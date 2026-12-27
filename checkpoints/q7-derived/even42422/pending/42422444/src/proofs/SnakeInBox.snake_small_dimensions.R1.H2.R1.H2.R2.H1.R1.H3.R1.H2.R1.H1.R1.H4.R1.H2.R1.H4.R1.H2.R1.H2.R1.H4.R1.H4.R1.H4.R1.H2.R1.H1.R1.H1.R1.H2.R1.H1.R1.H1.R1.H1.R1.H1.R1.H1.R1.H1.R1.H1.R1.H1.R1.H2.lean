import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s40681 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195235) (lf 134150485868566) (lf 90117)) (node (lf 7583703087) (lf 113260637044808) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 9371783751342576058408) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672215) (lf 15973228654) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 112161730035853) (lf 94568939094032) (lf 8707745992987516633114) (lf 112161730035853)) (node (lf 12416622761) (lf 138549404860528) (lf 12416622761) (lf 12416622761)) (node (lf 1108004270018969750) (lf 9371864822732938641460) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 114852675792889672121417788) (lf 675614713446580232) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 50029725442059) (lf 1134996726765027356) (lf 14093533222) (lf 50029725442059)) (node (lf 516157) (lf 774704900767727644) (lf 516157) (lf 516157)) (node (lf 6376087639) (lf 981896876469731404) (lf 6376087639) (lf 6376087639)) (node (lf 3440913) (lf 7748326142271943819276) (lf 3440913) (lf 3440913))) (node (node (lf 10773132750418941878306) (lf 1135001675037114412) (lf 130857722298476) (lf 10773132750418941878306)) (node (lf 7181295693) (lf 92363808899102) (lf 7181295693) (lf 7181295693)) (node (lf 68726792233005) (lf 78073983025166) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506487) (lf 9529868302) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40133315338245) (lf 3408241) (lf 9076680872263355498518) (lf 40133315338245)) (node (lf 1482805) (lf 963882481382768716) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 7527109346167288709164) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775554793) (lf 1157554859760517188) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 44531361898509) (lf 13087146000) (lf 9003083049351756234778) (lf 44531361898509)) (node (lf 94905178124558541550665754) (lf 92361661333520) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885013) (lf 1135007169977909302) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634616894) (lf 9127100424) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 119857237680266) (lf 113260637044766) (lf 945864778902454310) (lf 119857237680266)) (node (lf 1548473) (lf 8043537106642709839900) (lf 1548473) (lf 1548473)) (node (lf 106390194915959185433296928) (lf 981902374027870294) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3277083) (lf 127552744914956) (lf 3277083) (lf 3277083))) (node (node (lf 31338833174537) (lf 95668451278894) (lf 1044943972181000242) (lf 31338833174537)) (node (lf 7315529805) (lf 963869282075574302) (lf 7315529805) (lf 7315529805)) (node (lf 62129856700463) (lf 17248206870) (lf 62129856700463) (lf 62129856700463)) (node (lf 3260741) (lf 7305793436785970806798) (lf 3260741) (lf 3260741)))) (node (node (node (lf 106507) (lf 3408249) (lf 891797393312612378) (lf 106507)) (node (lf 65424767508519) (lf 113262784806990) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443449557) (lf 810743595270570030) (lf 16443449557) (lf 16443449557)) (node (lf 68727731871803) (lf 1126027460996972648) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14228553884) (lf 918823944382414872) (lf 14093533220) (lf 14228553884)) (node (lf 8389107765) (lf 702645109585575960) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357961242) (lf 8043735281518988918842) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105599) (lf 1107960283042988040) (lf 2105599) (lf 2105599))) (node (node (lf 121508719730843) (lf 819747502097350696) (lf 15570108466) (lf 121508719730843)) (node (lf 42336097181701) (lf 837755297430192156) (lf 42336097181701) (lf 42336097181701)) (node (lf 1908841) (lf 10805641224) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 9002902897670079692812) (lf 3227941) (lf 3227941))) (node (node (lf 1044936280432255112) (lf 1135006073083625524) (lf 8781695121958818873412) (lf 1044936280432255112)) (node (lf 130306960629901) (lf 112155286896670) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722499121) (lf 1056804) (lf 62129722499121) (lf 62129722499121)) (node (lf 3260747) (lf 9076842997451894620174) (lf 3260747) (lf 3260747)))) (node (node (node (lf 42333143965709) (lf 3473789) (lf 127553684439066) (lf 42333143965709)) (node (lf 135252682399894) (lf 117658683834454) (lf 135252682399894) (lf 135252682399894)) (node (lf 103366625961301253300994070) (lf 9371864819434403758126) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144052860663447770) (lf 8707493781512778776584) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 14362787991) (lf 837759151358033948) (lf 1107993268392067108) (lf 14362787991)) (node (lf 4228341807) (lf 6715425574329711493144) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 981902372551442504) (lf 8389369941) (lf 8389369941)) (node (lf 3449251) (lf 8707908112678497615880) (lf 3449251) (lf 3449251))) (node (node (lf 86441664369572614550798350) (lf 1134999476013858856) (lf 129755660517446) (lf 86441664369572614550798350)) (node (lf 13826056386) (lf 8043708243428550230044) (lf 13826056386) (lf 13826056386)) (node (lf 893035) (lf 76974471397388) (lf 893035) (lf 893035)) (node (lf 3440941) (lf 9076473702282449567758) (lf 3440941) (lf 3440941))) (node (node (lf 26941189316623) (lf 1144021519950659638) (lf 9003083080138081812562) (lf 26941189316623)) (node (lf 114912858267791) (lf 981902372551442462) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905641074869) (lf 13153894433) (lf 136905641074869) (lf 136905641074869)) (node (lf 3359063) (lf 891795194289356822) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335435) (lf 3342691) (lf 891795194289471510) (lf 1335435)) (node (lf 3288670225) (lf 117658683621448) (lf 3288670225) (lf 3288670225)) (node (lf 14027440332) (lf 1144006672785145896) (lf 14027440332) (lf 14027440332)) (node (lf 139654621749462) (lf 16509747233) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 43432789811215) (lf 100066497314832) (lf 7748524308352129875994) (lf 43432789811215)) (node (lf 16711622825) (lf 1135043453861691427) (lf 16711622825) (lf 16711622825)) (node (lf 5973401673) (lf 9371783759039157452854) (lf 5973401673) (lf 5973401673)) (node (lf 139105067245757) (lf 7305586267904576503816) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 50031738740763) (lf 92369915805726) (lf 16375513126) (lf 50031738740763)) (node (lf 499769) (lf 837755296490438684) (lf 499769) (lf 499769)) (node (lf 8523604055) (lf 1117004865827897420) (lf 8523604055) (lf 8523604055)) (node (lf 3211543) (lf 882782497342259212) (lf 3211543) (lf 3211543))) (node (node (lf 30239724216359) (lf 837765199141748782) (lf 134156391448686) (lf 30239724216359)) (node (lf 7181279243) (lf 1116985074618007582) (lf 7181279243) (lf 7181279243)) (node (lf 13429788191944845393964) (lf 1157552657113350158) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3506491) (lf 127552879132686) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40134926082057) (lf 3506545) (lf 9076689879462610255894) (lf 40134926082057)) (node (lf 64325524299827) (lf 112161125695564) (lf 64325524299827) (lf 64325524299827)) (node (lf 12544200349672429731908) (lf 7600977387255553949740) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905775456441) (lf 945864784204152902) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 82208726765350394861289480) (lf 139648916504592) (lf 3355754532) (lf 82208726765350394861289480)) (node (lf 104466222637210) (lf 139646432690192) (lf 104466222637210) (lf 104466222637210)) (node (lf 1794139) (lf 963872580610621498) (lf 1794139) (lf 1794139)) (node (lf 140204578889919) (lf 1044909887320260616) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1286173) (lf 117660831105054) (lf 1107994367903711270) (lf 1286173)) (node (lf 1515697) (lf 9297933718055750565916) (lf 1515697) (lf 1515697)) (node (lf 1810593) (lf 1144034160576168026) (lf 1810593) (lf 1810593)) (node (lf 3440925) (lf 135249326424076) (lf 3440925) (lf 3440925))) (node (node (lf 57728185999397) (lf 1135014320159031342) (lf 1108000964973576242) (lf 57728185999397)) (node (lf 7315496973) (lf 927841584031383582) (lf 7315496973) (lf 7315496973)) (node (lf 13503521126143666798638) (lf 1062938032812687382) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3211591) (lf 9224254820455253835790) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597722763) (lf 3506553) (lf 1098962979258662938) (lf 9597722763)) (node (lf 65424633258023) (lf 1144027565989544014) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002018649834406084) (lf 9297996778346138517550) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13946306041455445885018) (lf 1157562559026380908) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 47832447000599) (lf 89620399128600) (lf 16375513124) (lf 47832447000599)) (node (lf 12685107381) (lf 810731499300306968) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855771) (lf 9298140900131284402234) (lf 138003407855771) (lf 138003407855771)) (node (lf 3187075) (lf 115457848393736) (lf 3187075) (lf 3187075))) (node (node (lf 17044242358287) (lf 918826693899681832) (lf 16509747250) (lf 17044242358287)) (node (lf 1459212463588810756) (lf 7896044218846057807900) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 66527500509225) (lf 1044909887320236040) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162407) (lf 8781713105571002810380) (lf 3162407) (lf 3162407))) (node (node (lf 59926403915789) (lf 918834390481076278) (lf 9076861041537218084932) (lf 59926403915789)) (node (lf 1062970472298815628) (lf 119852807815198) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 111225898279994892218925104) (lf 311329) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3457357) (lf 9003083042754686468110) (lf 3457357) (lf 3457357)))) (node (node (node (lf 42334217805837) (lf 3383707) (lf 135250265948186) (lf 42334217805837)) (node (lf 3825655833) (lf 1135024766928781398) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415315) (lf 9298140893534214635566) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135045110511911098) (lf 639585916427550728) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 10330573028833030774792) (lf 918823944650850332) (lf 1126008766681628708) (lf 10330573028833030774792)) (node (lf 4228309023) (lf 7896026202248525037592) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 1117012562409111624) (lf 8389369885) (lf 8389369885)) (node (lf 3383707) (lf 8781713103371979554824) (lf 3383707) (lf 3383707))) (node (node (lf 270365) (lf 810742501865848876) (lf 137452242026566) (lf 270365)) (node (lf 48933166964805) (lf 8043744272225569259548) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960235) (lf 945844441829752844) (lf 16040960235) (lf 16040960235)) (node (lf 3457327) (lf 8559982882616152113166) (lf 3457327) (lf 3457327))) (node (node (lf 91277957943850287122137102) (lf 927843788759089210) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114363102445710) (lf 1144034160575987742) (lf 114363102445710) (lf 114363102445710)) (node (lf 136355885252788) (lf 13288128545) (lf 136355885252788) (lf 136355885252788)) (node (lf 3539287) (lf 10066640918) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 2483101701) (lf 3178861) (lf 1107967979624480790) (lf 2483101701)) (node (lf 11879702697) (lf 13087146056) (lf 11879702697) (lf 11879702697)) (node (lf 185823237144659) (lf 9371927866530652176424) (lf 185823237144659) (lf 185823237144659)) (node (lf 139654554370230) (lf 17249026170) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 9961593105864873598986) (lf 112161125400592) (lf 9076689881661633511450) (lf 9961593105864873598986)) (node (lf 33539064487963) (lf 1144052856904466556) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901717) (lf 1135007169977581622) (lf 8120901717) (lf 8120901717)) (node (lf 9445872513900345000124) (lf 9002686722688942260232) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10404369013426501156891) (lf 98966985670686) (lf 108856349179942) (lf 10404369013426501156891)) (node (lf 466993) (lf 963856087935860764) (lf 466993) (lf 466993)) (node (lf 8523603999) (lf 9372081008709192351820) (lf 8523603999) (lf 8523603999)) (node (lf 3375385) (lf 882782497342275596) (lf 3375385) (lf 3375385))) (node (node (lf 1324087980348203042) (lf 927837191689322542) (lf 137455329034356) (lf 1324087980348203042)) (node (lf 7181393931) (lf 981879282806915102) (lf 7181393931) (lf 7181393931)) (node (lf 138554371817644) (lf 1098956383061966862) (lf 138554371817644) (lf 138554371817644)) (node (lf 3440961) (lf 135249460641806) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205152083657170948) (lf 3277173) (lf 9003056025554968707094) (lf 9740205152083657170948)) (node (lf 11363716799950966136868) (lf 1144026466477916236) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14564368595) (lf 927836088755142700) (lf 14564368595) (lf 14564368595)) (node (lf 136905641107641) (lf 1157552661676752978) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12147990681) (lf 774708756306296856) (lf 127550328455204) (lf 12147990681)) (node (lf 137451705688218) (lf 981886979388424208) (lf 137451705688218) (lf 137451705688218)) (node (lf 6376087635) (lf 1144016568389795898) (lf 6376087635) (lf 6376087635)) (node (lf 1153061709118619838) (lf 9127116808) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10478164998020239958042) (lf 136350381572126) (lf 1062977062656868390) (lf 10478164998020239958042)) (node (lf 2105521) (lf 9297942725255005323292) (lf 2105521) (lf 2105521)) (node (lf 2105553) (lf 1144050653250650224) (lf 2105553) (lf 2105553)) (node (lf 3359007) (lf 1062926485121548300) (lf 3359007) (lf 3359007))) (node (node (lf 89464347826477860678582280) (lf 98966985834548) (lf 1126035154961088562) (lf 89464347826477860678582280)) (node (lf 59928551661581) (lf 102259413696542) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407411798191) (lf 1157560354231730198) (lf 131407411798191) (lf 131407411798191)) (node (lf 3342663) (lf 8781541969884674048014) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1155085) (lf 3244411) (lf 882790193923670042) (lf 1155085)) (node (lf 65424633159703) (lf 116559172206676) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 954858784151896110) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204713140459) (lf 1157562559563251828) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 10256777044239291973655) (lf 89620666892316) (lf 108856349179940) (lf 10256777044239291973655)) (node (lf 12685058221) (lf 981868287690522648) (lf 12685058221) (lf 12685058221)) (node (lf 137453719216282) (lf 9298276008120105762874) (lf 137453719216282) (lf 137453719216282)) (node (lf 3252619) (lf 134149546344456) (lf 3252619) (lf 3252619))) (node (node (lf 52228882915343) (lf 954870334661230632) (lf 127556503011396) (lf 52228882915343)) (node (lf 116561924366530) (lf 9297996768450533867548) (lf 116561924366530) (lf 116561924366530)) (node (lf 2031849) (lf 1125988426656464904) (lf 2031849) (lf 2031849)) (node (lf 3309863) (lf 82472901722126) (lf 3309863) (lf 3309863))) (node (node (lf 130304812884109) (lf 963870386754863158) (lf 9224480030123436720196) (lf 130304812884109)) (node (lf 6375989319) (lf 981896874993221662) (lf 6375989319) (lf 6375989319)) (node (lf 66528305913909) (lf 17247387686) (lf 66528305913909) (lf 66528305913909)) (node (lf 3162451) (lf 84672461881366) (lf 3162451) (lf 3162451)))) (node (node (node (lf 95118293049483) (lf 3506559) (lf 945840589646479386) (lf 95118293049483)) (node (lf 8120639541) (lf 119857707090010) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415255) (lf 9298276001523035996206) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727732084797) (lf 7305550239107557474312) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 101715094462601) (lf 954852741669879836) (lf 1071984262045827108) (lf 101715094462601)) (node (lf 8523341855) (lf 954846689523990552) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 1135043453861691464) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 8707502790911056789516) (lf 3178765) (lf 3178765))) (node (node (lf 1319065) (lf 918828892922937388) (lf 134154512400466) (lf 1319065)) (node (lf 57729259986953) (lf 9371927859933582409756) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 1157559254048997388) (lf 1941613) (lf 1941613)) (node (lf 3227955) (lf 1044913185855143950) (lf 3227955) (lf 3227955))) (node (node (lf 130854635831471) (lf 981891933633462330) (lf 130854635831471) (lf 130854635831471)) (node (lf 1712209) (lf 1144052852273938462) (lf 1712209) (lf 1712209)) (node (lf 69827109511255) (lf 14094180434) (lf 69827109511255) (lf 69827109511255)) (node (lf 3375457) (lf 1107967979624382486) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 4630814725) (lf 3244399) (lf 8560172038198548529174) (lf 4630814725)) (node (lf 11289668611578937106466) (lf 138551552344136) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 117661972979906) (lf 9297942734051098345516) (lf 117661972979906) (lf 117661972979906)) (node (lf 113643749955258445950943320) (lf 141303753916466) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 113261375774858) (lf 117658683621392) (lf 9224317877447106904090) (lf 113261375774858)) (node (lf 67624193450011) (lf 85763920461840) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901657) (lf 9371873831031705026614) (lf 8120901657) (lf 8120901657)) (node (lf 69827243729007) (lf 7305604282303086018568) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 120407060603019) (lf 10939334686) (lf 891820483057057830) (lf 120407060603019)) (node (lf 1564857) (lf 1134992876326076444) (lf 1564857) (lf 1564857)) (node (lf 761945) (lf 9372062995410194464846) (lf 761945) (lf 761945)) (node (lf 3490073) (lf 9395650572) (lf 3490073) (lf 3490073))) (node (node (lf 22542605918217) (lf 963865988708352046) (lf 1098986069003108402) (lf 22542605918217)) (node (lf 1486246157188956170) (lf 1135002771930857502) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 1957999) (lf 1157562552718147598) (lf 1957999) (lf 1957999)) (node (lf 3547567) (lf 1044913185855258638) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11275534473) (lf 3252619) (lf 9076897045045469675542) (lf 11275534473)) (node (lf 1499191) (lf 963883583041880142) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 1116987273641852972) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445854496202495295672) (lf 1157562557281550418) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12080873624) (lf 837759151089598488) (lf 137447141064740) (lf 12080873624)) (node (lf 4094124061) (lf 139646433361936) (lf 4094124061) (lf 4094124061)) (node (lf 8255135827) (lf 9298077849736501100602) (lf 8255135827) (lf 8255135827)) (node (lf 1056895) (lf 1044909887320277000) (lf 1056895) (lf 1056895))) (node (node (lf 12684861595) (lf 774711505823563816) (lf 1108019656671526950) (lf 12684861595)) (node (lf 1630403) (lf 7822239228152575868956) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 137449759055994) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 9076680866765797359628) (lf 3490079) (lf 3490079))) (node (node (lf 101166882300040) (lf 963869287243235380) (lf 9076689904751377694788) (lf 101166882300040)) (node (lf 130306155323533) (lf 102262098051102) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344681134) (lf 17248239642) (lf 131407344681134) (lf 131407344681134)) (node (lf 3539273) (lf 9076743918260092289038) (lf 3539273) (lf 3539273)))) (node (node (node (lf 42334217674763) (lf 3375485) (lf 10335174682) (lf 42334217674763)) (node (lf 104465954168982) (lf 1135023665269669972) (lf 104465954168982) (lf 104465954168982)) (node (lf 47834326425623) (lf 1116988373153153070) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067032763) (lf 630578717172793352) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12215058583) (lf 783715955829489692) (lf 1044942872669356068) (lf 12215058583)) (node (lf 16980091053) (lf 6420223625954293252120) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 1144026463994478664) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 1107960283043086344) (lf 3318163) (lf 3318163))) (node (node (lf 52231030431767) (lf 981891932425502760) (lf 135253084520516) (lf 52231030431767)) (node (lf 179225630408775) (lf 7822338307344378200092) (lf 179225630408775) (lf 179225630408775)) (node (lf 16644907176) (lf 9395511308) (lf 16644907176) (lf 16644907176)) (node (lf 3506473) (lf 8559964868217642598414) (lf 3506473) (lf 3506473))) (node (node (lf 1062952877965025420) (lf 107214598438966) (lf 8781695123058330501190) (lf 1062952877965025420)) (node (lf 7449731087) (lf 113257214492702) (lf 7449731087) (lf 7449731087)) (node (lf 1675405039931916340) (lf 409633) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3293523) (lf 9076491721079005593622) (lf 3293523) (lf 3293523)))) (node (node (node (lf 94568470126730) (lf 107212852920336) (lf 1125984577425653786) (lf 94568470126730)) (node (lf 12416639157) (lf 1144034163059310682) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 9371765743541136310324) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366077) (lf 8781289765007005958152) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7969822190145161576584) (lf 981874339434151964) (lf 1126030756914511908) (lf 7969822190145161576584)) (node (lf 12819292335) (lf 1143997876692123672) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 9298086866831360507980) (lf 16980353229) (lf 16980353229)) (node (lf 3244303) (lf 9076473701182937939980) (lf 3244303) (lf 3244303))) (node (node (lf 417827) (lf 963864889196724268) (lf 130857453863016) (lf 417827)) (node (lf 99135164195684672269221896) (lf 783718697226534942) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 59930564993069) (lf 9529729038) (lf 59930564993069) (lf 59930564993069)) (node (lf 3391797) (lf 78068681326606) (lf 3391797) (lf 3391797))) (node (node (lf 1450033) (lf 1135009371618508858) (lf 1450033) (lf 1450033)) (node (lf 5436465169) (lf 819747495990444072) (lf 5436465169) (lf 5436465169)) (node (lf 1684415537923154006) (lf 15570575464) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3490145) (lf 115458787917846) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3228003) (lf 135249997512726) (lf 286725)) (node (lf 3288703017) (lf 113262784528456) (lf 3288703017) (lf 3288703017)) (node (lf 5436416017) (lf 954855485617012776) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672183) (lf 17248927854) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1171471) (lf 95668450738192) (lf 9002893898167406329882) (lf 1171471)) (node (lf 12416622745) (lf 138551552344176) (lf 12416622745) (lf 12416622745)) (node (lf 1108003719927611542) (lf 1144013269855240244) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 114852675792886373586534460) (lf 82472499068936) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 50031738724379) (lf 1144000075715076124) (lf 15570108454) (lf 50031738724379)) (node (lf 516153) (lf 783712100156686364) (lf 516153) (lf 516153)) (node (lf 8523604059) (lf 9150566957436944203852) (lf 8523604059) (lf 8523604059)) (node (lf 3457297) (lf 8559982881516640485388) (lf 3457297) (lf 3457297))) (node (node (lf 10773096719422698307588) (lf 1144008874291871788) (lf 134156257230956) (lf 10773096719422698307588)) (node (lf 5302231051) (lf 918826688060915742) (lf 5302231051) (lf 5302231051)) (node (lf 13429788193594314408012) (lf 882794047180668942) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3359035) (lf 107761669537806) (lf 3359035) (lf 3359035)))) (node (node (node (lf 22541666230281) (lf 3441009) (lf 7748524306153106620438) (lf 22541666230281)) (node (lf 31339638579237) (lf 963882483530252364) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610195) (lf 8043618180232095678508) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905775554777) (lf 1157555959272161348) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 26939175854089) (lf 136350381572112) (lf 9224443978236673507354) (lf 26939175854089)) (node (lf 11585104751533025091610) (lf 102258473943056) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564368537) (lf 1144014369366868022) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186097745982) (lf 74770146426888) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 119859250954395) (lf 116559171977246) (lf 1044943972181000230) (lf 119859250954395)) (node (lf 1548465) (lf 6862963500321660567580) (lf 1548465) (lf 1548465)) (node (lf 1810649) (lf 1144031961552912470) (lf 1810649) (lf 1810649)) (node (lf 3293467) (lf 129751768203276) (lf 3293467) (lf 3293467))) (node (node (lf 57728185999399) (lf 107214061568046) (lf 1071965570347876402) (lf 57728185999399)) (node (lf 6241755205) (lf 981883680853491742) (lf 6241755205) (lf 6241755205)) (node (lf 69826438324271) (lf 141297310908438) (lf 69826438324271) (lf 69826438324271)) (node (lf 3293509) (lf 8560172033800502018062) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1812062219) (lf 3424633) (lf 945840589646364698) (lf 1812062219)) (node (lf 34638307680295) (lf 1117005968225271886) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832804037) (lf 9297978763947629002798) (lf 14832804037) (lf 14832804037)) (node (lf 69827243630651) (lf 1157562558757945448) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1237015) (lf 927831143637172248) (lf 15570108452) (lf 1237015)) (node (lf 4094009373) (lf 8043483061248158040088) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139091) (lf 8043744288718243676218) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105597) (lf 9127215112) (lf 2105597) (lf 2105597))) (node (node (lf 12684861581) (lf 837761900606865448) (lf 15838576690) (lf 12684861581)) (node (lf 46734143692805) (lf 7527109337371195686940) (lf 46734143692805) (lf 46734143692805)) (node (lf 66528037642313) (lf 9127862280) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260709) (lf 8707809035685718540300) (lf 3260709) (lf 3260709))) (node (node (lf 1044936280432255112) (lf 1144013272338382900) (lf 9003056050843736145988) (lf 1044936280432255112)) (node (lf 1062970472298815684) (lf 113254932742174) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 111225898279995991999184944) (lf 2105380) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3293515) (lf 8781713106670514438158) (lf 3293515) (lf 3293515)))) (node (node (node (lf 42334217707533) (lf 3506557) (lf 129752707727386) (lf 42334217707533)) (node (lf 1515577) (lf 117660831318102) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 927837188266770478) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144052860663447738) (lf 5534662808028219293704) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1253401) (lf 878304192388087836) (lf 1126007667169984548) (lf 1253401)) (node (lf 4228341791) (lf 810731500642664472) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 1117010363385823304) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 8781695088973470040072) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572614550765582) (lf 1135014319756378152) (lf 130855172161606) (lf 86441664369572614550765582)) (node (lf 14362927298) (lf 9298086840443081441308) (lf 14362927298) (lf 14362927298)) (node (lf 8255299691) (lf 882794047046451212) (lf 8255299691) (lf 8255299691)) (node (lf 3457325) (lf 84671925010446) (lf 3457325) (lf 3457325))) (node (node (lf 61026184060967) (lf 102259413696547) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405666967695) (lf 119854284357662) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104664330421) (lf 13154656324) (lf 139104664330421) (lf 139104664330421)) (node (lf 3424599) (lf 1044917583901655062) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597579) (lf 3178857) (lf 945838390623223830) (lf 1597579)) (node (lf 7583703081) (lf 117660831105096) (lf 7583703081) (lf 7583703081)) (node (lf 1728595) (lf 9371864816135868874792) (lf 1728595) (lf 1728595)) (node (lf 139654621749430) (lf 17248993398) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 43433863553039) (lf 102265520603152) (lf 8560181047596826542106) (lf 43433863553039)) (node (lf 16711622809) (lf 1135043456478969976) (lf 16711622809) (lf 16711622809)) (node (lf 8120901719) (lf 954863182198407222) (lf 8120901719) (lf 8120901719)) (node (lf 139105067180253) (lf 7748308125674411048968) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 50031738707979) (lf 94568939094046) (lf 16509747238) (lf 50031738707979)) (node (lf 499761) (lf 85766739050524) (lf 499761) (lf 499761)) (node (lf 6376054815) (lf 1144026463994773580) (lf 6376054815) (lf 6376054815)) (node (lf 3277079) (lf 1044912086343516172) (lf 3277079) (lf 3277079))) (node (node (lf 10846928735012546469922) (lf 95668450951214) (lf 135255903092846) (lf 10846928735012546469922)) (node (lf 7181393999) (lf 837764092583575582) (lf 7181393999) (lf 7181393999)) (node (lf 139104127639725) (lf 1157554856136638478) (lf 139104127639725) (lf 139104127639725)) (node (lf 3350935) (lf 129751902421006) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061028098951421956) (lf 3539313) (lf 9224263832052555104278) (lf 9740061028098951421956)) (node (lf 64324987412517) (lf 1117004868713644108) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262711230546) (lf 8043699245025388494892) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905775325369) (lf 1044943973859000390) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 82209907429036952849072140) (lf 89620398456856) (lf 107756703236132) (lf 82209907429036952849072140)) (node (lf 137451705696443) (lf 1144008871808172048) (lf 137451705696443) (lf 137451705696443)) (node (lf 51133398278171) (lf 981886979388538938) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204578824383) (lf 1062924286098178056) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 51129237069837) (lf 119857706909726) (lf 1126008766681628710) (lf 51129237069837)) (node (lf 1515681) (lf 9371720694350722990108) (lf 1515681) (lf 1515681)) (node (lf 1777873) (lf 9298276025712291807322) (lf 1777873) (lf 1777873)) (node (lf 3473693) (lf 137448349712396) (lf 3473693) (lf 3473693))) (node (node (lf 57727112224777) (lf 1144009973803499566) (lf 1108013059601662002) (lf 57727112224777)) (node (lf 44535388872717) (lf 981884780365135902) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584176538449985582) (lf 1071945232067444758) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3227975) (lf 7748524301755060109326) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10403029131) (lf 3539321) (lf 1125984577425539098) (lf 10403029131)) (node (lf 65424633258007) (lf 963886879429279828) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 9371783754641110941742) (lf 1761367) (lf 1761367)) (node (lf 13946306041455445753914) (lf 1157559260625666158) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 47832447049751) (lf 1116982327987077144) (lf 16509747236) (lf 47832447049751)) (node (lf 12685107373) (lf 819738698689265688) (lf 12685107373) (lf 12685107373)) (node (lf 137453719216338) (lf 9371927876426256826426) (lf 137453719216338) (lf 137453719216338)) (node (lf 3195139) (lf 127552476479496) (lf 3195139) (lf 3195139))) (node (node (lf 34636696870935) (lf 927833893154439208) (lf 16778215474) (lf 34636696870935)) (node (lf 1459212463857246212) (lf 8043618171436002656284) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1621361844068098088) (lf 1157552656710696968) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3211559) (lf 9003074034455920082956) (lf 3211559) (lf 3211559))) (node (node (lf 11068316686594672459788) (lf 927841589735833654) (lf 9003083072441500418116) (lf 11068316686594672459788)) (node (lf 1062970472097415308) (lf 136347495497758) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007157) (lf 1318950) (lf 2007157) (lf 2007157)) (node (lf 3490125) (lf 9076870019049658892302) (lf 3490125) (lf 3490125)))) (node (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 137449289236506) (lf 81000833945388945089052676)) (node (lf 8120639543) (lf 1144031964036055126) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748119) (lf 1116988373153480750) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144052309766652090) (lf 78074452492296) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 10268893321) (lf 918841536836894748) (lf 1062964968028782628) (lf 10268893321)) (node (lf 8523341879) (lf 9371765728147973521432) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 1135026961187029064) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 9076861008551869251592) (lf 3178761) (lf 3178761))) (node (node (lf 270361) (lf 819749701120606252) (lf 127557442535506) (lf 270361)) (node (lf 57729259987013) (lf 981870488190664732) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846266603) (lf 1157540562351046668) (lf 16846266603) (lf 16846266603)) (node (lf 3506479) (lf 8781343811501069385742) (lf 3506479) (lf 3506479))) (node (node (lf 131403519221903) (lf 954865386523361338) (lf 131403519221903) (lf 131403519221903)) (node (lf 130855844044942) (lf 138546787516446) (lf 130855844044942) (lf 130855844044942)) (node (lf 138554908508340) (lf 13288611910) (lf 138554908508340) (lf 138554908508340)) (node (lf 3359067) (lf 891795194289373206) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 4630585349) (lf 3244397) (lf 1125982378402398230) (lf 4630585349)) (node (lf 11879686313) (lf 136347495497763) (lf 11879686313) (lf 11879686313)) (node (lf 185823505580115) (lf 1144006672785473576) (lf 185823505580115) (lf 185823505580115)) (node (lf 2039929) (lf 108862456250418) (lf 2039929) (lf 2039929))) (node (node (lf 113811198697611) (lf 113260637044752) (lf 9224263834251578359834) (lf 113811198697611)) (node (lf 67624059232307) (lf 83564897173520) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973385241) (lf 1144014369366540342) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513899808129212) (lf 9076473698983914684424) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10404369013426366930954) (lf 100066497314846) (lf 127550328553510) (lf 10404369013426366930954)) (node (lf 1056825) (lf 981870486713778204) (lf 1056825) (lf 1056825)) (node (lf 778333) (lf 981897975981359182) (lf 778333) (lf 778333)) (node (lf 3408153) (lf 1044912086343532556) (lf 3408153) (lf 3408153))) (node (node (lf 1384489) (lf 927848737299611694) (lf 137455463252086) (lf 1384489)) (node (lf 1486246157188972620) (lf 95662343831582) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 130307833036972) (lf 1157559254183215118) (lf 130307833036972) (lf 130307833036972)) (node (lf 3473729) (lf 137448483930126) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11275534473) (lf 3309941) (lf 9076843001849941131286) (lf 11275534473)) (node (lf 16443187381) (lf 1144026468625399884) (lf 16443187381) (lf 16443187381)) (node (lf 121510330785989) (lf 9371873825534146887724) (lf 121510330785989) (lf 121510330785989)) (node (lf 9445854497302812360920) (lf 1157555960211685458) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14295474329) (lf 783715955561054232) (lf 129749620146212) (lf 14295474329)) (node (lf 1548349) (lf 1144026463994478608) (lf 1548349) (lf 1548349)) (node (lf 67626341195859) (lf 8043699252721969889338) (lf 67626341195859) (lf 67626341195859)) (node (lf 1153061709118554302) (lf 74770146443272) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 85837127663781805736280076) (lf 138549404860446) (lf 1071984262045827110) (lf 85837127663781805736280076)) (node (lf 2105505) (lf 6862999529118679597084) (lf 2105505) (lf 2105505)) (node (lf 1712289) (lf 1144052852273938544) (lf 1712289) (lf 1712289)) (node (lf 3408159) (lf 1107962482066341900) (lf 3408159) (lf 3408159))) (node (node (lf 89464347826477860678565896) (lf 918833290969448500) (lf 8707755023276515573828) (lf 89464347826477860678565896)) (node (lf 100344827939109294114897932) (lf 954865381221548062) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773255855) (lf 1125988427595989014) (lf 140203773255855) (lf 140203773255855)) (node (lf 3424585) (lf 9002902898769591320590) (lf 3424585) (lf 3424585)))) (node (node (node (lf 15944059559947) (lf 3277179) (lf 945840589646381082) (lf 15944059559947)) (node (lf 93696104730989123407855638) (lf 116561319690324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641470535) (lf 963865983540854830) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204713140443) (lf 1126035157578367094) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1252047979033067543) (lf 107212852936732) (lf 127550328553508) (lf 1252047979033067543)) (node (lf 12685058205) (lf 1116976278524903448) (lf 12685058205) (lf 12685058205)) (node (lf 137453652033690) (lf 9372062984415078187066) (lf 137453652033690) (lf 137453652033690)) (node (lf 3260675) (lf 135249057988616) (lf 3260675) (lf 3260675))) (node (node (lf 52231030431771) (lf 963862690173468712) (lf 129755526299716) (lf 52231030431771)) (node (lf 1630279) (lf 9371783744745506291740) (lf 1630279) (lf 1630279)) (node (lf 16644907176) (lf 675616918576742412) (lf 16644907176) (lf 16644907176)) (node (lf 3326247) (lf 675618012786769934) (lf 3326247) (lf 3326247))) (node (node (lf 103365905588364) (lf 963877534855512118) (lf 9076743949046417866822) (lf 103365905588364)) (node (lf 7449731143) (lf 112157702848542) (lf 7449731143) (lf 7449731143)) (node (lf 68727329169461) (lf 127550328455201) (lf 68727329169461) (lf 68727329169461)) (node (lf 3195219) (lf 693636809342795798) (lf 3195219) (lf 3195219)))) (node (node (node (lf 112710479093899) (lf 3539327) (lf 1071941381091901466) (lf 112710479093899)) (node (lf 3825541145) (lf 119859854573658) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164807) (lf 9372062977818008420398) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732019293) (lf 7748272096877392019464) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 119307280507017) (lf 954870333855924252) (lf 1108013059601661988) (lf 119307280507017)) (node (lf 12819325111) (lf 981868287690866712) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 1144050653250650184) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 8781289767206029213708) (lf 3244301) (lf 3244301))) (node (node (lf 1335331) (lf 918841537910636588) (lf 135254024044626) (lf 1335331)) (node (lf 57729796874309) (lf 1144000075715706908) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722712141) (lf 1157562552583929868) (lf 62129722712141) (lf 62129722712141)) (node (lf 3277107) (lf 1071934784022020110) (lf 3277107) (lf 3277107))) (node (node (lf 130853696299150) (lf 102265521045562) (lf 130853696299150) (lf 130853696299150)) (node (lf 5436465229) (lf 6641611585233067819048) (lf 5436465229) (lf 5436465229)) (node (lf 69827109511223) (lf 14093918290) (lf 69827109511223) (lf 69827109511223)) (node (lf 3408225) (lf 10066739222) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1122313) (lf 3285391) (lf 8707745990788493377558) (lf 1122313)) (node (lf 1378131176279400482) (lf 139648916504648) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 119860996235458) (lf 9371729710346070769708) (lf 119860996235458) (lf 119860996235458)) (node (lf 113643749955258445950812216) (lf 1157533969039278148) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13825851535) (lf 117660831105040) (lf 9003056027753991962650) (lf 13825851535)) (node (lf 67623924949019) (lf 837755296490422288) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384981) (lf 9298113876334496874550) (lf 14564384981) (lf 14564384981)) (node (lf 69827243728991) (lf 7748326140072920563720) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 120409073885339) (lf 13086818334) (lf 945863679390810150) (lf 120409073885339)) (node (lf 1564849) (lf 1144000075715035164) (lf 1564849) (lf 1564849)) (node (lf 1056861) (lf 9372081009808703979598) (lf 1056861) (lf 1056861)) (node (lf 3522841) (lf 107761535320076) (lf 3522841) (lf 3522841))) (node (node (lf 57727112241189) (lf 963877534318641198) (lf 1107993268392067122) (lf 57727112241189)) (node (lf 1486246157188972554) (lf 819754091852234782) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 69826572574827) (lf 141297310810134) (lf 69826572574827) (lf 69826572574827)) (node (lf 3178821) (lf 1071934784022134798) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138699) (lf 3277175) (lf 9224480004834669281302) (lf 1138699)) (node (lf 31339772796967) (lf 981897979403911246) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916741) (lf 1144008871808729132) (lf 14295916741) (lf 14295916741)) (node (lf 2056315) (lf 1157554862176436328) (lf 2056315) (lf 2056315))) (node (node (lf 14228357272) (lf 878304192119652376) (lf 409636) (lf 14228357272)) (node (lf 8389107771) (lf 1135043453861691408) (lf 8389107771) (lf 8389107771)) (node (lf 6107586587) (lf 9371864826031473524794) (lf 6107586587) (lf 6107586587)) (node (lf 1056893) (lf 1062924286098194440) (lf 1056893) (lf 1056893))) (node (node (lf 14832345243) (lf 783718705078321192) (lf 13153894450) (lf 14832345243)) (node (lf 1728707) (lf 8043600157037493141532) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1157502079175065608) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 9224254819355742208012) (lf 3522847) (lf 3522847))) (node (node (lf 127555698294953) (lf 981883685752750132) (lf 9076743947946906239044) (lf 127555698294953)) (node (lf 130306960629957) (lf 1116994970222805022) (lf 130306960629957) (lf 130306960629957)) (node (lf 139654017433774) (lf 1157562553523453978) (lf 139654017433774) (lf 139654017433774)) (node (lf 3162443) (lf 8707908115977032499214) (lf 3162443) (lf 3162443)))) (node (node (node (lf 15944059559941) (lf 3391869) (lf 107762474844186) (lf 15944059559941)) (node (lf 135252682408119) (lf 1135023667417153620) (lf 135252682408119) (lf 135252682408119)) (node (lf 65426781003799) (lf 1144009971320029230) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204578791643) (lf 76974940848136) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 14362542231) (lf 878297595318222876) (lf 1062957271447273508) (lf 14362542231)) (node (lf 16980091037) (lf 756688305114120216) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 113257214492744) (lf 8389369947) (lf 8389369947)) (node (lf 3326211) (lf 8560172030501967134728) (lf 3326211) (lf 3326211))) (node (node (lf 86440483642843358226989070) (lf 92369916395560) (lf 137452107808836) (lf 86440483642843358226989070)) (node (lf 179226167279687) (lf 918820093407363100) (lf 179226167279687) (lf 179226167279687)) (node (lf 1925227) (lf 10805673996) (lf 1925227) (lf 1925227)) (node (lf 3522857) (lf 8707538820807587446798) (lf 3522857) (lf 3522857))) (node (node (lf 129754989961356) (lf 1116992774085738550) (lf 9076843028238220197958) (lf 129754989961356)) (node (lf 61028197523471) (lf 1135020364117164062) (lf 61028197523471) (lf 61028197523471)) (node (lf 1675407238955171892) (lf 1318962) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3342675) (lf 82465922514966) (lf 3342675) (lf 3342675)))) (node (node (node (lf 112160656171146) (lf 10938990608) (lf 7305793443383040573466) (lf 112160656171146)) (node (lf 12416639145) (lf 136347495825443) (lf 12416639145) (lf 12416639145)) (node (lf 1108004270019068102) (lf 8043618184630142189620) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 114852675792889672658419804) (lf 9002650693891923230728) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269787) (lf 981891931620196380) (lf 409638) (lf 1269787)) (node (lf 17114325175) (lf 9371864807339775852568) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 9371873843126332932172) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 693631310845132812) (lf 3293455) (lf 3293455))) (node (node (lf 29140078370853) (lf 981879287706239020) (lf 134155988795496) (lf 29140078370853)) (node (lf 99135754527527676485877768) (lf 810740295393411102) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68727060930637) (lf 10805690382) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424565) (lf 882783596853903374) (lf 3424565) (lf 3424565))) (node (node (lf 3288719405) (lf 1144016570873266234) (lf 3288719405) (lf 3288719405)) (node (lf 5436448841) (lf 9297978760649094119464) (lf 5436448841) (lf 5436448841)) (node (lf 1684415537923153974) (lf 17248878696) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3514795) (lf 127553416003606) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286731) (lf 3260771) (lf 137449020801046) (lf 286731)) (node (lf 3288702993) (lf 116559171977288) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 963862685005971496) (lf 7583965201) (lf 7583965201)) (node (lf 136905775308983) (lf 16375513121) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 17043571204107) (lf 107214061027344) (lf 9076680874462378754074) (lf 17043571204107)) (node (lf 16711622837) (lf 139648916504688) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 837769591081353270) (lf 1777753) (lf 1777753)) (node (lf 139105067245805) (lf 675614714251886600) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 32437673615371) (lf 1144003926019784732) (lf 15838576678) (lf 32437673615371)) (node (lf 516145) (lf 810733698323562524) (lf 516145) (lf 516145)) (node (lf 6376087583) (lf 9298140910026889052236) (lf 6376087583) (lf 6376087583)) (node (lf 3490065) (lf 76968364376076) (lf 3490065) (lf 3490065))) (node (node (lf 10773132748219717271556) (lf 810743601377476654) (lf 135255768875116) (lf 10773132748219717271556)) (node (lf 7181393997) (lf 954855485616750622) (lf 7181393997) (lf 7181393997)) (node (lf 13429788193594314407980) (lf 1157532865903755278) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3391803) (lf 108861181181966) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133852274697) (lf 3457393) (lf 8560181045397803286550) (lf 40133852274697)) (node (lf 64325255864371) (lf 981896879892283468) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995625029) (lf 918828887084433452) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775554745) (lf 1157560357318737988) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 44531361898505) (lf 138549404860432) (lf 9224470999834437779482) (lf 44531361898505)) (node (lf 138001394393243) (lf 119852807471120) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711884953) (lf 9372062982216054931510) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711701987074490430) (lf 882780298319003656) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 981886983818403978) (lf 116561319460894) (lf 1071965570347876390) (lf 981886983818403978)) (node (lf 1548449) (lf 7527046286976412385308) (lf 1548449) (lf 1548449)) (node (lf 1810641) (lf 1117012562409291866) (lf 1810641) (lf 1810641)) (node (lf 3375389) (lf 130851279847436) (lf 3375389) (lf 3375389))) (node (node (lf 57727112241161) (lf 1116988376039227438) (lf 1107994367903711282) (lf 57727112241161)) (node (lf 7315497029) (lf 837769590141796382) (lf 7315497029) (lf 7315497029)) (node (lf 61030076637231) (lf 1044923634303172630) (lf 61030076637231) (lf 61030076637231)) (node (lf 3342661) (lf 8707745986390446866446) (lf 3342661) (lf 3342661)))) (node (node (node (lf 122891) (lf 3449251) (lf 1062934181702828058) (lf 122891)) (node (lf 65425170161715) (lf 1135020366734786638) (lf 65425170161715) (lf 65425170161715)) (node (lf 16443482325) (lf 9371765740242601426990) (lf 16443482325) (lf 16443482325)) (node (lf 69827243499579) (lf 1157559260491448428) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 30238650343447) (lf 963859940656201752) (lf 15838576676) (lf 30238650343447)) (node (lf 8389107757) (lf 9371648634557661675544) (lf 8389107757) (lf 8389107757)) (node (lf 121510733439131) (lf 981886980865081402) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105593) (lf 107761266884616) (lf 2105593) (lf 2105593))) (node (node (lf 14832345229) (lf 92369916067880) (lf 15972810802) (lf 14832345229)) (node (lf 46734412128261) (lf 7600896313666168111132) (lf 46734412128261) (lf 46734412128261)) (node (lf 66528037642281) (lf 1157532865501102088) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309861) (lf 8707908114877520871436) (lf 3309861) (lf 3309861))) (node (node (lf 1417261) (lf 837769597188259894) (lf 9076843027138708570180) (lf 1417261)) (node (lf 990906280989720716) (lf 116553870278686) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 111225898279995991998988336) (lf 127550328438817) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3342667) (lf 9003074035555431710734) (lf 3342667) (lf 3342667)))) (node (node (node (lf 24740957888517) (lf 3539325) (lf 130852219371546) (lf 24740957888517)) (node (lf 3825655861) (lf 1117010366271782998) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215052822) (lf 9150512897748741242926) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144052860663316666) (lf 5682236760618164142088) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10330573028833030774806) (lf 89620667236380) (lf 1044943972181000228) (lf 10330573028833030774806)) (node (lf 8523341883) (lf 7896017195049270280216) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 1135024762163740744) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 9003056017858387312648) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 1144006675268616232) (lf 134153707094086) (lf 1318945)) (node (lf 117661570228418) (lf 8043735265026314502172) (lf 117661570228418) (lf 117661570228418)) (node (lf 909419) (lf 1157532865769537548) (lf 909419) (lf 909419)) (node (lf 3506477) (lf 7305604285601620901902) (lf 3506477) (lf 3506477))) (node (node (lf 61026049777679) (lf 102265520717882) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532684431) (lf 1117012562409111582) (lf 131405532684431) (lf 131405532684431)) (node (lf 138555110105300) (lf 13154394180) (lf 138555110105300) (lf 138555110105300)) (node (lf 3473751) (lf 1071939182068531222) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 13020446858) (lf 3211625) (lf 1071939182068645910) (lf 13020446858)) (node (lf 7583703057) (lf 119857706909768) (lf 7583703057) (lf 7583703057)) (node (lf 50033618231379) (lf 9371900844932887904296) (lf 50033618231379) (lf 50033618231379)) (node (lf 136356019486902) (lf 16778215457) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 43433863667727) (lf 10939334672) (lf 8707755000186771390490) (lf 43433863667727)) (node (lf 9150418326558640242840) (lf 1144050655733727352) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973401625) (lf 963870381587365942) (lf 5973401625) (lf 5973401625)) (node (lf 139104664527069) (lf 8559964864919107715080) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10404224882845128286218) (lf 107213926793246) (lf 16778215462) (lf 10404224882845128286218)) (node (lf 499745) (lf 918820090991067164) (lf 499745) (lf 499745)) (node (lf 8523604047) (lf 9298276018015710412876) (lf 8523604047) (lf 8523604047)) (node (lf 3293463) (lf 1062926485121433612) (lf 3293463) (lf 3293463))) (node (node (lf 1324083581899038754) (lf 107214061240366) (lf 137454926381166) (lf 1324083581899038754)) (node (lf 6107553803) (lf 94562832187422) (lf 6107553803) (lf 6107553803)) (node (lf 139104127393965) (lf 1071934785297694734) (lf 139104127393965) (lf 139104127393965)) (node (lf 3375425) (lf 130851414065166) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205143287027277828) (lf 3178869) (lf 9076743922658138800150) (lf 9740205143287027277828)) (node (lf 11363464596172608782372) (lf 1135019267223158860) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 12544308438262711230532) (lf 9150503889449974857772) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136905641238745) (lf 1157552660871446598) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 82209907429036952849072136) (lf 107212584501272) (lf 108856349081636) (lf 82209907429036952849072136)) (node (lf 1126004373065261210) (lf 1135007169977434128) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241869851) (lf 1116994970222919738) (lf 6241869851) (lf 6241869851)) (node (lf 140204310388927) (lf 1071931485487136776) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10478020867438799962124) (lf 119859854393374) (lf 1108000964973576230) (lf 10478020867438799962124)) (node (lf 2105529) (lf 6862972507520915324956) (lf 2105529) (lf 2105529)) (node (lf 2105561) (lf 9372063002007264231514) (lf 2105561) (lf 2105561)) (node (lf 3490077) (lf 882782497342373900) (lf 3490077) (lf 3490077))) (node (node (lf 57727649128457) (lf 819754099167117364) (lf 1099009158747635762) (lf 57727649128457)) (node (lf 59929625468997) (lf 1135007169977434142) (lf 59929625468997) (lf 59929625468997)) (node (lf 140203773485263) (lf 1098966829831716886) (lf 140203773485263) (lf 140203773485263)) (node (lf 3260743) (lf 8560181040999756775438) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10403045515) (lf 3187075) (lf 10335076378) (lf 10403045515)) (node (lf 65425170161703) (lf 963886881576763476) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106587207) (lf 918829986596061230) (lf 48934106587207) (lf 48934106587207)) (node (lf 13946297033705294348346) (lf 1157560360137310318) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1252030385236410391) (lf 1134996726496591896) (lf 16778215460) (lf 1252030385236410391)) (node (lf 12685107357) (lf 837753097467183128) (lf 12685107357) (lf 12685107357)) (node (lf 120960977617050) (lf 1135009369001164858) (lf 120960977617050) (lf 120960977617050)) (node (lf 3219847) (lf 129751499767816) (lf 3219847) (lf 3219847))) (node (node (lf 52228882915351) (lf 927848736896958504) (lf 108864805060676) (lf 52228882915351)) (node (lf 13691822274) (lf 837755300114546716) (lf 13691822274) (lf 13691822274)) (node (lf 1621357445551554600) (lf 1157554855733985288) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3227943) (lf 9224434963340837355532) (lf 3227943) (lf 3227943))) (node (node (lf 11068532865974057410572) (lf 927848737836482614) (lf 9076870048736472842308) (lf 11068532865974057410572)) (node (lf 8707854109071898083468) (lf 138546787188766) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727597867093) (lf 1056806) (lf 68727597867093) (lf 68727597867093)) (node (lf 3359055) (lf 9224443971639603740686) (lf 3359055) (lf 3359055)))) (node (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 882790193923768346) (lf 81000834017446539126980612)) (node (lf 3825639465) (lf 1144031966183538774) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415303) (lf 1135002771931398190) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 639585917232857096) (lf 2072701) (lf 2072701))) (node (node (lf 12416393367) (lf 927831143905607708) (lf 1071972167417741348) (lf 12416393367)) (node (lf 4228243487) (lf 837753098406936600) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 1144034160575987784) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 9003083039456151584776) (lf 3211529) (lf 3211529))) (node (node (lf 270353) (lf 837764099630121004) (lf 129756465823826) (lf 270353)) (node (lf 40136939708425) (lf 9150566931048665137180) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846282987) (lf 1157552656979132428) (lf 16846282987) (lf 16846282987)) (node (lf 3162419) (lf 78067876003854) (lf 3162419) (lf 3162419))) (node (node (lf 131404458745999) (lf 963872585778118714) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071971074416623758) (lf 139646433361950) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1135043461982617780) (lf 17248600134) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 3440987) (lf 945838390623125526) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 2483134469) (lf 3342701) (lf 7305793441184017317910) (lf 2483134469)) (node (lf 97318457409704) (lf 136350381572168) (lf 97318457409704) (lf 97318457409704)) (node (lf 185823505596499) (lf 7600842279266732589100) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528440393833) (lf 108860308766770) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11678113930) (lf 113262784528400) (lf 8707809043382299934746) (lf 11678113930)) (node (lf 67624059232283) (lf 810731499300257808) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901705) (lf 9371864823832450269238) (lf 8120901705) (lf 8120901705)) (node (lf 9445872510601273245884) (lf 84671522357256) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10404369013426501148682) (lf 102265520603166) (lf 130849266090022) (lf 10404369013426501148682)) (node (lf 96718788214909369626001440) (lf 85769423405084) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778329) (lf 1117005965339525198) (lf 778329) (lf 778329)) (node (lf 3424537) (lf 1062926485121449996) (lf 3424537) (lf 3424537))) (node (node (lf 26940786663461) (lf 954858789453594670) (lf 891820483057057842) (lf 26940786663461)) (node (lf 1486237360290627594) (lf 927837185984806942) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 1135037413930401964) (lf 1107963582316724238) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3506497) (lf 882783596854001678) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1245321) (lf 3342709) (lf 8781713111068560949270) (lf 1245321)) (node (lf 16443220149) (lf 954876381639639118) (lf 16443220149) (lf 16443220149)) (node (lf 134705007206611) (lf 981879284283686956) (lf 134705007206611) (lf 134705007206611)) (node (lf 9445854497302812229816) (lf 1157560358258262098) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14295670937) (lf 810737553325326360) (lf 130849265991716) (lf 14295670937)) (node (lf 4094124085) (lf 113257214492688) (lf 4094124085) (lf 4094124085)) (node (lf 6376087579) (lf 918836586081779770) (lf 6376087579) (lf 6376087579)) (node (lf 1153061708850118846) (lf 882780298319020040) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10478164998020239958028) (lf 138551552344094) (lf 1108013059601661990) (lf 10478164998020239958028)) (node (lf 9445588753034933305504) (lf 8043591149838238384156) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1153042465383121056) (lf 9372081032898448162936) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3440927) (lf 8707745985290935238668) (lf 3440927) (lf 3440927))) (node (node (lf 128104984289417) (lf 927840490224205876) (lf 8781541999571487998020) (lf 128104984289417)) (node (lf 130306155323589) (lf 963872580610506782) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654017663182) (lf 10335035418) (lf 139654017663182) (lf 139654017663182)) (node (lf 3457353) (lf 9076689875064563744782) (lf 3457353) (lf 3457353)))) (node (node (node (lf 24740152582155) (lf 3309947) (lf 1107970178647638042) (lf 24740152582155)) (node (lf 93696104730989123407757334) (lf 1117009266760155220) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232641470487) (lf 981880382318772270) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204713140411) (lf 1157562559697469558) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1252047979033116695) (lf 756694358065217564) (lf 135247849472036) (lf 1252047979033116695)) (node (lf 16980091061) (lf 1134990677302820888) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 112157702848584) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 137448081276936) (lf 3285391) (lf 3285391))) (node (node (lf 34636696838159) (lf 963877533915988008) (lf 130855037943876) (lf 34636696838159)) (node (lf 47834058006599) (lf 981870486714122268) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908904) (lf 1157509776025010188) (lf 1908904) (lf 1908904)) (node (lf 3408169) (lf 7231799294908138962958) (lf 3408169) (lf 3408169))) (node (node (lf 129754989985965) (lf 981884785264377910) (lf 9224317901636362715206) (lf 129754989985965)) (node (lf 5302181903) (lf 1135019264605519902) (lf 5302181903) (lf 5302181903)) (node (lf 1675407239156768852) (lf 141303753916454) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3227987) (lf 7231817313704694988822) (lf 3227987) (lf 3227987)))) (node (node (node (lf 112711552835723) (lf 89620398407696) (lf 1098962979258777626) (lf 112711552835723)) (node (lf 8120639529) (lf 1117012565295038554) (lf 8120639529) (lf 8120639529)) (node (lf 118211661586583) (lf 819754093060210740) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732019261) (lf 8559928836122088685576) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12416393353) (lf 963859940924637212) (lf 1108015258624950308) (lf 12416393353)) (node (lf 12819325103) (lf 1116976278525247512) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 1144052852273938504) (lf 16980353237) (lf 16980353237)) (node (lf 3293453) (lf 5682272791614206427148) (lf 3293453) (lf 3293453))) (node (node (lf 303139) (lf 927836092177694764) (lf 137453047332946) (lf 303139)) (node (lf 57730333745221) (lf 9372080982320913285148) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792478797) (lf 78073982910478) (lf 68726792478797) (lf 68726792478797)) (node (lf 3309875) (lf 1098956382188896270) (lf 3309875) (lf 3309875))) (node (node (lf 1071961176731410574) (lf 107214866874426) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465225) (lf 783718698971414568) (lf 5436465225) (lf 5436465225)) (node (lf 66528440148023) (lf 17248698450) (lf 66528440148023) (lf 66528440148023)) (node (lf 3440993) (lf 107762206408726) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 13745036271621) (lf 3342703) (lf 8781532967083465801750) (lf 13745036271621)) (node (lf 1378133375302656034) (lf 927853684363739212) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 119861130453186) (lf 9371756731943835041836) (lf 119861130453186) (lf 119861130453186)) (node (lf 113643749955258445145505848) (lf 1157552660737228868) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 113261375774858) (lf 119857706909712) (lf 9003074042152501477402) (lf 113261375774858)) (node (lf 11584834534455804051482) (lf 981870486713761808) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711885015) (lf 9371900852629469298742) (lf 16711885015) (lf 16711885015)) (node (lf 69826975227999) (lf 8559982879317617229832) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 120409073868939) (lf 112161125400606) (lf 1044942872669356070) (lf 120409073868939)) (node (lf 1564833) (lf 6420223628153316507676) (lf 1564833) (lf 1564833)) (node (lf 1056857) (lf 1135023662652325972) (lf 1056857) (lf 1056857)) (node (lf 3195163) (lf 108861046964236) (lf 3195163) (lf 3195163))) (node (node (lf 26940786663433) (lf 981880387217866798) (lf 1126007667169984562) (lf 26940786663433)) (node (lf 1679437) (lf 837768490630152222) (lf 1679437) (lf 1679437)) (node (lf 69826572574799) (lf 10066599958) (lf 69826572574799) (lf 69826572574799)) (node (lf 3195205) (lf 1107963581577969678) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006739467) (lf 3309943) (lf 10335059994) (lf 1006739467)) (node (lf 31339772796951) (lf 113257214492707) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443416787) (lf 9298276000423524368428) (lf 16443416787) (lf 16443416787)) (node (lf 69827377979483) (lf 1157559260223012968) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 116560313417880) (lf 89620398800920) (lf 13153894436) (lf 116560313417880)) (node (lf 4094074925) (lf 702645106767003672) (lf 4094074925) (lf 4094074925)) (node (lf 67626072694811) (lf 8043708259921224646714) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056889) (lf 1071931485487153160) (lf 1056889) (lf 1056889))) (node (node (lf 103914386186381) (lf 878297596123529256) (lf 13288128562) (lf 103914386186381)) (node (lf 1613893) (lf 9297978754052024352796) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 74769341095944) (lf 1597603) (lf 1597603)) (node (lf 3178789) (lf 8560181039900245147660) (lf 3178789) (lf 3178789))) (node (node (lf 127555161366664) (lf 98966986162228) (lf 9224317900536851087428) (lf 127555161366664)) (node (lf 121509793800333) (lf 1135009369000722462) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144045712696787118) (lf 294945) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3195211) (lf 8781695092272004923406) (lf 3195211) (lf 3195211)))) (node (node (node (lf 24740152582149) (lf 3416479) (lf 108861986488346) (lf 24740152582149)) (node (lf 1107989974287310998) (lf 1144030864524427348) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65427317907479) (lf 918829989012013102) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204578660539) (lf 7231754255613330292744) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 117659959230615) (lf 810737553593761820) (lf 1071964470836232228) (lf 117659959230615)) (node (lf 1564735) (lf 9371720692151699734552) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 1144027563506122824) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 8707745983091911983112) (lf 3350935) (lf 3350935))) (node (node (lf 86441664234464075638292494) (lf 107213658914856) (lf 115462009143366) (lf 86441664234464075638292494)) (node (lf 179226167328839) (lf 9298077833243826683932) (lf 179226167328839) (lf 179226167328839)) (node (lf 7449976939) (lf 9396297740) (lf 7449976939) (lf 7449976939)) (node (lf 3375405) (lf 8781325797102559870990) (lf 3375405) (lf 3375405))) (node (node (lf 1062952877965025420) (lf 1135007172595253302) (lf 9224471024023693590598) (lf 1062952877965025420)) (node (lf 100949364644900102929432590) (lf 1144027563506122782) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028053) (lf 1056818) (lf 139104933028053) (lf 139104933028053)) (node (lf 3391829) (lf 10066624534) (lf 3391829) (lf 3391829)))) (node (node (node (lf 112161729912970) (lf 92369915805712) (lf 7748515301152875118618) (lf 112161729912970)) (node (lf 12416639129) (lf 136350381572208) (lf 12416639129) (lf 12416639129)) (node (lf 972895731106496662) (lf 954862082686779444) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 114852675792889672658419772) (lf 9076437670186895654920) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 32437673631771) (lf 89620667564060) (lf 13153894438) (lf 32437673631771)) (node (lf 17114325167) (lf 1143997876692451352) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 9298113888429124780108) (lf 16980353181) (lf 16980353181)) (node (lf 3375377) (lf 84671790792716) (lf 3375377) (lf 3375377))) (node (node (lf 24741763391493) (lf 94568939651116) (lf 135255500439656) (lf 24741763391493)) (node (lf 99135754527527676485861384) (lf 819747494782369822) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 68727060930605) (lf 9530515470) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359031) (lf 1044913185855160334) (lf 3359031) (lf 3359031))) (node (node (lf 3288719401) (lf 112161125400648) (lf 3288719401) (lf 3288719401)) (node (lf 7583965261) (lf 8043618178033072422952) (lf 7583965261) (lf 7583965261)) (node (lf 1684412239320891446) (lf 15839010924) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3539297) (lf 129752439291926) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 141839281766404) (lf 3309923) (lf 882787994900512790) (lf 141839281766404)) (node (lf 7583703085) (lf 116561319460936) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 1116985074618269736) (lf 14027448525) (lf 14027448525)) (node (lf 140204310192311) (lf 17248977012) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 25840603766799) (lf 98966985670672) (lf 9224254827052323602458) (lf 25840603766799)) (node (lf 12416524441) (lf 139651063988336) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 8043618185729653817398) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245789) (lf 7231799291609604079624) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 50029859659787) (lf 1144021518205829148) (lf 15972810790) (lf 50029859659787)) (node (lf 1056831) (lf 819740897712521244) (lf 1056831) (lf 1056831)) (node (lf 6376054863) (lf 9371927886321861476428) (lf 6376054863) (lf 6376054863)) (node (lf 3522833) (lf 9395535884) (lf 3522833) (lf 3522833))) (node (node (lf 10773132750418740527108) (lf 819750800632234030) (lf 137454792163436) (lf 10773132750418740527108)) (node (lf 6107537419) (lf 981877083783626782) (lf 6107537419) (lf 6107537419)) (node (lf 13429734148749316948012) (lf 891790800202547214) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3473723) (lf 115458251046926) (lf 3473723) (lf 3473723)))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 9002902903167637831702) (lf 40134926016521)) (node (lf 33538661834789) (lf 112157702848547) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135158341) (lf 1144008871808401452) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775456473) (lf 1157562556342026308) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 44533509398537) (lf 138551552344080) (lf 311332) (lf 44533509398537)) (node (lf 138001528610971) (lf 138546786844688) (lf 138001528610971) (lf 138001528610971)) (node (lf 1117012018962530456) (lf 9372080996614564446262) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 140204578889967) (lf 891787497707962376) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 119859250946186) (lf 117658683621406) (lf 1098987168514752550) (lf 119859250946186)) (node (lf 2105533) (lf 8043555121041219354652) (lf 2105533) (lf 2105533)) (node (lf 2105565) (lf 1135026961187209306) (lf 2105565) (lf 2105565)) (node (lf 3391773) (lf 134149814779916) (lf 3391773) (lf 3391773))) (node (node (lf 57727649128485) (lf 1135002774548742190) (lf 1071972167417741362) (lf 57727649128485)) (node (lf 5167947789) (lf 100060390408222) (lf 5167947789) (lf 5167947789)) (node (lf 69826438094895) (lf 1157552657650221078) (lf 69826438094895) (lf 69826438094895)) (node (lf 3162439) (lf 8781532962685419290638) (lf 3162439) (lf 3162439)))) (node (node (node (lf 221195) (lf 3473785) (lf 1071941381091786778) (lf 221195)) (node (lf 30239992635415) (lf 1135020368882270286) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443416773) (lf 8043618181331607306286) (lf 16443416773) (lf 16443416773)) (node (lf 67627146502203) (lf 1126029660020228204) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 47830836387863) (lf 981874339165716504) (lf 15972810788) (lf 47830836387863)) (node (lf 8389107741) (lf 756688302966554648) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139035) (lf 9150566947541339553850) (lf 138003542139035) (lf 138003542139035)) (node (lf 3162371) (lf 108860778528776) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939724) (lf 107213658587176) (lf 16375513138) (lf 8117414157133615939724)) (node (lf 1459208065542299652) (lf 7822257242551085383708) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 62129453998121) (lf 1157533965012746248) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326245) (lf 8781695091172493295628) (lf 3326245) (lf 3326245))) (node (node (lf 26941055082509) (lf 100066497462326) (lf 8781713136357328388164) (lf 26941055082509)) (node (lf 1062963875027648652) (lf 117653516124190) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 111225898279995991730552880) (lf 137447611514916) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3391821) (lf 9076861011850404134926) (lf 3391821) (lf 3391821)))) (node (node (node (lf 42334217674757) (lf 3359103) (lf 134150754304026) (lf 42334217674757)) (node (lf 3825655849) (lf 1135024764781297750) (lf 3825655849) (lf 3825655849)) (node (lf 119311441748167) (lf 9371900848231422787630) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372081034554964132026) (lf 639585916293333000) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 84628054252200188107210760) (lf 107212853280796) (lf 1107994367903711268) (lf 84628054252200188107210760)) (node (lf 4228309039) (lf 819738699897421848) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 1144031961552699464) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 9076842994153359736840) (lf 3547567) (lf 3547567))) (node (node (lf 270367) (lf 783720904101576748) (lf 135253218738246) (lf 270367)) (node (lf 44535120453701) (lf 9298113862040845713436) (lf 44535120453701) (lf 44535120453701)) (node (lf 1007723) (lf 1157533965281181708) (lf 1007723) (lf 1007723)) (node (lf 3359023) (lf 7748326143371455447054) (lf 3359023) (lf 3359023))) (node (node (lf 11142328850567662002190) (lf 918836589504331834) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 130855844044998) (lf 1135026961187029022) (lf 130855844044998) (lf 130855844044998)) (node (lf 138555110105268) (lf 17248583748) (lf 138555110105268) (lf 138555110105268)) (node (lf 3490135) (lf 1107967979624366102) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 872488965) (lf 3309929) (lf 1098960780235522070) (lf 872488965)) (node (lf 11879702701) (lf 10939662408) (lf 11879702701) (lf 11879702701)) (node (lf 1522266157846528083) (lf 9298140890235679752232) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144050661371592886) (lf 16778535034) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 9961593097067841052682) (lf 13086818320) (lf 9002902905366661087258) (lf 9961593097067841052682)) (node (lf 1531963) (lf 1144052854756982908) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 1116992771199664182) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345131228) (lf 8707538817509052563464) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10404368998033204142090) (lf 95668450738206) (lf 107756703334438) (lf 10404368998033204142090)) (node (lf 1056829) (lf 954848888546902044) (lf 1056829) (lf 1056829)) (node (lf 6375989279) (lf 9372062994310682837068) (lf 6375989279) (lf 6375989279)) (node (lf 3326231) (lf 9395552268) (lf 3326231) (lf 3326231))) (node (node (lf 1324087979945549858) (lf 918829992434565166) (lf 135256305746036) (lf 1324087979945549858)) (node (lf 7181295627) (lf 918828887084204062) (lf 7181295627) (lf 7181295627)) (node (lf 138554371817676) (lf 1157555955648282638) (lf 138554371817676) (lf 138554371817676)) (node (lf 3408193) (lf 134149948997646) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205152083120300036) (lf 3195253) (lf 8781695096670051434518) (lf 9740205152083120300036)) (node (lf 11363716799950966136882) (lf 1135019269370642508) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 119311307530437) (lf 9371864818334892130348) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641238713) (lf 1071965570347876385) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 82209907429036952849055752) (lf 756694357796782104) (lf 115454224154660) (lf 82209907429036952849055752)) (node (lf 137451571470490) (lf 1144014369366392848) (lf 137451571470490) (lf 137451571470490)) (node (lf 67626206978075) (lf 1135009369000837178) (lf 67626206978075) (lf 67626206978075)) (node (lf 1153061709118619886) (lf 1107960283042971656) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10478164982626875817996) (lf 10939662366) (lf 1126015363751493670) (lf 10478164982626875817996)) (node (lf 1450145) (lf 8043564128240474112028) (lf 1450145) (lf 1450145)) (node (lf 1777825) (lf 1135043453861691504) (lf 1777825) (lf 1777825)) (node (lf 3522845) (lf 891789696731332620) (lf 3522845) (lf 3522845))) (node (node (lf 89464347826477860678582308) (lf 837768497676632116) (lf 1108019656671526962) (lf 89464347826477860678582308)) (node (lf 51132458639373) (lf 1144014369366392862) (lf 51132458639373) (lf 51132458639373)) (node (lf 140203773485231) (lf 1157559254720086038) (lf 140203773485231) (lf 140203773485231)) (node (lf 3293511) (lf 8707754993589701623822) (lf 3293511) (lf 3293511)))) (node (node (node (lf 84671925944459) (lf 3219847) (lf 84665751093274) (lf 84671925944459)) (node (lf 65425170161687) (lf 981901277938794580) (lf 65425170161687) (lf 65425170161687)) (node (lf 48934106587159) (lf 927837185985019950) (lf 48934106587159) (lf 48934106587159)) (node (lf 13946306040904549089338) (lf 1157560360539963508) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1252047977422454807) (lf 1144003925751349272) (lf 107756703334436) (lf 1252047977422454807)) (node (lf 16980091067) (lf 83567715794968) (lf 16980091067) (lf 16980091067)) (node (lf 1126020867820241050) (lf 1144016568390123578) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3227907) (lf 130851011411976) (lf 3227907) (lf 3227907))) (node (node (lf 34636696870927) (lf 954855490918711336) (lf 115461874925636) (lf 34636696870927)) (node (lf 14228693186) (lf 9150422815860589019164) (lf 14228693186) (lf 14228693186)) (node (lf 1621361843598065704) (lf 1157559253780561928) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3260711) (lf 5682272792713718054926) (lf 3260711) (lf 3260711))) (node (node (lf 130304007577741) (lf 954863187500105782) (lf 9076897070334237114436) (lf 130304007577741)) (node (lf 1695823) (lf 139646433034270) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 2105382) (lf 68727597867061) (lf 68727597867061)) (node (lf 3457359) (lf 693636808537489430) (lf 3457359) (lf 3457359)))) (node (node (node (lf 81000834017453136196747268) (lf 3473791) (lf 891797393312727066) (lf 81000834017453136196747268)) (node (lf 3825639449) (lf 119854284357667) (lf 3825639449) (lf 3825639449)) (node (lf 119311441649815) (lf 1144009971320356910) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732084845) (lf 7231763262812585050120) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14563877015) (lf 927848736091652124) (lf 1126015363751493668) (lf 14563877015)) (node (lf 8523341871) (lf 8043618169236979400728) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 139646433361992) (lf 16980353243) (lf 16980353243)) (node (lf 3293449) (lf 78074720927756) (lf 3293449) (lf 3293449))) (node (node (lf 1319069) (lf 94568939323436) (lf 130855977467986) (lf 1319069)) (node (lf 57730333745223) (lf 9298140883638609985564) (lf 57730333745223) (lf 57730333745223)) (node (lf 137454927315179) (lf 1157554856002420748) (lf 137454927315179) (lf 137454927315179)) (node (lf 3195187) (lf 9529753614) (lf 3195187) (lf 3195187))) (node (node (lf 104465417232526) (lf 981886984287633466) (lf 104465417232526) (lf 104465417232526)) (node (lf 130855776862350) (lf 1135043453861691422) (lf 130855776862350) (lf 130855776862350)) (node (lf 2023543) (lf 14093533217) (lf 2023543) (lf 2023543)) (node (lf 3318163) (lf 1044917583901671446) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 4630618117) (lf 3211631) (lf 7748515298953851863062) (lf 4630618117)) (node (lf 32439284441139) (lf 138549404860488) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953392339) (lf 783720900679024684) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528305946681) (lf 141301337702450) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13825597578) (lf 116559171977232) (lf 9002956948562189631514) (lf 13825597578)) (node (lf 34638576115739) (lf 1143997876691730448) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973286937) (lf 9298086854736732602422) (lf 5973286937) (lf 5973286937)) (node (lf 2089087) (lf 7231817306008113594376) (lf 2089087) (lf 2089087))) (node (node (lf 102814874558603) (lf 107214866432030) (lf 134148203626534) (lf 102814874558603)) (node (lf 1564861) (lf 1116978477548159004) (lf 1564861) (lf 1564861)) (node (lf 778321) (lf 1135020364117442638) (lf 778321) (lf 778321)) (node (lf 3473689) (lf 1107962482066243596) (lf 3473689) (lf 3473689))) (node (node (lf 31338833174565) (lf 954870335063883822) (lf 1044942872669356082) (lf 31338833174565)) (node (lf 1486246156383649802) (lf 981880382318559262) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 138554371571884) (lf 1157560353694859278) (lf 138554371571884) (lf 138554371571884)) (node (lf 3522881) (lf 891790796242960398) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1376393) (lf 3211639) (lf 9003083047152732979222) (lf 1376393)) (node (lf 134153036562613) (lf 963883580894396494) (lf 134153036562613) (lf 134153036562613)) (node (lf 14832804051) (lf 9298140892434703007788) (lf 14832804051) (lf 14832804051)) (node (lf 9445854497302006923448) (lf 1126015366369067090) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14295670941) (lf 819744752580083736) (lf 134148203528228) (lf 14295670941)) (node (lf 4094124077) (lf 138546787516432) (lf 4094124077) (lf 4094124077)) (node (lf 67626341195803) (lf 9150503897146556252218) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105473) (lf 891787497707978760) (lf 2105473) (lf 2105473))) (node (node (lf 10537361549) (lf 139648916504606) (lf 1099009158747635750) (lf 10537361549)) (node (lf 1614019) (lf 6863008536317934354460) (lf 1614019) (lf 1614019)) (node (lf 23757406242) (lf 134151224172660) (lf 23757406242) (lf 23757406242)) (node (lf 3473695) (lf 9002893890470824935436) (lf 3473695) (lf 3473695))) (node (node (lf 128105521160329) (lf 954862087988478004) (lf 9002902928456405270596) (lf 128105521160329)) (node (lf 114912724033677) (lf 981886979388424222) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017663150) (lf 10805788698) (lf 139654017663150) (lf 139654017663150)) (node (lf 3490121) (lf 8781596013080202592270) (lf 3490121) (lf 3490121)))) (node (node (node (lf 24740957888523) (lf 3342715) (lf 1125984577425555482) (lf 24740957888523)) (node (lf 135802505322647) (lf 1117009268907638868) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426781003847) (lf 95665028399150) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067163867) (lf 630578717038575624) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 118209782161559) (lf 774708756574732316) (lf 891820483057057828) (lf 118209782161559)) (node (lf 12684992669) (lf 1143997876691779608) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 1135019264605519944) (lf 6241869909) (lf 6241869909)) (node (lf 3293443) (lf 1044909887320375304) (lf 3293443) (lf 3293443))) (node (node (lf 52228882882575) (lf 981877088682983464) (lf 134153572876356) (lf 52228882882575)) (node (lf 1468220762757857351) (lf 1144000075715379228) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16644907176) (lf 88520081571852) (lf 16644907176) (lf 16644907176)) (node (lf 3424553) (lf 7305586271203111387150) (lf 3424553) (lf 3424553))) (node (node (lf 129754184654988) (lf 100066497790006) (lf 8707908146763358076998) (lf 129754184654988)) (node (lf 6375989263) (lf 981897974504865822) (lf 6375989263) (lf 6375989263)) (node (lf 1675407239156768820) (lf 137449758998566) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3277139) (lf 7305604289999667413014) (lf 3277139) (lf 3277139)))) (node (node (node (lf 112711552966797) (lf 89620666875920) (lf 1107970178647736346) (lf 112711552966797)) (node (lf 8120639513) (lf 1135026963804553306) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164759) (lf 7896026217641687826484) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329366109) (lf 8707502788712033533960) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14563877001) (lf 963877533110681628) (lf 1099009158747635748) (lf 14563877001)) (node (lf 17114325179) (lf 1134990677303164952) (lf 17114325179) (lf 17114325179)) (node (lf 14832803997) (lf 927853680941187148) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 82472767504396) (lf 3211535) (lf 3211535))) (node (node (lf 319523) (lf 954857689941966892) (lf 129757942218856) (lf 319523)) (node (lf 57729259970569) (lf 774711497837576222) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478765) (lf 141296773939214) (lf 68726792478765) (lf 68726792478765)) (node (lf 3326259) (lf 9529769998) (lf 3326259) (lf 3326259))) (node (node (lf 130854635823246) (lf 1116994973108994106) (lf 130854635823246) (lf 130854635823246)) (node (lf 7583965263) (lf 9150368779262130241576) (lf 7583965263) (lf 7583965263)) (node (lf 69826975031351) (lf 15570108449) (lf 69826975031351) (lf 69826975031351)) (node (lf 3473761) (lf 108861718052886) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 22541129293829) (lf 3375473) (lf 9002893895968383074326) (lf 22541129293829)) (node (lf 1378133375436873762) (lf 954875282128011340) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1744981) (lf 9371765739143089799212) (lf 1744981) (lf 1744981)) (node (lf 113643749955257345633878072) (lf 1062957271447273505) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 9346855575561) (lf 10939662352) (lf 9224434971037418749978) (lf 9346855575561)) (node (lf 11585104751533025091634) (lf 1144000075715018768) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564384921) (lf 9371927874227233570870) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186634747966) (lf 74769341120520) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 102265051635850) (lf 112163272884254) (lf 1107993268392067110) (lf 102265051635850)) (node (lf 2105535) (lf 756690504137375772) (lf 2105535) (lf 2105535)) (node (lf 729121) (lf 1144030862041284692) (lf 729121) (lf 729121)) (node (lf 3244315) (lf 115458116829196) (lf 3244315) (lf 3244315))) (node (node (lf 57727649128487) (lf 981891932828155950) (lf 945864778902454322) (lf 57727649128487)) (node (lf 5436448837) (lf 98960878764062) (lf 5436448837) (lf 5436448837)) (node (lf 69826572574767) (lf 10805755926) (lf 69826572574767) (lf 69826572574767)) (node (lf 3227973) (lf 1125977980355887118) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1812045835) (lf 3375481) (lf 882790193923653658) (lf 1812045835)) (node (lf 31339772698647) (lf 113260637323342) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368581) (lf 9372080991117006307372) (lf 14564368581) (lf 14564368581)) (node (lf 69827377979451) (lf 1157560359734657128) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14228553880) (lf 107212584845336) (lf 13288128548) (lf 14228553880)) (node (lf 4094074909) (lf 6862891440528599253016) (lf 4094074909) (lf 4094074909)) (node (lf 8255135771) (lf 927843785336537146) (lf 8255135771) (lf 8255135771)) (node (lf 1056881) (lf 1098953083654029320) (lf 1056881) (lf 1056881))) (node (node (lf 121506572230797) (lf 810740302842593320) (lf 14093533234) (lf 121506572230797)) (node (lf 46734412161093) (lf 9371765730346996776988) (lf 46734412161093) (lf 46734412161093)) (node (lf 15705063586) (lf 9127075848) (lf 15705063586) (lf 15705063586)) (node (lf 3195173) (lf 8707754992490189996044) (lf 3195173) (lf 3195173))) (node (node (lf 127555698237576) (lf 1116991674574110772) (lf 8707908145663846449220) (lf 127555698237576)) (node (lf 130305886822541) (lf 1144016568389681182) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946281) (lf 1318948) (lf 62129856946281) (lf 62129856946281)) (node (lf 3244363) (lf 9003056021156922195982) (lf 3244363) (lf 3244363)))) (node (node (node (lf 24740957921293) (lf 3441021) (lf 115459056353306) (lf 24740957921293)) (node (lf 135252279746710) (lf 981902377450422358) (lf 135252279746710) (lf 135252279746710)) (node (lf 65426780905495) (lf 9298077843139431333934) (lf 65426780905495) (lf 65426780905495)) (node (lf 138004481663163) (lf 8559919828922833928200) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 117659959230615) (lf 819744752848519196) (lf 1098986069003108388) (lf 117659959230615)) (node (lf 4228341815) (lf 783709902878392344) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 1117009263874179144) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 8707754990291166740488) (lf 3416479) (lf 3416479))) (node (node (lf 86441664369572614550798358) (lf 1116985077504344104) (lf 127556637229126) (lf 86441664369572614550798358)) (node (lf 117661570228418) (lf 9371864809538799108124) (lf 117661570228418) (lf 117661570228418)) (node (lf 8255283307) (lf 17248124940) (lf 8255283307) (lf 8255283307)) (node (lf 3391789) (lf 9002686725987477143566) (lf 3391789) (lf 3391789))) (node (node (lf 1433647) (lf 1144014371850010678) (lf 9224480031222948347974) (lf 1433647)) (node (lf 131405666967751) (lf 1135023662652096542) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104933028021) (lf 2105394) (lf 139104933028021) (lf 139104933028021)) (node (lf 3424597) (lf 82466727821334) (lf 3424597) (lf 3424597)))) (node (node (node (lf 918828892453707914) (lf 107213658325008) (lf 8560172040397571784730) (lf 918828892453707914)) (node (lf 16711622839) (lf 138546787516451) (lf 16711622839) (lf 16711622839)) (node (lf 1108004270019068054) (lf 963869282075738164) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 114852675792889672658288700) (lf 675614713312362504) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 50029859676187) (lf 1116982328255512604) (lf 13288128550) (lf 50029859676187)) (node (lf 1144019321196298414) (lf 756690501989810204) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 9298154428528259072156) (lf 9371900864724097204300) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3408145) (lf 7231817308207136849932) (lf 3408145) (lf 3408145))) (node (node (lf 29139809902597) (lf 1116987276527599660) (lf 137454523727976) (lf 29139809902597)) (node (lf 6107553869) (lf 837761893560287262) (lf 6107553869) (lf 6107553869)) (node (lf 62129722466349) (lf 17248141326) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424567) (lf 1071934784022036494) (lf 3424567) (lf 3424567))) (node (node (lf 3288719377) (lf 112163272884296) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 9297996775047603634216) (lf 5436448785) (lf 5436448785)) (node (lf 1684415537855774774) (lf 17248911468) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3162467) (lf 130851950936086) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p40681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x322c35e822c8853135c214471da51e04b2366c85d0ebd146e18d81b888531404214410d82da0294051801f003a052428d92ab01f60c640868ac705122b4c0088281159209ec56586bd049e4a4419082a8849f0b7c116410d8642098c07d801300220004141828704fa0a2c57f8b7d16f62e240598b850ba2124412782bd056a2ddc08692af0e3a2e0c36684df0e121174067424f8d7a08c43bc86df0f1e210418a824f0c354abe0b784fb00ee051a214c487081a148421492ad8fe61f7642e87dc8ff31b943fc8520a557052400e801b0022003c009816d014a028c00f802101f6146c5c68ace8f971fec3e552a9862a49b4953c78d252721a443350ef909e1c2230cc4bb21dd08b615a8265042e0c5430c822c978321743bc4b8d818605c407c84850a4614b425184a5093e2e045e38bc517962c2c35e80b1173e174413881cb08ba137c2708bc1179a0b6c19a814705ba01dc5c682bd0dab08c418a86198ef221743c7445d8d7a10b43ee86df0fe62104290845d0c35072e1098b8d057a08c43bd86e10ec2072a28dc14901f6007400f80a302da003c00886d50c761864131831906424a4c563828104f62b24565851b055a4a42949c32106320a1c94982ad16fd49de08a87d50e3f20e438f4619803600740a480210022003c009816d014a007c36a8619159d22b614d913a8c3318ec06180f9090a148c29684a3094a127c93b891b17022f1c5e28bcb062e0c6c27186bd038615041a788ad0b9610b43ee86df0fe62104290845d0c3122b634890df0b9a2f3236ac00f0daa22b478752a58ad61652951c34f1e114a6e10982d103a549de09480c301f24a6c24284a3094a127c5c68bc7178a2f2c16184e30d7a04d439387290dbe1b843f987df24ee10a228dc2bf0a354a860b880f90a5a0cd294fc8450ef54a761688236915b04a40a480fb003a007c051816d001e0044456831906420aa49489293158e4a5e14080b8a5270ae41318283050e09f45bd8b7d0a37085c16f851b045922b609481490186008400e801f0026004400d88ad00f2002c949831b03722e02949cacf01f604a407c84a301824a5c081929305922ec2456c8ad062e0c6c0ea929d017602e411b844721794a7607c84a3094a030448d8919046e1794871c58b0a7d22b694d80bb017222b456388ab05a2084c11b81d5088e14fc2b590e2a53705c407c852d094603045c0929985a2084c19a5297816a03e424f84190a4613345e452958ad614fa949c2a917614a465bf828715994a3e39683150dca1e52946cddf1bb60cd2945cdcb1b9e0cd2944c2f305514a1e19c800ca50702e494180c0a4cf0cdc9335285850e4a0e25180f982e203e2940c337001949fe19b853ea4fb1efc3ea5279a4f21eaa93dc0910e9b1d3493cc8390df149de22a844f0a4149d619c8473083949ce4348782a4e315b429f526f8d4e18421afc33906bd1a9635c850d0d4949b635c86a4a4d7217439352698d7e171c385c315104a209c3c946d58292007400f80030e16091c36a52678876106a385c01121751b56066870b0daa1d3c0c752658faa214641c88508fd714843f588690fe11f8643487e08fb3207c3e6c8690f991b663ec85db0db220ca408c84d1021498e3a5818c9003200429b451b8ef21dec36f86e10f1e1ca418a851b0269498640d870a9a371b0c3608d1b0b3e345a62fc6c31832317a92fc1e51afd48ee91d83588f5f1fbc3d746cf8d9e001a3a4d2210e9149760758480a4b7001c36bc6d90dad1b7636e8752a4b31d4c1ae92578dba1ec292ac6cd0f520d7237bc84f0ded49261ea9248a45705dc124922b244d494e3628550a4771ebc3f7875086cb0c7c1b2856d0d861b04193923aa4a3115c927c35d249b1054925c7a9109e1f4a924c5610da11efe41c87bea48f0d2c364c79b0d921b1e3638006a48b00640c3522782ee489a3a3c6dd0e8d490e90787d0a413001c9048186a46b05dc91a52418fde1f62402c8050a6d48fe29b8413100b201491ec81b0fad1d2e29b874b109e200291dc2a90cc548e620a821f246f1f643f78774a46b07940c8436586ca1b0c36092010cc548ce427876ea463066c0c7522f82ee092490bc537242e087a916c6c50d820cb418f86090c1611dc12c421982ee091c10c522b832248a68f8876e843308643b786cd0e96063a6d8c2471b61489e124821ea44b201429b52238eda4886426873ca43f487490b8536a43b08ac10e46f1909a1bc290dc561100547ce8f987bea4331b14361843d0bc9485e402877390361dca90ac399000e1efc909c8390d9d31b619d8c6ca407012404c4c6d88760d42368c6d1073530663618c6d18311f0e3f787c2a3f70e941cc480387321b468fd87be86cb1b0c360856b240219946ff8527099a156c29c920310061b443df84a91c0636e4023839907360e741d283cf07a6379c6f68351082e0d92908d1fd0f79483e426879aa41b1b1436084730c1131b6361857f0b0231b260ccc190af6305a901c55b2405482e00392098e7a213436352078a7614e4902c0490019480e0bb8536a4030c9c18f82a8a3ff20048fec84f0f5147ee36891f9900614da8fbc53908ea10728fac57f0b02349a8f9c839100547c6427874aa3df37ec8f6c19b1b8547ae0bb8190843705e410d51e98662479e18f81eea3cb100410585470b8d478e198832d0375) (ReplayFast.packedGroup 6 0x2bdc559816d041a10142e488290dca1c14055808303ea0fac630808b19f5210e36086c31a221adc2938327063e05a427482c70d06218c372872d026603ec15684d11976040c68348258dc62092411c6c50d82343c6858545041609d42b886b7156601ec20285c910461b84421861f092202dc67f4a338d821b0c68886c51a1e173467f80b716be0b1c2b884e90d6e05a402881350e5a1b944318681146628c45e18b3f8c761b043618d110a4e0c9c18f82ad09a232ec3208d0695d7351c6a2836b1a952abe42387b5904e1ed21a7c6c50d861b0435b8ca7194632946498401092a150c1a78aeb02d609dc59f8c1f040e15f42e488230dc21c5407486c1069e2bac6498025155d2cfe5c089e186620c9c0ea475b8dce1d6a1a7c34f0d821b146528b8106620c9c4f08c51016a02cc63c8b3f04e22ebc0ee4c51869e1b043628ca50d86314465349e193c20d3c3608ca30d8a32945c086c3194e307c2be8e4518a3173c62849e18d8a15444f04baf80a21b0465186c5194a324c2a18495175e2aba4f0c5cb069e1b0465186c5194a324c2a1849517021b0c65385310a4e38ec2be857b183e32544f083cd00a201dc5578b3f175e09dc1388aeb18a302d463c49e1888e0d3e36089e1069e1b0464e85270a622e0436086c3194e328c6498c5107863252628c57b067e38825d7c6c30d82329c16384e919461014106816d0d8a329435b861f1082210c36f86e10e4e1c043fa8133015614840a88bae989b02bc622c7010dc21c540744c4180ea0032602d20f0f4d300e10684050b912fe6160868297ef210442dc85d10b52fd63a287a38fde1e8a5c0cb810d82277c4f0853e8ef71dec5f9c84510bd2f2e373871a978b390c25c8e30971b15146fd4b818d821b1465286c3194e2e345c08c790bce2e7e2e78e06971b1b1436185310a4e0cc419381d30b2e0f145c684470bc92e365cf8e06970315a436089df13c21b143618b8d0bca2e7c725920517012e362b586c30d82329c2938327063e02dc59f8b8d055a13446448c9f020619046dd4b9f8d821b1465286c3194e0cb419385cf046e31e25c6c6c113be27845e1479b8a6e1e6c5c4c84d0ffd2e063608ca30a620cc418f859903ea0fac62285a119312df6022839696f71b14681857b1a492ca6026812695ef1b0c2b4858e95eb10543ebc0070fae206c36946eb909a1baa578c74b03212b9e36186c10cc213241b247538ea6495c1ad4adf88ea0d7a56dc04d00192b3e3608534917f13c408c81468e3b084c0dc424f849e0aec15b8b28849f2c8c1628b50821b0c5430e80a395a61e42010c7790269007e010801d003e028c08680831639072e08b800c821b04340e5808715bd072e567810d81060a1c58e8b81010e2fd2051c021003a007c00d80a3021a2b6a096c04b00f9043606180f9093e2e04602808701962fd438e8bf8814704b40868021003a007c05180a502da020c009800f0022006c0e58acf010e055c56f824f117e1adc36186c515ee2bd405b8b7b15e122fe169821102de0cd417c8ae7117e02dc5be813725452df61a7906d048e4142127c24f0a352dee24885cd09c22de629092ad08592c7e35c84d70c8a2b1e2908ac70d412b66290926d158f4a4c3f8475f82de1d7a433c33b08f91d7e278853488bb0be428d442990ce21a442c422d82de0b3417983348397030c0b680f9016202cc24285230a56129424f81cb010e055421482110ebe1c7422e822d04ca09c4647471d85f20962116c45d0e3a08b435e8ce30196323a3afc2cd05ea4a82116c22d0ebe0ad464785d10da91c7664280cb1951117663a80cb18fd10a60b68c5118a626346208c590ba209c435e845d0852137c62a8c4d043204dc1a783c48433106426641cb818603e424f84a5016602c40948bc7178a2e345cf8bcb0ba204e413886bd039610a49508bc905ba046c5d882b50da904b609683290632043400e801f0146020c00782190e3a2b1c04381ef15b11c761318083050609f4145871d163b0ca4565c31903dd1c760b6871d010e05545f98b1d15962fda38ecaff16f62e245be8b79057e1af4173871c95970afc35e871c843304b41439296825b04340618021003a007c052816d001e006c0968adb17022c7c07c8157090a128c2528c03180e138c35e8aca825b0434010801d014605b4041800f04322b3c043815515be02e428d8317063e0bf417a82f902592f0e025800c972708440dc4af39ac6359419a4aed89d613b41a8424f85fa0bd417c824e95831e3c18a451b842207ba10cc01b0a36006c06180f9093e128c296852b02e20434010801f0106004c00780111582030494c8b8315e608445768af9023e0a3c10c833907d108661108013001e0d3c79682191e212bce07c84a301824a841648af2958303e4251852d02e22b040604b8585920aaa57cc00b06c60fa2579c11f1e12002c1a74aed95da022c0448b9295db2f0c0438c4e95834a645608079001603e4251834f207d2b0677f8783866e0d3a374d2a7062908f619b8350825b2b0457c8aed15ce1ae415c812d0e4a1c9c37486df0f061e3c18a826b047a2bd4150863b0c8a18fc5798af70bbe13bc348424f849e2be25c1c04b00f12b8e37387fc849f1ae45738ae3049e2bb25bbc59903e91c26919870895a71b844214acb825e1de6290872710ba1fca3afccdf18fa)) (q (ReplayFast.packedGroup 6 0xb1c34181310f1f218c396c7fb0e590cce1998b7116a6042458d433386662efc07f8cca8e7736e4708829b1bbd199e36186c10ccd1c9e36186c10a4e13442b586628dcf1b9c39d46e58e1617222f6c0a10d8a1b04669854518010cce08180fd17d1028636080a116e617b41998c5300690cce1938c6f0a4e0ccc36080a116e61c9c0a38a850d8634cc543800d03961e3c45f8ccf1c8a34a43208e510ccf15ac33345ed8e4e31bc2f68ab91ae117b63728c6f0d861b145758c550bd92bae36080a116e602dc6054ab98d822ae43938d4f013e364c360833318de149c19380a116e6051c0268cd88dcb1b041998c6f15721c9c293832701422dcc0a38a85150e2bac37247278d8202845b986c31a661b1469885cd0b9e328a372cd4f1ae2027c56d8d9281431b043628d3106620c7c193832d0142030c37292a115fa09dc24c8ab90d8634cc16384e90e4e33bc01287128dcb1b0c3608d33058e13a43628d3100361c9c3728afd093230ea519c3a91aa91c4e0b48a328dcb1c9c36186c11a660b1c274816918de1adc298852706620c9c64f81310e5a1b9443186830ae21c4a393c6c10a4e03ec5f680fd01fe333c69484d10cbe1c9a370c6e1173d30ee0b48277146703a4519813098270c9c18f82aa973f1f7c21547278d822a14543853e8dbf0b1c274867f17ee186a050c6c118de0cc419380a103a630ea050c6c30d8234cc274816901421b7c3938c7500be2ae23c7c5710a62149c19883270e2707641e48b9f1045070e163815d89d202960b4813481431b040b486c51a621c4c0508afd093209dc07240a18d82070c64186c50d86028464f80b50bca36ba050c6c115721b043628d3119fe348c24587f30e661b0c69984e902d231bc35b815d060603ac5f6850b0a42058c05280a11a75057642086c10d8a34c467f8d230916304c3f9878f0e661b0c69982c709d205a463786b7064e0c7c18a80eb17da142c1718521199e0aa407d8c8902ba029469d4c138d820c441048c130d821b1469886b7193e03ac630861e99ff1b040e18c8310821e3c3618d33058e05a43628d310d6e035c5f6834f04d60ba418a8c9f01d602d468f8ab90922082430f8c1318c3150463041c38d821b1469881c3092a33ba644c7f30e661b0c3608d3309d205a435b8bed0a1614840ae80a11571070e36086c51a6209c43618d330b9e1adc420861f0e2633fc57e86c30d8234cc3628d310b9e088463781c31b5e17b45758c55888e32220e1c5410d821b146988331065a03ac0e18c5499ff09c40b4849901c930fe0b58c3e99f717bc12e4ce38d8a1b0c21c85e499bf0c5407387910e2b211438a4cd9950a2a1c0064cbb8f220c52637c6c1150e2a1400686c106620c7c0248cbb03de31bc5f68087157132ee36186c11a66149c193831f0092012c6bb8365055a13446cc8ccf0c8234a2051c0a3062932a6360853107d216ea626c16b1899329638a88450e01328e68f80b71905327e36186c11a661b1469885cd0b9e347c05a8c828efb21a43be47798ef204ca64ec8490e331fec38c4c999bce37b41b58dfa992b15a42da4c9381ae03e263ac2c702692fe62e78bf898ab1b0462a854318e931563608c5519dd323e29080ab0dc61fda645cc7d0fe132262988527078932162908c818e2a21143fa4703883e02ea371c6e30e0531fe20f8782903f207c63ec8690e612fce5f987de98f315a42db4c5983a6164261fc0e9146604d260fc76f106f213c41b4aeb95d6302e36186c50bc9302614d92168da71b4c003477b8ef608ba5e2c6c50d82182a5afc0eb01b92bae57b8aeb16be1b14198832d016a00e45c6c55103752bde19b8b8c95d7208c36286c30d82149c198832d15ee494c61f8aeb19de33cc605858f0ad6070c90c8c09099615145e28cec9817307c9298331065a070c62c4aeb95d60ddc6054c3f95ee494c36286c106620cb46a28e1b1c3a0dc46778cf30a8a070c6044c1f8d861b0467a857b19dd2bde9298af6973f1b0c3608b9f183e34ca57bc82315ee318462c86c30d8231e42bd857f13c230fa63cc6c30d8234cc4f08b9e98b31b143608c591c7634c46778c758a92304a630c331065a070a57bc3390d8614c419883270b2e163c57b853b03a60d8490283ea98b31b143608e3b1c4235341bb8cf318ab15146044c538d8a1b0c05980b10bd931462f38c2f816e179260fc57f187d2e7e3608b9e98170db47164baf9c3236c46ea4b9f8af6160461d4b8d888e0d425c0c34b17ea061259fc6e70e0d208e59f882313c12cfe41186c10d8634446858c2f0afa37fa57dd1ff0a6d2ace12d8249069d1ffe3ff8536908714dc8f9839690471b143608d0f1a161b0c2cb882310864a6c2a98b8d1815210e36186c10d8a343c6888c8116be2e7a411c6c10d8a343c68580511046006c57d8ab310862cfc5afc6c50d86179a421c0510d86208c00d8afb0ae21b043628b810b1e15ac2f28843016e2d7a5c0c0511046006c57d8ab30d821b146878d0b167f38f42a18cd895f71b143608d0f0d8634442e785cd190233fc05b80b516be2bec0b484e9058e04d424c827701d228ce393885d0e25208e36286c11a1e1b0c68888230b9e28cc64048238d861b143608d0f1a160cc41968ab30386302c2a28e3d0b1e15ac2f38e431046012c59f4ab380a215c43608d0b0d6e14c4198831f0a82) (q (ReplayFast.packedGroup 6 0xa941538334a3cb129405f48419082216c33f5051843617643fb876c877b0ef411e4e4f874a004c1a3406d813e01b2722c36d06b5364e6c983609c8706ac71ec011030538ee22583cf06bd38d625d836106c60f3c2258e2d873649f45754e258f7e0e6a70ec411246e086a70cc6870cd13756115821b1ba3488c0c34dcf8f3e201c2c44db180964a026d7c8011b4720dc2fe4d9b81d602ea6ccc7f910e1365e3b486da9b270f3c1cb4d8ba48210426b2c397073a0d32645d27d073132062089243069531862e9821c988b012c6b24bf986722f0a5c4c3a9072d2c7e3bb87c495f31a5c2fc4aeb89761052543c3d506b921762e2884f904a1fca426c5ff082a1a5c254866a861705a4185471b892e1c6a422c175171100860b4802090730b9458f46df8d761b7a418c16b188920b60b48aea904f05a4543481b809a2be21a8c33706a10de61fd8378902705ac630480d89be32023fdc6bb19151fbe35e8bf88fcf0a0494c479984f6096230fc6bd0c3d187635e861c826705a4099413182d204c2097c169025d1a8635c86a08d471ae4351469f8d721a7a054c16d0151186e35e861a8cfb1aec33e418382ea060a0c3c175030d06160ba8184815f05b405740ab82da02aa2e1c6bf0b85172635f85c881d305ac07440e582d60392073c16b01cd19fe35d867e8d071aec341467b8d7619ea340c6bb0d01171635f85c48e5f1e6439747b78ff61f9a3c5c7fb0f6d1ce63fd8738800f1e2c00347778f161dda387c78b0e1d1c8e3f787228e1b1fbc38646f58fde1bd2377c7ef0ddd1f3e41387ce8f93209c3e44769904e1da23b1c8270ec51f8e42287e28fbf21143ef47b3908a1eca3bfc8450efd1f1e42e87c68f0b21743c2480b903620c2390c81b0e41201e41c88128de720e437947fd909e2032376c84f0dd91fde426882c8feb21344054537900e14da290c7fd0a411fce3fb85208fe31fd429047958fe614823c9c7f10a410c563ca83148db71e4c18a40078db6001a365c6cb000d362619b920482bf059c0af416182ce05820adc16702b502b60b680ac9aef05e490e421d82f208720c7c177031d062e0bb818a831b05dc0c6416382ce058a665c4011995328e3618ca299531b0c6544b5382da2d4a637c4dd18dd300e35f8c0295db0cdc57648bf82de22fa6b9c2812539346e5ee8d1a828f05bc0a34419867610626b8c6bf23c90d8e19c836286c30ce41b0441b8676106a20ec33b08391a5636186948c731b1431c46b58d821ad231bc6c50c6d18d636286348c671b1431946b38d821aca358c6c10d611abe36086ae8d271b0c34946918d861a42347c6c30d1d0d3619b834c95c70b5c957479183621d5e18a8791108a1d5a3cbc3150a422b8c3cb4d65826e04923c6c78d0629358e18a87990f2d35561f2835e9a9f012403e4d4d82ee48c26a5c04d0139346622b8d1883ef079487f41f383e60c6c0fb46f980861be26a3c0471a8b0e9490d4d3b8a4e14c41e18d8b1b0a0e946144869808a49223b3c8690ecd30ee0bb8c3a9a6b05e491c4d198972493a66ec6c50d82028468c854319b9345e36186c10cc532fe05086c3197e18fc68b418182f20602699d1fd0edd34c693d91ea830308ac0c04d298d8a1b0430586090472112c67246fb8fde1bea691c17500322e22573cae71b9d33a636286c319e218f467447e58f9e209c3f24d1f86ba17f43d6883b903620ea68ac1752489214e40d88529a23382c6fa84571bd9087e0bc821e8f53213c3d483589713061c39ec53717121cf25c0c1751701304636286c1014234b42a28c109a1f1b0c0508d270c7e3312673c55d2449339692c91ea999f1b046674ce18d861b046738ce10c7a3392685d23b23d5206641c88189a0f05e490b4af182ee2bc20c8c1910daf001c36b8750981305e46044c658a6e001c36b880698c73464632859f1a292ebe6318d9b175e092c6e84d058d322aca681c35d000e1ea442786ca900b201420a4c63975e09241288da28e971d2c0c74ab39c160cc418f832d064e4a2c559928c989f1b146328c630a86313a67fc7bd0b56205e427881699f3393c71a8ce31c4920264048536982f19143208afc96f72dec6954c15982e167460a4cf79ae60ea47244bdd8b4e16840504bd982ee498a5cac6c117ba2f642cf8b9499eb3414680857d185533be29b91ff06b130a641186c319ee1674614857d19f12ad66318bd9010e2ad266cc3bf0b1d333e6278cdd0b3e336a5b9ccd7184a15f466a46f98292024400392130df11c6e074837b16e61c6a665c6bf0416151c2e44ca985b61a4a398c40707d10c2e0b0873110d21bf439280ab061604ca2e3c6bf0b8d328e2f184f50d21327e36182850bbe18d2645c2c70d01322663e8710990715a42de4c81867e0fec1d94c758a42322c0b14379891e0cfc1bc4c6f82d20ae4081813086a316341a84c61891a031c072413582da0184273813498ab05a4161805f0269314e19d843d0835311613b84990a4232040724c3b8ea6063a393c16d04ee126462280ac8ccf1c9c3334c0b83a60f142cb4c019b26362430a8d9697db09d40d94be983de32a25cfc499080a08340b68543004a02bc383c37d0e0e2dce3cc87b896e320a4382c7fb0e092d4e106840501552bf69298dfb0d861b043628d350142150c67a4aeb89d231d43c7868295730ce41a64a8789d2) (ReplayFast.packedGroup 6 0x32fc10e436595ce09842b5840b0d8a14b42938327063e382c703861506ca11246f38a13084e295452b8bc30ccd0d96198832d064e0c7c19b8c5718222b6c1b2928a98230cc48f3811c981f1d240c6426184c23842573c26115ce3842605c6c119292b9e5738df497fb15a429f45ed97fa17b25ffc6c106620c7c29d91e903e20f942da45ed8bda305c6084bfd8d8a1b0c5fe8c170c7a3334668854517fd2ff63618d0f13c61514607863f17f9278e36286c31a5618fc663473b8d8a1b046968c1719a5098631d86c50d82278c13085691c06382c689861519e5098613089e30e760ce431d86c50d82149c7058a130c2a28546798ce917861342509c6c30a62149c1e2858e84c3278c39d836106c60f3c31d86c50d861b042938e0b0ace185450991f919e233cc3df8ce90c7a0e4c265841704c1278e70392190c76149c193831f0996278c1558c0a93c718ec193831f0556305c36186c113c5302e36186c1195633b431f8cea93c732c431e8cae8e771cec31d811d0d8a1b0c3608327063e302c70585670c2a33c4679863f0556278a605c63b0a5a149c7038ce3099611ec6888ce08e7718ec08e8327063e4d5c7058e070ace0aac4f1873b064e0c7c1558527181648642658c4493c7077c36286c106620cb4193831f13c632b465888010be647c48f5928aa6af382c31d86c50d861b04193831f0c2a33c4679863f055632b29aacc590b894d4e919835ca6a30524048534597ea061a68dc193038a359a66cc8530c9d306e0f2818c95671e6c1a4480592b625942cf893a823b1b043618ab30ad619842938cd9099a2014605804b1836047419c93450a622f0c04a83eb1a362644682c9ab0b3a268266ccab315cf15ac5734ab39c224d145598e0298d3216c3ca4bc598062dc45a94ab38c762f146898ab2978b0c7c193832d06624a3431d82ab023a1b1436186c10a4e48345e28609099637d411c844b0972343c69a84150fb61ddc10d822118d233642f38e0698d3167c6344805a68a380c40293510bde34129a8c11d0672315c29f856b1c21201608e833918ae14fc2b588051c214d3e0bc8536900b382c08e833918ae14fc2ad86c50d820cc41968327063e4834304844b251a37d40bc880498c7494c6fd4c5b98b61b143608c62a69b12e420a48058972201292fc44b0bf931a631f8c689adb091c683406d807a01b26b3c0190305346e198832d064e0c7c92f928a9a27384434c8e0a8ccf0aa43334cdd8b3614da66cc6c50d822bf469685cf0b9a333e10d8cbfa46e104a639c73f23e2063a635c6d7031d1ea61cb87a90f790476929811c982b1b0460a4c578d8614ec66c8c56823b4d1408e8e0298b320944374c578d860cc4193853b18b1313e38a80e8823b14c49a283e71bda0f4c08e8c4f1bf504766fd8531268a0f9c68d8ded07a6315c19b8327063e33742cf8a3f18d6384431e8cbf1a260ab408e800c98d728fc62ec3372529316e5ee86c50d8231ac2ce8c7298af306c298934507ce315a618c59d18b9306e9a28e0298171b0c298852706620c9c6054c159862305460d4c3386620cb4193831f1ada359c1b58af298632f743608c310b3e30ca62bcc990d82333c5ee8c570b3a316a9a5c36b068e4d266028358a68f0cc41968327063e4a2a9a2c6c118f14d0e2d986b4a68309fc31b4d8589d613425eacbd501fa2d726c1cd831b0a14d299fc4c908354cf617c933b84fa096a99cc6130bf94cde92084149b4f0f4c1cb4d339a66086a6d2cda71b4a0cd299ac2bb266719fc42d8ac0a66308e4963532f874a0d2c1cc932d883e12a420d532b8492063a994c251031d4c9e225841f08314c96264841ca64709447a953218496087a98fc33b17854c7619d8adaa6371b4c390810e9ad70b4410783349ad335ac6b48334a6330f743ec85c6a62f0dc42a753158492086a989c6150bad4c461d483a51e594c3e07580bea61b064c11c818ea61719e426d8796a61303ac01a530786da3a7295fc45b257d4c1622b835a8dd31ba4351530386ee393a980c7bf07314bfe71d8aeaa5fb107c2548412a5f7104497cc44b06c54bde225835ca5eb004c74f52f388ea0d8a978c3a506954b2e96586cea5df1dcc36952ed8836106423392d2a417482c0c152eb89ae0d2a974c27f0c694b8e971807aa5cf0f7c1b052e5868e2fd40c14d6587aa3592130c39d0479097e130831904bd4b8e16b81d4a5c310e43c152df886e106a96ec25104923d4a96dc2491d094b66254844b08394b5e21d8782a5ab15542a882890c694b4e2618534a5a320443ff52cf80964b3609b8120a5971efc6c946c98d920d1a964c3d50f5e0d72963c22104354b1693e8412a58715b493f52c1824205bc09f85349c5b12ec71652bf84a2035295ec2770f2d4aee12485fe9c7b066471e4afb95f64ae61e9835ca56f09448f552b5a1de0352908c73906291e26908839a849b1ce43c44241849a09043cb52b395f60d6a958c3a510854abe3c1834d093613cc29a52ad8aaa154414492ab893a18d2953c78515814a8e00c80111d694a86115821aa533096c948c27d01b54a3e2fe8549031d49ee1b5835aa4c73664351525781d600e2925c3771d31492630a85d89b17362c29b524587aa0e5c91dd21106b948ce9258410a463034c911d2610da54876009925aa42f496c909c775043547fe41285c6a3e7)))) (q (q (ReplayFast.packedGroup 6 0x2d4c0acc6e30e5501d624c827702d614c429380931962208c1e4805101422bf406186b7065a0c7c062834f155601d456e820d080a2d4c38086e315a6056467d861a82b319e433b86db02b21fca56ec00506721b04454800c955714c429380931962208c1e4805101422bf42be86c116560b1c27481330e561b8c5a98aaa951314c429380931962208c1e1833d079201440508afd0afa1b0403b8add15562e7c613452d8a62149c0498cb110460f0c0508261000a2a24671852d18c618542df8e510e76392a296c005241a102c65892530142098472a8e3f0b7e1cec2964a899512011c65885611c6a0012544c0051962494c05082611c7238c439d85bf1c65208e60b8822908f1b0c4238c2b186e15ec61a4847838a1b0c8fa8ccc8ffb05d43cd474b84ee126430e85c7104a211a2f6c1770e95098692980931bfe09842f692191c0d098600285ed241a37ec13085670d8a1b0c3378e0b0c2a2a2440092250ffa202c2a7931301261b143618331064e07546e1817b187917b66fd85270c76132c31d8331065a0c9c18f82ab037617b2670c5c716e202b2002d253000a37ea66dc2470435335e026809699ab332407e8b6e99a7010c9a84cd188ea1072339c0930ce63922616cc2d1a1133363618cf495e70cc41968327063e33341d48af3074a33360498e21074e35ba65fd22103091cf60ba80190e7a0612616c6c50d8634342be8c2c997312ec2094cb7808e0e6a657c019068d32669128c5f8ee6086a62bc6c50d860cc41938d0d1a1215f40ea8c2c986748840c34c298442309609b80c0982f02842bd8afc98272ed45d280c9159930062bf857d19712fae21e841894f7009462648118a620e742b083eb008a318c2df88108f53158442145bb812614c42938331064e07641e48d5f075230a4701458387b2380a296ce4d241a38ca002ccb10b06001436085bb03be15842a08331065a0c9c18f928b23de2f62002cded0a5a32c42b08261079e0d341ce87a9000a33ba3bcc3a91abd160e29883e7196209846f68e030b7e0f4c66d452d84c232c4298852701260f0c2c1809306620c9c29681d5184915be22387828a5b1b0c66a857d19ad0986360856f04c21de453d856d0b6e16d40ef83cf0a8237b436286c30d8214b4198832d064e0c7c33086630552326494584c9066e34a423d8d1114ca14fa130c2611c221cec53d4be9808e158471a4a7b9c0632c42b786c50b7e29ec2b088010ffa152c8f693469427092c6d7473b8d8215b45f485b48adf284c2a1856f0a92098470884a90d861b043328541064e0c7c154873b067214c41b08be915b60faa5f4c6c106620c7c1f2856d156f07bc2db4a7f8bde1a82537cdff1b8607246af4a3d85521992513c527064e01240268146942715bc25485410a86152439d86c30d820c9c18f87790cca198429c82a9012614c42938a1317860f22509c34d1931278e01d800c902328f4421477984c2384239dc331065a06ec4ad456f9962158462b856e8ce70e94713456f8a8615042b792250a6e48f43e18393079e19cc1b08c988ce71e0c20f8413087637d22b7c0930a62149c0bc8005144e0e641e187830f82107c91e84130876385a130c0930d6e14c4293863b0e760284658855f0ade18fc31e86730cea19bc1308811092a278c1e18d01144e32d42688537023603ec3e18b5b17a614440b48803072601041fa877893c71e0c4f18e0714de489491e841f067a338c509844b081e37d2509c0a10d8a1b0469085f10c12104c67c49e38c76149c2658ce31c0d204604986c50a62149c6928d0909964b5c1e14261873a09846584583874a379a2b7c73b0c761b0c2938327063e15bc2658d27182e160a2d8c169058601a43bc458582be1b9c290456f8d861cec31d8327063e15bc2c1c2ab199915be04986c30e762a0c540853f0c7615bc2a08cb10d8a34bc4f18a7f0abe149c60b87ff1a4e204426885830b0a0e740e28be906c60d8450983e50b62179462f8c0117d6021c55b4be98d862a0498e8331063e2fa24f1c6c3150629fc540855f0c761b1436085310a5a149c90686090a7e304c6668c170ffe349c4088a130b061e0c68e833f1c360ea44348c33240e360a39dccaf012637fc2a1866f0af61cec31f863d1c0e18ec193831f055618ec04986c50a62149c65b89e30786338c265473b8c76024c2988527064e0c7c41183c31c0e338c15584cb0e7532be2a1863b01261b1436185310a4e32bc658857f1a1a0f0c3c18cbf099634ac25c8df4997f107c298852701261b0c3628d0d07862a242b38ce30ffe1fdc2ea8e06995f32bc658c0931bfd32be36286c31512159c62b8cada5a2162262bc39d04c30e941a68de6823b0ce429f40938126098408e836107ca47a2608c0190695302e371873697ff066c0c64093823a09845ff83610a620fac049928684c3494c130811d06620c7c0f881ef1816024c64c833718ae0032130c26118c52b9e00c92e494af490c208426184c2295c5738c111a2e15046568e1123c617b2656c26114ae2b9c6088d170a4e48b42654c1182f21b1436186c1064e0c7c14782ab05521984304860b095213242258239247237d2573c331065a0c9c18f928c94af0474198831f0ad207c2509c52706cb105c26542618d8a1b0c3608ae704c215ac1b286630cc217942f3828f0952107c1108ddf0ccf) (q (ReplayFast.packedGroup 6 0x32ea638c51105e20582635c2c70cfd318e09981590155316e310855698af4bbc10f407389d601ca0edc4bd0829075e0eb832303b5312e1ea8d02989315946d34c47841a10142e34c3d84ee12640738ca5015930e604382ed02c530de1ff84df0fe130d61cf83a30fe130c613d8211038130b613b861a985712f42094c2789360d8a610c2fb0c0e1ad260ec2d5194530663428662982f11642084c15826e047a5eecbdd07b20f548d14c01883e02fa5fac4ef0d252fbe2e7900e97bb3e6c1e98f9697ab05e40bb90fa97a70dac1a34bcf884e2b1a5d7c2fd26852e7e17d86b0972b09f412c4b9198d219fa5c7c09f005d2e2e8d0836d232d2dee3b187868797101c1f543c7879614941e34b5b8c16184424e863896af0db41a34b2b89722bca592c36b06912c0624d80be95fb0f641cd4af3873649f420a4add84260b2c1584ad782f2376a563cabb06952b1602881d29577490c2094ab988b2493a55ac32b064a0cbc18e928c95570aac08f4aa982de05c405d470f81aa0d7438787b0953f126c1984a898d4e1822537c23901b928f62b384bf073528ce0bb824718d5289e30292e893c3127431b451f8936105c23f451d8a32147428f863f05ca4cca423c477083106be3ad8d63048606ba411c2df04ca2b02408c4e900d21604099878f0d011f9e13885cf0c3504be030812e8ef30bec30386b08ebf0b642c686928e7711e41af46c5894a18e2361c3bf06991b062dc86b785fa16d233cc4ed09e6106a30bc523028a10dc2e0c0c101760a0c07c4005800a35aa2ddc005255d160e00292c08a6b00149764531800a4b4a296c00523e5149e002875e866b00143f3422d800a08b2198c0050a690ac60028334855f0abc18b82b081e703cc01a432d99aa2f9a193c0ff16a10c7e01e925a84c33124625863d188d045e3d188328127176c2099241106501d65fa8184803f15140c240058b8232c40498331064e01d400280091046075435b807f14de1de44b8400580ea32c400283390126149c198832d064e0c7c0068117009201340ec801f075228cc579823d087613346b484bb108d007e0028339001a045c026853f06620c9c049804903b2289c6588075003e09848fb865f147a36e2130c0050672003408b804d06620c9c049804903b232c403a85270b75045e08b8261000a2fe42c14261800a007c29883eb15be0c7c36186c10a4e0c9c33c40758a62149c04983c9022e098430b80750092208c35b807884c335fc65888111c05007e6d080c30a5a007c54f86c50d862fbc002826106620c9c0498cb113c234bc2bf8c3d03b21cec18f8049151207d455d8d8f010e31c254fc261196227841d2839d003e001419c80930d8a0cc4193857b0b0229f461c81d90e7614fc55c8e23240e2a22339c51105e22b1a130c9e1073a007c0618cb104c2001419c80930d8a1b0c293867319ee2a7c11e8bc3087636ec2688e3909762dea54bc2f10d452a262cc801f0a620cc418f83eb03ea316a408c3d9102127861308e110186007c4f085310a4e024c54483c3153e00141b08531152d2a7e004852c952f362408b83ea9513007c658809318ad278665880930d8a14c42938331064e0f240ee8c2c8ffb1ff41a5401f8186007c296c00506721b1436186c1065a0c7c296800d04b227743058bae92074a4c35145bb899a240c42340718992048200fc005003e01c42e089e1009a1cec2c1c53107d635fc65885830b7527861988327012607642988527079232c436186c1240219942668db9147a2bcc4f0823c947b1b0c51e8a89180232d2544c6c317aa15f45e980fd16b528f66108b2501fa2e3a4f0c43b15e5240e6fa84bb1b7101c61308071022e3842380cb011722040c5c541178e760012038c0711c0501ce20b84cc80e30124198831f03ea14c41f5804b00e22e546bf81491b7101c61ec8d7e803f007c6588005012614c42938331064e0c7c2e08701144e045c45f811900e601c4266873b07d607d46dc835f082e08f47018c1513c2240c69d49e197ba30644f041178d861b04193831f0cca045c15449e197ba30c2481c6c302922ad42be8bda8e03170400283390e020034411c6c30d8214ec3304701800a0ce400686b78d861b04193831f0a76198c08d82a88cf3133451e4617812614c429383c91b120f0a2e0c2611c2114b6658800506721b14360832d063e003403a82590c162ebc4b5857d13ad055e33f815590c60286396813080eb024c4f0401f803e14c429380931962208c1e183c900a2028457e857d04c2001419c86c10f0602cc05a8075058e13a4052872d10c619fc2e78c1d1386310203ac90518822caa00fc0930a62149c6588823079201440508afd04c21b0435b852d1512007c56b8ac502ce0b1c27481330e561cb49358a970dc6218c106840516a619fc0aa8157062a185c3ca401f951214b404985310a4e32c441183c900a20f0c0508afd0d821adc0b58277093201d433c815502ae007c54f82c709d204cc396926b062a17043ca401f82ae0554022849904ee05ac2988527012632c441183c3067a0f240288c1715fa02842b086c10d6e08342028b9f01120e5c3e287010fe61e5c37182c7015e240c00f80068e0313a45ab4679867a01445548b9f179d01d6544852d012614c42938cb110460f2402880a115fa1b0403a8b1b058e13a4554834f8266) (ReplayFast.packedGroup 6 0x383e4f789f1176e05bc17882e9066637f46434be782de09845a58bb7064a14a415f82c718f62f9c66a4e0b8e32125c5b746779b322ac2130cd5f04c203f433b8e07892e2f22700c31d0c0235aa5f2c92b125a05bc16f82e517562db66fe83328cef098407e892b154a24b46af80a702ca05bc192852916da19dc181826904ee09bc5d58be517462f8c2028dfd06661a742f7860517c2142435088710ff2377c5f3c5df0d291a760b780fd125a24ac6fe8333154a101415c852f0656059464f863725d2377c5f386650a82172c729867f10c2218c41287f90d3a311a6fec31d0c0635aa33bc26101fa029c0b7867705c20b7c1728b9717560ccc6e98dfd1bff0cac18e825a9bfb1a9c707467784c203f45528677041a2f8a33bc16504c203f45b682b919761c546af867701d133ae0748135085a00743644cc38afa07543804b6f804a03a25b6c6bf17c519de13080fd1abe2a940128bc884c305bc192852902e209845b786950cee2c862ef85dd017919de294832502de09845b7869516260b8c6af8b6d04ee126433b8b6b16420adc6758b26964305bc54e820d093209dc35e85cb02ca358c425861f0a8a2c84195832f03752d567008df90b7e37f233bc16f16da1af429483250d2a172c58982e3153a059419785410c3e212c5b5820d1ac60adc0ea8b268ce3194429f426182de2c4c1718d5f057609845b6866d04ee126433886650d7605bc54e8165063a2dac10684051ac6212c33b861d24d217bc2cc86b48cef05bc5b5854316a919c635d816f153a2c4c0538165063a391c33886b10666144433b8b6b041a16fc374467782de2c4c28886bb153a05945b5820d080a358c3cb884b0cee187a338c6bb02de2a740b285ef0ce2150430e884b1ac608345b546718bde029c72386bb02de2a740b28e4116d608342a2857d1ac62c84593884b0c361f9c2e58d73166909863368d5f04c219943384c138bc22d92338c0a702de2a746798d51060f00945aa42618cda0c7413086b50d6215b4334426182de2c4c6af81710c06180459d80df018a367a053c16f063a05c431d82610d620c1c301860101be029c3388d5f182603f45b48b3b0196367a609c17101be2eac5f080c91b3d19c60b88529064a18ec349816502de2edc5588cc916962bbc6618c870d7613a4163848d0a1609a41748cc5041a10143cb40a78c760c7435885ef0a520c94349816502e212bc25e84b70ce22afc19386bb014e03fc6fd8c13176a12346f6c7f10ceb1f8c23140a78d7605c406f816502de2c2454d8b371692031413482e9091a118c6d487e90fc219d45e5878d0f26029c073467182de19c2183c2610a520c9431d869302de37b418386718212040c3208b18860f18ec18e86b10bde05bc5a783071bfe2afc24c82770a520c9431d8693064e1aec25b84af02ca05bc3fc88490c3619c43cb8e0301fe2a6c1068b4c9c072a8c1068bb8860f14a4192863b0d260c9c55f831d0d66166435885ef1c060c1a5a7c16f177603fc5a7432782de0c9a701c16f1bff37ec07f8a9b080a2d326fdcaa31beb10145dc4abf82de05c455f80ff15990c1e1828303060e12dc257816502de12643fc88491052186c33785c5177203fc5a64ded8c760c7413086b30b321ac42f78529064a1a4c0b281711bf637d45db8ab119922bbc6638cc50d760b1c13b8499041a10146f68bcb1ac6052c0724df582ca0a5414c8d5f01fa2f945f38aa51bea2f8a6fdc16502de05c45a58b6f16da2a745618b6b052a0a646fac6bb04ee126410684051ac637b6425882b0c3619bc2e24de796da03f45f24ddf81fa13a45f34d5f82de05c456880fd1585098629483250c761a4c0b783331b7636e455882611abe36661068cc49abf05bc5a58529064a18ec3498cc909d20b1c5db851105e205c45778ab10d7205946af8cab0806125c3cb4d5f976e1444178817115de2ac435c852f06560594134827704de321c6638c7b198a10146ef86371abe17bc3028cc124da330c2438d989bbf15042e38cab1052125c3fc42618a520c9431d869302de0ccc6dd8db90b3233142cf82611ba70cbc18e81f09ba31b8c36d4dc3818a09a490881629b7705bc322863f065936e60b7863d064f0c9c5de4daf9a5e1ec41ac4da789e6309c1984da189da38626c7c16b02ce11640674d8382d2059c98d4d7f8e3e043a6a4c36b256534f66bf8d49033634f26bfc1990356374a6bdc01500320eca6b7c4f1028d35ae35892710d6935a624485070a41357e14285e10c7134ee02180069a5f05dc0034d2d808e38b22bbc5770bb534ae0a480cc9a530b6410781d29a4f15ac3354d258e3e0452690c56b0d0a19a25abc01316ad34763e2839a9a2f1dc43ea821d08260884689c41f018134460eb89709a1f101c33c841d153e106a686c34707020d62684c42f0f0534062ae87fe99f7104c932864c99c70b8c151824d02c12ad62948ce30816133455a8cb499d70c9419781d4956b05bc01d8079007605bc08f81c5051e2ad40b7817119d636fa67cd2550fa533de0f8809499eb1a9c2da4cf382e200d2678c1930aad1d263a4818295cf06645734cef808a35ea675cceb19db088405c4ceb800233a66e8821c99c705bc192831d0076338c6f880711555338e0238db6999b18842f34cb58082356a658c3bf1bc53296098815f18fa1c92651c0e50e2a))) (q (ReplayFast.packedGroup 6 0x234c58183330c8a140c1728b3716320aec33e885910c24a4c41286a10bde18dc2a08c0316292cde0b8816f16412cce0b78665014e348447d88f916060ccc58982e31abe172c0b282951b760a6c2ef8b3504de2b045e0822e960b05bc5b580fd17c52c0e18e8aff97fa1aca3b5c6650ed6331a196c66502de0cb242ed229031d1dae0b78de68db319940b78c87174a03fc59b467184561b64208466582de048c6db4651879e1b4228ec20d0b890f26106840510b9093e24c92bc814f05bc09180a71b6d05660ac80ae831718842a8410d84ee126408641538e5a31ba0a5c0a10629037e3ca926b0261029e297832b02ca05bc192852902e2029c0a980df0212040c55e8a99162a1afc1068405049e052c2cc83c90666062c17286930d462c64435886f2526136c15d885b104a1e4c33f85c70932172c2a08639162d0f260a58599049e05bc0a980df0212040c54c8b15080a1afc46988d102ca0c9429483c90a3a311c41487f909b62c6433886928a3b054c06f810902060f240a5824f02de2a6458a84050d7e029c297832b02ca0c9429485410a3a17bc35386931c8e2c6426d82bb0afa1e543f8870110b62b4c33f85cb0c722c5c2a287e715fe35cc582451d8a8205bc297832b0c6e16bc58b41d9989e1fc20a5c24f02de054c06f810902062a6458a8405041a1afc0b88abd014e0c9429481d90d2a2c6426d82bb0a3a0ccc172814b02e205bc55e852f02ca1e4c3cb929304d209dc3508b07162e17bc974451d82de054c06f8109020614a4192869516320aec26d824f15322c5420286bf014e059419783c90f2a216c6618680879305bc4698171157a234424684991622380458b41d9849e05bc0a980df0212040c54c8b15080a083435f88d302e22af446880a702ca172c0ec8b1909b60aec33f88630ff2124c2468499161e2c4458b85e11c022c14199826f0a3907662e5824f02de054c06f810902062a6458a84050d7e05c455e816503b2177c2f18b17161e09dc24c84d70fe22b4c30f854116a907662948325049e05bc0a980df0212040c54c8b15041a1afc0b88abd014e0594299832f063a2c1415a826f0ca20ccc17283151ac61c1443986a30b3e2c0c0fa808316a601441e481d9161a018c380465182de14a4192869311a6234433845af8a862c2a0eec02301d1052e24b8b0a81bf037c5518df501be07740a98abf02962d3c24c816f161213740b2824f0a422f2c13b8aa316de2ec20e0c26100360702130cbcb01d1093e25a815282bb382c5d8414b83ba037c48a891702a605bc6fd815d029614042818bb51c020cca0eec0df122a245c053816f0d721aec69c83330ce22ef20aec0df02a62afc24b8bb08297054c0b780df161213740b287f90f2a1484431926b0fba2f2c5dc815302de037c584810109ba2afc05383250a52052c2e58695064e1fec2be870102de2c2416381dd00a205720eec325065e07720a5caa302de2c2456b83250a5231ac5de86950bba177c5d98b9d04de0afc5b78cea81bf054c0b783250a5205c406f869502962c845a7414b82de054c07f8b4d049e052c5aa424f8c26154206fc15301fe037c55f80a70cca05bc54d8cf31aa2053e0128b40829705bc0a980ff15362d34202820d01be0ccc35c814b0a0a2afc053852f0656059419285290b321a8c4378871104a171c2a0818b0d260c9c26d87f909322d3c0a78638831715b4335414f8b9621ac42d887102ca05bc26d867f0ff20b042498b330bc22d1a06fc16f02a603fc5a6814b02de054c07f88e311c22afc053831d02e2062c127814f169e37f47008b3701be03146d986a71ad5053e2cc816f01fe2a6c5968087080a083435f81070a0a2afc56b81650932053c3fc87930a421dac4148c7d167e07a42e38c39015a1514062818f003a1b5a0a7c16f064a14a426d8b51029e1a4a127c15301fe05bc0a5831d049d062e0a5815301fe05bc18e818b049f1ad435985ef04c22d3c12784db16a2053e328814e849f054c55f849904ee05bc07f8a9b080a083435f814b0a0a05941928529065e1e5c3fc88490c36172c34a81d5049d098618e86b502de03fc54d8405041a1afc47188e10a0a2afc1958165064a14a419781711bfa380459b80df169203141348da9091a36ac2df8da50c421a546d6930b064d062e07f85af029f05bc47188e10a7d052e0b7815301fe2a6c47188e1020e2afc0538ad7060a0bc40a7814b05da0ba41998b2d166e37f45a68b4f080a30f4011801d24b61d440c58dd31bae1a9c6ff415384c2054c6624a978a222a5a33bc8410c3d054e0b8826115de19dc663849904ee38440b78b4b15622edc0b283250a520cbc5c88cd50d26054c09582c303aa308a0a9c9ef13e22edc0b782f10ce20cca095c153080a08343cb831502561c1438c8b53029203920a9c20d02a52e46106849904ee0b1c5c8815382a605346514be78e3203925c8c2c709d21014106849904ee1e5c0a588308cef384413089ef13e205c4577816f16962ac45db80a70a5e0cac0b283250a522f9c33b826904de321c63d8dfd198a0ccc202851117221a5431a8cd50bde32ac27484970ce52e460b88aef02de2d2c5db81650b9617842ef8cc119aa138c2498b909c2309844f789f1176e029c0b786b90d7634e4199867119a919de1308e0f17ce19dc0b88aef1562059418a8e0b1955) (q (ReplayFast.packedGroup 6 0x74332816f0a0614041998e01162104ae0b78b4f02122c5a00ec66502de04ac5a58a9d0d3a00720a6c14902a23214073401d82de04ac589817115862a745a58665049e05340418149010e02245978b6103ea0a6418482b5166a2ac43b5849901ca05bc095814d01062c4c54e8087165e02245b081f516961994199801d02a20b8c388929305290a660b786650256093c0a6808316262a740438b2f01122d840fa83330d7200740a8814916960b8c0b88ac30a5e0cac0b28299060e1dac189878d19764a4c38a86a101ce17bc24986350bba2d92183c49904ee337a0fac32f063a16cc0fa429982de04ac54e8171060e2b0a14ac32f063a2ddc351401d82de04ac54e8b13029a19940a4824f169604141718171158623e447d80a715ae059419285290c760a543488b0306661ae43218b330ed6126413b8cbb0e2a0074073414d849e0a640b7812b16961994589810505c605c45618a9d11f223ec0538ad702ca0c94294814d0c760a543488b0306661ae43218b330ed609dc36d86e3015a007600e8c64829b05c40b7812b15862a74183824f053205bc0958b4b16260b8c54e80a70a5e0cac0b280ad0e0a0534196876b0c6a0c4c64f8d21166a34e415a8314865b05bc0958a9d05322c4c0b88ac306560c7461e80c3018a097459d414d82de04ac54e8299015a1bf4949870516962c4c1718171158619942f7832d0ed630f406280c7029a2cec5b486a10c0e0cca196c24f02de04ac5a58b1305c623e447d80a702ca0c4c1968315056e438c593432d82de04ac47c88fb014e4a5469c431382e205bc0958ac311f223ec134826f16762cd46fe8ab0849f0a640b7812b1696199458982e3153a093c289831307ae0ccc2c5867d015a1bf4196929314fd19f60b8816f15860c1c54e432d862605bc0958b4b065a0aec35d8b1305c605c456180a70ae214bc19581650dfe1c1442d83150cfa09dc2e586350ed5162e0b7812b16262a74197831d0106021c59781f5025605bc589866507ae0ccc18982991696029c2b88599152e4d5458243d782de04ac5898a9d0b162d841eb8087165e16cc6e943d7825605bc196824f0a262d2c15d86bb05322c4c171817115862a7447c88fb02ca0f5a2c5c16f02560cb4127851316960aec35d829916260b8c0b88ac3153a23e447d816501120f5e6e18b3b1bfa1dac13b86db0dc60c1c0564313865a05bc0958b4b11f223ec33280a7063a18ec31f8aff0665093e0b7812b16960cb415d86bb05322c4c171817115862a7447c88fb0cca0594189863f06660f5c5b080890a1e370c1278b3b1bfa1daa1ebc63b063a05bc332832d02562d2c31f83330d6623e447d85ad0a7d0c4e0b7812b16960aec35d829916260b8c0b88ac311f223ec33280a70ae214bc19581650d02216443188652526358c134827704de2cec3b58b351bfa0ccc28886a10ff217bc2498c130c690a660b7812b16962a7457786648257199409580fd154a357c5a38b490b160c0c053857105320f5c6ef832d0ff60c4c43143d78cca04ac6af80fd168e2d242c58be50ed612640b782e506660b845cb82df17562a9415c80a70ae205942998b05080a1b34380858d17a20184273876510521c143fc80ab07ae020c5eb85b307d51d965528405065e0c7428e859903e11b36202805f039a1d943668705104202bc2e4801b004615046188b869693199409586bf16092d1e332812b01fa2a9434ec20d1609162e332812b01fa357c7038665025603f4495892d1abe029c2b8816f0b1609a413b826f17561dac5d18dfd06662ac41968ddf1b761fec4318b470a122f84302869d16092d1e332812b01fa2a940b287f915df10145824ab1814e0c9429485df1a4e1a422c5c665025603f455282b91abe059418a83139c162f22095c665014e05940b7817113e227bc5db8aef1562162c1898b470ed61af424c8b491a422c0c19982f1025633125a4c17115de2d1c3b586bd15622edc4f789f10cca029c0b283250a5233145c88b54968f0c4c5a3858b1562199405385710a5e0cac0b28e0f169234dc31c85410dca33125a4c6651c1e0c4c5a3858b156205c45778bb713de27c4053857102ca05bc6908b0306661ae4662820d0256358c28c849310ca330434185dd19910c4e5a3858b156205c45778bb713de27c433280a70ae205940b7831304d209dc13786d90ed631ec6fe83330a222d242ef85e1065a330427484930d06218c3fc840519892d2618889ef13e2029c1928529252a33143488b4906592d1e4f789f1014e0c9429485cb168e2d566648b51a52a1a425a3c5cb15622d1c611820516a12d1e2e58ab11b322d1c1968b51998a2d2627486bb0b162ac40b88aef176e27bc4f88665014e15c4297832b02ca05bc5c884050ed618e47078541180620ac4128d6304d21b646fe8cab0666125c28887f2968f162c55880a70b1a3314659806109ce2d1c39580a4968f2ac4202820d014e15c429986e3104a2d4c2e2808307b216641f58cbc8b170b0c1638cc91846029c2c589ef13e214fa372c20d080a1b92590c4db0cf5213e202884f1805238e3328b47014e34842e5857102de05c447088e316060ccc590816f16120bc42828a9b0a5e0cac1938db909b619ec42c88612526209435085ef0c6e15046018b4c968f029c69085cb0cca15c4297832b02de040c0848a9911a2) (ReplayFast.packedGroup 6 0x127c07c4b9b82de01e25cbc12902252e461648236966700645994b87850602ea5bfc5611f152dde0a280ba8e83061c2c488070e8115d600c857496df4c545b6d23708212dae9a28c1096d30ee403e4b6585fa182a5b0c2f305612d564088f8096a305d45094b4f8d4e1982570cc771736031c5704b4d9ed60f4c7b24ae59f0a0f4c7c64ac995922e840628ae49593032c0648ac8969705140604b4782e22d1a5a4cf9b04563f225a3c16f01712d16203836096870b2c0404b41830a317c3a14b3b85fa1aca425c6e7109507460e881cf05612cde34b860a966b202c2ec4af589362bd2599d221241e1fdc0c283490a921762597c6a70c152cb625d8398964f08ac00c84110ce21f44910920f030e16046084b23993a03a258bc175101200645854b158aca3e32589c449094602e2588cb0b0fb62baa586c4a10c652c2e0238006961308ac98a4b0588621062581c0eb1cd52bfe07180be95eb127c05f4aef8f4e0d6a56bc0e300612b0e9a48348957f0d24602835a956743bc0694ab18976011c90a4aa5870e104a551c22b19b52a76239841895371ebc3d18d0c953306142e8854e94ff066c51ec22b03091e862b08577874a19f22baca3d0aea0d2c3d287a10e8e202c2bb81868aeb15e42ba8187109e176a51ec01902ea4894404867d10161d1c2ed8581030d289e69788089427006463248e3870a0e243c5484f90161d0a41cc239089649ba418c36b156520b625c8567247d209e11c860c9047112c11c86130c1920461158f8e8ffb0f3c0ef85bc8ff70a6c25e8d348ccf0a6c25e86668f33127c1af478b8fae104a0d7c267035d1df60228d648ed705e464c476582f2284a3afc0471c691c9e35f884e8dcb05b437243c982da0f22086c16b02191c6e0bc8af48e2f0114625471182ea487a339c1670ce516c627385b08e03158495845838096160a36cc16b0e351b362818838829b0b7c0a646c587ea35a2360c1791a751a760b68c368cfb00643fe4665856a208a321c17519cd16be02292448b371af4418458b858e20b20ecc20d03b104ae100812a80db003c036412f89ce04ba28ec2c5102112de35d882680bb126402e44b5880a14720dfc4e918d506f60df8329037912be2b68cf48957126461643d78ad216e2199c5690d810cb60238a3c864f13a43fd431385f21e62183c28b0d890a6624e8a26852b13e43af426189fa32a212ed30508ae48ca127c36b195d07d618d832904b1076620280ab16e214720e0c45f06b5059624a85430c39057610781ee829f08042e3414d856a099436d412b8b42171a053c0e704aa1df4388405d84ee187200ec16f0cca04ac199801d00ba042408180a711a2234c94a8b02825704ac332801d00ba040c0b8816f02122af424c8a990d7a029c2b881650c8a140c0a68b1909b60aec34088630ff2101458a414d80ba0b9400e812b0cca040c0b8816f02122af413b8a990d7a029c2b88165029a1364586858d162a1c0415b85af0dc90536332801d00ba040c084816f16160174172801d0a0619140958665020605c40b78109157a09dc24c8a990d7a0cac0b2831d004a100c3c9852125262f2c35080e70bde17cc061825d160d017609586bd003a1994053816502de2afc24c827700ba34840a680ff09ba2a8c48a891716060ccc28181d9003a19940a680ff17610536332801d157e05bc54d814f02de199400e8b090a0a2a6c0958abf04ee126435e816502ba2d3410684050299057633280a700ba348400e84af0956314c71b405d8256199400e8abf04ee126435e80a702ca05bc0ae850501fe2a6c5a6820d080a017459181c1029a136c26c83270b1a2d0a0e0c16f003a19940ae80ff1536053c55f405d803a19940ae80ff157e093c0538665003a057407f816f15362d34202820d020e04ac55f8277093215c456b81c101060524043808901ce2cb45a2871703ea1b8c4128333015e17142cd805d18c9093e0b7814f153507060b78a9b080a0834393414d829a148459f80ac82bb07045bf8aa30256007433280a71bea2afc551802302de2c2426e8917122a09dc24c86bd0ae20594192852904c2219429084b702b90766012840303b1070600e816f16121374551812b0cca2afc13b84990d7a029c2b88165049e07042a0884f177107065518bb906560594197840503821482127c665096a00720aec7fb16a20c9a095c01d0cca029c2b8852f065605940b78171025603fc26e81031546245456689171776057431c8bb10a8237d45dc84970d7e300c4148e0b0ff209a42818b6d0db1057600e8665025603fc0818e030b9604ac332801d020603fc5dd8b37064e0b1c26e80a70ae21a0c430882510b24a4c0b78d21122a245c58183331b72140c551852f0656057418186a10bde18dc2a08df50b922ee20aec5cb0256199400e810301fe2eec59b8327058e137405385710d06218c0b88acd02ba2a8a0a8c47906c504ae332801d02560cac29788e30c721504053857102de093c08488d111a60542127cad702ca05bc55f8a9b16122d345a081070a0a1afc10684051806125c01288290e0a1e2c3fc80af06fa136426b8017248d0546195852f003a238c31c85410cca029c2b88ad702ca05bc0b8810b02122a6455e8b1516161afc10684051806125c0128829104a1c143c580af06fa005c00387a502a21fcc26c92ea82a3))))) (q (q (q (ReplayFast.packedGroup 6 0x375e97c92b4966f159c3af464b966e192a615c4bb0ace000a325c4bb185643a422ac5670c96107c22a4c2ba2ca349c3ed87771856087c14d93129857091c85644558536115259bc019008e30ac59b84bb008e480420f8e530442337c8958cfb8536159c22a4cdf82f238c2615c01924152cde8ee9233224d208e213822b0bb21044411821a904f112c41346678c422a22325c621053612f461586670faa1f6c11088510eee333410f866d04722cdc3254857829224b222ace531c720884336821d10ae1932227c6211ca6183430482791c85044622a844f02f212f414d8c2b0cce33ec3ea87d10fb61aec160871f241e1ddc10f80cb19be375c088800109d20d2c1a483fb00414c4e89590e915464772985c39d19014a9634292a4a60333243ba425d86d6097297fd1f12486063297dc1870cda4bea619c1c518654bee0e28594956703a455952f7980a0d2a977c45925da0e3c1c88ab8a5db05e4681838b0e354bae29b8aa518c9000e0018001247e0d144014b239646187a974d26102120352625c45918961052972c0f706614b4e93982a296db115c5b69226a5a3126c30652c580823c72960c16702d6033255dc4b915764bc25e8c45708210d0e3d7924117a20d0c60b52bd867e0d541ca52b5808e12ec38d52b398fa058a66fc01719bd38e631085e490a71dcc4298e3904394ac606581da9c7338e432652af874e200a90bc4bb008e48fc90b8802a4ef1a142c74db79b6e496a851c5650ace428a932c4bb196d48d691a8f62a4ab12ec3ed87c525fe32da929c5651ffd49362b29144a48b215c32752438326155291cc56522dd36de22d8db6a46f09ec12d4db78e1a49046db52338536315a916c45b049605e4369871b24c21dcc06a8109264119462b2865086e705e45198c57248e1b2438d819f03460a5c1488373245311548cb521f8d0a17aa90cc249246947b68f68e1a87af077c1eb46518a6e49043285217868a319290ac4cd0039194657584bb008e1942908c56722e9483614d9174a417109c900c1790f1547ee2b39186a3ef12ec9628b2c98af05e462b51f58536461a6f3c71f0ee6379a5e4c045179147ce3f084648ca3112c328835ea3df109c91f51ed808a001a639cc730305028e051861aa3d33fa4125910aa3cf087410d829b200a091c8864e41849639028f1c247049644b26dbcdb7257d438e021814921c61b4a651c2211945468622d824b02f248946839261247a4afc08484149993005c6645197884a10843cb50e3a4c20352854c14500f5415622d8b6d26413dae0228f769ecb49b40b18e558dce21ca729c6210bd1394631086089c9b0e945964e4b897e0e62724c44b1aa9391e1f283609c870bec12c4dad8c1a36b43044ca982ee32a2720cfd9048e415271cc66d1c7138fe14d90cc9c7308842f54191848e06423cfc4bb008e15841d2879e9c6f11e46aa46d782ea066c36b4e3585fa16cc3594c4f876207246274e3382ee491a718c247242d315e1238c569c5b1874557caaf06f50f061dc83c09c4f15944044e23874a15846c946d78dae306a710c3e1066137ee2b083a502ea37ea6c9c7c31b25386e7bb83e5220d1c8e391821e954b00043d19241154a0d2a70bc31b03a9384602390628f3f1e7c1a54e0f8aca0f643684e0b8aca4602703c5650a6d380e3c78326817b038c05e4e018ea2063a6ffc67f0f1e070a6fec019217537ee00c92ca9beb12ec6a34de7822a032c10f4ddf85f207ba6ebd2770825374e3ed92fa9b87490497d4dbb848e48d26dcc29b22d136de08384149b6718346d6c2fb0d65322e2b08c8a9b57011c25d856123f52cb60238b2c99170e946454d1d808e0f5469d8d1c9b5309fc31c4da58336482a6ccc3d50f122a1a6b5c45918ca14dc3d7924117c635a61c684149acb40147ff926f2005357e35f86bd0a9535461c58414993f327c10f4d3987aa1be269bc1490122023c0f080ae9a6b0f5469641e98ece07a264ec05d193a039a645c0470976322c693c427197133e636083d50f8a2df2624c7c5189133d61e792f699d71a9c3354be583922f923a4c19b0e922ffa673c427182d337e01f80068faf05e43eb4cdb9e0e005c85e4cd588b2109c9198bd08eb735c40d8c1b10eb620aa592c4271649332601f925a998f44140e48f0e998b2a8c9148c9899871bdc0474723822a1c8c3ba4cc188be092c3874cbd87b6079437c4cbb851e341a3cdc79b17a532ce0cc8c73030932161b68c84995703dc01a4ca980863192651c66d0e81157e2af8c089933066c64c4c9fa56a1dba64cc247031d295e52b8c10990f11649268bd0990b4d245ab4c7b80263a8263bc36b1d5131ae86981a521512a660d58a9898bf084c0ea4b27884e2c9a627c53723f21ffc3d18807244232bc2c385471acd312e3e98d3521de041406a4c3d884e42f261bc29b0abe1c4242bc77710ad1536721854d195d2c4622c8b1098630db41ac4c2d884e1e2e25d80470f15308e29283e698270dac9a4824e98070db45614be58b0e151c0c14be388b20d725f0c45919f2305a5ebc39d158d1f5e3eb8c168f3f4c043cf454d8afe15325e8c45906b50f061e083309793011c7b14bbd96661f425dcc19b033239d25dbc13701752ed62b0879a9767101c1e14bb1822e17625d5c2d103a92e8e11b82d301752e86142863895f7159457d4b9d8506) (ReplayFast.packedGroup 6 0x10fc5674053953243f43c1857900a643fc1e790fb214e4424115876d16660dc47588ba1164a26e25dec0dd09460cc2592d0fb214e08ac21d910108b2086c5928fe8974302d401a4a998af2014c87f83cf22120dac54c8b338f4e0d62592c23916bd2a66853801921f608ac9078b33164a107c20c91008af3014c87f83cf003e429c88490fb0456372c0b9853b089616ec87e801906d626c41ab87a723fa488490787f5166620040c28187049e2a640c981c50af20e74758884580724414141859505aa08da029c01f2212372c87d90a706c6112c422910100a643f43c18da7069921162a0910921f611d4239825f23d2442c30a84670c66276a029c22b084e2ef4208401f80a6440c29590a7221243ec1158be518960d8487f8845073a0ed487e801906d6093c4d88a0f0f4a2e843a3801f14292116625836121fe2f9487d90a7045614ec1a690fd00320dac4fe8a01070221140e2859298972f9485390fb045614ec203834d0b2643f40e28019030e211439f87450aca47f43d1910707be43fc1b58d0c97cb441485390fb045605cc2b088090a6e47e43a387a3100e2f94203834d21fa00641d28347030a151c5144be5a20a429c1b08b3521fe093c87e834d076e3c3c0eb801517ca07244b74bb5976a393a029c053187714ac96a4b35873a0d341d290fc80a7014c2a8484f874a44122ebc84f0bad014e8538c3b073a0d3487e80190c52184c88490fb045615540c98053030a26c43a1833f166930ee2a88629189643fc1b084071875312e88485510c5243ec853822b0a7630ec203855500a626c44de89b506aa26e430089c30b6a167488340538326429c88490fb045605cc004853b1ae608dc16982d500f216447879105002a07240c288d71102488402986c6987743ec8539109045614ec4d98a29046e0b4416a859312e228b42be910480eb01d41a34671a1f6429c11580190a76109c5938dd3190219c48828747073a4bea616d15503ca43f2615c9a112ce15f44d34c1983ca4512600c36d033230ea5f6c0451c1d2f060228d98970305dc65e472782da1c9a1e4c6bf07911b9635f86e48ce71ae4339458b8d76162a560c01917011b562b08e0a82570fdc09541a18ac24cba0cec1a1033a1b52559c5270181194622083308c970a0c11b434581a60d1410d4179848e05e466f834524610dce09b80b88463346c6a7411181c63002085c00302160dac25d8c868217000c08581112205067e19c92048007067c00c90a7033e006411880171e0e12ec19c8001018605e41238df50006156c2b28567218a431c866864b1ede05241b98723084e0a3c86486850cc614fc48986a704bd192e02485fd87ca025a1b9c1490002104c3e987d50fb643bc38f87771a56043c10d80e3025233b2118c64b033f0dcc023819f0bfa067c023810b02f230ac365917d23e23264865419f95660a6c14784bb008e05e40cf910d2402109c88482310d82383c3e291071b5615b43538c19220908c60bc86510347386c1b0419f95660a4414b829b0976011c085817919be2c2c3c586cb1b0608843e2841f084e47c46d58bed193228cc0d1819f04622f046e08ac097db45fc8bd921f22ed02f609480bc971f0b2c1544aff8d0a19821b9c10b02f2011c25d8ab3052e0a4487f915f1bd637a466f8a3306e61e2c95a826d033e0e7c914419182f20642559c4bb008e05e495a86cf1bce1b4a3acc37703562e3a3aac063005d17f6916910a8367066c63941118366041a085c111021615040d983438032429a0d9c0130032116412383430ea21dd48f5818f043e086c0fe829104da06cc3ac87550e322f041188ce719aa1f4c1b48ab2821704440bc8b10820f116412385fd1896042c0838c9e8bfb091c22c81790da61c6c9748c56868b088457f411182220d142fe8bed0496116c009801919f62baa5f6c019219517f6061825f0816120c8b3845b0496274c4e890ff2342156c29f43458bfa04441a28bec9857116c0bc8db7245a1dd49908c2d021643bc3e9841497db442c0bc9201008e2c2c20f8cdf18ae1f14110829b1b56464c90f91848eaf052448945fd822215046158427199e006400990cb08b6092c82a8411052e0a443e987db21de47c441b877701a64b0410d826f214e17fc2fe92b7031e1ae40fe875717d9333e9058c2a985b4afc082922c985704448648019231e0d16023922c822304441a280191856429c1238ccf0976091c61686852189333e1d285611c9a47dc3e0841f0ee64b1c7294c2d9c72333420f8221199d30ae1a28019185630b48534dc799164312616c247002600646168d2719f71f4c8778ea106c6112c06980e3006930b600c90c898570d14325c019217d0d1608880c3068a18840bc92b50f16112c20f86090c1a394c354845584f209621a2cdd702f230b48b24225873e465a088c64b1c6233ec112811108aa1fec1a290b88ff74be45754345848e1f4c3ed90ef23e21ddc960821f04360a5c148818f04da0d1222ac4bb08a908963258cfb1c62349c3e987db21de47c43bb8c2b2172091c960821f04360a5c1488225068b004c2a0818f23d607f40d98dc70ead04468c884bb008e0a6c2b38111068a2cb43e087210ee648f408a92b1043d04462b381110ff6091c85b4cfb9c6212ec023920b1c86480420f8e5319f6088466f90b89c872cdc8c84e318032)) (q (ReplayFast.packedGroup 6 0xe7434b865115662ccc88686490972159c42a8a5f0f860e4c1e7835f21fe2f961aa8a0c9667007c6e586850d4e44148838331080e0d8c0c590ff22060f4c2df8a3e8c9312e43244ab38aea007c311860d21f6194411c8be504361dcc559910d0d2e2cca5f2c01f044211042f44b3388aa1dc44288b330c93159c3244b338aea107425c91009567007c85386850d4e441432191068ca311540298575083a440400f8dcb14ce29dc2068a590ca219c6533840706c6285c3388a4488ab43ec004853b0cda11541478669221a0a6c599467186aa43fa22ac66d0aea1074880853b08aa19a433889ee94df096c13c827f0bcd11563368a6f221a14ec33082f70aea007c22a80db01c209f412d86030bce02d42f244558a7619842ba841d2202007c7f4876d0d4e2acc2f384550c192ace88380530aea1074880801f1b9605cc00486230662101c1b1809721fe381c7bb845925911db67f490fb2216097c8f4876c94df15d420e910121f6002431d82af02420b3415582f705e61844070910b23d23fa43b6c45b13a1014e2ba801f0b96002426a84fb09e613e4029876d11f229dc1638a6f0ae20f1c02880a50e5a218c33f863b156627bc5dec121055d2ace87d8009051e0a6c092904c94df13cc27d857500a643f43b684f914ee23e400f85eb044243ec2e581730a7612dc2c59301043a0a3c14d8e1922191db6853857509e6014c87e8019003e13e42f5822109f643ec20e9101073a172c0b9853b097212ec8868e19051e08743ba87730f460d2c206922511ea299c2b084b68aeb0e742ba84fb09e619e427c801f0bd6088487d9101089600243b6828f043a1dd49208aeb024241323b6c01f001214ec70c8125221a41342b388448aeb112c1ce801f1b9643ec8538a6f22022acc110856f21fa295c20f85e9018217ac5d88be507860f145de8d21188a15d43b64be582e614ec20385b506c2441c57d90fe977b0f0c1e28685026e0aba3b6c53b0eda27ba5d8c49d0c020cc45a2847a9567007c5598b258ade43f2559d0fb14de4404225801f214e05cc00c8b250fb6202420a8ab3030a1d0c3b9821d051e191c8868d210ac24412559c19315662cd601b8eb09567064c85381ab15652c96537910121f6429c00c80090e8e1ddc0c2821d051e2c947f4810b1667049c8264b258326429c59281ab24ae3ac2592c193156715548814a6f98a6007a422caeb24fa2cb2419c00925991db63358671897244322bad04d049f0a6c88640538832440411e90a715da0ef41dd8f0f03ae44140e4897b12ee10344bc401f803e429c88490fb0456372c0299103049e26c42ba8eb10eda0d8c4dc90ff06da43f43c1834d083e13cc338910108ae442c4198acf0c22182411c861320a120ce3c184a10aa11db6127801f21f6429c884822b1b961db487f85bb21fa20cc4db84272202106c2338ab2906743ec85391090456093c6e5801f0b7643f4004849b066213dc27989b3074e01ec787476da14e15d475890fb221208ac12789b1003e372c1b68b328aeb007c6e5857521fa16ec2ba90fd0f060d34279841f049e007c853910921f608ac6e58363137243fc338910108b2115c7f4910b177a08e410d876d0fee17643098b248ce334241984575849e007c853910921f608ac6e580190aea26dc33889b91066440420e84eb0662128c45a803903262d0411c80c9177a3fa2419c67106c643fc12790fb214e442411589b9003211647f48b5f01d608e401c8193168119c687d90a7221208ac1278575136e006419e853b0896126c338910108922c9c20884f509e644143e88c330b2919c6127857521f6429c884822b136e126c00f8dcb086e0cc22bad0fb214e4424115824f1362007c6e5841f084e0cfc88089b3017e19e4972424f80a6440c00f91091b962e8411b831705a20b5441990ff06c616ec87e8671049e03ac07b80b504b215d4213910108e64b522bad0fb214e0064225822b0a76273c2ba91e9220a11cc2ca930b220119c66e5801f106643fc1b185bb21fa112c0299103174208dc19191090372155c24e863508e619c4880483380a6440c5d082370646429c88490fb045621140dc85570c262cd487e8783083e02d421d85d9220220cc41a92410eee305c208821b1fd2112c5374b3580a6440c5d08845046e0c8c0dc85570c26429c758801105a6442487d822b06da2cd405d841f17620d225d0c281050a155a59ac0532206442414180b5046e28141918427037244042ab8419093a18d44238b9c908b2cd442290fc966b2e843c1484580a6440c853910921f608ac00c824f01d603dc05a884524422bbe9218184908b43ec7f4801f214e44241158dcb0eda1f446739101083614c419891e7098a4132127d0a70032014c881910921f608ac29d8039032635cc0db8185046e1d1416982d50f4602ec20f834b073a2cd42ca910480a74424029836121fe2f943c190fd06d6281421391010832112c57790fb214e4424115805306c243fc5f2878321fa0dac4d88019153214ec910920f030a061c1278193038a0e7459a884497cb014c1b090ff1532007c87d90a7221208ac6e58ba1136215e41b58b338b7643f254cc541214e06f47588371035625122bcc9b1136a0d544dc4053803e429c88490fb0456372c2bc8a9921fa1e0c1a6841f09e6014c3fb85d92492184c8858b258c12) (q (ReplayFast.packedGroup 6 0x3621c3c2b5070d0a763c2829c872713f40a3438784da1e321abc0eb01b5070610d876f23fa07020d3c01902ea20c20c3c5930b1e0b6427a869082e715b45a7401f870e007a029c4eb153d007e02984a9089e112c00f9101082a1f4491081a708aa429c2ba8aee803f429c227878321fa00640d3854100a6112c22a84a9003e37246e690fb02e60d5c82684c9221a159c1c990ff10024894404876b23fa214c3a382df06b60a4c0c3818506da080c13387908727014c1ab904d099244342b3844f034e112c87d847508e615447f4910b0c261d921abc0530952007c87d80fb008e0d5c88684d10ace0a6c27788530e8619421abcdcb0f0643f40d3839300a612a400f81730a760d5c6a2910486af1a142c885eb0b1e0f040d4d29b0aa9069e22781a722021e0c87e9103089615d40d4873f0e8a1d0c91091fd0f461dcc1ab90ff08ea1db21abc17306d62f4c3ff838106ad1db6227878321fa112c22a90fb043647a4239927b21fd06a62ba90a7220611540c2819303562cd20d3d0a72206014c227844b07261154254801f21f6102c20a87d10fb648843bb821b0472069c2f284ef0aea06140c981ab1d6200e4075847f109e182a0d3c45521f6014c254844f089610543ed87770436087416f87d12442490420590a722060e4c00f8dc91b9a05cc3b684ef0bbe02fc14586370bde18044e18575030e061415b81a703521e3426592931c0e18ec34f45758aea429a3b6c28f00a6113c1c9801f0a7617ac14286370c02198c32884ca8aeb00642ba465188aa014c8538aed09e213b487e86511a29113e227836321fd113e22783cf0832440402984a9003e1db454c925122152a663108e390c1213bc427c65309951db654c844f079e1064880805309522ae47f4444f8832440402984a9003e0d7c87f884f1fd21db42279103190e0dac592484f883244041af90ff00a612a4591841508ae442c00f884f0316440a591c45521f61f6c3bb821b0472038254cd103109f213c0758a98909f02ec20c80bf003e213c2ef805309e2440426586530c12036c3b64ab3945a3444509c57d1451213e00f85e506c643fc20c91010ade43f401a801f1d622a641b691031412188422b910a87270e4c242801f0b9643ec427841908ce11a4235849f21fe097c8f4856f116e271c4ed90fd04ee0dac1b68b22909f0e4c22a80530952007c8539101109e112c24f84150ade1f4487e9221003206140c985570072440c0d58eb0909f440400f867104660e4c42786090c1a0bec3248258909f19243b64393803e127431183930832213a338d1e50bd1115622a8053003e19c4275843d099519c622a910d0ace19c487e822100a612a400f81730bd613bc2688c251e1e0104957485580820e9c1cc484f8eda4402338c56f003d11561c384550aeb1e0c87e445588aa413400f8221070e17ac342910500a612a40b98d4688ab0cf400f8221070e17ac34291050bd230941e383a50ae90e1e02984a9003e429c004841f09d6111c21e90fd22020064563839d074e3c3c2668295826e01ea029c01f214e0a541c3841f08aa111c21e90fd220212e488680530442179c34287a12209014e29d805308aa007c1c3843d220212e488690fb214e111c87e8019052a19c42f38669016e0a3c3288ce88ce3014c22a801f070e10f488084b9221a111c87e85e30d0a213c4d94651a14e002429d81c500fe16546634455852a014c51283870a76007c6e5844721fa0e9c1d28f0f220a115488686851a42179c2ca866104660bdc0e84455803e0e1c21e9101083e05cc416438780a608f487e8455074e3c3c41980530836440400f82950bca08f487e8455074a4414342910d09720e1c87d4455a14e014c11e90fd00320a5400f85e904421794336841b2202289425c84bb221a413434291050ac21d040e281c9025a3c3a1c6c14509fd0e1e82682af10a90a5600f829518a6440214ac2950896014c1a690fd0c2614ec00f90fb070e442c1c684b90976443482684550822107c3288685109e15d2328c5eb0cc219a41108697051e17e460f821c8aeb007c85385df0d0a30948828f0f0392344222ac53b071a12e4886838722160a542258613003e05cc3e9923d106e48942fc85610d2e2bfc882438d852a112c8538053069a43f400c853b003e10545128a0d0fa20cfc1d29221149e44142ee8595038a060c0c98037113a009c7584387852a112c8538053069a43f400c801f02e618848818387082a28343ed924106d6381c87f91ed06c10e1e00f862122060a5430090a700a60d3487e853b02e612e425d910d209a198434285dd0bbe44142b08c4f184a3c3a14ad0a700a60d3487e8019003e05cc20e8363220243fc14a910b0c42440c1b58a0d13fa0e1c1c28c64852b05cc22b8a5f1412288419f83851b15014e00f8dcb214e05cc2ba841d2202014c22a829522161db43248331080e0d8c338865121fe177422b878314be28dc87e838b071a284a328c6510aa2440a42ac29b13dd19462ba841d22020a54885836321fe115c5328a090a862982324c0ef01b50e4e25280da852b007c2ba83930c2208e487d853b052a19ac3308685051e44142b08d06852b007c2ba83930c121894310861108aa107488090a7221a12e453b85dd0bbe0a544dd897b02f6255c05f81bd037603ac0fa439388aa014c2ba841d2202) (ReplayFast.packedGroup 6 0x374c00387db02e205bc05d841f0a66206c2258dbe95532aa4147852906560c746ed8c571b952aa6197816f023d17f61ea8b7c8a5f02046e98df0803b0074294cab5065e05bc6ab401d8656001c00e92f90fb602040b781711ba63694714401d8a520cbc195816f0a5e00740268cb500e2001c3e28aa90bfa025c1e78ae70e3648e41cd4ae7a49a0e6a554c32b1c521c6c709452f95ce33bc554452995ce14bc29484cb065e14cc2c18cb515532aa420f8df10656360a00ec049003a2e6a6dfc4111be1356e6f58be2968f0f4c196432f865e2b9e6e98080865702046e9816f065600745c1832e865736fc00a8d5a864b0e7462540818102378c2948533078a0cac0b7832502e22b9c025832f168e02ec21e82369aaf00ec09047038aba14da040cde30e06006400b8d5702de0202726c45919251c0e72683a7008205bc0b88703189539360b780811ab5390e20f8c4a9c6311646eb4e27879e324a595c567165538760c981df1c1d367e20f935299131d1c40446f380d61bcc367415b9912056a18ec31d1b3d2e2602085611711386e37586c69c33112c6eb47538ea647aa707ce010319382e1ec8e078aca4992700d1f10d9537e691e8cc69beb107c6084deba3fa20026f3c01903090c7618e8dda9b07360c2074ae782de2e6c573807a9baf360c20a4d8f993e484a040c01d01010c766c781710656036418e80db08ee096a6e9c16f02e210ec05d4db7802206646d3cbd503093696381841297cf2f9c4244d99833206326c7cdf102de05c405d8b47083e08840b880d901b608e42258e1c9b17003c64f4d83800e1f6a32fc65f0a7d32361d48c86978f2f1c64680c7174d2f1e06480c5178d35ae3df86ce99630d6400387b0865f0c94294831d1ad50076658832f064a074c0ea816f00f60024005804b252a00726bfc1b90aa935ce1ea8358803b14a4268801c99632b9c192832f03aa32c40e94d6b855248525eacc9f0e891f565ea87d4863f2f5418f4d4597aa35125dacbd517692bee5ea8afa9a932f549754cc997aa3322513cbd5144d20b65ea882c9a8f2f5490b4d4197aa37d269dcbd51c4d34e65ea91ee9a432f548714bed97aa2fb268ecbd51c0d346e5ea8d1c9a2b2f546d24c4f97aa313a684cbd51ad51e6e5ea879a9a072f549044d0197aa34e267dcbd51a752ac65ea8ab08f172f543c54b0b97aa2c2a588cbd5162133ce5ea8d4891c72f544714cad97aa32b2632cbd518c91c5e5ea871699db2f5491f4ce997aa3402368cbd50da11ea65ea87a899cf2f546c5480397aa200a66ecbd519b933565ea92ca90872f54421470197aa1c02667cbd524611b2e5ea86ca8d8f2f5436346cf97aa1b3a369cbd50da520265ea8808998f2f5491247ff97aa1ffa65ecbd523f114de5ea853690032f544004c9f97aa496a003cbd5000d1be65ea86f899272f54681486997aa21a2643cbd5243532061ed835c98e72f5490e4c5986da0ab2364c12105510ab65ea86c8803b007429783250a660c741564c4b97aa491a156c58305592b9e1ce8dbf038a0cac192832f063a33cc0dc928b1a822b9c1bb85551bf130ce21f84430661307e25091e4957f0dac55f4c0f8952314a5fbc63713c22d862508418969f0f6c2d54b35893e128c20c4b33893613d41984b2585aa1a42591c50d0d7208342ce92a895df1834358422f84ca085c11744298a1218fc35084290cfd2b8620383c5078e13e42c84ad595aa475425f908895ab12ec25c909286f70d541bd4ad186aa0f72566cc590d4522ee45c88bb00192af616b81d2952b084c0e9490d921624340064917922a245c0064a9397ee187a45fc4bb021d1f5618f8e008ee309ec01c40d181a21c266ce80eb1525072e6bf87d482ef03ac6ce40d1839637bc11c8709007605dc0689223258103460688de1002e35640258db5021637620bbc1771b9105d60ba80190d9503460688de91b1e43bc3e98c7f182d03460b5816725f2034487787d318fe1042384c2391b921c247028dd9258243bc3b78aa31b791c266ec8239039637bc96090ef0fa61c240e58def04724b04877876f043e0a3c0938db5021615bc6f047098952105422584590ce30d8c6f441cb82d6059c11c8dd903961c243b88d9d1b7a08ac702843d0832112c06892610e9e372412f8c9908e619c46fb47718e12072c6ec80eb017e10f4702822b1b791c2611c8dd9039605ac0b687091b3a03ac54a41cb9bb205ac0b4816704722b840e580b71579072e11c8dd90ee22b8499f80bb1c1a0b4c05d933f02d6059c455813702760cec0b58167001a072c45f8acd15a2314c320869115a91c260b581670e112b86110816b02ce03ac3848d9c8ee308846ec833b02d205b40b382391b6a2a4c05a80b1083612a43b8810f10ee2b823b8c71f0ee2086a549c16b02da059c5494ae1807e010c6ac92051af110d621a841a906309f44184ac984fa324a54fc17500320dac609835923fa36bc1c4880095330bb40b0485384f22d82427cd2109d61332088c83723e247f422b8249251e4c12018c6ef0f4600c408883488ce310f420c8e530ce21202384c21b0e120332418c49f19251e465648ae08edb00440cc8c0f03091d9612390508ca319443a1c4bb097e46f2328d087097241f230cc575209612e48214575897e186222ac455225e12fc8294455897212ec82b444f8506)))) (q (q (ReplayFast.packedGroup 6 0x1a3439e84c50e812dde57684c30e8336947a58f35084e3d0a39ec72b20891a364748da51e9a0a6c7984687810e2362277c05701760a0c11b82c9071a002429d84a9083613fc33481250d1a0eec328868711e2238439e84ee8d0f015c254841b0a760a0c11b82c9071a19a42b887410d0e13be277842720bd1d0652c89eb18de1904701468d8012015c05d8283046e0b2425481250a760e34334868d0e822ddc52c872913d52dde29182830c6a14ec11b82c9071a12a4334805708362ddc4fc810320be41ac206864514ce18045474b778a460a0c31a853b046e0b241c684a90cd2015c20d80090e522ddc5c3c0ff122d2dde835863d13f6419c300866f13da103484a472982061ca23a0c0090952049429d866912022384320873d20d51a36004805701760a0c11b82c9095204941c6868d0e8223fc48085cd11e11d0602b838d05921c4c29d84a90cd2106c159805b02d2040c637872d0e5226045458a590d7a41ac3228a8f20be1034533877913ba09ac16f8315040e2a02394c64120d51c4e4fc89f70b9a27aa346c05701760a0c11b82c9071a002425481250a7619a420d84ef0d0e2404470864123211a1e00480ff0206245a277d097097242921c6c05705aa13f41c68b87046d0e36277800909f2015c20d84fd00b6088426a85cb0bbe1a34343838d02422b9c004807f047a0abc30c84550ca21ca439587130e822392389c2c30206279c4fb89eb00d2124438980a48e531ca446b474191e20cfc474473d82122342394c97712fe25b42488c6f0e271c4c394472b9dfa0724831471395a61cf413a819b0c3d0e364bd8a75149e289447c82c3092201a405287290fbe10b419f8a0c8203017c030897080b7040402d84f909fa1a346e9410185a2015c94e832905062ddc0e9405b80ae0404254805b071a15d202dc2d10a46016c5d5848d8782074a02dc48d02d2015c16885e5050a13ec05d839d0202172c02d81c50442149429184d50a760c6c0fc820f04261c4c1e083bd1b96376c01b855501f218dc0a8872b14b22a043a086bf080a0f9c37085b70c02299a395c1c30e561cb43718863037e18ec32082ab128627cc4f28405004e02ba6edc8a503861cb443181bf0c761904155888a8e83269c540853b0b7229149018561011616847b98fa700321d026e5c5cb0b1630fe4b088a51502285c01b8555004e151c77047138426172c0eb85710b162a044528961142e00dc2aa80270a8e397a246c4fb020212a42e582d10a461c4c2b883c12536074c18d848c8e2713ec47e89010d76015c47880bb0202172c29184d51756083c109887711b205b420286e111ea239446a887711fa009c2a380370aaa3ae4564818911bd0406080871309f613b447c47138aea051459341018b9604a40808a7709da2c9c2bac53b0ae90406094805b0b16070c2b8872b03ae2eac3718b27041e13b444e899d14e22d4c043892a80b70b4426a853b00a24a6c0eb81d30ae20c6c0fc8329041e08dc2e5868d0b1e13ec276848d00b629c453b889d133a0b1c25b84050d0603ec43082a9104a36842e285990b3e1acc53c405b85a2014494d81d70ae2074c18d820f065208dc2e5868d0a76163c27d84ed091a015c05d8679038a0884004805b096e258452c89a7020227740c481210e251b86280840d090e1b843f847138cf214ec1548da108a904064d388a5001207d406b8a67012a0484499840d010e3d9a02dc6790a7603ec08182a91116368402d8100891b23e448088d511fa372c5908861104a332c47240578a7613cc27a8713091a014402b85758b1e075a246c48d187d04060808d030ae9123627b84f30ae212346e9cb2703ad30fe27a84f30a76163c61f4dcb8c76190415588e0987f13dc2798f23164f002403d47138a4a214a02bc05709e625c4246853b09ea16546d2448d89ee015c2798971001201fc2928853075201961d28f1a80af002427b84f300fe13ac27a841f0442149426a844510a610dc05a87131aae123402b8065003e1584513448d9e0e0b0c00f8f1f1e363c6479383a515822c9c46081970332123461f47138a761654004807f0e2623a46dfcf231b4b0e9c8a94a57874e436a389c53b0b2a002403f8221058636947918069144a230438990eb097612e470181308e2701a4161801f22a645b456084bb032e066452b848d0e2536965168d8580d23c8a6c1c641230d355e480858111d1343e75c8ee704923b5a677c2750a8a1872675c20d015932d6005800924e1315e09082cd055530ce7728ea904563b5a60bc56d19d52ec61a684070a5d2e6e20c8d8508392cce19d9294876f0d341db852e965712e43684ae78ac247ea56ec9cb139a0032567c3d526a52ad602283d516552aa692c818c93ff27f44ff853e803b00745d84853803a30ca40dc01d1665014e00e80528b77007442943c1803a0f0229ac01d1c41074600e81d08a6700746874531803a2b72002c01d000914be00e85ba8a5b007429a4529803a14c219ac01d0a590cc600e8ace865f007419a432b803a0cc2158c01d05610c761b5835915861eac0008e2482e30d2c0b7d20f0ffd048e2b284bb100502062b286d0803b14a4195831d02de05c405d841f000e1f6c00e8c170a5d00760408361065e14a41958c9f0eea05c40b780b9044200742548123051e0874709408186560cbc55485290102) (q (ReplayFast.packedGroup 6 0x649784577883e0b0c29288530ac215dc89d42c38a760b0c34684f309ea1114394822b0b1e450a394c53b0b1e460a346c2c300ae14ec060814509f613f42ba85eb0b2a450c11591828587015c29d82c30182051427d84fd0aea1a344d942c380ae002429d84f309ea13dc27589b311ba1ca416189690b2a01fc6c24729937623744e080090a7626bc33481250e510b0e29d82cb10b2198417b82c28e57084c392c2cb03a519e624a857d84e21fbc2e78a9289270ff42e442c3855203ec16143bd841e07c21c6c2cb02490b0e02b89b313820b1c26a863b0a3a0c9c4b488630aea1cb40288132844b377c4ce419789e603020a9c961096e235202dc9610afa256a02bc493071a0ef4112853b00ae368416484ed0cc20bdc15480090241015e0a9822509da124c02b805b032e19e432082c28cf3124c11284ed02a6216402b88e100be222a259c72b2079065e249822509da216400481250cf241ac25984d502a6016c16283bd0b9619fc4328009092608942768859024a015c83586bb0442007c706914b219a0a5c00a81c7032d12ce50989ee858723e402f889c80b70e34249890102a6015c02f88a480af0024249822509da216409281530cf20e3402b83bd0bca148c26a805b120229644fc8a770586040c099905f0e7a1c94259840d0c8a31f45338a8f0c0211fc35880c305ba057c499405b80b6124c11284ed10b219e447088f90c821cf4509c4bb22e91cf60048493044a13b442c812520d5016e39e8009092608942768859024a054c33c83bd0b96016c2c58571142627bc48a80ff15db12e482f4a138012190449580fd00f213fa39ec153058a0ef42e584d51bfd054e11284ed09260ef42e5838d00b6260439e81528f1f1e3c0df485980122ef239ec38d0926089427683bd001214ec6d0866105920bdc36441538012054c5de896c82a725ec46b8641037e054c4314225871a016c02b853b047a165411289710e7a31bc6d2473d80b60e34112849300ae25c429d8595001201fc11e873c844b14ec02d838d0b2a0024249807f00ae08f41128901145a01a439ec0651e4513fe3958efa832f358c0cb823b1681089627f822510b2124c474838d0012016c03f853b0b2a2bb44f38f2b00123c1c78c829b023e1caa27fc859092623a426a8057071a0ef42e5800900b601fc29d859509fe0b1411e863b0986131c0df88630e5a284c39e80a494272bb479148598b02015c1c684930012016c03f853b0d1b165411e8dbe898b279c518863f230e3cac0e490cc844b14ec02d838d0b2a0024249807f00ae13fc11e82c90d1a0abc15584c505ba0bdc17982f510b2284c48088f111d2241446f88d111b2355c35d82c50a22059c0fd8da51e6a3cc478a8f4304760892509c85905921a3415582f505ee0e3415780fb077a172c26a82c302621c9463e8a1317562a3c49989a718e2021c4524bab8b0212da509ca31123a263c638808711212166346838d09260abc07d83bd00b6172c4b8898111ae284c25b468d8592016c1c68057092613fc1de85cb0c76197426382a905ea1a344c088d71306242c4b381bf10b24a4c54b859f12f91a361c68057092613fc26384c30a76016c2ca823d0d1a1cf46d288e915db0404448473d8392430485e8d4120791a361c684930c760ef429d805b0b2a002403f85cb09aa3c8c6ab82c3014a1cb443184ef037e28b2277c57f0b022a02249c38d00ae016c110853b05a613ec278813b028a124c15482af05ee1982249c53b0b2a08f4334849313de25b44f38df10e7a369425f8f4c8927106c29d8595047a124c4c08bab0d19124e29d859515ce106c11e84930d1a13bc6d28d831449124e20d823d12f618646918650877b0e3402d805709aa14ec1de82d309f613c409d8145016208dc2ca841b0632098c1428281055219a4576898112f622c44bb896d12fe24e422a86190c82124c15d85cd16ef066c33b4aed8a7619a420d823d16ee1a345d58aed09de217c6d28715143e2894460894908aa1864249819901d12eae5168a771b4a072430c468d9e463cac3468a2d14ee0e94328468d8b021a325bbc23d13ce37c43898da51e952bb615b8ddb09de3694340868d8c822892277c1c90b02186451243bd871a016c02b80090a7602ec141823705920ef433484ed00fe1654277898114b228b45bb857f150113be02d853b00ae02ec141823705920e341de866909da1a3427788630e5a070c08087418e822202277c53b00b60e3402b80bb050608dc16483bd0cd213b431d868d064e13bc4b88a138af625f2277c58114250ef634684ef00ae0e3402d8bab15da0ef411e83bb14ee25ec44e805f1bb73c8c6ed8f2a97571a34277805701760a0c11b82c900b600245d5867909da04944bd8a4f13de01e444e805f1e4e378c701c0fd1255378e77f84271e01372e07e814a97571a341c6805b001201fc5d58dcb1bc601a40e48a2d219219bc8664de39bc63caa6f8c9f90b02279a6f1cddb00ca28b26edc66f1e4d372e5d5805b071a002403f805712e226044bb8c6f1b960cfc4b74dcb9e6e19bc79d4c6f875225c25d5c53b00b60e342ca8057175625c44bb896f067e454a5d5c53b00b60e342ca800900fe1a34791805f0e8301a4448468d89de015c05d8283046e0b241c6805b001214ec46b88f911e223842768aed00fe16544748d5716ee) (ReplayFast.packedGroup 6 0xdc41bb91949daf3a8c868837121a53abe75782491d3d3956759819b1dad393e07e8fd29c5324ec0bd89669c4b250401489c69c4325040648952978f120c7098e0d178d384e70989d1018a249a709c0c70192244a706d015204a0ddc7444bc789062f1c4a28a091bb63f840cc8e889bff239447a835511d937c615c80fd1949378e144828b0071376e7f58ff108ae3fb2549c27b1525371e0af8e550d412c1635f820b0f192166285851114d520ce2e882710c351cf6179933a89f3002415782f518ad0e166f58358863b20048fe8a2707060d620bcc39d108505d60ba836322ce1cf41e7838500ae05e41958407069a456427c9173083a106421e84a9083e4b5418e917c89f3432c39e805702f20cac203834d22b200640ba836322ce0e145a88d471a12010483490031e52036c27c883282f305d42958b0522e62164865801902ea0d8c8b383851a12192480141758e7a452400f83851bb6371c8b381751f221fbc80182470bd905d66e3916708964524865801f008a05d42958c2708de14bc8019159003205e20bac01f008a371c8b3873d1bb6432c02b8bbd0656462c2038c1b069a47c40ba91589b8f1cf46ed844b079e4524865838506a60d743d392211b8e3e441f48bc10a56101c254847b069a314c8ac918f0456379a6edd0cb003e064c0cd855522f9371e39e83cf003e112c55481df1b5f002404a4d8581de0caa3f7c05706c611bc29a473d86c2459c3f783d30e7a28046c293091da536161b6837122b245f43c1843f0ade4b523f7c36122ce432c1c287ef07aa01146c2844b0b5e0e741a691590032324a6c2c36122ce1fbc1ea873d2316360e29d80db0dfe03842de8abb84fa2a4e17d825a8e7b452439e801e8fdf002404b8f908e7b097c801824713951ca600480988e3727441aa89c68a67007c0048991013a07947c84385803e15948c5871b219615848c287ef0a660e142548567232614ec39485b50b72194c0ef858f0b220e741e081c51e521d24020917d072a4bfc3de472986c2459c5498a008e3714cc2b091850ace464c38d873d0e522a4e2958a9310b321648ac4a9386d60db48be8ed30aa2129401a472980ae14ec195840715251c6e8658561230a1fbc2b2918b2292007c8b38363177a0f94225849b08de3e44801804502f114ce1c783cf0ac246142b2918b21961fbc00f853b0d9647c42dc81df031a15dc0c980371da50e162b091850a6645cc3948abb22ce0e141c7871a98df096c608c279017d1c6e8a490cb141a1fbc1aa871a95771ca429991730ac246142b2918b0ace464c55d8bbd80ae2e1e1b08b4b87be0caa55dcc27149e1e0c8ac8427231e1a142f2849d06c51ca629991730ac246142b2918b00ae0e2c1c8838522ce4b9c19583632292432c00f844b093611bc3f78179200514ce2b2918b2196106c20e849b0e52112c299838b07222aec64991669577452400f805708ea097c801832b048e0f7c4e54533883a452400f853322ce11d412f9003048e2752299d26722b214cc1c0838f2196106c3948e428a67159c8c9841d0836126c2b091850a761cf451d853315270d348ac858f06d61a1496a917c870b432c2b091850fde452400492ef20060e1402283911f22493c22586ff01290e168658561230a1cf43f7800719261f6c3e287a5070a104c1ca841f067e1e0c8ac4385a19615848c28385081a30448ac8a57869a0ed442cc8530f051fbe00a80191e521b0c8ac473d803e15848c290cb06b21e9c907873d22e621641c28391195e36bc8ac80150d863ca239ec7ef06b21ec42b091852196106c39e841f0e520e24020839115863ca451283bf22b11fbe00f83590f561efc2b39193219612a442c9173099241a40238daf0e521fba42cc3590f5a48f43d587bf0f4e483c2b091852196104c20f87ef071201046578f2922b20efc11e47efa196007c1ca8daf073a00643cfc23d22b11cf6865841b000e1ca600c843b22b11bfe06d933d01c115de0cc80111c1d13f61ff84e501561a0442d86fe89f3015c29e800900f602cc09b821889ef2a2c52c85d1138113d60048b8713dd13562a881bc886f0b0c26a8ea51d4e0dac21b44d5858606948558377086f28542a28a0e8587256c4af85431289055e0138874828b0b3c1554057858614ec02b84f509e6055c2ca800909ee01fc0a288e911ae355c786844314ad0b0e29d805709ea13cc0ab8595028a0b0c08090c507522242161c1450012015c27984f702ae01fc783419793f6169c4c441578012015c27b84f509e601ec2ba405780ae13f402b85eb028a14ec8648859018204ec27d84f1207a15d411e841b0b2a42f46e390c0828b055c0a282c30ae2015c27c84f50e5226cc11e81d712d207240324157828a015c0ab81971365055e02b8145138215dc1614145828a0b0c02b822b0e7a1fbc0ab85eb10b21cb479341578e7a1fbc0a2822704560b0c29284d5083e13dc4298445086e455c8b88019074a2aec3cf8a2d02ae23a242cc05716951cf602b84f509fb13f406041458586015c0a287ef13661cf41d489691e32160439489c08fdf015c0cbc4fb032d1cf62b881d700ae26cc39489c10aef15ec4de4145858615dc0a28f190e5b15c40e483a91a2105162bb81450e53002427e807a8aef13e40a2c2c300ae15dc2f580c1028a13ec11e9311145a287c2e991468d1b))) (q (ReplayFast.packedGroup 6 0x39b40858e648383092c0e05223809201e290ecd4b19ea038267fc33b24e116be1d485ae991745848ae905d22ca322c8a64afd8aca33fc57e521b8a560fa290bc7c30ef92bf6022856515f9330e66186caa42b112c0705213856a085c33287850541302e0558c0b20f9032613480c901c904c607f8130a41708142748158a4130bd429845bb859216ea900c407065547ee2398362868b49843b98344a3f3128496851ef862e0c8c0f751ed982e11528f4c36317620d82613cc270f052d5e1d88b569597084456581b896fb0f642b283a716f9479e13c825b062e08da8f2c567097e200a017c02f031947761a68783080e214a8ded1bd23ab0dac98351bda496422a8d0c7451bcd39167228c0516ad30061248c0097472e8c05f519786460ca411b407586da066403a479b8ac20e943cd518787a61c0289bc19b1bcd2a7621d8a9ca26710f499f512f893e02ea017c08b005d415e1f48525099539fe284905698ab142473f415998aa017c0ac512b8d4e15b42db51278d760b8c99a45f98bf220ec321425584ce062412a50518806414288ac3f515a106c666580270a8e06c27b2c511011a169c7b25113850e06e26b8c12b011a0bb46b847d987ee4c621eec3f70b4204ac3ec83dc826713a416381329a530bf43584c478b1e34a42c9481f98e2207c62350f38aa2155414492ab06c543ae1798530a1d30b3c1584b1386760cdc58980c0a1c71afc35d8a8294f7100c53d50db988e2dc466c50d18016025a85cc0170082312a85bc5550aa2084414482b0864f05a42748c69064d2de6247833f16f12abe2a18aaf02c942b62ee8638a11308342a1926880430184010507d85c6058282bc5f10d4141562ee8634a0a3021c0ff80aca08b031413480e6906712444194fef82ce0fe40448feea04b10342808dec9fdf143c63a4feb81fa142c2d84fdf8516129407c43798d3a1ecc1bc4c63860a0c046314f678092353c16b807a96870b345a14f4d894a0a2c31a4e7f8bee1a8272ac3fd0b892b462838ad099d718049554ce18a16032c6524cd9880a33aa626d0bf22c2072478e4b49893e0caa53dc49704de29ea2cbc39d0b020cfc2cb823d1e69149e2038526958b07947c9479185920bd415846318972200a069c25108be034a315c013002e395a314ccd9198d189631288c316921e447404625916e26b47098e7e84ff0a1413f8625135a0a2c45b862b00ae0a241318321065200e460f832b07e2155462646258c5218ac312805705120a1413f828b0c620cac1f88407158a00e42aa834d02ae395444389bd19c2151c4d84ce184123ae467081891309395672a80571692091c05f8eaf089211dc06e4f439d6e3952749d13704564452461c8c325b63a4a772c20b040625f276cc991147e167c52448c39d6e094476c46298c52230a76bc2491fbd35c640f81628c533b5c1458285051200e431489b104fe26b41f8862b06520c644438ee504122c740f880830b3202b438288291ae226f2772c887136a00244c280990312022c7344ce186520c6458e81f1010616646704ed7851618ac0abcee502ae22f2710d133035642d2314c625169218ac3148e21186518a629586250c524b5275fc9d7178a222274fc53b0b712d265a48eb29c43066c7504b499d7e08ac74f462b969218ac1448625158a3c025a4ced7050a0a2449f862504fe0a2c24e80391c412b1629585550c6518ae76b8289051622bc1318321065218ac5a48f01080e0fc4019887d128a256c3178497041a2b125a4c2891dae0a1449f862504fe0a2c1948319006638843008b489d2321f4019894b115e250400480d91212025c06280891cc5388645780dd1c4239fe73f8e8504563a425a4c95b10fa252c004853b12ca16d42ce81f1127602640458b491ee53b5e144828b1d831a0c45748c38c623c0236cd00908ae402a318c285183d1896144828b0c4a22bc318868390fa00944a2463185120a2c31288af0c62015c19583f10d06125c4a246838c4a0a2443e828b115e230c6f1826306420ca4203895b041a2b14317c94912b621f4004853b00fa24e42c980630afe3982312cde30c4a18bc318827f0516098c78083f10d063b9476086d901b23aba626cee51112271c4eb8209092e151c754817b12d62b165628c4c8db339540618eb70902271c4eb83530a8e1b62760cee501ba384c7574eb78496091c7604eaf9d5e3a32460c8c11a1e3abe73f819b1d01230646688c11fb631ae0d58fee9183066463546839186101c1f8828b0d062302635c1a5049243ca466cc6b033206ac88948c3850a0a2c19083291d6e21d446183f90d06230446688b103a601dc05c48cd85163adc43a8289115e0a1445a827f116e378c312862f02f60d8445e80271d5e3b5a341c28b051222bc14288b504fe22dc2e5868310cb177405f468390ea08240b6826306420ca446686bb0582139479b88b103aa074c2b880510d06218443286e31ac602ac1738083163a22ca79bc39d001214ec0e2817b00c6160403e85951e193bee4e589b5042e27a2262c971098a28b275bc56f1df53a8e0cd8eb506d63ada63bcea718ee3a9272ace551d453bee6f186250c5e18c4144828504fe0a2c77d4f0180ae0caa77fc29b1da93bee05f843d06c211ec06e8e13178e3a0c7728ee7929625141aa89529dcb008c014888c845f0ad41174b8b9716) (q (ReplayFast.packedGroup 6 0x6a419d833905a215c42e5863b05524a2418d82f703a601442c58ae3077202ec5d6861116f1162e19d8339111e1c9c0b3849d08fa036405892310b16296c5488a2f0d721444406458b8b1623cc44288ea911f249449a891f12362216247833f166121fe35d83fb09ca20863ca885b0cf51c9e4948a2314d229345058a6d02ce144435d880c8a4b05b42448cfc89f715547b286850ad6163c2f2862d243e0cbe1e0929a83632a0c86d88a683531a142f2921f050a3d94168856b0b1e06a40d8833700160cbc0e883c5098e13ec090432f80160c6c17b81d300ee047a0d8c3370ad61a1433186ef054e13b40e883c483531a142b585e5243e0a147b2858f01f615c42e5852b080e0ee40d486630dde16d4153811b2536001405d8555006e3f7c31b8963096e030c2f7890711a6236c71088ee835315ac2c783b9080e14ac1f8852521c60cec16882850ae200740d4832f000a0ac42aa80370b7207e431b860312c621fc39389cd1326253444a8a4104ce06240d847278c761c9c32e88a11042266c4cb899f111e2212450ca531142298c539888f89c205b437048218b42171487b882112b2216c590487f9416281c501898d111e2844283848713511c9e393895512ba254449e887f0912141c4d4c4e1134716841e44727866e0ce470490f71a7a26a44cd8997110a268c244850709c2151c39349a98b4227d44ec8a5314c60aec170826709c21b166b186c492c728645418a471352258c2d090f683530a1435481a89ecb1a142b5859097e70bcc12c4bad893a4a3c377860108f52dd624e847c96c738247518eb8967b116c12889d0966313842168bf30cf52c665b18b7516322cc459e82eb1ec92ea622f915c974f08d4158432797522e9c5d6850707ea1aec193528f89da0caa945c2c9251149f610384010b913ad67028edb03363ad25f3c05d09322f9a2b1c3db0ac649ee6f5835c8f130f4c3c492b8a48b491499052798c062e7a3adc5470eb5496e0248094a4970104924c3a71085491e10882f903e148fe3108e510c1a1aa412c523b826e2e0a0d4c1a90c6d344e378920f00de0d2c0948d12a46721b43f184649c1b148c2654cfd88061e525b3c3551c192d762e984b695b3142456c4b5996ce2d6427084e316b92d665b38b5909d233f25b3c4df09ca139c5b3523191ce162c50c520382da1fe287bc337067243666ce8e0895b31ae456c45df85aa177a771c057183e0caa748c9c3136a244471089849caf38a40bd890b130625d4710c2ed1ec938760bd8e089c37038c3418e909c13381463b837706da4392702cea521b206948554df79cae397c0cd8e588dd31ae43744b0d8bba2c325bcc4a5051618da406c3fb09be2de23e4c4df091e1fcc3e4880c9bc30dac7434dc98332066c7654dbd83ca3d426cecd791c423af26bcc19903363b8a61ed0c1187a432269fd0ed21ba109c87b49038d720b9448183869a6700a40744bf58cb22fd22efc2850bbe08da3c7c2f10d4104ce3c781329a3f12742a84cc38a5611f2602cbd3180a49ea630c0411005301e8fe92b897c748ec1ca463387760ed419546158a8218540cd8633037a301a57fcec71d42007c76581bd033621e61b589448f4f0cec5fe46ef8ad62bfa338c7af1a39185e17b86b2886710cc1954159840a056223fc66d247a1dcc2b686a702e6198c254828f18c2104a068c47f06c5033e067802d0ce1033e06786ef1bc1033e068802d1bd2072c6f784751b3a11cc704844b02d6059c30b8d3f019e49843a78dc904a2063c379c193006d185e0168de9039637bc23a8d9d08962f8c0168de9039637bc23a801b08ce05dc0228d790a6a010430b8d5882ef00b41b08de8805b21e43778de1005a034600c8dbc805b330c01687a71af100b60168d3f1b921bcc6ac803501a2072c6f7833b02da48144448dd9048e05da661c02d1a7e37243798d59079e0f546bc92031c3a00da016c6ef1bc205ac0b6801306da00b25f1c16b02ce347a3e8c0eb01b11bce3778de1002e05a40b686f28f4f05b40b38cc2805b386c01646ef83964b5c6f741cb82d6072c6ce8d3302ce1e9c6f480cf21de1f4c93087ad17c610541c58cc6839705ac0b681cb1b7a1bbc0088d3f01d621d2377c6ef1bc234cc6e48dd91b7a15bc3c18e05083e08ac20887d124421fdc0c285d90326066c30985571bed072e3778de1066e003469981cb007634cc3d38de90dde378419b8adb246235e245fc16902ce22fa918c3d51b6b05b40b3808f24f20d72595c567165534ce3778de102d605b46e48dbd1a6634fc008819900561bb439f856f1c0a06141158dd89a671e9c6f484591b3a112c6994c4189460caa0e5cdb5008e072a279c4f306551e9e37791e91bc1072e0b481670976072c57547098ace0f5459546ef9b921c2469f801302d605b46de819900561bb4375879d0d961e9c3778de906da30c41c18cae8ddf31046ce86ef02a23822377c7091a7e004c0b5816d1b7a066401586ef0ea2063c1248dd88e1331043844d3381a22d7a620cc411b79347e36590ef019d310600c816b02ce372443c86cb21de347a43cc16902da00ec02380411b6a356409b807910f221dc620807a8de70e9c3794d1f819a091c6ec45d188ae347c1ae93530ba234ca916c467065548a63108448a44b004c00c8ea09ce70bcc08f438586d60e12732ce731cc6) (ReplayFast.packedGroup 6 0x236a453c057112b0d34224442b869a10aa2c0ce57218d10ae304853b0cc61844179827f0cc20ee4187836f0856172c2c082a9111f03ec08d896f142e2eac47245818a76165400482cd00fe25bc50b88e500d216047a4442b8c1214ec331861105e609fc12c866101b6129402b8449075a0b2416680c0875b09fc11b88f286df14ec4ff430f8c12184413f853b0cc60bcc12c80c30cc217bc31d830f075a172c728836f0856247442c88a68857172c29d83b90b2a002421582a901f6046c03f84b7111e2254483c90b12661474468442b8b960d8c1a6853b0b2a002419182cd037601fc25b888f112a0d5c86c8908875b0d3429d860904fe198c330861105e6096406d84a500ae18e41d6844909920d5c15483231afd0eb6304861104fe14ec33182f304b2036c2528639061e0d3433085ef0c7615549238907045a2d648aa83ad1452100421543ad867e0eb452e82ef1329241e191919711e70aa408d80c090ff015c19a84cc861f14ec304827f0cc61844179825901b61294479887f061d23ce304827f0a76198c30882f304b2036c252836f0c7221fe43f88da91db112406048eb891e122452548db80ae44ac25781ef11a70f8c195487f8aaa0844895436f8c1209fc29d86630cc2184417983b904b2036c06185ef1ca20dba1dccb8f023615d40e88dd286df172c1b1834d0a76198c31d92a507722164453887f0912299c4bc858123660dbc8df48a7946228b41788a9710d621c442d8739037e057c47480fb11430b34154487f912a137c27284b7016629621dcc34d121624cc4938937123a160424485091c3e21fa187c6090c2209fc29d866305e6096406d84a50c72172c1b185ef001218ec18782b1037608b42dd82b305964a9403f83b9096e223c44a890b11a224cc62680690b020dac7a2489587f6059c42c867313062a3c2c0887e911f0d8c1b48489189a25e225bc4e509ce24021dcc91d146225244d9897102ce2164178826d04061ba2187c6090c2209fc29d866305e6096406d84a50c72172c1a6866100ae002431d8323055203ec08d832b07e2163c8958dd3042201f418788911292009c410430f910a30fc18784b710b221dc47a84e50d760ee433d48858762019242fc027110110ae50f891d085628c227ac4f50206380a1d6c3fb067e292c44b892314a22974244816d0a161e3c56c886f075a209425a4821945a25c490588e88fbf139c0ac477f8d7e1af453e47279c121c9c0d5819922391c9e3198eda8ddf0bf417a86628c673a8c63b45c984161722197cf7f03323dca00ec6850bca007490f8f650c6618b4342856b065e163a319c55500390f761aa83dc8b17059c0b68aa089f70bcc12d448d9cd239d40cd8e668773216c292401d8d0a007490f85e516f20a1431b856b0b1e3d942b7888500ee02ea12ac1571d5d06a608d8ae2803b1a142b5858f243e3d9416885e50c46123434285e50c4615ac2c786331eca083c8958213039e1a142f286230ad6163c0d4921f0ae2172c31d801d0cd2198c6d092010c02180c1e282190a7e0d7c1f880fb0012026401b8255077229844cc8a09146e22644a985a10a8e022c7de43b987720374058815309f612dc52c8a45134e2294540848709c6141c4d144fb91fa37fc47288d911da16842a391d887733f7c45589191242384c5b342558012059c377811f01c2142c058877f0fb2095451a8b671409095624384fa803b3d94107912b0426073c18d86850bca188c2f7856b0b1e06a490f82d10ae2172c12a83b90a7e015c15483c501f64cfc20383610dde181423e801d01860364058858a8ddf002404a8a611332282451b889912a616842a386e1810e3ef2215c48f0ce50ee612a8f65063606a490f82d10d0a17942b5853f05520ee43008926877303ec34285710b961bbc08d830e84ab3d94109820f0d0a1794311856b0b1e06a490f85710b9618ec22583b904aa1974301853f00ae0d8c19583f1080e00dc370842b14b229144d388a514ee2a04243850709ae268a215c923090e1384393885f10c21f7c412842b081a29c45068ccb12ad1b8600480fb0896059c285812101c202c43bf86bb0fb21b84174815f0e66216c5908727149d1b864ea89cf09ae1b823ecc44b1c26032c45b477f942e29144ee80cb16cd09567b286850bca03ec109820f03f2188c0d4856b0bde163c2b885cb0c761bbc263811b065648041f8825503ea14fc061830f0b170c9c25b8a45151e38844d34327920a236471088ec861f24cc25b88d084ab0954243830f0efe162c19382eb18aa21ac437885b0f9e1c9c5e68b9917b62a9c04585a715a11dfe24381670a16032c27d8c9117f6325c6218ca1155a329c1aa85a7010e151c3ec430f890e0c3c19381670a1613ec64b8c431c42329a193c327160d0c3e187858b05d63154284848710d621b442d87e308ca1c9c5e6835517b51c9e270867a8b172fc425b8b1a861f121c0b3850b05d213ec0af8b1918fa138c670830f0f2509562c5850b0e4e032c174815f0e6a1ce43bf887118aa303412a8c668e4f2ce425b8c9a8b172c3c25b8bde89f71aec27088208773223c7b241a9a43e3d9416886850bca0cec0d484fb0b160ee42258727111f0c6c5c748858a4614ac1e24727850a0ac42dd82f70dde184431b85230999162e2b58669099a13b42c743b989f61a1490f85e51eca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x245c48e82e5056a1a84497887b10d621cc106816d24d6358c09a826f11a202cc4554219845a182413f86110bde015c29e863b08020be412c80c301b6129445388a10856239452e821901f621fa472c0db094a09fc856855506ae2e4a215c5ef0c22182413f822d08020be412c80db094a229c45080c3001214ec31d866b059e0aa407d812110fe10aa453c05707e20caa450c6110c1209fc20082f904b2030c0b3822d0bde14ec31d88a10cd60b3c15480fb10fe29ac53c8a85090e135c35f90249143107c20c86090c2209fc20082f904b2036c25280c310b2059c0a7822d0bde015c31d86592402133407d887f114e29ac4fd8a8509be121c17186bf0b091e3e24388eb14111006004836322560254200451d8bbe3b8a215c0b314b910061f7814e87bb0d345188a1b14ba0cbe19f8726829f182411685df04fe18442f78057001214ec31d835f029e19ac16782f30552096407d80c301b6129419583dd0b7a02741978e9102ce216443f8a4913562f74176808d02be31f4200896504da29244d5808d05da14ec2de888f1142089c7b944018a7616f417982b103f243ac4c1888f057a36344728f72865f002404e853b0b7a0bcc158835f1256249c49b892112221404487832f17ba0bbc2d3890921d6242c497887b057a05b40458b2304463dca1eec009012e12bc0f9432f924224dc1f881f9001214ec2de809d121e0bbc2d386a110de1b8c43d808b065e02b2193c1991efd053e1af8609045a177c30885ef001214ec31d8659064e0b7418b831b04ae0be42de809d029e245c49389371242244448785090d42169c4378825025624240fe8903005a38ba095c27f03761504095892e829f14ec2de827f10b210ac0dc81bb0036150444783dd0f1e21b443787b3104a14744c88a01147e10040a7451d8a3226644c5848907ea0dea1eec85914d629244d58a1b150a02341ee442b90b2059c29d85bd0bbe10ac53589fb1492270c4b289ab056a09b40fe808d1afa0e1c18a8c7d0e0a41f40b180fb01fa031c48288cf1ade3f7c028801b015222a2215c1670d721e3c949842b0a321472472c2230f1914764c2893b11e6082c4d04519811a169c7c6442b93d226d44a5899103fa0e1a193c22d0cb218242ef827f0c2217bc31d8259018610ac28c816710b2147447286b905e21e3c43892930e72058c04184af03e60c9c74882db056207e44798e2113d20e1c4a548f393120e1c49d48e593f6270c4b282e3056a09b4450ca4902ce12bc5428b0518fa058c041808d03e626aa28ec519045a182413f80090c761474524890505b60ac410884af111e26ac04e85c3811a3e3228ec8590c2209fc12c80c30bde015c178878f10de21c4412873902c6020c22e832705b60ac41ab81f9111e06f42a086210d2a15c42e1889f011228fa28cc609045a177c13f85ef001218ec48b8927126e2344490891105ca142416d86a105624a4c28c8909042212bc04e888f121e21ec0458f8c8a3307e435c82e5070e05b443d442b8c22182413f8259018608b432c85ef0c7610aa28bc519194910ae2158a6b126e27ec5248a1b0a160b8c07e83550912057c23287e30e6910ae21588a10a2e279428e89189143249c4f6851d81fa21fa28bc0090912145c48b892105ca0d5491986a08a2f122443f878f01fa21b44f487e306aa1192116c60904fe18442f780570a7618ec331866105e6096406180db094a08b4900851d0a2610ac4508517142e299c4998a4509120d54919878e9143234447a842b1bfe23943c784892465144e08d88a08857144c21545178a3a015c29d86090c2209fc33182f304b2036c252822d240217bc31d84e911e610ae28b85090a1a10ac50448f38c1214ec331861105e609fc12c80db094a08b402b920109d20b1c0b4851d0d72030c2f7863b0f2621fc178878f10d621c442d87390d02058c07d82a9171e0c8c0418ddf1856388404388928f27249c49083b91231147602b853b0cc21824308827f0cc60bcc12c80db094a08b490080c30bde29ac49b8a8f1492142c0b386bb0a3a0aa4166890509d2286c1dcc48906aa0fd41dc451d8d76015c9008a4902360cac4828a1b07e213a42448355077347cc3c9422d8c22182413f853b0cc60bcc12c80c30cc217bc31d83b9045a0c8c15480fb0236229c483887f1306241428e8a8e914f2474518887f90b20bc46e3422d8a76182413f86630cc208b443f43ad914e263a187c95b141e25f470e89bc845b184429d866305e60c3c2cc81f10b76182413f822d0cc20ee412c80db094a18ec29483ad17d618e2447ced91a0a169c2d08a84885728dc49088f314910eb6061827f0bde18841ab81b906c60fc40048599012a0fbc748842b096e229c1d6888f0b4e28dc49088f3891219ca447c96513062a3c79b88a888572474518898f1c4228721d6c599001202541f78e91114e10ac1b7cb551edd0c3e29d860904fe198c330861105e60ee42ca825901b6129406185ef00120c3c1b783ad09920aa41b1832305920b3403f92d706ae06e446d81f10012025445383ef0856223a453c93b130a259c4418f37134d10ae215808701162482447cfc31de60ec47d3442b90f622a47108a00875b182429d86630c220bcc13f82590cc20ee4187836f01b6129421583ad0b96223c47982a8875b14ec3318661094a229c1d688f38646) (ReplayFast.packedGroup 6 0x9240af90031aca1ccc306862110b6184c7fd867b033616fc67487f50a95041607d80ff05520b3447a40a5845635dc4dc87751722490413f84110b9a299202ac0a5020a29ac17883cd00aa21640b381350a7618ec00f824913a2097c06186ff01b6266413e84fb04b6198c33589ed063612a41b1817d13720ad40a7824d217e03f447a8357016606e420c8953218207f448185a724a105f613e84fb13da097c06191e70162178c47a8a4b09c637c20a7c135020a01541e6801f0492274412f80db04fa096c18d83170a7613ec33186ff1332029453582f110b218ec116822b03aa29842db86850b3e4622082c3cd00aa029442c81350a7618ec00f82490fda097c37f80db04fa13ec12d86630cd60b7418b831b06c60e1c1a88f4d0bbe172c34281d5029e1a8c08289850e7a38a2082c0c3045a26bc4b482b7049a041410d877306ae06e449f817d0da508b6061801f02ce08b4113896d049a04142d189390e7b0d5c0dc45a383fa240c0bf85a318c908b611186b902ce0af40fd822d0f1a079495946a3a17e115c860414f803e059c4c189c3057a0d5c0dc896502f637040a7435181b60d8c061801f10b2015c45388e501621cf415a824d01f635bc1ab80b300a206e42f486950ae223cc1a8887303f607343ae929318fa058c61c81e5152e22a21a8c8f30a760d4403b85530b6e23ac39c88710d460f744b246a38be21a8c2cf8a7c91e726ac2f889a491d7058c0b38c3903ca07844548897045a34fa126c15f049a0a8a472c8a70012047c43f80fd120a17c447f48a793f617c44fb487fa0ba115c82f438797d604d43f6825f0dfe0f3443f85f11356036c13e84fb13f61af420c853b0cc62cd482a825b06360b7405281670c76479c1ab873d037202cc15a8965070e241243fc13508321fb412f80db04fa14ec27d8663166a415412d831b05ba1bfc1e680a502ce18ec4fb8a8d134a1ae45f591e706ae1cf40dc80b3056a257c47f838783fa0e1c07e92d28fdb0f3409a80e10f0a1dec13f887f094218d41b188a117d61fb2450c45708b63fda43fc4190fda115c22d83631fed1fb67fc845f06c645723eec45b17511cf64e185f1137d015609a83cd00aa1cf43ee80e101b609f412d84fb06361fb400f90bb06ae06e4761819912ca17c44af4873930617c44bf47ed8a76198c22b84a520aa106489f47dd88ae117c12f900b0f0a10643bd84a104fe2fac31a47858be217d44ef477b951a17dc4ed405580aa1cf61b1913c8d43402412891108b03172c2ee85e10166299c4dc88f504ca0b043bd81be80ab29ac1e680a5026a0154324825f13a217cc53284a5118a03147f942a1a6463de202ac055026a1bfc7f9813500aa1bfc12f89d1079a094400f405580aa3e040528999010e226202ac5810106029453582f1079a216409a853b0c76011c63887330e6e1ce43c286e310e21a8c2cc8daf0dfe097c4e885f314ca01540f882f50dde27b42ef82a1056a26e202ac20f113225e4530805516a516062c080090d42389c04e46a1879a04d437f825f13a2007c1288ff28b030f3409a8057065600242c08675879e025a2c0c009141228dc1ae84070f620d3451080950dba0d040ef86ff200e4adc887453d8166237a216cc9f269d10ae0598120879b04d40ba43ab8a521072116c223044e1ba20cec2f523de0aa2052c135126e02940ce892704be244c2fb90030433091c00f419d924e097c489812b8bee4522064c217229102960528923126e249c28481350a7618ec06186ff01c2036c487823904fa128c17784fb0cc619ac82a84a9126217c42458e7f10da2b4c3f184632292104c3ed8777043609c430d822b2195029649b8927026a14ec20f841901920294335892b081a04ac12f929109f504ae49380e1122617dc8d4912d048e40b2064c937124e04d429d863b0cc624cc095827f09f6038448982eb0bee3154435886d10b61c5406485cb0ba62e4448840c989f6244c4998487083e06742f581bf11a202c406488aa825724cc20f89270bca24c42e685f10256067439e80e0833b46bc89c825f2072091c489412b81b622ac12f8e13207102964938487126e1ae42848135001218ec32c891705ca04ac49885f11cfe21ac436887124d61f7456987151066244405280db1156097c709827701c9029616a8057050602c411b88d10b961a140b482b909c61fe4052842d07e201441d5833d079a2472095c9370012196448b82e50d72249c09a827f0bbe244415a812b0bee244c12f825b01b60c5c18d8f4d0b961a140ea890b019e03ac00f827f037224240bd814f833a3a82095c5df1222002432c8917083e10644938135025603844898217202246a422c8363234904ae31d8937124e14240048659122e0b94350886f104a21c42ef891104fe121c35c813504be096c06186ff01b60c5c18d890f1e9a1294342853d03aa360c490812b0b4e16044844135801218ec2f786110c1209fc11685df029e086449389370a121ae409a8923090e10ac32c891705ca1a844388c1f0a7b015c900832b123a0fc426f920310f510ae24389370a1214ec31d866b12560b3c17982a909ae103412c80fb0982030c33a87ec826b086449b89270a12053c116860904fe18442f780090a7604d433582cf05e60aa412c8121080302cc06d413589421ae42ef891100ae002431d86592402)) (q (ReplayFast.packedGroup 6 0x142c26f82a50d7a1fc44e08ad31065057e33f80e101b609f4350815f0a1624c4468891d054a24bc48c89110af60c362a1857c82bf038406d827d01860fc402b815f01f613320afc5e5001214ec0af82a5253a047c2ca807f0966235a0afc6a102be059c1868931124624443f385cd108119fe245848714a90c0628585071241057e35d86a10a421fc43fc86e715a6218c0af89310fce24420afc15f06020b8c389867e8d4313842728a1e8a2f015c00484cd08c302cc08f440180aa197432980e105f6036c13e825b0c061a9c06183cd026a0284205884708c2145c20088d11202142c47f84630fc220fc3f380b511b9145e24580b311fd1186061836307e2118415c86a10a1603f4171815f0e6a1f8c28b84628d4305a41f8893112661af424584e91bda141c490840707de2474497891910f6020c2bd854300c22f12230c169122a27dc4fc850b0d7a122c2748dec879b01542f783cd01c22aec06d43cd8bde0d8c050805504be0f342059325083a106432e8461049a117c05986c90d4241bc48989c501fa237a364c24b1226271446f80fd20b911862f78461003e09247f946a38a76101c2c7446184be002448989c508c2272c5d789871112025433dc0871ea1118648982e308c219247a844619226142c0418163138e1cd424483550fc611821e6c5ef04be0d8c05085e3079a22847fc4649811222221e6c3630cf6028209ac0a100aa04d407083cd06c63c042528b350c1a178c2fa86490cf72cf45d44649966a178c2c089c709461e0c25286492046405c1b680f71d1519264e78457081a40544ea84270ca6179481345f5894a18341b1900322ce2cd422c91728bc7376c2f1912908b244b22f1c45b08be44822c0c24904a21b621e6c5810aa20f322dfd02d0492402a2d1c0090b4516061e680570b020caa2d1c09703e5160613f854b894218b45d143cd814204d402b83cd04fe152c195862323f22e8a2a5c27f049a03845fb863706c612846ed8783006a06f414f854b128a2e2c742454b837a0a7c4a088af128a230c1248bc706da40821e6c0a1026a0934070860d079a00d40de894112be17d480144118422025c0f743cd826a028412680e1032600e414fceaf08220a7a126c7d91c2622aa09ac0a1026a098c13f827b04fa036c12f85ef0aae093401c8351879a0d42208c19918d50f366e4801e870f243c06388b286a30a7c1c380c712620d444974387919623241a8c54521850a7e7578fdb034a3f8a126c909115e031c457895f05862f9a09ac05505f6015c12c86490655028602a80a101c20bec06d827d04b6180c09a823f09aa155a11fc01f037a254c116cdc91d420694861421b843606940d58f6c84373dc40cc8f7c83c7086c00f413586ae0282086c17d03e102960f989988143249c02a863b014a27b408680a10d521a9c12c89d10c1a04d406288c51fbe086400f892705c6059c004823f03c605f404a8999043730647c041e3a28a377494681f10566266414f81e3254d05f61088036826b3fcc050810d00aa1aa412c860d13a202944f689270c76085c4dc85df14ce05f407e801f11ea08ec09a417d8142043402a86a904b2183405289ed13a2085c4dc85df14ce249c004863b003e3f4411d811f026b059c1698237056202dc2e581f91496138489340a1814a015431d825f13a205f453281350ca6028410d801f0492400a10dc63b014a05f45328055026a194c7f980a193da299c15d825f13a2249c06288c51e9a172c10d8581149617ac27080b10cfe23d443180fd0141086e12f821913a104d612f89d113da249c0048a5f024e04d4116824c82fb097c4e8810d014a27b449380550012086c0be865314be049c09a822d821239020bec61304be27444f68a67045a26e42f382170b9e05f2116ca67124e097c4e880c5118a184c4f68009016a0a9452585e5023e23d42e680fd1c8241d210dc613021a02944f6892700aa00241268653043608b4152811f1c9e23d2116ca670c2608b44dc421b84be27444f689270012085c4dc82a5023e23d407e821a854b0b4c6178236849b097c4e889ed124e002452f8127026a042410dcfcf04923f62086c27f0436231408689b904f20a044e88e130c1a254c01985531181043610d88c504fe299435e83290632249c05289ed05c6015415a824d04be09ec2f786a712a607c44cc81fd021a1524504424d8442086c462827f14ca02944f6805513a2384c3068217026a194c533822d8bce2fba10dc27f14ca02944f6805504fa0a0c4e8860d1372085c09a865314ce179c2e7900f02fb445c12891ae826b27b4493800914be049c08490771fa60944827410580120b2405886c8814b0294493805505ee197452f81050caa299c26d863b003e04d40be8a65043627440fa825904f616ec131827d12a626e42f388c50582432424c8b768437007c11c824704a218348a4417d803e002413f825913a2384c12388c520b2451c09080b1016617aa09ac01f014a249c02a82f70cba297c082865514ce172c09a89d11c26091c12888c520b24524152860d04fe3f7c18382b1029f06d42aa413584be07d430185bb14ca173c4dc40a5924e015417b865d14be0414282865514ce136c20e828f001218ec7fc8ff31fba3f4409081350b96029209aca67200204d44e8825f0c06314209ad0011fba3fcc00f823905d2) (q (ReplayFast.packedGroup 6 0x44d2439c0f709a9210642085e282d705b40b5887490c7188c5d14861806a06e2420c58110673be41238f329043091c08247f1888200723f6c1e5003d1f9e25080ba8fc72e2c466894482af055c76046df8dbe2522397c9b9135a16042f141a59b3a1cbc85a81a521e11f8619181f08fb314ec29882130cc60b6415846c9862e385a034c6c900d225c23c9c53b24ed1e162ef80b88ef70b6c05c475d806a14ec2c9800900fa06f434181571d52397c3968ee08d0700dc34188ae8e97286c50787418b3e262a39ec98312fa167c4b347338e661dec53244379b3a10dc87847338f0a29ac2f989d082ab1ccc0aa8a7c8e6715142a48a0e8e5f3ab46bc8ebc8d07101c341862e8e5315143a5471389de01a479146e7876a0d3236fc95b0afe24e2034c6c900d2235a36ccfa5074e3bc2081c97d12d6235c4b6888112d225ec35f820d05be05a408192128d931b2402f87408d9321dc03188e88d53222410b888a8773224c0b683b88d430fbc51f89d713e626f410b8bdc829b256c4a08943127e1afc0a6432f847a2244446832f112d1a261b681992245145e29d839d0b1e0d342aa80370a2e283c4e38a17131615ec0c491311d7606ac85945178a760e742c787270a2e1a2444f89a113ae009c0c48b628d13151c2bd91d706da3b8228bca81114a27744d38547004e062475c44dd832600dc2aa810109de2dcc26e889089df13bc28b41019e2a3c340cc8e6080d3040403488808cff2084448467b91020094458437b89120dea30dc0af041a07fc4d0459584fe155446a89610c720b1c2e580a08b0b009c57f87268afb252c88a89448a2f25f42bd898089b7019477844b3850e104601a81bc8803151493443cd842615520dfc133037e040443091ff113d0ee64e58a3f13d226d435f839385be484a0afc549226905562a38a14826b006c86d413187c61ca2086c24721aa066c8d54105a34a11648d440a1837e13a40aa405580aa028409a852b06c60f34082813104fe043412f86370c6a400c1268fdf003615540da815f05fa08d65d7830282bf0fc4004853b0c7636bc0af86ab1d3e0ac420382b30d1208d42c785eb016601ec0eb839310f624cc468920b12150e4e0b3850b0196275c4e389c913ba12241dc430380121042086c10506c6015435486a7021a0c0c1c98401042207c2200cdaf07dd0ee627286bf0af631a434043938b4636bc1c98921132219ec44943938b4636bc1c9835186a2243c045887a87273d5c1e98f5c860704d41b1810502620154301810d006e0c0a1a8c08d0112220a181cfdf0aaa0954457887d128a0c0401284071d1a3a241a68de08603386c457410d80aa04c430186a70d5204141b180a1049a3f7c00d810d1b5e057e0af890f123221ec49783ef124216841aa808b1f61057e065898713ae271c444808720a21bf43e6815f07de272a0afc5a1222904c608280a100aa04c40af86a90c1a096413d827d0aae00e418080c706a22422180c0390aae0d44457415f826204141e680a104be057c06589c713b615444eb854322f9057e4898931123215444978543226a091c8d54131820a04d402a800902be36bc17e813107c6025a0afc105079a01540af82fd03e607bc54485b304223f9c7f88f610aae40cc0cd89091296022443e415f820a0f34801810500aa1aa4353860d04b209ec13e855700720a7c49d801f1b7a3ffa098c6b503e207d43064105879a04d41b183f10142015429d863b0186038406d82fb04fa096c353860302be107418086690772041435d8131125629d44dd81670a16122c3f382710b9e212436f87f911f213840598a4e82630fc426d83030afa059c26d85010d7614843f890250e5e2b4c1c987e7136e02cc46e82c702610e4e26d8a55137e0b04059813111fd0c0e498891109160b043f385cf10810c0629d800905f60fc402b8655024e145c18083ef0efe15442be8083012a491c1de81f1021a01f42c983230d2a0e4c2e584010a0212cc181891d123221ec485890900c613760138df68967137426c88e88607059c3f88c7515a60c0c171861b13ed100649589ef144a25ec7f588f88603145c2d183f10efe002404e8301024e15f42ca8401096624741bf89208967059c25989e9143a042417184d90b0912ce259837f131d1656004809d14ea24c44d284b31485145e1f884070aa2168c28b857d8916122450a45178efe002404e8301024e15f453a89310a2e290a2bec009013a0c0409384010afa2464490892f10f6243c2a1835501163eb22bec51713d2224c4c88a3f1402042404385431ed1145e2598989110604240448b4c8967059c176808d18ea12b45a64401925628ec5068a71096626721dcc52b07e214ec3348a771516041428086bd0916179c1dc84070b4615f21dcc93302ce015c51684d9204a225452c415f80aa038417d80db04fa096c30186a701860f3409a80a100ae002431d86530cba100428b83b902be04a408f84cc877319fc1f884070b460c043bf857d0d92059c350859514aa0ee452146c9924621ec270816d0f2516560b386a10b2a29441dc8a3e8d4328144c58a01111a13841768fee8b2b059c2a18595132a26441dcc4e1077116560b382ed1ae228d444984e1010e31d22bec9331516285c5228a81134e12ce2a18d7082bf19fc07080db04fa0fc40af893314b224045458a2d02ce) (ReplayFast.packedGroup 6 0x8ac8c44003879e19b402a844b03e60bfc32c82a707de03ac1a9927507ba0afc82390dd1fca000c87643dda0e6469c9268d2c857f060485091cb23c2000c81b41818456175c0c0414d8012025c0f98687029a08264478f8c829b02bc03b805500ae0cac20485510b1a1b2445340af8a2601dc039805100aa015c29d814d015e082418c86c90ae21a142c68639253a0afc01b815507ba0bd417c81f305fa19ac5ad80830a6a246c75f847b1866105c466832f042e2f144f943dd806e069418c863902aa002404a89510b2a3b2c32a82fb0fda24544668987042e2612104c0af029a01dc1de8209057f00dc09942098012025402b8037065606942038209057e086c3f68883004e262a15fc34d1d96055413f90ad057e24bc44f8a29141e2a1452885110c661ae4247835306f10afe2a387411435082602b805506560fc40d28009012a1ad445385ef0b2a0fbc3f683531342220c4c589a5004e09d424a8aae815f053403b807300aa015c004853b015e073c0ae85b90b6e44ac3298331006e2ef4203847b00f6106c58680b311a1073e4698096815f16640a6807700e6014402a80570a7618ec16e83190d561b242db85710d0a163417a82f90c7219ac3058037177a0554195847b07e2105c19783dd0412073c43786e3104a02bc2e48027141d073e54b869f126217cc489414d80ee0b6403980510b1621f44ad820d057e083c0ea85710d0a16340e789490b3239540ec88250106057458e8ddf05ea4a740a642bf92b6101410689090c7624ec04380ab0dfa4a4c63e82bf0caa194c4a189570a0a042454c42bf900a2a5c4b241cf80ee256c43e890900e6014402a8571039e1a1415f893b077a07cc18c80830c720b0c5e242bf92b621f40438bc5006e23ac16141338012025c0f981a5126a086c735407780ae0cac039805100aa002429d863b057e1b2421b8077080e025c0ae85b90cc209fc45386630fb2223c5c780370aaa03ec0d2863912c223542e581328cc3101c29d85b90aa20f14289c213096606ea21bc073057e1b2402b832b07e2014402a80090c7601ec16b81d503f20ca4109820f0d42139445382a5086d139629d86610a26198a21bc4fd001202542a985e709ca19e443a8437145626cc2a2870a90eb1dfc4978a7d113e26f4540816705da09d405582c11ba110de2f38437138226fc2bd85451f7510de3858545114610dc545470b9f323dc41158fbe8cf326144d089a7110610dc4c744e58dc21fb44c289a1134e263c4d2898b02aa13942bd86788d43002403982bf00f60b5c0ea820f012a084c19481f90d92015c195805100aa14ec31d83cd0b7244ac1ef803704b6278424082a501b202cc27e832f0b2a145c48e8087131d13f6484887d127625844a4895b127e021c21bc2c10af613f215fc53b0782163a039c057001214ec0eb82bf0b1a01cc21b832b0d46025c2dc86ef02b910de0eb80550936127c00e81a90176465c55e41a995ea0152039c073057e015402b8437080e06a2039c1d7057e163429d872b253601cc33444378012025c0f982bf03ae163402a853b0aaa0f1413f849d0c7218dc00e86010bc201cc33043c586a21b821dcc46d06550d4601b85530012025449a85951276256c2d0894a835314bc1e2407380aa0afc0398437157a0c6c35a8607114e0024107809515c603ec10981f90c7606a41e586e1006e154c004809506c20ee435083510b4224ec2cac155129910de0eb82bf0b1a14ec33081a90cc501ce02a870b01720afc0eb858d10ea00dc564855500ae002431d832b076a1a8c04b81f300e61c9418d8b8f01f6048432e8437111e06942ca487583ae0afc2c680550a760a1c39582130cc6074c0dd8317114e1542385c05509360302039c53b0cd2002408f807300a91a1e1a889211126021c4c842bf83ae14ec2c782d903a60ca43c9805500ae0afc2e2c32b10360e4e24f8ba2857f075c3c9853b0b1e0b640e99197042607e418d8c47001202542b8805707e214ac43a8b8f028e00dc1a78955122a1a1c15f887b1106227c443816705c61fb435f85c4857f15c40b6839305c6021c46c898513420afc13686e50a8e262a1c9c0550c7624bc48886bf01720e4c56489128d0f25640b68687125e243c48886bf0fda0b842e2c26d056a1c2c2e2495990f603f443b468781fa1a1a48ac9151116021c4c44955842639ac2aa821a869f242443e893b1292256c49f894311aa021c15a80fd09ce01841a7493586a21fb44c8407380e6030243ac52b03ae1e4c29d858f05b2074c8cb82130652311c49a887512a10c9e1938e7892a3002404a80370aaa18e4370880502aa25343f689851316220c0138c32929b086c73a46e18aaa00dc37081551b3a43c2370c55500120254484887d12760b0c3704935801219543298126886f182c29d85bd06c2154444781bd086e25944a0895f058617cc8be49259e1a3cc41158f4a923f00dc07c491b910e2f144de49078c021202468c15711a124062a884b291e700d42a88409037a1a0c0aa875c91d709fc24e8d7f0c7123a629d86850b2123961238249193915264ed8549138d23460aa8eca919308041068882914f180435a48a580c601940804079801201e41e348a187c20d8244ac03509a9169e4e589870b4e277a43ac53b0b6d043625284d50aae17d453289d11412254c4608549021a)))) (q (q (ReplayFast.packedGroup 6 0x15c29d860702e6305c16d8695055204dc2da8ae10b250ed602a81810352015c96b834d076e181c27282db0d2a0ed429743b788f601520d4cbbd08da11bc12f418180ae0edc0c082bf03520caa1dbc3b706520c640f8818104f60c8402a82990006015c29d83dd0d2a164c20383c487bb0edc18c8055030209f461083dc876f01540c08c21057e0a64001805707f20c6c19181f504b6035c238832b09921a541db44c98a76164c2a88035080e06f42d183c487f30604001805500ae14ec1fc82b105e6198c33586950b8a13242e483610cc3101c2c944c9857e000c02a80570012105c26480c116d2051a2e4c52b1986095c23d45bb8a22058a1fcc181057e015418b825901ae1dec0c0831700aa096406b83dd857e0ede27280b8857f015429d919704f2479c2dd82370c0e0b543314181800600241fc807d057e06048cb86a08303015400183f903020afc02b834d001214ec05c80c1093e112420b80710b260edc334866b0d2a0bf43f043b785ea1f8415440ff922225a446e89bb01fe13fa15fc18100ae01541fc8003057e006c1ee83f11b5e01a4792835112ce236444187df131d0d463f68eee857f06041fc805500060afc10a855511d602bc0348f20857f060415f9113252e06e215fc00907f20604001805700aa0d3429d831b06460ca48cb84d50b26127467586950cc60aa403888ec83030fe402b8055000614ec0c08351037a0afc26a81b919d60c6c19184e50b261a521bcc21103720c640f8435183020fe400180570a76164c2e481b506a219e40f8435180aa06041a8800307f200d414385c90aa233ac330801b069a002404a80b307de0d4c1bc8009012a14ec2c983b71e4a3e3426d861ba18e175e0e4918089b7242c0438880876f002404a81e30a76164c39e87ed076e3dbc11588871366018c26d45c98302015c02a83510a76000c1fc85d7006a0a1c2c9852b07e2006c31c81bb06360c8c10886951b5e03ac05984e507de1ad41a985ef0b92186c35481e30fda0edc7b78f51198a007a354c98b134a150c4d0461b9e4a186c4b3888300c6263a30dc1e3003e46248638cc51ffd17267c485c9130e262c4ca89a5091e09ac71645d786560f9e24f8034830300dc02a861b030212742aa863883030fe400180090aae0f9c35080950bae0b4c16d81810759175e1fc83510006175a350c3f90006015c29d81f10b2619e618b86950ddd0f9e02b805506a2155c1fc834d000614ec18d83230bae07cc2c980af0d2a13945d783e711421d74059865909ba0cbc2c289fd00c625ba32cc9451272253c43e894912c2018c2cb43e7865611b41f3463386560e4e24d83928c370fe41a8800306320ca4190827f03e2175e2ab8057001214ec04a83eb11e6164c05786e10cc21a547c487ed07590fe602a835100ae101c195849f09362e8c0048319065233dc1e543518b46000c004809d06a203ec343861b12ce243c4c889871106059c174850f07f208140b0873718fa1b8c055805f11b2175c3308985057a09943c68d911b0208ac6ba461b8d0e0d44001863b0c660a3c004809d1ede186c7c74633801202747b785a503c603ec08f86590c66198406c82191ea118ce4d789b5122218cc4b4466185a6192a32cc91312d6272c4e286338a1e0adc671461b801202740f18b150e21175e06c890f130e22cc0628f508b4b20440f143518d0e002404e8f8106a2002404e8f8d0b4a175c4878987042e261400f8f63048e03f47a888d9016203622ebcf8f1ede08ac58a801f1ede1dac3ff8189048e48847a8818501b2004458145a5931227a42d28f8f0e223dba2e4c7ed22f10d462e48055111e0bdc45382a90aa20d44191832103751726004809d0d0e3e322c6d0372142472c08591e08a27244c4e5808d130d124e02b8b48886f1274195440597ba078c4c843dd86560f3624d912e858706f438e82bf84fe15420c0c6e1015e1fb47c44073893e00d424e807302ab155c0a6c15700ef02bc765400380aa000c24f849d00ee00d444a855702ae02bc75c407780aa01dc00140af82aa0b0a03bc49f006a1274039855702ae3b2c1618dc91d4101ce24e84d48007071402a844b00ae002403b866d05b202bc00181cf00e6077c107815d03aa0ccc34283cf177a15542a881930c26101400f8aa9227a06048b2407380ae14ec2dc85b722560cc496a8407079a1e4c0ea40038012000c15f807303be1fb404a8f6e80e70afc02a8077015e015c0a6855105b2155410981d504fe1c7400d85710656101c1f88193079e1504039805108960f740f98535080b42fc554801e857f000c02a8077015e015c0a6855105b2155410981d50d0a0a6413f8ceb00e6074416e871d006a006c2b880090656101c03d83f10bbe184c0c985410cda01440e282bf03020edc1ee920903e6020c48d8ebf0446085c11386a90dca27ca1eec9a11106263c464849316e2186a1dbc00903be1fb404a8f8e857f015c1958407001214ec15f866b05ea02541f780b306a6078c1bcc90f1342220c4d5898b131e265428886bf091e0de215fc05700aa0f3c225865905fe077c0f98535003e2aa489e400380aa01dc0578057029a154416c855504260754342829904fe33ac96a871d006a15c403981d10bbe184c0c983b7079e150402881c50896000c0418daf0a6a246c0ef90c71d260afc55491a2857f) (q (ReplayFast.packedGroup 6 0x1052072c7ed218d02160a381df00ae0cac6d7805b000623a40728009010a101c03e834d02be136c3f6861b1e49057e7b7815f06a206044b883a90db106060e48f8a82bf3f0c3968f24810b051c0ef8daf01ca0d840428ae50157077c3434085828e077c34380e5028e077c02b832b1b5e3dbc1b0805500b6000c4748085089606042b7820103c60fc4204889300f20f1c02880ab0e0a20a40af819d037a12cc01a81bb226603ac058814306360aa40fa8efa833b280410081df0a8215440c5927d0b8e184c2cf85f90a6506061b086d503be36bc485896f12ea02342d08fb1110206047d3878325c2107c6738fb683030db41b590da810b051c02d800311d203940c081df1b5e064c004892f12fa28a41a6807d113e02140318f248303077c6d783cb030228fa0afc47b08fa062c98481bc828f000c0a380e500b623a46d7890f02be0f2c4c881818d0e0d84572415f9106259c0c9800900fa263c0318f25069a021603180651de23c3478a8f35010a306c00c8e00828f039402d805500ae07cc108837903e20c640dd832b1142051a072c057001214ec07281cf0b6e084458e8acb0376016c02a8bbd028f00d40c5925c81cb1aac35382350a7616e402b805506561a9c54986ab0b32101c1ef847b0902036407280eb22250396001800900fa016c02b832301ca44cc0a340e5864607e454980d90006002403e805706560fc402d88e90b9618ec0348071055210f462980eb0ca606f42a080e51216235c4b6898101fa06fa072c4ff02be3c8c07284ef1239057e4f289eb13f2165c4f340e581fa355c791405b81ca016c0c0815f040606720afc055093e016c07fcd1f0821039602d818100aa015c35586a701ca0ca4143828101fd039602a81810d4e016c1c980e48207040c27b85cd137d039602b853b065630ec07281bd0422057c2dc420784fe4aaa07fc0ff16020caa101c057001214ec0e785b705ea146a0d7c0bb01820a0c5c8419d80b6060402a8057065611b418b832311b603fa0afc3df24ba00d207fc52b246e039414380d9177a1202072cc3b0375016e0c0800300aa015c29d863b01fe0afc072823717220acc16982d50cd2198c3538ceb02be127c05a832b00b6248c4848931122624cc24884e10b9a099c33b8545125d016e1f88009023e166429d819d0b2206bc49c895f128623544b0805b129e03f42e6909c835f0ba40b3820704ce08540d78ee5080225f20d7c16704061b6c3c6882524e606bc2a285c6835f23f40d789f2842b059c10388ff12fe29544fb8a8b040613846e542078d761af454541af81fa0a8a0cec16712d6276c4a089c511be273c10186bd04ea0b8c2718dca82bf036428f8ba281cb03fc15f818104c609fc1418b2f01b200e40ce8ba1035e03944a08549116e389476540e582ce000c174815f128a24e44af88af092a1af406280e50e32081c18a82c5056e258432a8942840f081c4ad415f853e3d0c06288cd119622f4125824702bd06be14180d91212244c14188ab1742246414f80291e85067607f828300720afc06c818104fe2cbc13185990c76067428a81af121224c449b8913115617cc175869f10da1c546998918835f0a0c288896513be233c0628ba11181067607f81810632465c29d819d01062ada0cec63b0302166407f82bf04c609fc1418215033a015c01c80d906420c6400181af01f60aa4236832b0aa61214122896513be233c062829e848b059c1788a9702c621b438a8245018a38940744245915e22c445c8203056e1ba210ac0ff05060afc0c0827f0b3224244988937122622ac2f982eb093249b44368ad319de24ba0d7c19d02c231c417489de833b1cd439c871510e22a5c54689df119e031424c80e48207174c27b40ff820603fc194805500ae18ca081c0ff06520ed40c085990006015422583f10a56155401b8bbd0c7202bc597821508f6077c96b8103033a06bc4d689b1110e009c68741af857a30cc42f896e833b24fc15e893882070c3c0818941127e2514484895f10fa162c13282e9211103fe1da818100aa015c146849f177a0edc18b832b0aaa0c1c597847b033a03fa081c0af0efe06ba07fc0af006e155402a849f177a000c02b80090a7618ec0e781ef0b6e16e4203859300fa091420d8127016601a41a7810301fe05ec78542458006002403e8055082e194c32c83ad0b2a0cbc28b8087123906760c08055051a127c5de83b7076a15541838b2f08f60c8496b80030c760b3c19a82cd006e15545de8057001214ec187859100f201fc0e78069033a137446484fc835f06bc133827513b506be1878ee50b8e20ac2649269035e0fe468787e30486091489a43f992d605ec4d641afa1a606bc1fc44c99a7a37121dbc055051a127c02b83b705620cac0c086ab0a7611b417a85b6876f0ed414680ed076d11b60c0800300ae14ec33186950cc216d21dbc18100aa127c5de83b704fe2cbc240428d876a015406c828d1746126c1dbc18100aa2ef424085550d4e2d6a146c27f05190ed60c0853b076a1aac17c85b6876b01541db8831076a02fa1dbc03924ae2e521dac0550936015c56480b9076a112420b83b704b60cac001805505322b241ee81810352155c02b800902ae073c7628b1d0d0e39d47338e691cf639c473e836b0c290fe670490e50ea642c21eec40711e50ede0c0800300aa) (ReplayFast.packedGroup 6 0x94c82f906b1fa23d8c25c8247147624ac4ea808d03ea089234fce13048e0934574463f911e1a1c73c459b8e36272a209cb6106550dfe4c78995067e262a196c4a10c4612945d142538d52000c1578253065a13a41bf8b9b227a106c24d800300ae49d429a8b4b0d5e078c0f989ab133a19144c4432d84a6000c1bf8b9b08960f3c354835d0f561efc196905886ff094c1e786a90ace000c15784d321761aac4f79059008e32dc89f87c1247a104c5a8841f0f06186a129c6a90ace094c1bf90591a8e44fa1bfc6a900060abc274837f0b3627bc25f836120dd166e00183610cd10dfe274825321761074225841b083e166c1bf8a3b07a61aa40019059228a0e4c3d0839d0d3e10f4163437f8d52159c29b867d0f5e0dfc1ae459b89d2106c20f90bb04a61aa42b38003055e27a44f7837f0cf913a6001805709a110fe4f48a490c7e2912129d13b0d52000c15792d709a61aac4f78a3b04a6297c1af8be50cd1094e35486ab0ade13a44dd8783087e1aa43558a3b00060abc4f7805710a60d84661866908f60f441ea825314f218fc53b86e70d1d094e2f780c300061de44ea826505be094c3c0873902c624aa274ca3b00060abc4f78057164a29dc31f8a790f0610fc42980b5016e0fc41b08cc3118e23e4334847b018613a41e886010b3629d2355c4b9097e41c2354c00322951a9620f878a8d430884689469fa28647d483146998c1236a43084695841e07c418b81d48d1319b42c746818536087233cc00319fd19de34c92448cd344f46dc905c8cc72d1411e4661972e030232cc0030a7d19560018b328ca7130c96f463988de0caa319c56118c9165e3e285968b3b00442ce46079d6a381430381ab223918c620f83448c5f3e1c67d905e8c57072478f461da2ea19bc8b8461ba2b61856456905a868f05bc1a3400f8c2a00540078ea48c2b3c240088e5c8c0f066470245f98332379a0c0ceef03023dba14cc29906c517667298ca31c71039e13b80e6835b18d47a6849d01b903a624c8ad30e2a01740d680e88ba7115c543458d8b1a46b22e6c5c70ea11726023856716a1171e0228c9e8b8b01141ea8cb08b77158434683a51b9d16be1ea8d18873f07946dd874d19a50c260019270858316bc1cf8c350f2a2b4c42d82c106121872087c16702d2043a184c30904e21a042ed42c18bb2175416086808b5f1aec35e85d48b4b006451345a1881a0e522cecbd51c79165e3d281a08b2b0bd4874458b927a24ec00645858672219a2bfc50f02c115a60258c148a93047c09384f1099514ce71f903c8a3707d46ef44fd849213f228bc56124c913fe27f91548a2b205c2d444ff8aca1d7a27ec85d254110a6124842889cb15844044101848e0402271c0111d89136e1ce91f6899312e40a344b3985a3e0a248c6211b663942200c22b08011206001833917f911b62f385eb09424d02214c0111965104677e8f1905363caa204c59d0d49101656684b4880306ac008818487f3109c5674123808e048a1e5c84f0039029e13480a685770aec21443b78b4a3dba1dac3ef08090eb62b287888727011c8f24351802631621a7c3d915f90cbe2b38630858f15a40c34103883e040a050c2c701410c5602388be861f011c725430b85e216ea16ac41f0f1d0b4e7068244858b128482a42bf803218aa14fc2eb18a90a3600c834884eb0b3c5fa424589da480210ac1cb1bdd00b60168de8837f00645b5419d98c60c2a0afc1d704264b8a0aac45919e50406125911e815718445ba860a810b0be406c4079806a13540aa407384d209dc4ed405b803e3b2c46185491281015639386891c11000e02a80730005009e00c8d008007015c1958027042a12bc0af80830d0e2c7429d85b50d56096c02d800311d2021402a83610aaa102423d8481037e4b8406c8079016202cc2f4402782be020c055808500b6000c02a844b00ae002419588e9080e01f401b802703e624ec4b3898f1342220c2bf80630201009e203834d0aaa00dc004807d079e0f7c0ce893912de22044be89710e4e009c2a388851dc106762aa8037001201f4626819d003e37248628f070ac216ba0cec555006e002403e894510fa18bc554809f06e23c4a0afc0ab010a016c00180570012067419588e9080e01f411a83e302bd08d62aa8037046a07cc49d89a11316151c4a64235880e0d342aa803700ae14d411a893912de161444042358aaa00dc004807d189a091411a895b128a21f44a4862f06e2018c5e24235869a04046d28234848b0d342aa8037001201f436f8235114a15fc44f4235869a14ec4ff8585112106760ce82158156021400480370aaa04ce04b813303e624ea0cec19d073a021402d80550896015c00484af06c200dc2aa81cf08f606fc97080af1cea3eb47228fa2837f09fc4f0419d8012067402b81ce833b016c00192a5037d02ae29d81df033a16e400481df033a027405580850aaa0d8401b813315ca252a0dfc00900fa057a0cec0ab03be015c19584070006002403e8daf00b623a40afcf6f1f161cb477740ab83be021402d800300aa112c02b80090a7602ac19588e90d0e0f3c1ef8407006e155403e84db0b6e44ac1a68c4d0d2e007c1ae87ad1076057c57f8ec482bf0d340ab87e316f202bc95d917c815703943f6805b0006015c004832b11d202ac203807d09b6175c79241479bf2))) (q (ReplayFast.packedGroup 6 0x279c29d805100c6311c34a896c84ef05b424b80250a422cfc66c40a780060abc1628989167627ec1298009090a127c24e88bb13ee279413b82c7138a0bac0538551111600d448b8025037a031405788e51d010b1e00182af058a262417c849b093e0b1c6088258858f126c24f847118dd0b160ef82699b5e0422053c0c304a6000c1578057090a11bc238846b09361274267878313ee27944f785f3014e0b14134908523a212f48dd42c5a122477c25e91d284d309a41b6836b11c9029e053911f06da44a2126c2530006483482f40c78012031c45d421ba3f2183413f88628353384c12688c4832f49640c741098212065c0d4821b058a0b1c06d42c5821206a400f82530a360dd4162844b0d3d0b1e58e808501b2057412d860507b90b160cb81a903e6086c1ef81df02120f3c1298003055e146c1ba8247138a3394334421b8352065c0848057058a007c10d852f058e0cac1d9851b093a00d42a884d502ae02bc1ba88c31d8a39943ab8e9c8437065c1b183e8835304240cb80570436007c0d480db058f18e41f442c5832e000c02b8b9b245a0fa20d4c21b032e13a41298057058e091c1e483e906560fac23381a905890f26001819704360b1c129824709d22e6c35589d50766097a063c9ed018e245a1d9c05707d20ee41b142c789d2000c15786e10a2627ba162c6ab13a9086e0cb810904a6000c02b852b058a1bbc10d8b4b058e49e41ba89070d3e007a1bac03500060abc00486e11d060c0e45d89e5004a222a163c109032e00d41ee85510586053210dc2c5032e13a400183ef043649d435742c5832e14ec2db83ef09d2086c93a8cd104be094c00182af003e0c0c37082c5048e41ac16389d4860714ec2db8989122a27ec4f9859f1f190b1600f8197079e094c001829b0d921b841cf8f928437042401a84e904a6000c15786ab06ea27bc4638a0d113a009477f410980060abc10d82c5021224547b1421b858a065c2748109079e094c001801f0606101c1a6861b06ea2e6c20d844b207a41ac10d85671792006466f86e119a249ec334437589d23d8c355892b133a021c44e42c58212065c0f982c506ea0c0c00f8003032e38d4274840707662894163906a8767000c1ce8197069a186c1f8866903e6166471a81df079e094c1d983c905be091c37080e108960d7455491fd0326155401b91bd1002283448c8a0f111a286c32385730a0a10121e4c91313be2754685816705c6141435c864509b20da493143b3832e077c1e7823908ba342c01b855523a90dd61ef8302858f094c00186450c8240f43558a8f0836307410d89c2858b07cc2cc8197000638d48f784e9055e015c004853b122e27bc4fd89f30a0a0bc416282c7073a13641fe85451116101425a863d105227e43e586930766014462342c780060abc1638196858b000c15781970012245c16282c793ce101c18142c580060abc4458003055e47bc0f9819713e6151427489ef09b20e7471a89fb05e214142cc8b1d0212015c35d8b3508362d2c4f283c9080a0da41ba84950c7a423484589f713f20b1c0c582c48a8b000c02b85710af61a4c4fc4519816627aa084c253032e000c157810909d21aa44f7829b22ea0c0c00182af13de101c506834d144a186c1a0833f0f150c0e02b832b07d2127c1b141098006015c2688003055e106c27a8519060602d44d78911021226ea28cc25300060abc71f90cd097e27ba181c41b04a6000c157822b06060a6c05988e08607000c21e9190843708ac21e9066832f086c12980030606065c14d8f9307aa0d846dc41978606086c0cb800300ae3d8c1ea83d90cd21b243cc8b868607015c00184d114761aac02b800309a20c0c51d821b04a6106c20e906b000600243228641149229143bc8c1d15ba085c4da43039476086c0848920844b00244bc896b0196243210dc00300ae134400182af044a146410d8e9f0d5e1acc3008319063615440dd83c48437002448b89e9000607cc69482fd0b3227cc300830313ee155c10d888a8a33000c1578009122e1b9c28c421b9286022410d854521b5089600182af083a1ad20cbc003055e14ec11286ef0dce16f437489e9032e13a44f7918d097e4192374c2250dde14ec37485bd0d911bbe00180db0ef20362374c2530006007c377829b1f262b1437446ef926a3d8a374c3d913211b9e29d85c38b6a07ca28cc003055e27a429d89890b7a065c2e1422580060abc02b8009044a22ec28c86e389a227ba28cc00900060abc48b89e90a3226240468f93097e3d8a28cc00900060abc48b851b138a0314289c0031fa212fc8024225844a094c001851909521b84289851b003e091c4e5891302123d8c83583d50c8a19a44ef92751a51144e37084a9083a094c001853b003e091c371829b0c8a3d8c28987790b7a26ac3f690648dc71b84129801f048e12a40018f9320d6144c084825f124249d41ea86688dc3094c0018fd10536401228cc5191ea213a451d892b0112227236cc4d108391466001805709a21462364c2530006419414d918c870f0e1c4cc4519844a000c29d841d1476231c49580c513aa07d43bc8ddf14f216f428c899c844b000c26982af044a1ad235dc003055e134c35ac9ef0d57000c3548aed20d51aa625f80031425089600184d304a6089414d9175200a3e4c25d81491255089600f800309a6) (q (ReplayFast.packedGroup 6 0x1f434982291d99086e07f81630006015c004853b0036086c13f825303721c74203832303ea164c03e8693045206a47fe421b82c6006c26a41638436058c0b2827f04b20be46d7425380ae104a100c0570c22189c1984163807203fc0018157040238d428d86110aaa05840b18eca849b152c195421b81fe06a40ab80391d05080601c815701fe0d8c29d855502ca3b2c13f82010a56101c31b834d043606a430185b7070e2bfc259421b82ae00e412a8e8910f23a1a100c03902ae1554765816501fe0d8c00180570a760cac1f685b724f2086c0b0816281ff03fc02b82010656127c01c849d0aae126c22581571d963b0c00f8ea11d06091c64c83450e9d080607f8bb10046000c004852b080e155401b820102ae094c03d824d03ae1a8c16c81d306362aaa129c023026e03fc5d8852b080e08040ab80370aaa008c0018057001209340eb8abd05ae1a8c18d82ab024e132c20b80bf0bbe01da126c407079e000c29d86830b26181c6fb8ae7057e0e9c0208d6b072d080601b85550046000c02b80090a7603e47ef8b9d06520c8402e80af023e15a405981d30bd2164c3488167845245da07fcbb10046000c02b80090a76059c07f849f050e0cac2038201043215440dd831b0646084c155807d0b26047c13080b104523c8c6d289ff1366287c5168a2b1452123c270830c84330a1c07c801b080e008c10c80b1027204dc54a8287000614ec2c982610bd60c1c2a081b505620b741148f231b4a08d64e489b31a2228a44488265057a1b92114c53b0b2613bc5594219880e0fc459380c10bbe4a6c35187130cfd080602b8023000600240598365024103fe5d880230006015c004853b01fe0cac2038035037a0b0c2a8859304fe06e418d832305561a4c0938201082e48a428f42018012154413f853b0b2601f40018ba30c421ac426284ef1b7d031e4c580c71165059e12f81f50c0a09ec5c641658aae00e40a64163938e25042a389d680b7155c02d416191863acc4618eb71d01056e02e8bf2826b0ba4062815b208904260de82110aa209fc0dc40e988ce14d202ec00300b9031e012888280bb0c6419082aa8047000c02b82530212008c00f826903be0b141e780c70dc2091c074844b19ca19a429a83e10772127c12f80351112271c45b802500b903a600f82530046031c370824704d20b141e781df00060d8c3348ce508b22e6c12640c7821209a416283cf018e077c00f802300061fbc334813508962aa40c9819901d104d60848269058a000c71a81df0106015c004853b01c2036c37f860905f2129419581cf080e491c1de8593046903a601b805c81cf4cc405f405d8046094c001805c818f008c12980030a65029e123819680bb3bfc74a4023821236bc1298003055e01744e280a7021207ac01180c70d5a039c577827f05620acc07489f30d7e0864445816d0106166409a894304ce1b6c121801e826b06ec0dc8541026903a600182af0212029c06380e70b6627a44f6859901061f3c88a89e481cf000c15780a7018e16cc4f489f307ee1afc011805d138a17bc084808300ae002430089f704d6245c0b3850f05d227940b28495107e212463e87f902c212b437140c780ba008c3058611093a029c08480570012073a02ec0230bde029c2cc81090106000c1578009018e0c1418880e713ee058c3bc89fb122e0174288898924da07b443688710e720c2c0618259062609f44a180e91175058e063802300060abc309860902c638d44c4820113e5058e01180a70c26182435680c700060abc0b1825904f6250c10589f282c7000c15789e90046029c4f6848b0bde166408480830186058a10cc003055e27cc106888a82c727942838355222a1f9423240c780060abc011821913f61de408480a70d5a015c063825901b6058c0988d8482c7029c08480090b66025a063c00900060abc48b8023043227ec30189f70ef227b42f780a70b320424041826304fa09ec45d80c71286058c17689890b6627a44f983f70e51058e28581630e6a1c544094219804617bc05385990212020c1298003055e002435c805d131207b407389f7122e059c28882f124da21b4438929315a61ce418580c304b2098c13e82790f1a22ec4d782290955039e01186050006015c36c8109014e355400182af13da015c26789ef15aa039c19583e313d20d544f240e784fe0cb4011405d8d2e008c2f780a70b32042400182af00ae14ec0ef82ef026216f4274832b13de140c936886d15a60b1c00182af014e042427489ef00ae0cac1f280230bde00244fb8609093e14bc23489e51176194456a836b00b9008e00182af004627ec6948268804704246d7800900060abc48b8109010608641e489c504be030c18587350e2a0be437f825b246e035c13f8943117627dc24c80e70046222a1e4c00900060abc053810900ae17dc2f989ed13ee12740e742198012000c157891705e2144405385990212020c129926d10e21ce418580c304be08644e240a38d7a08ac11380a287674a6412f40a780060abc05384e917361ad21bac0090b460272163c27f0659029e05382c5821209de0048096814f015c053832b07e2000c15782c513122cec4fd86b90212020c004840709a2279444589f313ce245c4f7816d041a1364178851104ee22e41638c8f16a61bf463e816109ea23842478518858f) (ReplayFast.packedGroup 6 0x3cd479f80111805037e2038063000614ec35185dd030d02d603184a500ae0cac02b80630046030409c8003016a17ac34985cb04fe14ec20385930e3a1554067823f004a25144a7895b12921afc406850b1211035e3c180091316162c1bf87268197007c7c581e5230102d6031830700ae008c060813900061a4461284190f061294004832b080e1a8c2aa815f04522b9c766916d218a454c8c184270022352203cc78306fe454a02cc10300b226da031c063004203bc03c406798ae049a032c035037a0532031c02100c6086c076816480c7008c0048063023e01940b2813900ae018c19580090046047c2a88065015e049c2938003016215a405985e90d221a8c2ba816680cb008498484d480c70084001805700c60cac203855100ca036403381bb014b0c6c19182aa80cf154401180030a7602bc01b8067059a02c408d80b3055613e42f482f70b6e2542033c003001201ec03382cb010f1c9418d82aa80cf002403d853b00d2164c72f8f131e163d140cc86de80cb154400180d705e600d415581bd059a0b2c5a180af02ae01a472f40638042000c02b800901c20bcc27d82ab00c2182419182cd05960b3c19886a30bce101c2a8807b00d206ec11484dd124a24fa030c0031709016608184f70b9e2952012c22d003d008601180fb01fe009402c806702d60084030872b016a0d340658a09113229ac510897907fe1ae403180650236249c47a885909ce16c40ce84850106021c10180a480cb226451080630d720ffc0b68a5f00ca140c26c87c914964a14059801b02b223d2065c72b0c220d8c06f89df1462286c454898307f6122403180cb083a2102065c02301f6046c49b89050a16032c6a985b081bf1cac3088363004604ac2fb80df023601a44198f1681bf107406f412b8a121ae41a6802301f6271c44489c912d612241fd816d00c616c409780650f91037e2f185f71042400a030c05701be101c195802500c2019a06fc0df0045008601180b50042037e09b8b26816b00940338057080e0cac030c4a510e5008602c80ff02d618440128363069a07e4010841f0832018406f80b5111a222419f85f722b1037e2f189df1436160419f919b048e408205ac2d50c220d8c20f84190bc602d44e385f7025603261239002816b142435c869d0f660ffc308833f016a1ccc8ac40b59fbe2de400d854106f9018602c80ff02d6107c20c82d50006015c29d89ff139222444f38a31080617dc0b686cd09962892010c1f900b203fc0b58611004a00844e489e7143e28c42fb80b5019226ca010c1f9004a016401180fb00422234454888b112e12241fd86b90a1202d4059888710ee0ad40b484e701bd00860b5802500b2008c07d816d0042277c52e89fb016a02cc16f89c3120a085c13282b500c2139c5428d61029500860fc805901fe05ac308802500060084273812f0402238425b88f10256307410b88dc840302c405989eb136e085c095412f8a7a273a010c1f90a121ae40b58025004603ec01089c7139e1494059926b025e237a010c1f900b203fc0b58611004a019c01180090bee17d4010846113d500860958217004202c405989b680430a1c07c801b07fe008405a929b12ee056447840218a121ae41ff89b111ba122415c802083f3016407f816b0c220094033802301f622644e88a6b144227b40b686b905d607e452580b5137202cc13282b511ea2984273814b841a052a0fcc8991412100c510834d004603ec00482d509be0cfc0fc89790426057c94d81d3157a0b642b889b911ea2d7453341f98d7205b40018063040a0adc79c8f111e761a6c120416b80ce016407f83630a760c4c6d785b707dd019e02c802501fe058c033827d123d019e0b58067004905ae02c80ff0c22155c39980af22f9058e252860904be1ccc0adc0f70219016601280ff0046002402c8131062e0c6c17b811f0162056c25284a30006008c004812700ae2cd4169853b0aae02bc2f486910b1e07542b4816682b703fc012805902620c6448f41318006019c5ca8aee80cf00dc7ef4059804a03fc0018057050e016419884a500ce0964577406786362e3202cc131004a0a1c00180ff06c6008c004853b080e056c16e831b05f606ec093811f0ad2150425480b301622af420c859304c208a48b68f23046a3ff41128c4d00ce0164718415b880e0d3401282870a5604c400180ff0046002412c8aef08c20862098c025050e000c07f802300ae14ec0ad82f70a622bbc15584a5059a0b3c195923b0b22101c03ec06904523c8a012c25500fa058c07f83630046000c0048035037a04240dc84d506360c8c0fa82ab004a184410086b30262415c093402584aa058c01a81b90636000c19182ab03ea07e40de854109aa1c74084807d01fe0d8c01180570a761ac40b58025232e177c8ee923b0b9618b42c8832b080e08a4262826302c23bac7478edf08be2742131c363018e098c7919153075e099c50d8a09142e271c17385f70575099e33d836d1899098e004830282d700d4004816b02c20c0c10b801f227e452459e8ff282d705ac4c389c7116e27144ef888913ae100c13782e1056a167c9344025806a26b44d888b5110e00940b0425584fe24040b142538352400a10dc27f120101f603e889502c501f610d816301fe000c02b80090a7609fc1298407006a06e438e83230b26))))) (q (q (q (ReplayFast.packedGroup 6 0x1de79285d7013e2202034c1f3018d00e60148157005200e403080210046335c0f980550c7d018601080030a7616d42dc80290046335c01a8acb0aaa055c03080dd24f201da02ac6ef005303ac011800900aa1e0c014842a80ab01e405a81f300421a1c1b0802300120154014812680ab07cc010800300e6185c889888f0aaa03fc73c80551f4d00a603c80b503e600a422580210006015c2658adf082e11dc1da87830d5e223c3438f6f1efe39e47d880691f9501e601480618042008c0018057001214ec2da85b905fa1ac423b84cb00f900a6070802106be000c00480290bde0ecc37f80b9173e0c6c04e888f222601647b98fb1064e3b9a014c0e10042008c0018057001214ec01485b9016a377c0398127023e02cc20c84ca80530384010800306ea07cc014825700b71acc03c405980421a1a014c02106ea07cc0018b9f111e1a1c7e5401f803e00a402b8086803f0294014801f00b63f7c304860d05f62e5200fc02900ae310401080a506be02d4014801f0006106402d825f1fbe179403080f9021a135439981311a520c5c11b80590e5e1a1c5aa8f7480c3007c014805b1fbe179412f80a506320a0c03080590e66463a05cc0211b050296249802880fb13e4093406180061ac202dc02900ae3612014c057005209fc02d806100e609340dd407380060292030c02904fe015c19584a110c600a402b832b093a016c13f84fb01ba00e40d4815700c1016e0118009024e015c01480030656128402d84ca80cb159c25c8c6080b7015c21b841880a7117401940298052016c00f80210012225401c809702ae39ac3438b1d054a02fc2f3805301b6146c306862480b7016c0118009024d016e01180290272008400180090a76046c15584f905ee0bcc04e85bd0c160364065402980ae0cac05d80230172000c02b8009088210c402d805d0051016e011800300ae00245c880298996049200fc0230012016c06b811f00ae0cac28e800305b61a4400f84a3016217a200fc0570656000c16d86910882147402b805b003e0cac00186b105b61a442f480291a3e147403240298c1a09e406d8258803f016c06b851d0046000c02b8009023e0b6c348832b01be206c2f4801f04f2096c2388258803f015c00180090046035c08f82db0d22037c24f84850b96008406c801f00e603240628029148617cc5244029804214ec0148083011a170c03e40c5926217cc49b402985be031401180fb0afe212c01440c993ee17cc4fd40c5942a17cc50d402980420d8401180fb018a232c09a801b005215440de895e818b008c07d85f304d6187c46780c5026a0dc47fb407380ae000c004802301ae047c16d86910b96008407d89cb116e276c4e289df1226271c2868073019241f439a8ad30c3e150c4eb40c99226008432489ca803f036430580570006002401180d7023e0b6c34880210b96007c06489cb116e276c4e289df09560b9441f92930812275a064c0c92291037e30483b301c21ccc0ad825281af000c0a2405b80ae016c19540cb8d0e02dc0ba82a104963d4205bc0210b4e3e3203ec9ab134a17cc4c3405b80ae000c18b8691088201f402b8003062e1a4c18d83190a3a008425380b5006a06e42a8815700b60bf43bc8687091a0c0202dc319063600d40dc81570042016c17c8c830789016e06c860b00b502d6010827680fb015c00183170d22147403e408781ee0caa03ec02300ae0024195849f094617a407780b102c60bdc08f40798d0e0822034cc011f4d018e1e9924a80c300841b081610b363a22010c06100d2018c3c2806900c2018c02b807900421a8c03e402180c2018c010805703ae021c195849d01b5021e0348009080e01ea03cc0870d4601e2043c06900c2018c02b807d8fce0caa03cc0690046101c096807c80d30184031827f0042008c00180570a7601a45d8849d0656101c01a8079010e04dc29a815107be278435781f30aaa06e438e831b0b260aac1308229098a02d406580c6816b39841d38edc80f3018402b806900c612741958035080e09fc011853b064604f416b82db0372164c114855500f1021e02b806900c612741958407176200840118003026e021c05b80df04c2075c1148079016a081c23b8448816b10f4666847a810f008c09b806100ae01a4031849d065600d4203827f00422e8c05f85df0aea1a8c11480790aaa062c0dc831b04b6036203cc061006a06f40ab86831d763aac0cd8ee080d3018406d802080c3018c25280230006015c004853b0656101c03c807b023e01843518593059e021a030c009004202d401180790242047c02b8063094a0cac203807b04fe000c6e9827500d208a426e80eb06ca008c07d80c1035e01842e5831b0372054a03cc0230272008c09b800301ae0984031827f0162008405a8057094a0cac203853b03ae08a407580b30bd60c1c4758ceb0aaa08442db80791b5e032a06bc06300ae129405a832b080e00845d8853b0b26037c0768c4703a603ac6d782130aaa2de430081510b6e035c25980ff15fe015629d85b706ee0db48ec8055100903fe29d85b70aaa25143a581a481db04dc01140b5804203ac1b18063094a015c07680b50bbe02c419584070d462c9c0eb807c81db018c252805701660cac20f8063079e000c02b8009080e477403d80df03ae01a407682290bba1a3a076ce611e1a) (q (ReplayFast.packedGroup 6 0x314c32b8e3880ab413402a90688213107c67640af8dda2b5a02ac10900aa40f4057856f023620243bb80ed20f22c2485240ed81da1e0a08dd0a3021a021a057c055021240f42b792d72132425c8388567015d0436001833717f9042683480550206000c8f4927f2586156c205880110fe4174603906482074b5c82f40ff8cc614b207cc00318b903b620f882c81cb159c07240e99a72419a072c4570991037e2b38d3880ab015483440c586d62a6a043c5670ac2427a006c0030019015602a8087209902ce8f5818f03be064c63c85530d2e184c2fd4087811640f4043880123e2063c0c98199016502de05b92071df9022e2b3906a810f092482c4055a0b6022c02a8087018a40f206bc3770559031611c80df018a035a070c3a718c24cb433e40dfa09a032c40091f11a9a4182062c68500f211b419d928b07950156043808b20b641a406282390ac2102c82688010a6e20dc06f887f00a9037e001833913c6388a062d03d018a035a06ec0190169035e00c9067018f109c05a40c5818e418a02ad33900a9022e834905b209a021c062808a81a3000c421924b1792481477e40c780062ccc34283cb05e629ba062c25f25e6417a05bd23520c900e601c8362810f021c83440b59a92238c6258391158d021e043904d016e40f406280b520f6420483684570ac209243b58801198e17b40bf91fd247a289c6b4835c816b02d429c905d08ae032c4008cc7106e48f406390588197158483140c5818a416a064c38b266d0316062905d08ae419c82c842704562dba062d05d018a4162063c24919762132062c40b003a0f2c20f828f16d902ee3cd905c8173422c847906f045644da05bd05b011740f404580b5067642548388561049217b40c98199006e3a6a05ac0030a7e49c42ad905d20b2418c8328249074a0f4c2f68c85032602ce01b8e94815f08ac124876a810f021c834904d207a0ce482c90610492066c03c80af20c502c62258b5e815f15842f640ad833617b2052c2490456066c5a04087a0d2416c04380a5207a41348338427003202b43ba8aa5193d02b68338b0920b10296834808720b6029404ed0630ac2027429b40a58caa414c821909720e208ac2148e9b06c6347c2a8855501a206dc0d6409d874a364c04cc03b0051022e32a905e810f000c19c807924e241a482d9065207a418c82687a10c86107c3b9883b20b2092498a82210bd20d8c309925e80fb06642f6407980064a5203bc4270456370c8d04073883e01a6309876480c30f6c0f28aa880bf01543e9405d8c26015202dc321250501661d8817080af000c08e4055a3e233c40c7403981d20d82014c003250d00962a88c950c262be2011c6a71512128434c40219aa214da00fc40709e5002613981dc8007002401080970006009401b80290072008429d8023042226842dc8883003e1a1c0ec4023804601640128035006e0a1c01c802103760ac42a0833303e6268400f805c804701640018025006e00a40118f2318be48ea001c025006e00e400180570ae202d402c869300aa08441098c2a80ab015c2b88003016a01643498025006a00dc1438039004214ec15881d500aa30aa02cc025006a00dc1438317064647bc0dd854100b5007e01c89a11192220c01089910052007c1f8802301f6000c4478617121e1a1c4c4850f181500a60108009012e009402c814f004214ec014802500b200d40a7854100a200e401080030a76268444185b900b60c5c0e9896700be2364058898500ba223c357868703160dba02ec0391106009400d80210d0e436a02dc0210a7616e401c88831342009400d80030d661a1c44790da80b300940108003001214ec01a8037050e06ec18d8211013216e402d40558d6e07ca014c1f30d6e07ba012c055004214ec2dc8109003e00a4295805901f23f7c039805d050609f4012877f004603ec4ad887d1282250c49f816d041a0b7c15a8217053a199202cc0210a7601542dc802900b2146c030830080b30164030c5550049016600f80550106008429d85b50b3200a429583f112b621f4106815721b602b437e87cd06c202bc2be890712a5015602a855500aa01cc2a0837900722684010802301f6000c03488830d66243c343888f103e26aa02ac1bd0072008400481328073008400481df0132077c02c805500720184039802103be3a7c01480030fda3d4444786af0d660c6418d82fb037206a4300855680e700a400f852b01f23f7c143855680c300e400f855100420d840ef8e9f005214ac001803500c2223c3f68f850d5e1acc4838621062e192c1db857880c300840ef868700ab00840ef8e9f1f1900e60ef80210a7616e40f1803903be00a40108003006a00dc14381bb063607d43598687111e3d447bf8247016d00e60ef803900aa06f4014802102ae3f7c1e2405580423a7a01cc1df004214ec01c85b91d9d00e63f68e6a8053018402a80290042008c66b81f3111e00e4039803505861552039c1f30042002401a81bd034a055c43e894b0b16022c73c4039804201840118cd703e601544478029007200d4767406986320c6c430403980c200840118cd703e6223c7c6802100c2008c66b81f3111e00e400d81bd0052007c001805700120d842a8827f03720c8c039806916d21a4c8c6916307aa10fa034c06901ca000c02b853b00ee16442ef88650d21) (ReplayFast.packedGroup 6 0x60c7ce823b048607ec113821716222bac3c6811508a64aca104c0471a5e1f6c13d820904fe156c2b2856115d605347e1844b1f4a1a9c6938e511f8909fe0238a26841303e40238c9f0eea34bc41a87db0f16107c00e82091f0509ee02384bb033a3e4213bd1c114fe472a027c02100861b4c3908cfb0f8a1ec438b83d50ba6171425d8e0b062a013c2298517072a156c471833f083e0fec1ce879f029a37948aa91530f920144623912a825f04bc54440b3907a1d44059427584724852027c4bb1a3500860108047009e09ce319916c809f0084027426f8672056a027c56b00ae4572010c021009e2dfc0238c64809f0084027426b9a4e3efa027c08d1f09008601080430da648f43fd8043000e1f140278e0b066e09a61849162809f010c00387c522c236ac8a640218042023413483bf009d09a602186d3247a1e2c20f801d22ca349c8a64267a28e349c89d404f8d4a08f2010c021066e03ec027800c84c7107c26d426183364caa102c3a90409043e2b28c6480430084087914c84b7470c8cc8c99203d05d60cd81748117159404542058ac22ac20fcc2050d8d071e12492192656489c98a85ff032a240a010c021021f03ec0278028811b0ce403c402184b645740fc86d3000e1f1491e80211a4e36ac7a08f3f0d4a0072010c1f90da61c8408780070f8a48f464f87510e8a0e9c85c82ad072a108421283f50042141c1308da71ace063415e81c7011a063c6c382e704ca1b12046c10f0faa0b9c132808d0f2e045410b8e1484c3141c1fa8193033606641bd87b50fe61554715425b8976457212bc2471a41095600b8c64832f1dac0bf85ec81df03bc06d80d9089608e40cb425384921742126c24708b23392120c41f003a30f211fc139229d08de20f840d0cc108d600c84e2846309246c7420184023c9a117c0150d961bb40cc836d0b3a1d541a8422d813a4562114c0151ddd00be00c819918620db401741bf88be06fa112c44b083e2afa10dc09d22dd086689f9173243245ba106c19b013908267c088231f1d02ce12480b2840f00748bd42058d42340a0ecc04303b1080e762915503ba3e0a100c01d1e4507e601f80431ddd07d62ae8c4e83c700648a741dd802206640ecce011835074e00c80151e3506fe1288d208373115c6cf801c835f0e3c1c4934a8343314c0d08bea835b10f400e41a99bd630c20d2c0411df9068622584a90759067e1258d06833b115c6eb4189a59214da0c3c22b0ed505d61158da682e30e9c66a416d807600320b5c3d50ac605a696c86d08263324c96c8086822f0dac00c8b5119620e041564109808a3192081c04516a1037e6d1880081970e74084823c81731a3408b85da816308e43b5405580aa413204ed1f123fa1a9c2b6818f031a08e40ef926f19ea16f2045c1e517b1021e6b5839a80ab021c02a808b066e0c2407c91e920ba032c29b87c30efa418c8328f6307a604e45c48efc811703b483540878206015602a809d010e022c09880b9207e421c83f906d2106159c662822b0ffe331c7ea876b244248f411c8401269a02c474b40b981be00640b6816902d6159c3ff88090172483c697838507062f4a0b5c19b20f242948498427045605ac560416d803205c40b64131810e02740458055026240fc843907f20da159c0cd87ff1002331c3fa91f1247a32649a68fd50896054483d8d4d047218345af8613262e3a5a098c055010e0274045903d20d6159c25c81710ffe331c910923d20c2066c89b81311ace4d3422582bd0336159c29b87c310aa20048f885cb17fe17b40fd8239039a18443b08697253e08bc31441718972159c00c88010a6e47c43e1885502e205d42e38187193241620c3cef502c23d3a0bacf030b8e05847b441718e760f3c04c8b2a81bf102c825861901be4122045c08b20b503a6310817502e1022e043809d00aa062c045906b097203a20bac0570e7611e42d68e5082e311e46d6416d818e429205bc0450e11021e82d905f016e027404340bb9a5e3122043d03d010e418c65e87bf0ffe483c00c833b01c202ea095c0070b2d02ee0d08efd02be2f2205bc055207a02dc05d905f02ce418482e906501a30f4c54f40b780aa027481e80bb016e059c82f40b7a0be022c3ff922110020cec07080b7026a006482c906701a228f205bc621067604d404580e1100247f48f8905d20ca02dc41392b881a347c405b818925fd02ee8fd905e813b416c81e812b01a2027405d41318ac200643cd87a110021ffc837841f23e248849078c99226e4c0c7eb8221261e3a6205dc01920c204c400c80ba8263032c7088a26813b0274068c0d1026240f20b5c36b003205ac1c08ac282d7069c05c4169818e426a095c05501a204ac81e400380064a020b3c0030f4d0596001865e82c7000c96141618006067a0afc0032409056e0018bfc82b3000c98f415780064c720a9c0031b61053e0018ada829b000c93f414b80062fe20a2c003178504e60018d88826b000c29f412b826200640c590630256419a099c231006d04c606e841f084e0074833412f8c261752095c561084e05bc978412798260f3c25740b9991202e2068d05f0256000c599833b24e2049c82d80cb06760e9482e906507a60342095d1fb00a9049e0018b3320c504761d285610032176420f85bb037e19b41108ccc8237000c19d853f087a))) (q (ReplayFast.packedGroup 6 0x56c0344073808e0cec0308c9f025601cc0ad8b7f0a6d01ce32a8fc280d33e942b0853680c30f4c2b28130809f00240108069033200447c2804f25e6011c64f80610ea201cc96b8f9519323e8a039cf531eaa4cac0484061867a011c0088199193e36dc095875100e64ca4052806108e61064011808e814b06b45f584731f8d01ce7a98073045606b47af4091953a3d82047c011021e05d2027c021001201a40278f8480e7011c7aa812b1eb5013e32a804f0022011c7c1812b1f1501a603480190012008419d808f00e6003465a82b31f4612cc0cd8b1517b101ce00c8072811f0064039804f1f0501ce96b8fa080d3002401080691ce2011c0398bb925e6398c5198e6c80e7011c02786551cde04ac73b406980120084034807300520ab401d808f23f601860488061193e28cc3ba819b15463efa048cf531eb23d840528f5e811f002401082ad005200ec0d68c5317d615bc254844b08e600d4071808f00c2091c667408f9eaa35147ad40739f2e3eb4023819b14663d5c07580db08ee3ed41248b41044208ac05f843d1f6501a6010800900d200a41568363196a11cc12f8037036e06d4956833b18a610f402b81650cae196c0f985eb05fe2e9a034d2d71f2e3e8402393091eae327c09587751f5e2a8c0d68fb280c33e747cc8f5303363804994400980424b5c00482350042002496b80610caa010c0ee8679040604ac8c04061a5ae010c32a8ec502563b32027d1fb01fe10e48794009808600840278009003201a403983d52612024404783d500c2052412382690e1e112c20c8beb019a008c8e08cc5239503368e28cc5239d01861ea90192042066c066844b00c22aa4106901c819b106420e8beb004612a45f6901c81230f5402180911fea023e21d9267083208f4254844b058901ce010804f00124c2496b8019043200a465a8ff504d24552034c0150032006c021854125ae01cc1ea9309011e03340a4824704d21c3c698844b08a2077c20c841d17d6107c21884a907560fc4034818f0ea21ebc37d8d730e0e34da034c019032605fc0348655225621a48e34069a39e01a42ac40cda5ae3fd2047c3d501223fd2039d2d70032023c984807300520d841b18cb5079e11cc8e6839f204101ce96b82c7202a46e43b78149048e09a408d90ef236a46dc06a86a70456112c30480730831023e96b801904924c2432a8037006a064c071932b0ea21b7438684e51a56406a004c04f0086008436986cb193e1dcc8f887450012023c1ea87170262112c2b2841917d64b5c0669309037e09dc12d8023154640820dfc71708961074254841900860f540988565057e07640f09033004640ba066c0430d9647c4369877304924cac0df92a11a9a064c92b9030811f008412b804e8013010c36586f70da6498436087c500360cec2a092d704ae0f5438b85c50262112c24485650ac2106420e843109524c24294839507e20aec1d3837d0f722f2c1678149048e03345198009011d0b3e80e815b20350b3603c91528577010c1ea813106760aec0f0c5c507aa010c36586f70da649840a482471a02033466f808f03c229ea12bd30904ad0b1e96b901523722a8c08d91b684d30f641cf425780861b2c8f8833b058e095c6dd844b06c609a2163c33b00860aec63242c5873a2f8a0ecc3a717c60e5422587bb0832483c6fa404f8042013c00c82c2809f008402781d885874b5c89d42bf87aa2a7a027c04306764b5c9848ff3009e2e040ad914485771584929815b1ff90ae6225835683b3076400c8021227a44ec159c43b01fd0ab623a835683b3008489e92f306c20d8c1e784670ca62d2c01b819318321be40ec900c809f44ec09591428043013c0108f86850f115c1358aea8043013c01082a5002a3bbc1a687830d860e7420f8286854b00647c14289869a1e0c1ce841f029a156c8fb40cb8196200a143cb7f23ed02460a48cc0809f013c01080111d92008402780910032453c14383d505120a860b1916e85130e7c9848ff8850f00840278019229e47a48ae4091a27e013e0108091009e0a2400881631d9e12ec143829da6123ffa144c01100320f5425d8ab9249e112c76283571fe90a1e1ea8ab884ff000436887fd17b109ae3ed87770fa647c4995817f262902ce19c830881230244010826b23d20ce400c8079016509ee00c913a84d715b400c814d229902460488020843300648a640918032013c04840b397d2454a048d16323d24552027c4bb1c1607941ec85650f7a1f0c1a7881719ba16a2010c04f1f0e02cc010804f008e08640484261847247ac106c1df2255024636585ef0c7644fc8b5820d01210866023871708961b4c3b985ef0c7644fc04886a724de394411c92a122e102462e2871709121b2c37b8d2f103a0f5491c916f1a3633e40f28090842f485c29b411586a615542a88193051218d408a818c8167008402780470d9647c40598209a2d644fc13091728167011c0594115a4360f5a048c0910b560fec256867281670f5464f81150ada053489f9173229e02cc380916c822b1b2c8f88218809f008402780470d96082408a8217144e15942b08fc3041a3eea10bc0471a5e1f6c365878b144e107c2b2801d02ea027407c819b04d63e8a0bacfbd1f3605d47e44115808e1b4c3908315193e1d443a28d2f0fb612ec0ce8fc11b2a066c6a68bff1b4e) (q (ReplayFast.packedGroup 6 0x13c64f8751256a112c27287a50f62041c8e39035144e34341b6806f1dd1024e0458055001205e42b680ff0126391c8a640938976024c6aa844b2569024e2059165191608ac2138bcf01260e7434440ff8ada12ec02b914d02f6007434280fe82f7453425d80471a8a45820bcc17902f613fc8a6417b897605ec2b28d390ebe45920bdd163231205845e783a71e4905e62e5804702f2015c2ad800724a905e68a684bb22c615946a08ced083e02f20bac1611e5905b63c182630699022e004808b0032054600a913b02723c620a5c15f1ded022e02a80090976011c045833d029644f469780850fb618cc20f8267003a450a0a5c08b067212ec0238079026335148a140ff883e2f5c2c740cd889601ba045d13b02723c6410280cd0ad6450a042cac71a5e238c04387db0f4a103c1aa828c8057116438b4009801201540158023010a054c1524085804608a401540238056002402a80850046054c19b80151e42066c04580b186123c9204fcf1d1e423ca42b781511e4e331477b40919e4215bc0cd84fd1e4d008e011802b002a0064004809f00a9008e04880ff010a00ac00880190002002402a863b016204c41ea91511d8a45640cd808b22aa083409b824d15523fd422580eb1b362a241b985e1004504c61ea84570ba649446da87ad0f6212c43b9883b0dba071a058c1d3005502160158131010a0f5419b8001026a0d342ad8178810b00ac0048055010a005400c809f813e3c6a042c02b00220064762800900aa00ac00c81310122052c00a8f1b22b20f5404280b11ab63fd2058c13701d6366c1b9841f04424d4c22580b116bd02162b2856122aa454c3538c790316077c1268ff501d60dcc042919703dd052e00a801904d6115c20a84a9259e3c6a098c0ff005600540048055066e47a40a28f1c81ff00ac00c800900aa4534071c14b03a500ae0158091066e05b419b842d01a7156c09a405d88ae0924400805d01bd01fe1c8838f24a100be1248c9f04621d443ba8227265647ac913819518ca0b84151856503ce1da43c3402b805601fc7c1800900aa034c0178f871f124c94112933e805f02d420f84271f123e3c3cd802e81a7002402a80d3009600a47c240d381223bbc7c48041074e066c06b8a331cd64c247a8407f80563e0c004805500fe034c0ac8f8681a73bbc7c38041074e390c99f407f8122002402a80b5083e109c03f8c2504423e3c00e8b7f0ed609240c58f9080ff024400480b5084e107c31d8eef1f1e0104035802f803a3e2a015c00900aa00ac017807f013f05648a7407f808a171c00386cb0ea21ec40a5914d07aa1c5c2e98e4d0896027a017c00900aa00ac048802f0b8e1d140988045009603fc110822b026e309420f8c4b073a01fc0e28d67033645ac899917a805f00ac048800900aa011436590ef0d8e1bac00387b10b8e1d4409880ff044208ac0ba8a87005e112c9928ec922e20dcc07580f501c63fe491f80d322e505d6115814b22ba44cc8b240ff808a001c3d8863b1a0607140ba8d73150e112c992812d073a03fc6254175809604b41ce8c4b083e4cfc014915c826301142e3877500a218ec098822102cb309420f80b48263001c6818da71b1e0874272819504860adc0e68b7b0545036e61292fd188900ae004802b01b5046e1ea8045016a001c2e287170f8a0cfc2d040db9e36011406d8f1f0256195479140db808a35646ae863b0816036c78e87170b8a18cc05a845306ce1f2407f40db867219642ad8b50805700f404880090c7601ac0048091063e1d4401e86cb0056036c8a8915303361b5c995915922aa0274240914c81b70c7c3a8803d000e1e9402a863b074e32bc625841f267e03fc06d916b0412457464c81511ff1036e01e83a71896107c36386eb063e1d1421380bd01b604543ac820722ed0456766801d1da1036e1d38c4b083e07e498480db1bce088406080bf19aa04ec07b8b871466494a06dc19b02f6337c7fd40bda2ca00748b0402b8012015418f8751007a1b2c0159153011a45341ea871708964c948a78e4d08ae027e7fa915900de3b141018199013901be92b930d16bd01ae36386f1000e20542b083a903921624681806f04560282015c00900aa00f436386f10dd6001c3d287c50c760e9c5be8caf1896107c99f80ff01b6066404f8db7005601ac11080bc81ff085424780070f8a0f5438b8367072a140420684d7098237cc3f540db81b63b3c0598ec681b7002402a83a71896107c99f809103f2072406d915d011a45b206dcc4b083e109c06d8cdf02f628ca06dc0a51b4e088406080bf027603ac07b8ff7170e3ffa052c19302f6495c118900318b64002048c00900aa024413d8337028a005478c40919f0202947c0809101b60434240913b057e44f2048c0912281036e60c85cd17fd03360a6913a81233e0404880a5808a18cc8a14091812219e4052913f0ad615c42a0863b019a17bc0a6912b03163e046ec913b03be451c21392ff07f21e74417844d08a60d2c1d182c0819b3e0406691490ba61ec436e8114819b15ac00e868502c6107c2c7839d229244ec97b85d2814b0244240913c81233e04022924d18c9023e6f585d281030f4c04040739abe1e32034c047021d013e1e98e06804306847d34009809e0064004802125ae3e0a027c0210012013c02392d7067601cc0308c9f1f4e) (ReplayFast.packedGroup 6 0x1041d380bf015e391c05e8e32817f05440c9829d074e002409180bf00a9064e1d391630aca07d405e867c831b107c00e917682a3002400f915f22a20ce41d3815102eb391c8bc41518012048c034402f801200bc19e815102e905ee0af8f2082eb00bc00f8009228203e609c8f19008234540e480f9228504c601d8002805f09ec0a5802f001244ec098845902ea02146028f1900aa0e7405d4131a27a022c19c80411a2a072403c914281cf3cf47a2826f1e8d00be0a580e702620cdc00481391e320054020802f00d3053c02a402f833612ec034819d005e1b2a0a3c457028d04c689d80e7029605d400481311e31021600c84bb010905d689d8015038d052e00f91408263057c86883cf153d041e00c8ff481ff00648a84085808e021407f8dd681cf002407380150022041c0988161066e052c9848e5a8263041c19b80e7002a00240af8f1c820f041c07340f382ea4652073c0e7227a002409c8f1900820cdc0a78055193e12ec68e8dd71c924512073d13b001206b400480f301ce015208ac029227903ce1d3804109762f3c563841f228e007409840af8ac2313a02fcd9703cd007e004801f02ae017a046d2ef1a1101de0208ef6803f007c004805f00bb0134001401f803e08d403b801f0012017c00c80010126074c8a78137195602ec5c1839d078207148a98561195a1ea402e88030cda0f4c8ac84a902e6455203bc27b003f002402f801f01e6045403b914f033203ec046914d015e3c6c0c6817b033214dc03e8bd91a121ebc11c81df243a3fd20bdd2ef0aca158403f838f1fea45548a9915901de1a9c0bd418d832615da057c1990082362c003857714661d443d881df1fea063c11c921c811b18ec0b08f1b008201ac046915280ef017c0048077033201340c6915d06da06d478f8295073a01d465782210f3a02bc1b9418d82c2073c78f407780be00240268077031a0db405a8bb5083e109c0da8201052a30941ce822100e901de0cc816100ee073c79380570ab601f4124818b1e51073e19c8041074e034c66a418d81f6063478e80b5083e02f461284e504421d1c2fc418d8c7601041d3806b017a312a08acec5031a3b2405a841f084e3b4408a856100ba062c769418d9d8e058472d8041067237ec03c8ecc81e744ec00f805f1d8603cc0c68008836b0104117418d831a064e0ef811d809a0252079c05f0012039e89e80bf8672053a017d149013a451200fc00900be00bc026800d0052453c8a6913b017e010478d8cab017603cc1e0915309ca34243bb8ff501ce007c86840bf809a00a48a680a50da63fd422c82470c621f5a05dc04d0529029664f875124ae4c343e8402f8012017c0e780a5009a00a48ae800d01f6020c0178f1f026e32ac91d807b038a0f0401a916d01d63fe423e82471baa45c408e917304be117c4e9402f8c7601041d38555005e1b2c05d8193043645ca052c1cf00be002431d81b5016a107c21380a5017e00740ec805d1a1220243bb80e70316400a073c0eb01ce1f420ecd2ef0ac23ff479181d7826e366a05fcf27184a2edc91d80f52539029605a8427083e013400680fb010601041d3842d1a5e02ec0178c9f03f24bbc3d887450ea202946f38e0f031e08840ef8239017e48746b280f70b0906d60e7800900be01340068029036a3c7409b8cab247601ec0e283c1006a45840758ff708fa091c6ea9165023a459c12f845b13a506d60288041074e38cc05e8571036902f620f84270179073e004805f009a00a489f913d039e3c6409b8cab00f60f0401a914301d615846848ff2839f44fc0e3c3a70082312c319841f084e450c00e9146837f107c61441b5839206d2079c145009a4bbc2b28ff522aa03cc86881cf07c6131c2c141ada27a022e0b08f1880c71594031405f8116017c00481ad25ae0024045805f035a0cec0af81d2835b00540f1833702be3c7a045c08b25ae022c02f8055008e043c150408b811606b402a8047000e0cec27282cc8257056c8aa408b835a022c02a804700c204ac32a8679230106361b681990eda063411080310ea106b602f914f00aa017c0d641b5878e075c4b941ad808e09cc023913f036a08ac0d69170836b490c6d341ad8ad60074342841f064a163a045c05f0012022c0d68363229e00e423984c3086a4ab20d6d14d0117002402a804700be022c723836102c20f3c0d686550daa05e40958f228117017c004915d0676057c33c808a835b48e402392491e3d05e600387c5074e21549968c4a8117458c78e856501c101be19d800c80bf0154144806f00220064762805500de022c0bc8009050e12ec00c800122b237940e981cb240e32ac02f9157045602048aa86a702f6454c2b08c870e221b44676876b04fe137c1d0829705220f44211823b032a1e5a0bdc049192a0f8c19583c12151017e25d8621010245543538a890c16112c11c805f15d505e603781078012024e00c914d02c2074a037c05500de31fc3c5406f8116015402384bb0126041c697878b256a327c0ce84e508961dd403780ff083e05e48ab822b254236dc11c8ec516be3fd20bcc01d0cce472207fc0471a5e1e943e287b10976289c95e8d0c80df011c69787c5009e1e2c20f80ff003a45540238d2f0f8a013c64f8751256a112c3d287b10f16102c51384271a1a16341b6806f1dd903fe0238d2f0f8a)))) (q (q (ReplayFast.packedGroup 6 0x4960ad90c48247056c88241078aca431a079c00121820024000910081cf07f448140df8002453a06ac001218102ce00c80171e09000697991fb0001022e0208f0e80d3010478d405f8282049201cc1c9214d0006000815700be00e419c9059008e02cc8a58069097e44ec6a280f280d34b9c045878280c3005c0bc405f820e00e433c800107ca05dc6aa844b0b32020c19c815b15ce018402f8fd12006048c802405f848e017c83491930abe461202fc247245e037c2f685370ed6200435e870d23e203548f582e303fa017a030d10d1fd241348858061220900e696b8039228a041c01c800106a644ec82c8d1d199206b201cc0391ffe041c01c90031fd209247e885651a0e0a6c80280091fb900e601c91070002055c0738009218d00e60838565007201a488590692326091c6044069807200040b0806900a900e6329803881cf41948c6918b0192039a01cc0390001041e0ab800081ff005c0b8406980d203ec0cf8e3f01c21042034c0fb0c36456c034913a81df48ac8ac40e78536067a05fcc7b024d008e81080191fcd000600082b3017e03fc0958001016602fc156802301ce041a011c0bf0262056402a80ef0032008c87e40ef9fba03bc8534131811a02fa096d0ab002a3c42000d1fb25e60002095c0bf244a049e76280112179038e95180e2800347a40008f6f00020a9405f41079eda00647bd4001817e00040834123853648ba08ec249032d041e7ee91e9020d03fe13d90ba81c74bd48554001a5ae02fc08e8123227642f4123800122b6038c07f4123823a02fc00c90bb003202e4865808d0672051402a8e3f245d03fe02a8149053603fa08ec0bf000204746fe919d219e159c00a8f2d02b2015430d8149097e349465e411d817e044408e8101000202340ac80550c3605246078722823b456405f811d02b2023208ec24b00aa0abc30d814926422e943b78b9f053243bc5df8bbb0be2035208ac0151e7104461a180be81ff12fc39140f982de0d22079c15b228503be13490c681cf00247b740d783fa0b8402fc2b504da017a069c56722b503461d28392819315942b3918c818b159c8c940bf8672034c04c8c64817b15942b390f88173159c86640b18082011477740af8ace4432053cc730a6d02962b3914a80b3005c02c409f84220252049c20b0eb502360e98cda811710bc2194085808e0692039c33b026901c62b3830e8063004c018406b8cde02e2034c567097e19da030c24b0abd00be00490bc803f4304004c02f003e002419d801500324b5c048402f803e005400c802f0116002200fc009003e055c038401f80d201ac00f8055008e01c4030867922f101a6035801f001201c419d806922be0584023800718ca13942b280e725ae024c8a84071810a01ae0358009010601c419d80cf011901c60048071033601ac017801f0106085404f807300aa0134001914f014a45cc10482490ea203142f640a581a245bc1b5819b013a049c39f879d074e06141a481bf1e3d01ce0238072813f066c8ae809f02c209240d985ed0c5648e4240916c813f45748b981611c6e3c7c91c804118c901c6038802f1ff101d619d815e80e301ac12381b3038a066c519803b198a00bc023804100aa01d4038813722663c9a03ad23b1e3d01ae04f806b067601d400f914101a20c248a2409f858601aa045c23f1e3d01d6035833b0012022c00c801501e60acc03a408b801244f4045806b0296002407c913b008205e408a8cb52499024e0bc856502e902460af8f1a810b00bc00f916a80eb057c797406ba27e00be004802f002a01ac03a8001066e057c0a7805509760204058402f805e021403583370012020c0e5808d80e6011c034408580d6000c03a806b066e007c004803b009a34bc02a87c5009e0c248bc407580d60cdc017801f001201d400a815f0122027a03ac1cb00ea01ac0178009010604c4039c19b1b4e327c11182270e8a1d444078d1d03062ffc0c781fb0486079c3b3807280eb01ac19b801f001201d400a817a80eb002400f802f00d6000c01d804d00aa4ad4225842d0aca457c6aa917880d701ac0088019005e007c004809301fe066c76293091fea091c22c8c99032e029c064875080d7021403a819b00d600bc0048f1b014a45340468ff5015e011c02a811d03be1d245ec81c50ac20e3c096915301de0f02057c19b193e1b2c68e80bc814b0584004408580ea066c03580a50f3602141b580b500aa107c2138201184a08846f3873f0e8a48848fe87a31a1a1ffa052c075033601ac01780a5048e042c05a8cc5168217b402a841f044215840b28200814b01d40358009014a058477b93091cb60ddc5da80b5083e109c10040a580ea066c035801f00123fdc78e8049261206f4763800d06ee251a03ac01f22a201ac017801f014a021404680b500aa3fec20f84271e4245ec09b8c25003a366c11091771d960e9403a40a58012007c0358f2102c2457a035c02f003e029402086cb23e2326466f822b0c7645448bd83a7021638cc035818c814b010401780af1a5e1b2c052819b022e34ec05ec111045a4552052c0af0082007c7fd9151045e029476540af8082054405e80af1d8a45342ce8c65067207242b2812b22a502be02083a7015e035c7668ec716a215942408ece817b002405e914d017e391c8aa40bf8082043a05ec00902a2) (q (ReplayFast.packedGroup 6 0x1fe13c844e804b01fc05280092176009403f40a580fe0094052409d8032014a03fc07f016a44040578561220a027487e801d01ba429a05cc0df0b0502d603f833b0ac2048a04ec561021a441203fc565220d007620f8427003a4422039c02d004a4334663923d00fe4304416934d083e11647ee805d217a01cc6a380c9207a075c783407f80a6009419d807e80e742f475080bf06da0c741a3402d804a01cc00480b52182001c6e08353005a15b42cc8053010618ec4008cc723fa48f405e90cb0d4e027405c8239048e49bc3058fdd08960d7420a83cf095216f406c8c1702e607ac1458594817320048f88d0701721daa05eccc70ee620048f88249028e115c917932b262a47ac25880e702c902e606b91ea816b0cec012800900a601fe02e90bd00c202f2039c63b005206f2012c5670aca01cc0048025037a431c2408192804b01cc0048193004a01cc004800702ce4302012c02500e600240d6402580e601fc2058009000e014c2ad833d048202d404680bf004a432c3538cab192a0f8c19583c10d16163a012c007004a0974861407f8012064a039c567022e45fc06980b9003200a48b480732422031c8c8807f0316031203fc07f08ae4bb2039c55b00e5045e06980b9003200a42b39169035e045a0e1c05d1f51070614982270439034e02e80d2837b42fc00491688373159c6a341b5a09a3fa408590fc8367083c02481f1062e075404b8d4f18462eca04fc049036607c404f803683670c6417c82fd033e2d6c30886230b0906b602e90bc826720243a3867d073a04ca018c19906da00c42fc402588ae2f449a987d3079e20dc01241ab81be132a0d2c6f30bd9067e17c8b64833b02140ab80b0832f11dc248416f82de2d5a0c4c36d03810616000913c82db11dc1ab414d87aa0f648da413b802e327a032c3a700c90136594804d023e04ec265409181223e0a030c04100c1046e02e8f82820f15940c2408f87aa31944218341011d00f678d803d1f05033640091f1019a062206ad14d00bb01740cb800900a60cdc0a7903d01aa067408d814d020e05b20cec19700ba002406a8053066e053c81e819302d9065e0cb805d001242fa0cbc05d0012067a076c00900a501c60388b1f0d01017696b805c8197005401f8a2680bb295c065856f0f06107c57391e90ffe1fdc02e916d227e18748b8822b0bb50176663923d0f06107c65c805500ba14dc0cb87c3033a0d341ce80ed0bfa3e4a0cec0ed22d1065e8ae82171f0d05366138b86819702e40298337029e18648608337001a00ec065412f8082323202fc32100bd04462958110825b012403d40b3816604b2092c4ed0995028e13880a280a73dbc0298029217d046e1dd84430479014e09280532181023e6f58d7280a7429c029819d02360f540cb856f029a01141ea808f025d065e0c9814d8372432a097d0e10e0243d208dd0bb000e014c0ce856d029a0f540978193217a007408d8013083e3a849a98be108960d5c7ee412f800e04bc2548c17051e062441c8d06825f01141ea839b17821ef422591f104c249ba029c125032e007c85390bb07aa06941ea81970356001c09286a7025e432463c90bd187a046c00983f917c23a842258fdd24de03ac029412f808a0f5400381930da214dc6328189108610343d7812f1ae60d0486f412f998e339c405847f089604ba0d5c19f032d069686482532195067e19b8309000d065e0928196833b0f540228b2b2199049696b8001217e42f419d800707aa011438081248087010c82d4197808a433438490c083271584862418f873a31b20b4c3d5008a05a40c4418d808a0f5425c8567010d06161e9884282f72edc3258c2482ef1dcc0bb417990d6193493581c2806308840184177a47a05d614d81db04ea087a0b8c1ab06ee14dc40487ff0f461d1c3fa854c82d730942518372822b006408a405f898e0cd402f41658bfe20dc400415b87a62e220a8c3bf15ed05063e08721046d04d60208f18818303042758b128257308c26540f389da01ea02dc2ab0592016a040c515100101e602384bf0101007e00f90ae800f431c09a800701e642f419d80791ede01148c3812a80f30f4c85e833b00f243143808041017b057c783400781e602f409a90cd000e05047b7414b8026052a003d0bd0676057c783808d00820e9c0038c4882970db440091fd06b64c9c07c4141808a05aa09ad0c7218204d47ee845915f504d609a82b915f504d686380f3217a3a841e98671186104461228cd681e703cc86340ff88b234d2079d2d72182159407982171edd03ce2b283d3066e053c02a804709761b42064c04104a902660238c9e80af01045a8402f823a3192014d1e901fe00bc02b8099067200a4064815b15cd00a619c8145011a0ce40a285370b8e00a401d804d1f2603cc77740ff867200040178057028a0264006803b1e3e484407f405780ae015204cc1110012015c81e80990ac2159400490c70902431204cc339028a002429b8339029e3dbc04685c6805f04d40178339028a0264069808d18c900be0178110826b015c82d4111822243f2079c3a7065d015e8f4805681bf012427684f100f5015e02b80df01e62cdc06f8057219a03cc00c84bb008e38641b14131a3c616fc7f640f381aa1724000917481bf015c06f80d30ebd015e079875f0ab6015a095c0792189) (ReplayFast.packedGroup 6 0x2112078c0251ad903ae0128a2681cf00948fb40e5804a32a206dc0251659035e012876a81a3009438840bb804a33b205cc02519cd02ae01288028153009466340a1804a32f204fc0250b0d025e0128398811300943274083804a341a01bc025035100d604580dc805700940c3402780160512011c0251011006e0af800b8a7200ac00585b5005614e400585b90056006c3568023010600da011c0231eee002c868401b80561664011833b066e0ce400d802701064c247f4848304be178c4e9889b14c6436c01a9111049644a201ac02521f6478c0aa8100804f4c24011833b1eee002c19c84830bc628e449480891135002e984803500160154013802b00460ce404b925b243602842c2809e814314e412c82fb0b6d027e19d926f09a61154050409780160154013802b0b32008c19d833900a2006c241825f0bc6266c04b8083013d025e19c833b0bc6120c7f48f77029224a201ac00b00aa009c015802306760ce418c8321055200d47f4925b1eee05240548483012d02a619d80a92256134a054c33b23da028201ac0f10069027e19d83390906178c44d89d303fe02a417381e90df9002e013800b012a0ce400581370e6201ea013c3cf00560cec19b802707c607ac0558137017615a406c809f0786049406b82450fe22c4a055c02300aa0cec8808025008e0cdc25d90fb036a0ae45794027879e00dc012802306763ddc02981df066e0ce417c82f50fa215a47f480550df2009c00c80ff2231027e29180b88057008c005803501d63fa40158675013e008c01a80eb1fd24344015409f8676008c01a80eb1fd200ac07b83391846027c12280bb0999027e0128339184600d4075802306763fa401580ab01ea14e406c8055008e034465b892d0f821c8406d81290286044c14780e50cd60bf45d790b7013d039612790fa81b70cdc096922311f6101c1e180fd03a20bd44f840d980164b32068c4bb220102ae005809480570ce40298f7707de07cc055801901b203444c9802b03ee449206cc3d507b24492055c1f306720fbc7bb8337096605344c940a19eee215c7f440978bc624a2017c025005d008e984802280cf00942f6403782fa07ba019c02517b1008e011803306760ce46f180d90c1a0f9c23e403386760ce4241825f00660284019833b04be3fe4012833b0672120c01b90091fc209240048d070ed640ac663828f0536088491e80db00a900de22b80e513a6002476b4033a006009419d825f0672120c0118067006e46948738247015a476c0db80f50065019e012833b0155008e012833b0672019c241825f0046400c04b80aba352091c0d240978672459c01bc45913a6091c8a44023804a008c04b833b00ce00dc12f833909060cdc05080ab01ca40247f09015049204cc0df876a81cb115c4e9824901ca404a055c0250676019c2df81a481430cec19c82510fba274a011c33b00ce00dc12f83390906014c01189d301560284073845f08b6467a073c33b06723d4c073900a8157009419c80ab023a03cc07d845718ca01147ab40fb86763fe2079c025023a0cec19c845f08b604247d540ab804a0cec19b80ab01e63ee408191ba81e7009419b833908b246e40818fb481570cec19c90291ec240ec05b902c80470cec19c802301560924123813120523d8455a903a81570cec19c80ab04a24b742df80e7a01216bc80940ab86760ce48d491a5236202dc7ce402386760cdc19c85810142091c09890291ec240ec011818c81430cec19c81052021025e012833b00aa00dc19b8047021a43042d2914e806f03b401b925b03be045a01bc03700bf0a9c2b4403781da002491d80fb0676020c31d833900ce120c19b800b0036074404b8d4b0246083c00281b303aa166409e805f05b200dc0dd8b130a82172c0d880a111ee23bc1aa88e6812f03b404b84070175025e076923b03a2025c19b800b06463d9c02f83c2812f48ec1588213006d019e005809700ce0254029406781ce002c0338259026e39ca033c00901ce002c0558067001604ac09f80f282570cec26540ab86760ce400480e70016152417b80aa81cf025c92d805301da039c19d84d300aa011c1578147025627c20a3c025066e186c00c842c81cf039c02a412b804a0cec19b8b510e85025e0ef8097022e07cc095815d247504ae19d833905f21ab40cf8b750c21025e0ef833b0672002c08b814702ca05cc04b812b165105ce17a87e10555059619d800b03d607b40d582b1027a0e34911414786760ce40048123000e1a9c0f682590155048e19c90be822f0154073833b066e00b4023810d229e3fe40c8801921810436157833b09a60cdc25d89f101a6186a073c33b066e0ce4023913f22763fcc85d913d0976006471840df804a2bc206ec02516a1009e88d80272241036613e877081af002c06b87910129035e14182810065034e0128d4681a30cec880408f804a011404740a7804a029a065c025068d031601287fe816b009429b40219f020094062829b097e011c010859900a63ddc063922f197a157c36886290e3e214412183d124da05e40894021808e02d406581a1004203447e640cb804a3ddc0298047016a3e3c65e87bf019630dc5a881c2819702d47cf8b471f35031e01280ca818b02d47c940bf804a348a010d2d7004102f60128cf2816b03b47bb40af804a3192052c1bd21fd))) (q (ReplayFast.packedGroup 6 0xe7403880db01ce03cc1108140805b00340a89104804f43ec826801d036a05dc054401da21a015414484bb001a441487e801d01750056002808a80230004880400d8002003488380290006005487e9101016a1f0c0ad804f1e1e413409c80271ed60044087400d802a43f401680010052000c880801521fa12e405b812f001a3dda016c1632219005600080151e1e4404069811c802b0cf404e80390226005400183b1016a028401180bf01961bd44038747013e060c136809300da068a00ac3b10212028401180bf0196201c3a3809f030609b40494011802202e2009c23901ad000e85f80031e3a005402d4003a1fe0174001801321ad000e00180d8802702d4029801b1d4e004c0028099208100ae02b8f1e80430174046400780020174880400381f64532000c00302020002001c001006e00bc00180211ec6001c0028180800f044401b8035000200bc01187471f0200b40108f631c7a39ac0138eef000e0332000c185000200d406a802d0056211c20f84770002029401b811117d64594115806a805700bc01a80ed005500de001800122c200bc00181011f1500d600090ff005e04047bb402f80ea00bc01a80371e0e001c0d6403780ea00bc01d803701d500ee02e81d2806f01d40ab8084806b000c862807500063c8c00a804101c500be03a92d7005d00ce00d8ed4805f000c88290fd000e3c3a015c00122ce00ac85f4007800e107c02c4007816a1f0c20d84a901ed000e0038003000242fc8a68019016a03842e38f1d00ea3e12015c0a90ee600b40008249244e00ac03e866922ca043476340078222001c32a8167228a000c89d914b00f2018c1e990591e3200dc0138ec2800f059c0178003006a001c067819b015a00cc01180c5048612cc3a387f500320dac07a80bd226e060c2a7848703f6028a01ac03d000e00b4061840b22f2033c8a8805f1f1100be00190fd005e03f4758402f811e00d2001c0010006017487f400380ba032432a8003007644340ab904d097e063c0554017808e4162006c1391e1d001e00b80070676003401d804925ae00bc08a80ae802f00f400b800702ae00b4423841f08ee0174030833b02be2fac063804280c3418407a905a8087002420880d11e4d005e0168847002e10ec87e4017807a00b4423841f0676440c021801702be3c3a021c36b01f100f60218007007a006403080ea80bf07941ed80b50046028406f803301021ebc3bb88190492090c11d81950d7e32041ac810506d2142423187e90f6e358c43881c1053d010e01e9107000e0064043803507a6006c01b8eb0807b001c037803d008643f475881390022017a021c06f000e025402e8ec50332010c8ab822b00f5010e0048199005a065c0609158807b01fc08d806f00fe025402e80eb0086001401e409580ba049a03fc0951eed01be96b90fd00de00b4003800900ba12cc03f861b02da03ba03fc06f00ba001c013803d005e00b40b6915880df01bc00d800700ba074c04b406fa1fa441c001834d00760e740834061807601ba016c07f000243fc016806101a900b6000802d022e03c4002866880ff044403f80b30116026c78740b380fe0464758801b1eee021c00c8095820643f2043cf6b015d01fe08b8087048e01cc015802d232201fc02e8083016a01548ab828f012a15a4793409d8166027208cc1170222046400880af0116011c08ec00520990466123807d00e5045e7f4811700ba3fd208bc11101ba01dc02380d8819b0cec02e8ec5029e03347c1410d8676003421e8c530232366a030c00100c23c7204bc06901d5021e08692d718a60014254808d000a000419d814f033a1b3c04387bf012e045c1d38f8307aa453208bc0011e3a0f54777410d821a015407d81118002429c03990be821b4b5c85e92d700aa43f489d8ff5001201fc8ad40e381d6441206bc28f0105019e12380d702fe019a06cc00500a9030612480668147092405140b381c6006c059408f8036023c7bb40b9800a396204dc015015d0256020813a80ff0a6c078407b997e0312039c0732175012e0258009005a42ea007c00f015d012e002804b0166017e04580ae80b74b14057404b8096017401490fe80970174086401f88b202e2002d23b259e00142768116800b001402f801e800b00140ac81370096047c16582ab01da0a3c09084a91ed6016c1ce807a80b7025c3df90fb1a2e440200fc1590221001602580c1003e01fc0028094803f054c02581370242006c2b4805b098e19740ac80d9018208840b0809b0656047400f83cd03a20024142860f0245026e00d852b0b8201ec22484070466001404d401f809604dc090801b0ad2016c26384a902b20304168832b023a1fc40bd841f0176007a08ec1530239044626592ce81833094060844502d604dc0258121022e04441954123a1fe43ec7f4910b1d62062487e411d8786045e09b804b00f5044e01490ff0e061f0c0ad410d866e053c06440d9826e012c739825904fa09e41b940c982063dda060c15f026e030406c4025804a032202bc02500ad0426012816e80c300940304105804a2d3a066c0250199040e0128216820300940b440ff804a05c2040c025010103f6012814a815b009405640f9804a03e207dc025162d021e012808680b3009402c40e1804a038203ec02500f903de012885481eb00940d340f3804a) (q (ReplayFast.packedGroup 4 0xc04280b1000201dc22c801f048e18c2000c001009a004c3e84015801a00140054007800e00048a780050055002e01080ae800b003402e801500160034004801722b602a4002923d20b612f40ed844b001a0024050885122b644ec30a8083011208e434b8610802f00340048015015248f401187770032005c002805501ca007400d8f931f0205d47a8401d801a002400e80271da9007600e8027808e029a00ec0a10f7e033c6a180471b56009a00bc01d002a037400280550216005a00ec00d000a008c02a8b0b00ce44ea00ac001229e002c000801900460054764801b000a18ba00ac00100461b743a380b51be601440068009019e01f471e85f91b320af40fd826505ce1b6c3b1913f039a091c11580ff1ff245c48b5803101d2000a005c001001645cc05a914f00320054764801b0b8e3e1a00ac001001a008c36e8199265644fa005c00d0012002c8ad9193003202d48a585c704923e4c03e80328017002c0dc80d8801701448ac80a9247a00540058091008a02dc9a68b2b1c76000a00ac00d00461b747628199265644ea008c05d001b003400e80111b9a033c025910d002a009e054923d105a0cbc595934d09be141c1f984870f2a1f1c6bd80ae802b005400ec0012202007401390fb209a0a6c0689109005a3c3c01f8447047a) (ReplayFast.packedGroup 2 0x290006000403990a680030044003800500d200040074007800e001400680090016009478c8f2b01ba02a403e923d0472091c9a6921500ed002e0038001000a00340048e5b00ca3b52000c00d000a002c000800502690006003800d000a002400a80a90052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40681 : (runProg 6 (evenMask 217) (s40681,get4 s40681 0) p40681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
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
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h57 h66 h67 h72 h73 h74 h79 h82 h83 h85 h89 h100 h101 h111 h114 h115 h120 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s40681 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,(R (R Z7340 u21 21) u85 85),(R u1 Z4 1)⟩,⟨(R u32 Z1210 32),(R Z4558 u100 100),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),Z5372,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3031,(R (R Z6478 u21 21) u85 85),Z3031,Z3031⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),(R Z3990 u72 72),Z7448,(R (R Z299 u66 66) u72 72)⟩,⟨(R u96 Z1450 96),(R Z4714 u120 120),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2240 u111 111),Z5624,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3182,(R Z6766 u83 83),Z3182,Z3182⟩⟩,⟨⟨Z627,Z4182,(R (R (R Z7571 u21 21) u83 83) u85 85),Z627⟩,⟨(R u32 Z1627 32),(R Z5058 u79 79),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2402 48),(R Z5807 u120 120),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3394,Z6939,Z3394,Z3394⟩⟩,⟨⟨(R Z905 u50 50),Z4362,(R (R Z7678 u21 21) u85 85),(R Z905 u50 50)⟩,⟨(R u37 Z1874 37),(R (R Z5198 u79 79) u100 100),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2754,(R Z6127 u89 89),Z2754,Z2754⟩,⟨Z3578,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z154,Z3827,Z7360,Z154⟩,⟨Z1307,Z4598,Z1307,Z1307⟩,⟨Z2138,Z5455,Z2138,Z2138⟩,⟨Z3080,Z6552,Z3080,Z3080⟩⟩,⟨⟨Z357,(R (R Z4036 u72 72) u120 120),Z7483,Z357⟩,⟨Z1489,(R (R Z4768 u72 72) u79 79),Z1489,Z1489⟩,⟨(R u112 Z2280 112),(R Z5703 u120 120),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3234,(R (R (R Z6794 u21 21) u82 82) u85 85),Z3234,Z3234⟩⟩,⟨⟨(R (R Z666 u73 73) u79 79),(R Z4222 u79 79),(R Z7598 u83 83),(R (R Z666 u73 73) u79 79)⟩,⟨(R u96 Z1648 96),Z5083,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2471 48),(R Z5853 u120 120),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3446,(R (R Z6976 u21 21) u85 85),Z3446,Z3446⟩⟩,⟨⟨Z997,(R Z4406 u120 120),(R Z7699 u89 89),Z997⟩,⟨(R u37 Z1927 37),(R Z5241 u79 79),(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨Z2797,(R (R Z6248 u21 21) u85 85),Z2797,Z2797⟩,⟨Z3637,Z7128,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3859,(R Z7402 u82 82),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1369,(R Z4636 u120 120),Z1369,Z1369⟩,⟨(R u74 Z2178 74),(R Z5511 u100 100),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3115,Z6670,Z3115,Z3115⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4086,(R (R (R Z7505 u21 21) u82 82) u85 85),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1532 32),(R Z4911 u100 100),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2318,Z5733,Z2318,Z2318⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6816 u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z707,Z4266,(R (R (R Z7637 u21 21) u85 85) u89 89),Z707⟩,⟨Z1725,(R Z5138 u100 100),Z1725,Z1725⟩,⟨Z2628,(R (R Z5982 u21 21) u85 85),Z2628,Z2628⟩,⟨Z3491,Z7006,Z3491,Z3491⟩⟩,⟨⟨(R Z1040 u83 83),Z4462,Z7755,(R Z1040 u83 83)⟩,⟨Z1970,(R (R Z5268 u79 79) u100 100),Z1970,Z1970⟩,⟨Z2856,(R (R (R Z6355 u21 21) u82 82) u85 85),Z2856,Z2856⟩,⟨Z3666,Z7161,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z262,Z3877,(R (R Z7428 u21 21) u85 85),Z262⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z4678 u120 120),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2211,Z5558,Z2211,Z2211⟩,⟨(R Z3152 u121 121),Z6726,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u79 79),Z4146,(R Z7529 u82 82),(R (R (R Z564 u67 67) u73 73) u79 79)⟩,⟨(R u32 Z1574 32),Z4979,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),(R Z5774 u100 100),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3333,Z6869,Z3333,Z3333⟩⟩,⟨⟨Z748,Z4306,(R (R Z7655 u21 21) u85 85),Z748⟩,⟨(R (R (R Z1814 u67 67) u100 100) u115 115),Z5167,(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z1814 u67 67) u100 100) u115 115)⟩,⟨(R u49 (R u37 Z2687 37) 49),(R Z6059 u89 89),(R u49 (R u37 Z2687 37) 49),(R u49 (R u37 Z2687 37) 49)⟩,⟨Z3530,Z7066,Z3530,Z3530⟩⟩,⟨⟨Z1154,Z4512,Z7827,Z1154⟩,⟨Z2010,(R Z5298 u79 79),Z2010,Z2010⟩,⟨Z2988,(R (R Z6453 u21 21) u85 85),Z2988,Z2988⟩,⟨Z3716,(R Z7311 u82 82),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3774,(R Z7344 u89 89),(R u65 Z29 65)⟩,⟨(R u32 Z1218 32),(R Z4566 u100 100),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u120 120),(R Z5381 u100 100),(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R (R Z2079 u72 72) u100 100) u120 120)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z6485 u21 21) u85 85),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z309,(R Z4002 u72 72),Z7454,Z309⟩,⟨(R u96 Z1457 96),Z4721,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2247 48),Z5662,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3191,Z6770,Z3191,Z3191⟩⟩,⟨⟨Z634,(R Z4190 u79 79),(R (R (R Z7575 u21 21) u83 83) u85 85),Z634⟩,⟨(R u32 Z1632 32),(R Z5062 u79 79),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2407 48),(R Z5811 u120 120),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3424,(R Z6949 u82 82),Z3424,Z3424⟩⟩,⟨⟨Z941,Z4378,(R (R Z7682 u21 21) u85 85),Z941⟩,⟨(R u37 Z1881 37),(R Z5205 u79 79),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2759 u50 50),Z6148,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3595,(R (R Z7112 u21 21) u85 85),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z161,Z3831,Z7368,Z161⟩,⟨Z1314,(R Z4606 u120 120),Z1314,Z1314⟩,⟨(R Z2158 u10 10),Z5473,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3087,Z6574,Z3087,Z3087⟩⟩,⟨⟨Z374,(R Z4046 u72 72),(R (R (R Z7490 u82 82) u83 83) u89 89),Z374⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z4783 u72 72) u79 79),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2295,(R Z5711 u100 100),Z2295,Z2295⟩,⟨Z3250,(R Z6800 u82 82),Z3250,Z3250⟩⟩,⟨⟨Z671,(R Z4232 u79 79),(R Z7603 u83 83),Z671⟩,⟨(R u96 Z1652 96),Z5100,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2480 112),(R Z5865 u120 120),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3454,(R (R Z6980 u21 21) u85 85),Z3454,Z3454⟩⟩,⟨⟨Z1004,Z4416,(R Z7716 u89 89),Z1004⟩,⟨(R u37 Z1934 37),(R Z5250 u79 79),(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨(R Z2810 u51 51),Z6274,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3644,Z7136,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3863,(R Z7408 u82 82),(R u65 Z221 65)⟩,⟨Z1375,Z4646,Z1375,Z1375⟩,⟨Z2183,Z5540,Z2183,Z2183⟩,⟨(R Z3126 u57 57),Z6688,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z522,(R Z4106 u120 120),(R (R (R Z7509 u21 21) u82 82) u85 85),Z522⟩,⟨(R u96 Z1546 96),(R Z4924 u79 79),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2340,Z5745,Z2340,Z2340⟩,⟨Z3318,(R (R Z6822 u21 21) u85 85),Z3318,Z3318⟩⟩,⟨⟨Z735,Z4278,(R (R (R Z7641 u21 21) u85 85) u89 89),Z735⟩,⟨(R (R Z1736 u33 33) u50 50),Z5142,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2648,Z6005,Z2648,Z2648⟩,⟨Z3498,Z7027,Z3498,Z3498⟩⟩,⟨⟨Z1114,Z4478,Z7761,Z1114⟩,⟨(R Z1974 u101 101),(R (R Z5272 u79 79) u100 100),(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨Z2866,(R (R (R Z6401 u21 21) u83 83) u85 85),Z2866,Z2866⟩,⟨Z3675,Z7167,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z267,Z3881,(R (R Z7432 u21 21) u85 85),Z267⟩,⟨(R u32 Z1419 32),Z4688,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2218,Z5579,Z2218,Z2218⟩,⟨(R Z3156 u121 121),(R Z6735 u83 83),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R Z591 u10 10),Z4154,(R Z7538 u82 82),(R Z591 u10 10)⟩,⟨(R u32 Z1578 32),Z4996,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),(R Z5780 u100 100),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3341,Z6874,Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4318,(R (R Z7659 u21 21) u85 85),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1820,Z5178,Z1820,Z1820⟩,⟨(R u113 Z2708 113),Z6074,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3540,Z7076,Z3540,Z3540⟩⟩,⟨⟨Z1173,Z4522,Z1173,Z1173⟩,⟨(R (R Z2025 u101 101) u111 111),(R Z5306 u79 79),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z6457 u21 21) u85 85),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,⟨Z3724,(R (R (R Z7320 u21 21) u83 83) u85 85),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3810,(R Z7351 u89 89),(R u1 Z38 1)⟩,⟨(R u96 Z1232 96),(R (R Z4576 u100 100) u120 120),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5411,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z6492 u21 21) u85 85),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R Z326 u3 3),(R Z4014 u72 72),Z7459,(R Z326 u3 3)⟩,⟨Z1472,Z4732,Z1472,Z1472⟩,⟨(R u48 Z2254 48),(R Z5670 u100 100),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3207,Z6776,Z3207,Z3207⟩⟩,⟨⟨(R Z641 u9 9),(R Z4202 u79 79),(R (R Z7579 u83 83) u89 89),(R Z641 u9 9)⟩,⟨(R u32 Z1636 32),(R Z5067 u79 79),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2411 48),Z5816,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3432,(R Z6961 u83 83),Z3432,Z3432⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4390,(R (R Z7686 u21 21) u85 85),(R (R Z962 u3 3) u51 51)⟩,⟨(R u37 Z1891 37),(R Z5217 u79 79),(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨(R (R Z2782 u114 114) u120 120),Z6159,(R (R Z2782 u114 114) u120 120),(R (R Z2782 u114 114) u120 120)⟩,⟨Z3616,(R (R Z7116 u21 21) u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3847,Z7385,(R Z165 u3 3)⟩,⟨(R Z1333 u10 10),Z4618,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2166 74),(R Z5484 u120 120),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3094,Z6632,Z3094,Z3094⟩⟩,⟨⟨(R u74 Z497 74),Z4062,(R (R Z7495 u82 82) u83 83),(R u74 Z497 74)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z4854 u72 72),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u37 Z2306 37),(R Z5716 u100 100),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨(R Z3260 u111 111),(R (R (R Z6806 u21 21) u83 83) u85 85),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4242 u79 79),(R Z7618 u83 83),(R Z694 u10 10)⟩,⟨(R u96 Z1656 96),Z5113,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2484 112),(R Z5870 u120 120),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3460,(R Z6987 u89 89),Z3460,Z3460⟩⟩,⟨⟨Z1014,(R Z4430 u100 100),(R Z7732 u89 89),Z1014⟩,⟨Z1943,(R (R Z5258 u79 79) u100 100),Z1943,Z1943⟩,⟨Z2829,Z6288,Z2829,Z2829⟩,⟨Z3651,Z7141,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z247,Z3869,(R Z7413 u83 83),Z247⟩,⟨Z1380,(R Z4658 u120 120),Z1380,Z1380⟩,⟨Z2198,(R Z5544 u100 100),Z2198,Z2198⟩,⟨Z3133,Z6708,Z3133,Z3133⟩⟩,⟨⟨(R Z535 u9 9),(R Z4122 u79 79),(R (R Z7513 u82 82) u89 89),(R Z535 u9 9)⟩,⟨(R u96 Z1556 96),(R Z4932 u79 79),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2345 u101 101) u111 111),Z5750,(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,⟨Z3322,(R (R Z6826 u21 21) u85 85),Z3322,Z3322⟩⟩,⟨⟨Z739,Z4288,(R (R Z7646 u21 21) u85 85),Z739⟩,⟨(R (R Z1763 u66 66) u114 114),Z5146,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R (R (R (R Z2675 u100 100) u114 114) u115 115) u120 120),Z6026,(R (R (R (R Z2675 u100 100) u114 114) u115 115) u120 120),(R (R (R (R Z2675 u100 100) u114 114) u115 115) u120 120)⟩,⟨Z3505,(R (R Z7056 u21 21) u85 85),Z3505,Z3505⟩⟩,⟨⟨Z1141,Z4490,Z7768,Z1141⟩,⟨(R u37 Z1988 37),(R Z5280 u79 79),(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2962,(R (R Z6408 u83 83) u89 89),Z2962,Z2962⟩,⟨Z3697,(R (R Z7295 u21 21) u85 85),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z281,Z3885,(R Z7437 u89 89),Z281⟩,⟨(R u32 Z1426 32),(R Z4694 u120 120),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2225,Z5584,Z2225,Z2225⟩,⟨Z3165,Z6739,Z3165,Z3165⟩⟩,⟨⟨Z599,Z4162,(R Z7553 u82 82),Z599⟩,⟨(R u32 Z1582 32),(R Z5014 u100 100),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),(R Z5786 u100 100),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3372,Z6896,Z3372,Z3372⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4334,(R (R Z7670 u21 21) u85 85),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1828,Z5186,Z1828,Z1828⟩,⟨Z2734,Z6092,Z2734,Z2734⟩,⟨Z3557,(R Z7089 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4536,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2030,(R Z5312 u79 79),Z2030,Z2030⟩,⟨Z3005,(R (R Z6466 u21 21) u85 85),Z3005,Z3005⟩,⟨Z3758,(R Z7330 u83 83),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3821,Z7356,(R u1 Z45 1)⟩,⟨(R Z1275 u9 9),(R Z4584 u100 100),(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R (R Z2133 u73 73) u121 121),Z5429,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3073,(R Z6528 u89 89),Z3073,Z3073⟩⟩,⟨⟨(R (R Z349 u67 67) u72 72),(R Z4026 u72 72),Z7473,(R (R Z349 u67 67) u72 72)⟩,⟨Z1482,(R (R Z4751 u72 72) u79 79),Z1482,Z1482⟩,⟨(R u48 Z2261 48),Z5686,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3222,Z6784,Z3222,Z3222⟩⟩,⟨⟨Z653,(R (R Z4214 u79 79) u100 100),(R Z7588 u83 83),Z653⟩,⟨(R u96 Z1644 96),(R Z5071 u79 79),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2461 48),Z5836,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3437,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3437,Z3437⟩⟩,⟨⟨Z992,Z4398,(R Z7694 u89 89),Z992⟩,⟨(R u37 (R Z1896 u33 33) 37),(R Z5233 u79 79),(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨Z2787,Z6168,Z2787,Z2787⟩,⟨Z3620,(R Z7122 u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z3854,Z7395,(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z1360,Z4628,Z1360,Z1360⟩,⟨Z2170,(R Z5503 u120 120),Z2170,Z2170⟩,⟨Z3104,Z6652,Z3104,Z3104⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4078,(R (R Z7500 u82 82) u83 83),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1522 32),(R (R Z4900 u72 72) u120 120),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u37 Z2312 37),Z5723,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6812 u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u74 Z703 74),Z4254,(R Z7630 u83 83),(R u74 Z703 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5131,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),Z5951,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,Z6999,Z3465,Z3465⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4446,Z7739,(R (R Z1036 u82 82) u83 83)⟩,⟨Z1966,(R (R Z5264 u79 79) u120 120),Z1966,Z1966⟩,⟨(R (R Z2836 u115 115) u120 120),(R (R Z6304 u21 21) u85 85),(R (R Z2836 u115 115) u120 120),(R (R Z2836 u115 115) u120 120)⟩,⟨Z3660,Z7156,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z257,Z3873,(R (R (R Z7423 u21 21) u85 85) u89 89),Z257⟩,⟨(R (R Z1407 u83 83) u89 89),Z4666,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2204,(R Z5548 u100 100),Z2204,Z2204⟩,⟨Z3141,(R Z6718 u83 83),Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z4134,(R Z7525 u82 82),(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨(R u96 Z1560 96),Z4938,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),(R Z5760 u100 100),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3326,(R Z6837 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z743,Z4296,(R (R Z7650 u21 21) u85 85),Z743⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5158,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R (R Z2679 u100 100) u115 115) u120 120),(R (R Z6053 u21 21) u85 85),(R (R (R Z2679 u100 100) u115 115) u120 120),(R (R (R Z2679 u100 100) u115 115) u120 120)⟩,⟨Z3514,Z7062,Z3514,Z3514⟩⟩,⟨⟨(R Z1145 u85 85),(R Z4500 u120 120),Z7783,(R Z1145 u85 85)⟩,⟨(R u37 Z1993 37),(R (R Z5288 u79 79) u120 120),(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z6449 u21 21) u85 85) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3704,Z7305,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),(R Z3980 u72 72),(R Z7443 u89 89),(R (R Z294 u66 66) u72 72)⟩,⟨(R u96 Z1440 96),Z4706,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2235,Z5597,Z2235,Z2235⟩,⟨Z3176,Z6744,Z3176,Z3176⟩⟩,⟨⟨Z616,Z4170,(R Z7563 u82 82),Z616⟩,⟨(R u96 Z1603 96),(R Z5020 u100 100),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2388 112),Z5794,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3385,Z6930,Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4346,(R (R Z7674 u21 21) u85 85),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1840,(R Z5194 u79 79),Z1840,Z1840⟩,⟨Z2744,(R (R Z6121 u21 21) u85 85),Z2744,Z2744⟩,⟨Z3564,(R (R Z7096 u83 83) u89 89),Z3564,Z3564⟩⟩,⟨⟨Z1201,Z4546,Z1201,Z1201⟩,⟨(R u48 Z2039 48),(R Z5353 u100 100),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6470 u21 21) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3762,(R (R Z7336 u21 21) u85 85),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3769,(R (R Z7341 u21 21) u85 85),(R u1 Z6 1)⟩,⟨(R u32 Z1212 32),(R Z4560 u100 100),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2048 48),(R Z5375 u100 100),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3032,(R (R Z6480 u21 21) u85 85),Z3032,Z3032⟩⟩,⟨⟨Z300,(R Z3994 u72 72),Z7450,Z300⟩,⟨(R u96 Z1451 96),(R Z4716 u120 120),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2241 u111 111),(R Z5649 u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3184,(R (R Z6767 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z628,Z4185,(R (R (R Z7572 u21 21) u83 83) u85 85),Z628⟩,⟨(R u32 Z1628 32),(R Z5059 u79 79),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2404 48),Z5808,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3395,Z6940,Z3395,Z3395⟩⟩,⟨⟨(R Z906 u50 50),Z4366,(R (R Z7679 u21 21) u85 85),(R Z906 u50 50)⟩,⟨(R u37 Z1875 37),(R Z5199 u79 79),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2755 u50 50),Z6130,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3589,(R (R Z7108 u21 21) u85 85),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z158,Z3828,Z7363,Z158⟩,⟨Z1309,Z4600,Z1309,Z1309⟩,⟨Z2139,Z5459,Z2139,Z2139⟩,⟨Z3081,Z6556,Z3081,Z3081⟩⟩,⟨⟨Z359,(R Z4038 u72 72),Z7485,Z359⟩,⟨(R Z1490 u21 21),(R (R Z4773 u72 72) u79 79),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2281 112),(R Z5704 u120 120),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3235,(R (R Z6795 u82 82) u89 89),Z3235,Z3235⟩⟩,⟨⟨(R (R Z667 u73 73) u79 79),(R Z4226 u79 79),(R Z7599 u83 83),(R (R Z667 u73 73) u79 79)⟩,⟨(R u96 Z1649 96),Z5091,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2477 112),(R Z5859 u120 120),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3447,(R (R Z6977 u21 21) u85 85),Z3447,Z3447⟩⟩,⟨⟨Z998,(R Z4408 u120 120),(R Z7701 u89 89),Z998⟩,⟨(R u37 Z1929 37),(R Z5242 u79 79),(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨Z2802,(R Z6252 u89 89),Z2802,Z2802⟩,⟨Z3639,Z7131,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3860,(R Z7404 u82 82),(R u1 Z205 1)⟩,⟨Z1371,Z4638,Z1371,Z1371⟩,⟨(R u74 Z2180 74),Z5530,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3120,Z6672,Z3120,Z3120⟩⟩,⟨⟨Z512,Z4090,(R (R (R Z7506 u21 21) u82 82) u85 85),Z512⟩,⟨(R u32 Z1533 32),Z4916,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2327,Z5738,Z2327,Z2327⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u74 Z714 74),Z4270,(R (R (R Z7638 u21 21) u85 85) u89 89),(R u74 Z714 74)⟩,⟨Z1727,Z5139,Z1727,Z1727⟩,⟨Z2645,(R (R Z5983 u21 21) u85 85),Z2645,Z2645⟩,⟨Z3493,Z7017,Z3493,Z3493⟩⟩,⟨⟨(R Z1041 u82 82),Z4466,Z7756,(R Z1041 u82 82)⟩,⟨(R Z1971 u101 101),(R (R Z5269 u79 79) u100 100),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2862,(R (R (R Z6356 u21 21) u82 82) u85 85),Z2862,Z2862⟩,⟨Z3668,Z7163,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z263,Z3878,(R (R Z7429 u21 21) u85 85),Z263⟩,⟨Z1413,(R Z4680 u120 120),Z1413,Z1413⟩,⟨Z2212,(R Z5562 u120 120),Z2212,Z2212⟩,⟨(R Z3153 u121 121),Z6732,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z565,Z4148,(R Z7530 u82 82),Z565⟩,⟨(R u32 Z1575 32),(R Z4981 u100 100),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),(R Z5776 u100 100),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3335,Z6870,Z3335,Z3335⟩⟩,⟨⟨Z749,Z4308,(R (R Z7656 u21 21) u85 85),Z749⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),Z5170,(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,⟨(R u49 Z2692 49),Z6062,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3531,(R (R Z7070 u21 21) u85 85),Z3531,Z3531⟩⟩,⟨⟨Z1155,(R Z4513 u100 100),Z1155,Z1155⟩,⟨Z2013,(R (R Z5303 u79 79) u120 120),Z2013,Z2013⟩,⟨Z2991,(R (R Z6454 u21 21) u85 85),Z2991,Z2991⟩,⟨Z3719,(R Z7314 u82 82),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3793,(R Z7346 u89 89),(R u65 Z30 65)⟩,⟨(R u32 Z1219 32),(R Z4568 u100 100),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2083,Z5389,Z2083,Z2083⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z6488 u21 21) u85 85),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z310,(R Z4006 u72 72),Z7455,Z310⟩,⟨(R u96 Z1458 96),Z4722,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2248 48),(R Z5665 u100 100),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3192,Z6772,Z3192,Z3192⟩⟩,⟨⟨Z638,(R Z4194 u79 79),(R (R (R Z7576 u21 21) u83 83) u85 85),Z638⟩,⟨(R u32 Z1633 32),(R (R Z5063 u79 79) u100 100),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2408 48),(R Z5813 u120 120),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3427,(R Z6953 u82 82),Z3427,Z3427⟩⟩,⟨⟨(R Z958 u51 51),(R Z4382 u100 100),(R (R Z7683 u21 21) u85 85),(R Z958 u51 51)⟩,⟨(R u37 Z1885 37),(R Z5211 u79 79),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2769,Z6152,Z2769,Z2769⟩,⟨Z3613,(R (R Z7113 u21 21) u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3832,Z7369,(R Z162 u3 3)⟩,⟨Z1316,Z4610,Z1316,Z1316⟩,⟨(R Z2159 u10 10),Z5476,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3088,Z6579,Z3088,Z3088⟩⟩,⟨⟨Z377,(R Z4054 u79 79),(R (R Z7491 u82 82) u83 83),Z377⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z4812 u72 72),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2302,(R Z5712 u100 100),Z2302,Z2302⟩,⟨Z3252,(R Z6801 u82 82),Z3252,Z3252⟩⟩,⟨⟨Z680,(R Z4234 u79 79),(R Z7604 u83 83),Z680⟩,⟨(R u96 Z1653 96),Z5101,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2481 112),Z5866,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3455,(R (R Z6981 u21 21) u85 85),Z3455,Z3455⟩⟩,⟨⟨Z1005,Z4418,(R Z7721 u89 89),Z1005⟩,⟨Z1937,(R Z5253 u79 79),Z1937,Z1937⟩,⟨(R Z2813 u51 51),Z6278,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3645,Z7138,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3864,(R Z7410 u82 82),(R u65 Z225 65)⟩,⟨Z1376,Z4650,Z1376,Z1376⟩,⟨Z2189,Z5541,Z2189,Z2189⟩,⟨(R Z3128 u57 57),Z6692,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z531,Z4110,(R (R (R Z7510 u21 21) u82 82) u85 85),Z531⟩,⟨(R u96 Z1547 96),(R Z4925 u79 79),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R Z2342 u101 101) u111 111),Z5746,(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,⟨Z3319,(R (R Z6823 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z736,Z4282,(R (R (R Z7642 u21 21) u85 85) u89 89),Z736⟩,⟨(R (R Z1737 u33 33) u50 50),Z5143,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6008,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3500,Z7028,Z3500,Z3500⟩⟩,⟨⟨(R Z1116 u21 21),Z4482,Z7763,(R Z1116 u21 21)⟩,⟨(R Z1975 u101 101),(R (R Z5274 u79 79) u100 100),(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨Z2946,(R (R (R Z6402 u21 21) u83 83) u85 85),Z2946,Z2946⟩,⟨Z3677,Z7168,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z269,Z3882,(R (R Z7433 u21 21) u85 85),Z269⟩,⟨(R u32 Z1420 32),Z4690,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2219,(R Z5581 u120 120),Z2219,Z2219⟩,⟨(R Z3157 u121 121),(R (R Z6736 u21 21) u85 85),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4156,(R Z7547 u82 82),(R u74 Z593 74)⟩,⟨(R u32 Z1579 32),Z5001,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),(R Z5781 u100 100),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3351,Z6876,Z3351,Z3351⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4322,(R (R Z7667 u21 21) u85 85),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1821,(R Z5183 u120 120),Z1821,Z1821⟩,⟨(R u113 Z2712 113),Z6076,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3542,Z7078,Z3542,Z3542⟩⟩,⟨⟨Z1184,Z4526,Z1184,Z1184⟩,⟨(R (R Z2027 u101 101) u111 111),(R (R Z5308 u79 79) u120 120),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z6459 u21 21) u85 85),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,⟨Z3733,(R Z7323 u83 83),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3813,(R Z7352 u89 89),(R u1 Z39 1)⟩,⟨(R u96 Z1238 96),(R Z4577 u100 100),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z5414 u120 120),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3052,(R Z6498 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z342,(R Z4018 u72 72),Z7460,Z342⟩,⟨Z1473,(R (R Z4734 u72 72) u79 79),Z1473,Z1473⟩,⟨(R u48 Z2255 48),(R Z5671 u100 100),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3208,Z6777,Z3208,Z3208⟩⟩,⟨⟨(R Z643 u9 9),(R Z4206 u79 79),(R (R Z7582 u83 83) u89 89),(R Z643 u9 9)⟩,⟨(R u32 Z1638 32),(R Z5068 u79 79),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2456 48),(R Z5828 u120 120),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3433,(R Z6965 u83 83),Z3433,Z3433⟩⟩,⟨⟨Z989,Z4392,(R (R Z7687 u21 21) u85 85),Z989⟩,⟨(R u37 (R Z1892 u33 33) 37),(R (R Z5225 u79 79) u100 100),(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨(R (R Z2783 u114 114) u120 120),Z6160,(R (R Z2783 u114 114) u120 120),(R (R Z2783 u114 114) u120 120)⟩,⟨Z3617,(R (R Z7117 u21 21) u85 85),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3848,Z7386,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u74 Z1349 74),Z4620,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2167,Z5487,Z2167,Z2167⟩,⟨Z3099,Z6640,Z3099,Z3099⟩⟩,⟨⟨(R u74 Z498 74),Z4066,(R (R Z7496 u82 82) u83 83),(R u74 Z498 74)⟩,⟨Z1519,(R Z4875 u72 72),Z1519,Z1519⟩,⟨Z2307,Z5720,Z2307,Z2307⟩,⟨(R Z3261 u111 111),(R (R Z6807 u83 83) u89 89),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z695,(R Z4246 u79 79),(R Z7619 u83 83),Z695⟩,⟨(R u96 Z1657 96),Z5116,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2485 112),(R Z5871 u120 120),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3462,(R Z6990 u89 89),Z3462,Z3462⟩⟩,⟨⟨Z1015,Z4434,Z7736,Z1015⟩,⟨Z1950,(R Z5261 u79 79),Z1950,Z1950⟩,⟨Z2833,Z6290,Z2833,Z2833⟩,⟨Z3654,Z7142,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z249,Z3870,(R Z7416 u83 83),Z249⟩,⟨Z1383,(R Z4660 u120 120),Z1383,Z1383⟩,⟨Z2200,(R Z5545 u100 100),Z2200,Z2200⟩,⟨Z3134,Z6710,Z3134,Z3134⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z4124 u79 79),(R (R Z7516 u82 82) u89 89),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),(R Z4934 u79 79),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2347 u101 101) u111 111),Z5751,(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,⟨Z3323,(R (R Z6827 u21 21) u85 85),Z3323,Z3323⟩⟩,⟨⟨Z740,Z4290,(R (R Z7647 u21 21) u85 85),Z740⟩,⟨Z1765,Z5147,Z1765,Z1765⟩,⟨(R (R (R Z2676 u114 114) u115 115) u120 120),Z6039,(R (R (R Z2676 u114 114) u115 115) u120 120),(R (R (R Z2676 u114 114) u115 115) u120 120)⟩,⟨Z3506,(R Z7057 u89 89),Z3506,Z3506⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4492,Z7780,(R (R Z1142 u82 82) u85 85)⟩,⟨(R u37 Z1989 37),(R (R Z5281 u79 79) u120 120),(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2965,(R Z6425 u83 83),Z2965,Z2965⟩,⟨Z3699,(R Z7296 u89 89),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z282,Z3886,(R Z7440 u89 89),Z282⟩,⟨(R u32 Z1430 32),(R Z4696 u120 120),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2229,Z5585,Z2229,Z2229⟩,⟨Z3166,Z6741,Z3166,Z3166⟩⟩,⟨⟨Z600,Z4164,(R Z7555 u82 82),Z600⟩,⟨(R u96 Z1599 96),(R Z5016 u100 100),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),(R Z5787 u100 100),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3375,Z6897,Z3375,Z3375⟩⟩,⟨⟨Z830,Z4336,(R (R Z7671 u21 21) u85 85),Z830⟩,⟨Z1830,(R Z5189 u120 120),Z1830,Z1830⟩,⟨Z2737,Z6100,Z2737,Z2737⟩,⟨Z3559,(R Z7091 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z4538 u120 120),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2032 48),Z5327,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3006,(R (R Z6467 u21 21) u85 85),Z3006,Z3006⟩,⟨Z3759,(R (R (R Z7332 u21 21) u85 85) u89 89),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3823,Z7357,Z141⟩,⟨(R (R Z1278 u9 9) u57 57),(R Z4586 u100 100),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5430,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3075,Z6536,Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z351 u67 67) u72 72) u79 79),(R Z4028 u72 72),Z7476,(R (R (R Z351 u67 67) u72 72) u79 79)⟩,⟨Z1485,(R Z4757 u72 72),Z1485,Z1485⟩,⟨(R u112 Z2269 112),Z5691,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3223,Z6786,Z3223,Z3223⟩⟩,⟨⟨Z654,(R (R Z4216 u79 79) u100 100),(R Z7590 u83 83),Z654⟩,⟨(R u96 Z1645 96),(R Z5072 u79 79),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2463 48),Z5837,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3439,(R (R Z6972 u21 21) u85 85),Z3439,Z3439⟩⟩,⟨⟨Z993,Z4400,(R Z7695 u89 89),Z993⟩,⟨(R u37 (R Z1897 u33 33) 37),(R Z5235 u79 79),(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨Z2789,(R Z6244 u83 83),Z2789,Z2789⟩,⟨Z3632,(R Z7124 u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z194,Z3855,Z7397,Z194⟩,⟨Z1362,Z4630,Z1362,Z1362⟩,⟨(R u74 Z2171 74),(R Z5505 u120 120),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3105,Z6656,Z3105,Z3105⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4080,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1523 32),(R Z4901 u72 72),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u37 Z2313 37),Z5724,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6813 u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u74 Z704 74),Z4258,(R (R (R Z7633 u21 21) u85 85) u89 89),(R u74 Z704 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5133,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z5956,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3467,Z7000,Z3467,Z3467⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4450,Z7752,(R (R Z1037 u82 82) u83 83)⟩,⟨Z1967,(R Z5265 u79 79),Z1967,Z1967⟩,⟨(R (R Z2838 u115 115) u120 120),Z6348,(R (R Z2838 u115 115) u120 120),(R (R Z2838 u115 115) u120 120)⟩,⟨Z3661,Z7158,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z258,Z3874,(R (R Z7424 u21 21) u85 85),Z258⟩,⟨(R (R Z1408 u83 83) u89 89),Z4668,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2205,(R Z5550 u100 100),Z2205,Z2205⟩,⟨Z3145,(R (R Z6719 u21 21) u85 85),Z3145,Z3145⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z4136,(R Z7526 u82 82),(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨(R u96 Z1561 96),(R Z4942 u100 100),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),(R (R Z5764 u100 100) u120 120),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3327,Z6842,Z3327,Z3327⟩⟩,⟨⟨Z745,(R Z4298 u120 120),(R (R Z7651 u21 21) u85 85),Z745⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z5161 u120 120),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2681,(R (R Z6054 u21 21) u85 85),Z2681,Z2681⟩,⟨Z3515,Z7063,Z3515,Z3515⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4502,Z7785,(R (R Z1146 u82 82) u85 85)⟩,⟨Z1996,(R Z5290 u79 79),Z1996,Z1996⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z6450 u21 21) u85 85) u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3706,(R (R Z7307 u82 82) u83 83),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),(R (R Z3982 u72 72) u79 79),Z7444,(R (R Z295 u66 66) u72 72)⟩,⟨(R u96 Z1444 96),(R Z4709 u120 120),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2236 u111 111),Z5603,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3179,Z6745,Z3179,Z3179⟩⟩,⟨⟨Z618,Z4172,(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),Z618⟩,⟨(R u96 Z1605 96),Z5028,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2389 112),Z5795,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3388,(R Z6932 u82 82),Z3388,Z3388⟩⟩,⟨⟨Z894,Z4350,(R (R Z7675 u21 21) u85 85),Z894⟩,⟨Z1843,(R Z5195 u79 79),Z1843,Z1843⟩,⟨Z2748,(R (R Z6122 u21 21) u85 85),Z2748,Z2748⟩,⟨Z3566,(R Z7097 u83 83),Z3566,Z3566⟩⟩,⟨⟨(R u32 Z1203 32),Z4550,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2041 48),Z5361,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6472 u21 21) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3763,(R (R Z7337 u21 21) u85 85),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3771,(R (R Z7342 u21 21) u85 85),(R u1 Z13 1)⟩,⟨(R u32 Z1215 32),(R Z4562 u100 100),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),(R Z5376 u100 100),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3035,(R (R Z6481 u21 21) u85 85),Z3035,Z3035⟩⟩,⟨⟨Z302,(R Z3996 u72 72),Z7451,Z302⟩,⟨(R u96 Z1452 96),(R Z4718 u120 120),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2242,(R Z5653 u100 100),Z2242,Z2242⟩,⟨Z3189,(R Z6768 u89 89),Z3189,Z3189⟩⟩,⟨⟨Z632,Z4186,(R (R (R Z7573 u21 21) u83 83) u85 85),Z632⟩,⟨(R u32 Z1629 32),(R Z5060 u79 79),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2405 48),Z5809,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3397,(R (R Z6946 u82 82) u83 83),Z3397,Z3397⟩⟩,⟨⟨(R Z907 u50 50),Z4370,(R (R Z7680 u21 21) u85 85),(R Z907 u50 50)⟩,⟨(R u37 Z1879 37),(R Z5201 u79 79),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2756 u50 50),Z6132,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3591,(R (R Z7109 u21 21) u85 85),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z159,Z3829,Z7364,Z159⟩,⟨Z1311,Z4602,Z1311,Z1311⟩,⟨Z2141,(R Z5464 u100 100),Z2141,Z2141⟩,⟨Z3082,Z6564,Z3082,Z3082⟩⟩,⟨⟨Z360,(R Z4042 u72 72),Z7487,Z360⟩,⟨Z1502,(R (R Z4779 u72 72) u79 79),Z1502,Z1502⟩,⟨(R u112 Z2287 112),Z5706,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3236,(R Z6796 u82 82),Z3236,Z3236⟩⟩,⟨⟨(R Z669 u73 73),(R Z4228 u79 79),(R Z7601 u83 83),(R Z669 u73 73)⟩,⟨(R u96 Z1650 96),Z5093,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2478 112),(R Z5863 u120 120),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3451,(R (R Z6978 u21 21) u85 85),Z3451,Z3451⟩⟩,⟨⟨Z999,Z4410,(R Z7703 u89 89),Z999⟩,⟨(R u37 Z1930 37),(R Z5247 u79 79),(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨Z2803,Z6270,Z2803,Z2803⟩,⟨Z3641,Z7132,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3861,(R Z7406 u82 82),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1373,Z4642,Z1373,Z1373⟩,⟨(R u74 Z2181 74),Z5531,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3121,Z6680,Z3121,Z3121⟩⟩,⟨⟨Z518,Z4098,(R (R (R Z7507 u21 21) u82 82) u85 85),Z518⟩,⟨(R u32 Z1534 32),Z4920,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2328,(R Z5743 u120 120),Z2328,Z2328⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6819 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u74 Z715 74),(R Z4274 u100 100),(R (R (R Z7639 u21 21) u85 85) u89 89),(R u74 Z715 74)⟩,⟨Z1730,Z5140,Z1730,Z1730⟩,⟨Z2646,Z5992,Z2646,Z2646⟩,⟨Z3495,Z7022,Z3495,Z3495⟩⟩,⟨⟨Z1095,Z4470,Z7757,Z1095⟩,⟨(R Z1972 u101 101),(R (R Z5270 u79 79) u100 100),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2864,(R Z6377 u82 82),Z2864,Z2864⟩,⟨Z3670,Z7164,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z264,Z3879,(R (R Z7430 u21 21) u85 85),Z264⟩,⟨(R u32 Z1414 32),Z4682,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2214,Z5563,Z2214,Z2214⟩,⟨(R Z3154 u121 121),Z6733,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R Z588 u10 10),(R Z4150 u100 100),(R Z7533 u82 82),(R Z588 u10 10)⟩,⟨(R u32 Z1576 32),Z4985,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),(R Z5777 u100 100),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3337,Z6871,Z3337,Z3337⟩⟩,⟨⟨Z777,Z4310,(R (R Z7657 u21 21) u85 85),Z777⟩,⟨(R (R Z1817 u67 67) u115 115),Z5173,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u49 (R u37 Z2693 37) 49),Z6064,(R u49 (R u37 Z2693 37) 49),(R u49 (R u37 Z2693 37) 49)⟩,⟨Z3533,Z7073,Z3533,Z3533⟩⟩,⟨⟨Z1167,(R Z4514 u100 100),Z1167,Z1167⟩,⟨Z2022,(R Z5304 u79 79),Z2022,Z2022⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z6455 u21 21) u85 85),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,⟨Z3721,(R Z7316 u82 82),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3794,(R Z7349 u89 89),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u32 Z1221 32),(R Z4570 u100 100),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2084,Z5402,Z2084,Z2084⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z6489 u21 21) u85 85),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z320,(R (R Z4010 u72 72) u100 100),Z7456,Z320⟩,⟨Z1463,Z4726,Z1463,Z1463⟩,⟨(R u48 Z2249 48),(R Z5666 u100 100),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3201,Z6773,Z3201,Z3201⟩⟩,⟨⟨(R Z639 u9 9),(R Z4196 u79 79),(R (R (R Z7577 u21 21) u83 83) u85 85),(R Z639 u9 9)⟩,⟨(R u32 Z1634 32),(R Z5064 u79 79),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2409 48),Z5814,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3428,(R Z6954 u82 82),Z3428,Z3428⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R Z4384 u100 100),(R (R Z7684 u21 21) u85 85),(R (R Z959 u3 3) u51 51)⟩,⟨(R u37 Z1886 37),(R (R Z5212 u79 79) u100 100),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2780,Z6155,Z2780,Z2780⟩,⟨Z3614,(R (R Z7114 u21 21) u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3842,Z7381,(R Z163 u3 3)⟩,⟨(R Z1328 u10 10),Z4614,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2162 u10 10),Z5478,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3092,Z6580,Z3092,Z3092⟩⟩,⟨⟨Z378,(R Z4056 u79 79),(R (R Z7492 u82 82) u83 83),Z378⟩,⟨(R Z1516 u85 85),(R Z4847 u72 72),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u37 Z2304 37),(R Z5714 u100 100),(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨Z3255,(R Z6802 u82 82),Z3255,Z3255⟩⟩,⟨⟨(R Z692 u10 10),(R Z4236 u79 79),(R Z7616 u83 83),(R Z692 u10 10)⟩,⟨(R u96 Z1654 96),Z5104,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2482 112),Z5867,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3456,(R Z6982 u89 89),Z3456,Z3456⟩⟩,⟨⟨Z1008,Z4422,(R Z7727 u89 89),Z1008⟩,⟨Z1941,(R Z5256 u79 79),Z1941,Z1941⟩,⟨Z2827,Z6282,Z2827,Z2827⟩,⟨Z3647,Z7139,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3866,(R (R (R Z7411 u21 21) u83 83) u85 85),(R u65 Z231 65)⟩,⟨Z1378,Z4652,Z1378,Z1378⟩,⟨Z2191,(R Z5542 u100 100),Z2191,Z2191⟩,⟨(R Z3130 u57 57),Z6696,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4114,(R (R (R Z7511 u21 21) u82 82) u85 85),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),(R Z4926 u79 79),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2343 u101 101) u111 111),(R Z5748 u120 120),(R (R Z2343 u101 101) u111 111),(R (R Z2343 u101 101) u111 111)⟩,⟨Z3320,(R (R Z6824 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨Z737,Z4284,(R (R Z7643 u21 21) u85 85),Z737⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),(R Z5144 u120 120),(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6012,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3501,Z7030,Z3501,Z3501⟩⟩,⟨⟨(R Z1119 u21 21),Z4484,Z7764,(R Z1119 u21 21)⟩,⟨Z1976,(R (R Z5275 u79 79) u100 100),Z1976,Z1976⟩,⟨Z2958,(R (R (R Z6403 u21 21) u83 83) u85 85),Z2958,Z2958⟩,⟨Z3680,Z7169,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z270,Z3883,(R Z7434 u89 89),Z270⟩,⟨(R u32 Z1424 32),Z4692,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2223,(R Z5582 u120 120),Z2223,Z2223⟩,⟨Z3158,(R Z6737 u89 89),Z3158,Z3158⟩⟩,⟨⟨(R u74 Z594 74),Z4158,(R Z7548 u82 82),(R u74 Z594 74)⟩,⟨(R u32 Z1580 32),(R Z5002 u100 100),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),(R Z5782 u100 100),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3352,Z6878,Z3352,Z3352⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4326,(R (R Z7668 u21 21) u85 85),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1822,Z5184,Z1822,Z1822⟩,⟨(R u113 Z2718 113),Z6080,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3553,(R (R Z7082 u82 82) u83 83),Z3553,Z3553⟩⟩,⟨⟨Z1194,Z4530,Z1194,Z1194⟩,⟨(R Z2028 u111 111),(R (R Z5309 u79 79) u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2998 u114 114),(R (R Z6460 u21 21) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z3737,(R Z7325 u83 83),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3817,Z7353,(R u1 Z41 1)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z4578 u100 100),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5423,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3054,(R Z6499 u89 89),Z3054,Z3054⟩⟩,⟨⟨(R (R (R Z347 u67 67) u72 72) u79 79),(R Z4020 u72 72),Z7469,(R (R (R Z347 u67 67) u72 72) u79 79)⟩,⟨Z1476,(R Z4738 u72 72),Z1476,Z1476⟩,⟨(R u48 Z2259 48),Z5679,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3210,(R (R Z6781 u21 21) u85 85),Z3210,Z3210⟩⟩,⟨⟨(R Z644 u9 9),(R Z4210 u79 79),(R (R Z7584 u83 83) u89 89),(R Z644 u9 9)⟩,⟨(R u32 Z1642 32),(R (R Z5069 u79 79) u120 120),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2457 48),(R Z5832 u120 120),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3434,(R Z6966 u83 83),Z3434,Z3434⟩⟩,⟨⟨Z990,Z4394,(R Z7688 u89 89),Z990⟩,⟨(R u37 (R Z1893 u33 33) 37),(R Z5227 u79 79),(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R Z2785 u114 114),Z6163,(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3618,(R Z7118 u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3849,Z7388,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u74 Z1352 74),Z4622,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2168,(R Z5499 u120 120),Z2168,Z2168⟩,⟨Z3101,Z6648,Z3101,Z3101⟩⟩,⟨⟨(R u74 Z501 74),Z4070,(R (R Z7497 u82 82) u83 83),(R u74 Z501 74)⟩,⟨(R u32 Z1520 32),(R (R Z4879 u72 72) u120 120),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u37 Z2310 37),(R Z5721 u120 120),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨(R Z3262 u111 111),(R Z6808 u83 83),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R Z697 u10 10),(R Z4248 u79 79),(R Z7621 u83 83),(R Z697 u10 10)⟩,⟨(R u96 Z1658 96),Z5122,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 (R Z2487 u111 111) 112),Z5872,(R u112 (R Z2487 u111 111) 112),(R u112 (R Z2487 u111 111) 112)⟩,⟨Z3463,Z6996,Z3463,Z3463⟩⟩,⟨⟨Z1034,Z4438,Z7737,Z1034⟩,⟨Z1962,(R Z5262 u79 79),Z1962,Z1962⟩,⟨(R (R Z2834 u115 115) u120 120),(R (R Z6301 u21 21) u85 85),(R (R Z2834 u115 115) u120 120),(R (R Z2834 u115 115) u120 120)⟩,⟨Z3656,Z7143,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z250,Z3871,(R Z7421 u83 83),Z250⟩,⟨Z1385,Z4662,Z1385,Z1385⟩,⟨Z2202,(R Z5546 u100 100),Z2202,Z2202⟩,⟨Z3135,Z6712,Z3135,Z3135⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4126,(R (R Z7520 u82 82) u89 89),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),(R Z4935 u79 79),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2348,(R (R Z5757 u100 100) u120 120),Z2348,Z2348⟩,⟨Z3324,(R (R Z6828 u21 21) u85 85),Z3324,Z3324⟩⟩,⟨⟨Z741,Z4292,(R (R Z7648 u21 21) u85 85),Z741⟩,⟨Z1770,(R Z5152 u100 100),Z1770,Z1770⟩,⟨(R (R (R (R Z2677 u100 100) u114 114) u115 115) u120 120),Z6044,(R (R (R (R Z2677 u100 100) u114 114) u115 115) u120 120),(R (R (R (R Z2677 u100 100) u114 114) u115 115) u120 120)⟩,⟨Z3509,Z7058,Z3509,Z3509⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4494,Z7781,(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1990 37),(R Z5283 u79 79),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6444 u83 83),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3701,Z7297,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z283,(R Z3974 u72 72),(R Z7441 u89 89),Z283⟩,⟨(R u32 Z1431 32),Z4698,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2230,(R Z5588 u100 100),Z2230,Z2230⟩,⟨Z3167,Z6742,Z3167,Z3167⟩⟩,⟨⟨(R u74 Z605 74),Z4166,(R Z7559 u82 82),(R u74 Z605 74)⟩,⟨(R u96 Z1600 96),(R Z5018 u100 100),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),(R Z5788 u100 100),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3378,Z6917,Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4338,(R (R Z7672 u21 21) u85 85),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1832,Z5192,Z1832,Z1832⟩,⟨Z2742,(R Z6115 u82 82),Z2742,Z2742⟩,⟨Z3560,(R Z7092 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R Z1198 u85 85),(R Z4540 u120 120),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2035 48),(R Z5330 u100 100),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3009,(R (R Z6468 u21 21) u85 85),Z3009,Z3009⟩,⟨Z3760,(R (R Z7333 u21 21) u85 85),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3825,Z7358,Z152⟩,⟨(R (R Z1279 u9 9) u57 57),Z4590,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5442,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3077,Z6548,Z3077,Z3077⟩⟩,⟨⟨(R (R Z352 u67 67) u79 79),(R Z4030 u72 72),Z7480,(R (R Z352 u67 67) u79 79)⟩,⟨(R Z1487 u21 21),(R Z4763 u72 72),(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2274 112),Z5692,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3228,Z6787,Z3228,Z3228⟩⟩,⟨⟨Z664,(R Z4218 u79 79),(R Z7591 u83 83),Z664⟩,⟨(R u96 Z1646 96),Z5074,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2466 48),(R Z5848 u120 120),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3443,(R (R Z6973 u21 21) u85 85),Z3443,Z3443⟩⟩,⟨⟨Z995,Z4402,(R Z7696 u89 89),Z995⟩,⟨Z1924,(R Z5236 u79 79),Z1924,Z1924⟩,⟨Z2795,(R (R Z6245 u21 21) u85 85),Z2795,Z2795⟩,⟨Z3633,(R Z7126 u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3856,(R (R (R Z7399 u21 21) u82 82) u85 85),(R u1 Z195 1)⟩,⟨Z1363,(R Z4633 u120 120),Z1363,Z1363⟩,⟨(R u74 Z2172 74),Z5506,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3108,Z6664,Z3108,Z3108⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R Z4082 u100 100),(R (R (R Z7502 u21 21) u82 82) u85 85),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1530 32),(R Z4904 u79 79),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2314,Z5727,Z2314,Z2314⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6814 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z705,Z4260,(R (R (R Z7634 u21 21) u85 85) u89 89),Z705⟩,⟨Z1712,Z5136,Z1712,Z1712⟩,⟨(R u113 Z2520 113),(R Z5977 u83 83),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3488,Z7003,Z3488,Z3488⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R Z4454 u120 120),Z7753,(R (R Z1038 u82 82) u83 83)⟩,⟨Z1968,(R Z5266 u79 79),Z1968,Z1968⟩,⟨(R Z2839 u115 115),(R (R (R Z6353 u21 21) u82 82) u85 85),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3663,Z7159,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z259,Z3875,(R (R Z7425 u21 21) u85 85),Z259⟩,⟨(R Z1409 u89 89),Z4670,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2208,(R Z5555 u120 120),Z2208,Z2208⟩,⟨Z3147,Z6721,Z3147,Z3147⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4138,(R Z7527 u82 82),(R (R Z562 u67 67) u73 73)⟩,⟨Z1572,Z4965,Z1572,Z1572⟩,⟨(R u48 Z2352 48),(R Z5767 u100 100),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3328,Z6843,Z3328,Z3328⟩⟩,⟨⟨Z746,(R Z4300 u120 120),(R (R Z7653 u21 21) u85 85),Z746⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5163,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2682 49),(R (R Z6055 u21 21) u85 85),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3527,Z7064,Z3527,Z3527⟩⟩,⟨⟨(R Z1147 u82 82),Z4506,Z7795,(R Z1147 u82 82)⟩,⟨Z2002,(R Z5291 u79 79),Z2002,Z2002⟩,⟨Z2984,(R (R (R Z6451 u21 21) u85 85) u89 89),Z2984,Z2984⟩,⟨Z3708,(R (R (R Z7308 u21 21) u82 82) u85 85),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),(R Z3986 u72 72),Z7446,(R (R Z296 u66 66) u72 72)⟩,⟨(R u96 Z1445 96),(R Z4710 u120 120),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2237 u111 111),(R Z5610 u100 100),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3180,Z6746,Z3180,Z3180⟩⟩,⟨⟨Z621,(R Z4174 u120 120),(R (R (R Z7568 u21 21) u83 83) u85 85),Z621⟩,⟨(R u96 Z1607 96),(R Z5053 u120 120),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2390 112),Z5800,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3392,(R (R Z6934 u21 21) u85 85),Z3392,Z3392⟩⟩,⟨⟨Z895,(R Z4354 u120 120),(R (R Z7676 u21 21) u85 85),Z895⟩,⟨Z1844,(R Z5196 u79 79),Z1844,Z1844⟩,⟨Z2749,(R (R Z6123 u21 21) u85 85),Z2749,Z2749⟩,⟨Z3572,(R Z7101 u83 83),Z3572,Z3572⟩⟩,⟨⟨(R u32 Z1206 32),(R Z4554 u100 100),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2044 48),Z5368,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6474 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3764,(R (R Z7338 u21 21) u85 85),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3773,(R Z7343 u89 89),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨(R u32 Z1216 32),(R Z4564 u100 100),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),(R Z5379 u100 100),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3044,(R (R Z6484 u21 21) u85 85),Z3044,Z3044⟩⟩,⟨⟨Z308,(R Z3998 u72 72),Z7452,Z308⟩,⟨(R u96 Z1456 96),(R Z4720 u120 120),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),Z5658,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3190,Z6769,Z3190,Z3190⟩⟩,⟨⟨Z633,Z4188,(R (R (R Z7574 u21 21) u83 83) u85 85),Z633⟩,⟨(R u32 Z1631 32),(R Z5061 u79 79),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2406 48),Z5810,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3399,(R (R (R Z6947 u21 21) u82 82) u85 85),Z3399,Z3399⟩⟩,⟨⟨(R Z908 u50 50),Z4374,(R (R Z7681 u21 21) u85 85),(R Z908 u50 50)⟩,⟨(R u37 Z1880 37),(R Z5203 u79 79),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2757 u50 50),Z6135,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3594,(R (R Z7111 u21 21) u85 85),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z160,Z3830,Z7367,Z160⟩,⟨Z1312,(R Z4605 u120 120),Z1312,Z1312⟩,⟨Z2144,(R Z5472 u100 100),Z2144,Z2144⟩,⟨Z3086,Z6568,Z3086,Z3086⟩⟩,⟨⟨Z372,(R Z4044 u72 72),(R (R (R (R Z7489 u21 21) u82 82) u83 83) u85 85),Z372⟩,⟨Z1508,(R (R Z4782 u72 72) u79 79),Z1508,Z1508⟩,⟨(R Z2292 u100 100),Z5707,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3248,(R Z6797 u82 82),Z3248,Z3248⟩⟩,⟨⟨(R (R Z670 u73 73) u79 79),(R Z4230 u79 79),(R Z7602 u83 83),(R (R Z670 u73 73) u79 79)⟩,⟨(R u96 Z1651 96),Z5097,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2479 112),(R Z5864 u120 120),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3452,(R (R Z6979 u21 21) u85 85),Z3452,Z3452⟩⟩,⟨⟨Z1002,Z4414,(R Z7714 u89 89),Z1002⟩,⟨(R u37 Z1931 37),(R (R Z5248 u79 79) u100 100),(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2807,Z6272,Z2807,Z2807⟩,⟨Z3642,Z7133,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3862,(R Z7407 u82 82),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1374,Z4644,Z1374,Z1374⟩,⟨(R u74 Z2182 74),Z5537,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3125,Z6686,Z3125,Z3125⟩⟩,⟨⟨Z519,Z4102,(R (R (R Z7508 u21 21) u82 82) u85 85),Z519⟩,⟨(R u32 Z1535 32),(R Z4921 u79 79),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2331,Z5744,Z2331,Z2331⟩,⟨Z3317,(R (R Z6820 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨Z721,(R Z4276 u100 100),(R (R (R Z7640 u21 21) u85 85) u89 89),Z721⟩,⟨(R (R Z1735 u33 33) u50 50),Z5141,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2647,Z5996,Z2647,Z2647⟩,⟨Z3496,Z7023,Z3496,Z3496⟩⟩,⟨⟨Z1107,(R Z4474 u100 100),Z7759,Z1107⟩,⟨(R Z1973 u101 101),(R (R Z5271 u79 79) u100 100),(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨Z2865,(R Z6399 u82 82),Z2865,Z2865⟩,⟨Z3672,Z7165,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z266,Z3880,(R (R Z7431 u21 21) u85 85),Z266⟩,⟨(R u32 Z1418 32),Z4686,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2217,Z5571,Z2217,Z2217⟩,⟨Z3155,(R Z6734 u82 82),Z3155,Z3155⟩⟩,⟨⟨Z590,(R Z4152 u100 100),(R Z7537 u82 82),Z590⟩,⟨(R u32 Z1577 32),(R Z4992 u100 100),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),(R Z5778 u100 100),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3339,Z6872,Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4314,(R (R Z7658 u21 21) u85 85),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1819,Z5176,Z1819,Z1819⟩,⟨(R u49 (R u37 Z2698 37) 49),Z6068,(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,⟨Z3536,Z7075,Z3536,Z3536⟩⟩,⟨⟨(R Z1172 u21 21),Z4518,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R (R Z2024 u101 101) u111 111),(R Z5305 u79 79),(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z6456 u21 21) u85 85),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,⟨Z3722,(R Z7318 u82 82),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3799,(R Z7350 u89 89),(R u1 Z36 1)⟩,⟨(R u96 Z1229 96),(R (R Z4574 u100 100) u120 120),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5410,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3050 u115 115),(R (R Z6490 u21 21) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z322 u3 3),(R (R Z4012 u72 72) u100 100),Z7458,(R Z322 u3 3)⟩,⟨Z1466,Z4730,Z1466,Z1466⟩,⟨(R u48 Z2253 48),(R Z5669 u100 100),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3205,Z6774,Z3205,Z3205⟩⟩,⟨⟨(R Z640 u9 9),(R Z4198 u79 79),(R (R Z7578 u83 83) u89 89),(R Z640 u9 9)⟩,⟨(R u32 Z1635 32),(R Z5066 u79 79),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2410 48),Z5815,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3430,(R (R (R Z6959 u21 21) u83 83) u85 85),Z3430,Z3430⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4386,(R (R Z7685 u21 21) u85 85),(R (R Z960 u3 3) u51 51)⟩,⟨(R u37 Z1887 37),(R Z5213 u79 79),(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R (R Z2781 u114 114) u120 120),Z6156,(R (R Z2781 u114 114) u120 120),(R (R Z2781 u114 114) u120 120)⟩,⟨Z3615,(R (R Z7115 u21 21) u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3843,Z7384,(R Z164 u3 3)⟩,⟨(R Z1330 u10 10),Z4616,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2164,Z5480,Z2164,Z2164⟩,⟨Z3093,Z6585,Z3093,Z3093⟩⟩,⟨⟨Z379,Z4058,(R (R Z7494 u82 82) u83 83),Z379⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z4848 u72 72),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2305,(R Z5715 u100 100),Z2305,Z2305⟩,⟨(R Z3258 u111 111),(R Z6804 u82 82),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z693 u10 10),(R (R Z4238 u79 79) u120 120),(R Z7617 u83 83),(R Z693 u10 10)⟩,⟨(R u96 Z1655 96),Z5110,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2483 112),(R Z5869 u120 120),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3458,(R Z6983 u89 89),Z3458,Z3458⟩⟩,⟨⟨Z1011,Z4426,(R Z7730 u89 89),Z1011⟩,⟨Z1942,(R Z5257 u79 79),Z1942,Z1942⟩,⟨Z2828,Z6284,Z2828,Z2828⟩,⟨Z3649,Z7140,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z3868,(R (R Z7412 u83 83) u89 89),(R (R Z244 u85 85) u101 101)⟩,⟨Z1379,Z4654,Z1379,Z1379⟩,⟨Z2193,(R Z5543 u100 100),Z2193,Z2193⟩,⟨(R Z3131 u57 57),Z6704,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4118,(R (R Z7512 u82 82) u89 89),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),(R (R Z4927 u79 79) u100 100),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2344 u111 111),(R Z5749 u120 120),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3321,(R (R Z6825 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨Z738,Z4286,(R (R Z7645 u21 21) u85 85),Z738⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),Z5145,(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6020,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3503,Z7053,Z3503,Z3503⟩⟩,⟨⟨Z1137,Z4486,Z7766,Z1137⟩,⟨Z1977,(R (R Z5276 u79 79) u100 100),Z1977,Z1977⟩,⟨Z2959,(R (R (R Z6404 u21 21) u83 83) u85 85),Z2959,Z2959⟩,⟨Z3684,(R Z7294 u83 83),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z272,Z3884,(R Z7435 u89 89),Z272⟩,⟨(R u32 Z1425 32),(R Z4693 u120 120),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2224,(R Z5583 u120 120),Z2224,Z2224⟩,⟨Z3163,Z6738,Z3163,Z3163⟩⟩,⟨⟨(R u74 Z595 74),Z4160,(R Z7551 u82 82),(R u74 Z595 74)⟩,⟨(R u32 Z1581 32),Z5007,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2377 112),(R (R Z5785 u100 100) u120 120),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3357,(R (R Z6889 u21 21) u85 85),Z3357,Z3357⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z4330 u100 100),(R (R Z7669 u21 21) u85 85),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1826,Z5185,Z1826,Z1826⟩,⟨(R (R Z2731 u85 85) u101 101),Z6084,(R (R Z2731 u85 85) u101 101),(R (R Z2731 u85 85) u101 101)⟩,⟨Z3555,(R (R (R Z7083 u21 21) u82 82) u85 85),Z3555,Z3555⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4534,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z2029 u101 101) u111 111),(R Z5310 u79 79),(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨Z2999,(R (R Z6465 u21 21) u85 85),Z2999,Z2999⟩,⟨Z3756,(R Z7326 u83 83),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3820,Z7355,(R u1 Z42 1)⟩,⟨Z1255,(R Z4582 u100 100),Z1255,Z1255⟩,⟨Z2110,(R Z5427 u120 120),Z2110,Z2110⟩,⟨Z3068,(R Z6508 u89 89),Z3068,Z3068⟩⟩,⟨⟨(R (R (R Z348 u67 67) u72 72) u79 79),(R Z4022 u72 72),Z7471,(R (R (R Z348 u67 67) u72 72) u79 79)⟩,⟨Z1478,(R Z4750 u72 72),Z1478,Z1478⟩,⟨(R u48 Z2260 48),Z5685,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3211,Z6783,Z3211,Z3211⟩⟩,⟨⟨Z652,(R Z4212 u79 79),(R (R Z7585 u83 83) u89 89),Z652⟩,⟨(R u96 Z1643 96),(R Z5070 u79 79),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2458 48),(R Z5833 u120 120),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3436,(R Z6969 u83 83),Z3436,Z3436⟩⟩,⟨⟨Z991,Z4396,(R Z7691 u89 89),Z991⟩,⟨(R u37 (R Z1894 u33 33) 37),(R Z5230 u79 79),(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨(R (R Z2786 u114 114) u120 120),Z6164,(R (R Z2786 u114 114) u120 120),(R (R Z2786 u114 114) u120 120)⟩,⟨Z3619,(R Z7119 u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3852,Z7392,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4626,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u74 Z2169 74),Z5501,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3103,Z6650,Z3103,Z3103⟩⟩,⟨⟨(R u74 Z504 74),Z4074,(R (R Z7498 u82 82) u83 83),(R u74 Z504 74)⟩,⟨(R u32 Z1521 32),(R (R Z4899 u72 72) u120 120),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2311,Z5722,Z2311,Z2311⟩,⟨Z3264,(R Z6809 u83 83),Z3264,Z3264⟩⟩,⟨⟨(R u74 Z702 74),(R Z4250 u79 79),(R Z7627 u83 83),(R u74 Z702 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5127,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z5943,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3464,Z6998,Z3464,Z3464⟩⟩,⟨⟨Z1035,Z4442,Z7738,Z1035⟩,⟨Z1963,(R Z5263 u79 79),Z1963,Z1963⟩,⟨(R (R Z2835 u115 115) u120 120),(R (R Z6302 u21 21) u85 85),(R (R Z2835 u115 115) u120 120),(R (R Z2835 u115 115) u120 120)⟩,⟨Z3658,Z7154,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z255,Z3872,(R Z7422 u83 83),Z255⟩,⟨Z1405,Z4664,Z1405,Z1405⟩,⟨Z2203,(R (R Z5547 u100 100) u120 120),Z2203,Z2203⟩,⟨Z3139,(R Z6717 u82 82),Z3139,Z3139⟩⟩,⟨⟨Z548,Z4130,(R Z7522 u82 82),Z548⟩,⟨(R u96 Z1559 96),(R Z4936 u79 79),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),(R Z5759 u100 100),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3325,(R Z6833 u89 89),Z3325,Z3325⟩⟩,⟨⟨Z742,Z4294,(R (R Z7649 u21 21) u85 85),Z742⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z5156 u100 100),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R (R Z2678 u100 100) u114 114) u115 115),(R Z6046 u82 82),(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R (R Z2678 u100 100) u114 114) u115 115)⟩,⟨Z3510,Z7059,Z3510,Z3510⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z4498 u120 120),Z7782,(R (R Z1144 u82 82) u85 85)⟩,⟨(R u37 Z1992 37),(R Z5287 u79 79),(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6446 u83 83),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3703,Z7298,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z293,(R Z3978 u72 72),(R Z7442 u89 89),Z293⟩,⟨(R u32 Z1432 32),Z4702,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2231,Z5592,Z2231,Z2231⟩,⟨Z3175,Z6743,Z3175,Z3175⟩⟩,⟨⟨(R u74 Z606 74),Z4168,(R Z7561 u82 82),(R u74 Z606 74)⟩,⟨(R u96 Z1602 96),(R Z5019 u100 100),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2387 112),(R Z5792 u120 120),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3384,(R (R Z6920 u21 21) u85 85),Z3384,Z3384⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4342,(R (R Z7673 u21 21) u85 85),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1834,(R Z5193 u79 79),Z1834,Z1834⟩,⟨Z2743,(R Z6120 u83 83),Z2743,Z2743⟩,⟨Z3561,(R (R (R Z7095 u21 21) u83 83) u85 85),Z3561,Z3561⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z4542,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2038 48),Z5337,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3018,(R (R Z6469 u21 21) u85 85),Z3018,Z3018⟩,⟨Z3761,(R (R Z7334 u21 21) u85 85),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3826,Z7359,Z153⟩,⟨(R (R Z1280 u9 9) u57 57),Z4594,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2136,Z5453,Z2136,Z2136⟩,⟨Z3078,Z6549,Z3078,Z3078⟩⟩,⟨⟨Z354,(R (R Z4034 u72 72) u120 120),Z7482,Z354⟩,⟨(R Z1488 u21 21),(R Z4767 u72 72),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2275 112),Z5701,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3233,(R (R Z6793 u82 82) u83 83),Z3233,Z3233⟩⟩,⟨⟨(R (R Z665 u73 73) u79 79),(R Z4220 u79 79),(R Z7595 u83 83),(R (R Z665 u73 73) u79 79)⟩,⟨(R u96 Z1647 96),(R Z5078 u100 100),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2467 48),(R Z5849 u120 120),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3445,(R (R Z6975 u21 21) u85 85),Z3445,Z3445⟩⟩,⟨⟨Z996,Z4404,(R Z7698 u89 89),Z996⟩,⟨(R u37 Z1925 37),(R (R Z5237 u79 79) u100 100),(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z2796,(R (R Z6246 u21 21) u85 85),Z2796,Z2796⟩,⟨Z3635,(R Z7127 u89 89),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3858,(R Z7401 u82 82),(R u1 Z199 1)⟩,⟨Z1368,(R Z4634 u120 120),Z1368,Z1368⟩,⟨(R u74 Z2177 74),Z5508,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3109,Z6668,Z3109,Z3109⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z4084 u100 100),(R (R (R Z7503 u21 21) u82 82) u85 85),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1531 32),Z4910,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u37 Z2315 37),(R Z5728 u120 120),(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6815 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z706,Z4262,(R (R (R Z7636 u21 21) u85 85) u89 89),Z706⟩,⟨Z1723,Z5137,Z1723,Z1723⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R Z5981 u21 21) u85 85),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,⟨Z3489,Z7004,Z3489,Z3489⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4458,Z7754,(R (R Z1039 u82 82) u83 83)⟩,⟨Z1969,(R Z5267 u79 79),Z1969,Z1969⟩,⟨Z2841,(R (R (R Z6354 u21 21) u82 82) u85 85),Z2841,Z2841⟩,⟨Z3665,Z7160,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z261,Z3876,(R (R Z7427 u21 21) u85 85),Z261⟩,⟨(R (R Z1410 u83 83) u89 89),Z4674,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2209,Z5557,Z2209,Z2209⟩,⟨Z3151,Z6725,Z3151,Z3151⟩⟩,⟨⟨(R (R Z563 u67 67) u79 79),Z4142,(R Z7528 u82 82),(R (R Z563 u67 67) u79 79)⟩,⟨(R u32 Z1573 32),(R Z4969 u100 100),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2359 48),(R Z5771 u100 100),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3331,Z6851,Z3331,Z3331⟩⟩,⟨⟨Z747,Z4302,(R (R Z7654 u21 21) u85 85),Z747⟩,⟨(R (R Z1812 u100 100) u115 115),Z5164,(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,⟨(R u49 Z2686 49),(R (R Z6056 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3528,Z7065,Z3528,Z3528⟩⟩,⟨⟨Z1148,Z4510,Z7796,Z1148⟩,⟨Z2009,(R Z5296 u79 79),Z2009,Z2009⟩,⟨Z2985,(R (R (R Z6452 u21 21) u85 85) u89 89),Z2985,Z2985⟩,⟨Z3710,(R (R Z7309 u82 82) u89 89),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z3988 u72 72),Z7447,(R Z298 u66 66)⟩,⟨(R u96 Z1446 96),(R Z4713 u120 120),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2238 u111 111),(R Z5611 u100 100),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3181,(R Z6765 u82 82),Z3181,Z3181⟩⟩,⟨⟨Z622,Z4178,(R (R (R Z7569 u21 21) u83 83) u85 85),Z622⟩,⟨(R Z1624 u79 79),(R Z5057 u79 79),(R Z1624 u79 79),(R Z1624 u79 79)⟩,⟨Z2399,Z5801,Z2399,Z2399⟩,⟨Z3393,Z6936,Z3393,Z3393⟩⟩,⟨⟨Z897,Z4358,(R (R Z7677 u21 21) u85 85),Z897⟩,⟨(R u37 Z1873 37),(R Z5197 u79 79),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2750,(R (R Z6124 u21 21) u85 85),Z2750,Z2750⟩,⟨Z3575,(R Z7103 u83 83),Z3575,Z3575⟩⟩,⟨⟨(R u32 Z1209 32),(R Z4556 u100 100),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),Z5371,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6476 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3765,(R (R Z7339 u21 21) u85 85),Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40681 ok40681)
