import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s28401 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 963865988708352046) (lf 1138821) (lf 1138821)) (node (lf 137451571470490) (lf 134149949104244) (lf 137451571470490) (lf 137451571470490)) (node (lf 6241755165) (lf 15570108466) (lf 6241755165) (lf 6241755165)) (lf 3309861)) (node (node (lf 1243022086335823893) (lf 119857706909772) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 46734412161093) (lf 1125976880844193804) (lf 46734412161093) (lf 46734412161093)) (node (lf 2064556) (lf 111063962566706) (lf 2064556) (lf 2064556)) (lf 3490145)) (node (node (lf 1288081174635479071) (lf 7896026202248525037592) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 7583965263) (lf 13288767508) (lf 7583965263) (lf 7583965263)) (lf 140204444672183) (lf 89619861962768)) (node (node (lf 11879653521) (lf 7822239236948668891180) (lf 11879653521) (lf 11879653521)) (node (lf 14564384967) (lf 7748515301152875118618) (lf 14564384967) (lf 14564384967)) (lf 69827243729007) (lf 900809546275553310))) (node (node (node (lf 4899282961) (lf 981883685752750132) (lf 4899282961) (lf 4899282961)) (node (lf 16980091067) (lf 1622177) (lf 16980091067) (lf 16980091067)) (node (lf 8523604047) (lf 15973531758) (lf 8523604047) (lf 8523604047)) (lf 3359035)) (node (node (lf 14429905055) (lf 1080980469741125716) (lf 14429905055) (lf 14429905055)) (node (lf 7047094345) (lf 130851414065188) (lf 7047094345) (lf 7047094345)) (node (lf 139654017433774) (lf 7748542345840383574084) (lf 139654017433774) (lf 139654017433774)) (lf 3482023)) (node (node (lf 160531650773029) (lf 7895981168451274506268) (lf 160531650773029) (lf 160531650773029)) (node (lf 50033618231379) (lf 945837291111596052) (lf 50033618231379) (lf 50033618231379)) (lf 136905775554745) (lf 878297595049787416)) (node (node (lf 93089501971846011145191444) (lf 9371927868729675431980) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973286937) (lf 1622052) (lf 5973286937) (lf 5973286937)) (lf 1056881) (lf 783718705078321192))) (node (node (node (lf 86321394720901) (lf 1144014371850010678) (lf 86321394720901) (lf 86321394720901)) (node (lf 8523341871) (lf 909805199450259468) (lf 8523341871) (lf 8523341871)) (node (lf 2900074) (lf 134155988795496) (lf 2900074) (lf 2900074)) (lf 3162443)) (node (node (lf 1270064574955225115) (lf 1135043456478969976) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1486246157188956235) (lf 13288718386) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 16846332147) (lf 3219847)) (node (node (lf 1342130966965370923) (lf 8043591156435308150824) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 102762089264516544363790356) (lf 9003056024455457079316) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 69827243499579) (lf 1134996726496591896)) (node (node (lf 3825655861) (lf 7379535399074901999670) (lf 3825655861) (lf 3825655861)) (node (lf 52232909905995) (lf 134148203626532) (lf 52232909905995) (lf 52232909905995)) (lf 3457297) (lf 1080956280485314600))) (node (node (node (lf 927837191354310794) (lf 1144021520219095098) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 401441) (lf 76969169682444) (lf 401441) (lf 401441)) (node (lf 132506789159081) (lf 111063962566698) (lf 132506789159081) (lf 132506789159081)) (lf 3342675)) (node (node (lf 85837127663781805736230924) (lf 7895963151853741735960) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 114912858300559) (lf 693635709831168020) (lf 114912858300559) (lf 114912858300559)) (lf 139104933028021) (lf 3506559)) (node (node (lf 3288719405) (lf 7896161319033439420456) (lf 3288719405) (lf 3288719405)) (node (lf 134705007206549) (lf 115459056353306) (lf 134705007206549) (lf 134705007206549)) (lf 2072701) (lf 107212853313564)) (node (node (lf 16711622837) (lf 963872580610654266) (lf 16711622837) (lf 16711622837)) (node (lf 138003407855771) (lf 1099009158747635748) (lf 138003407855771) (lf 138003407855771)) (lf 3375389) (lf 954870334929666092)))) (node (node (node (node (lf 1597579) (lf 1135002774548742190) (lf 1597579) (lf 1597579)) (node (lf 4094124077) (lf 1044916484390002708) (lf 4094124077) (lf 4094124077)) (node (lf 14832853149) (lf 16778215474) (lf 14832853149) (lf 14832853149)) (lf 3309867)) (node (node (lf 99516339658901) (lf 138551552344140) (lf 99516339658901) (lf 99516339658901)) (node (lf 116561655931074) (lf 7748515293456293724172) (lf 116561655931074) (lf 116561655931074)) (node (lf 69826572574767) (lf 945866977925742642) (lf 69826572574767) (lf 69826572574767)) (lf 3195235)) (node (node (lf 12819095695) (lf 9371783742546483036184) (lf 12819095695) (lf 12819095695)) (node (lf 5436448785) (lf 130851816718356) (lf 5436448785) (lf 5436448785)) (lf 1144050661371822294) (lf 981874338628845584)) (node (node (lf 32439284441139) (lf 837764093791649836) (lf 32439284441139) (lf 32439284441139)) (node (lf 16577650899) (lf 945864783734390810) (lf 16577650899) (lf 16577650899)) (lf 115457138711701987074490430) (lf 927831144039825438))) (node (node (node (lf 13624254603) (lf 1135006073083625524) (lf 13624254603) (lf 13624254603)) (node (lf 12684992669) (lf 945863682545041476) (lf 12684992669) (lf 12684992669)) (node (lf 778329) (lf 115462277578826) (lf 778329) (lf 778329)) (lf 3375425)) (node (node (lf 14362787998) (lf 1144030864524427348) (lf 14362787998) (lf 14362787998)) (node (lf 128107132035271) (lf 1622158) (lf 128107132035271) (lf 128107132035271)) (node (lf 13577380161132323012656) (lf 945866985710436426) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3277173)) (node (node (lf 3288670245) (lf 1134992876326453276) (lf 3288670245) (lf 3288670245)) (node (lf 120410953392339) (lf 891820488291549204) (lf 120410953392339) (lf 120410953392339)) (lf 136905641238745) (lf 837759151089598488)) (node (node (lf 103366442524820) (lf 7379535397975390371892) (lf 103366442524820) (lf 103366442524820)) (node (lf 16711885015) (lf 15972810788) (lf 16711885015) (lf 16711885015)) (lf 2105585) (lf 878301994170105896))) (node (node (node (lf 702640716170477700) (lf 107214866579514) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12819325087) (lf 666609713080860684) (lf 12819325087) (lf 12819325087)) (node (lf 16241934498) (lf 135255903092846) (lf 16241934498) (lf 16241934498)) (lf 3342667)) (node (node (lf 120407194837147) (lf 6420151563962208682000) (lf 120407194837147) (lf 120407194837147)) (node (lf 119860392116362) (lf 137452242190458) (lf 119860392116362) (lf 119860392116362)) (lf 16846315731) (lf 3375485)) (node (node (lf 11879686285) (lf 7896026211044618059816) (lf 11879686285) (lf 11879686285)) (node (lf 119311307530389) (lf 10335059994) (lf 119311307530389) (lf 119311307530389)) (lf 140204713140443) (lf 878294296783290396)) (node (node (lf 3825639465) (lf 8043618185729653817398) (lf 3825639465) (lf 3825639465)) (node (lf 67626072694811) (lf 1071964470836232228) (lf 67626072694811) (lf 67626072694811)) (lf 3293461) (lf 783720904101576748))) (node (node (node (lf 114908697059469) (lf 954873083104755784) (lf 114908697059469) (lf 114908697059469)) (node (lf 1564849) (lf 1125976880844144652) (lf 1564849) (lf 1564849)) (node (lf 131957033337000) (lf 1098989367538040874) (lf 131957033337000) (lf 131957033337000)) (lf 3408215)) (node (node (lf 121506572230797) (lf 7822194189957278826520) (lf 121506572230797) (lf 121506572230797)) (node (lf 131405532717255) (lf 9932406804) (lf 131405532717255) (lf 131405532717255)) (lf 1135043461982863540) (lf 734172510832263184)) (node (node (lf 3288703017) (lf 9371909852132142661672) (lf 3288703017) (lf 3288703017)) (node (lf 9003002018649834406036) (lf 135250265948186) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 114852675792889672658288700) (lf 963859940924637212)) (node (node (lf 9150418326558640242840) (lf 9371909862027747311674) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1126020867820241050) (lf 1622058) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3490077) (lf 1080958479508570156)))) (node (node (node (node (lf 13221666949) (lf 900818892459933748) (lf 13221666949) (lf 13221666949)) (node (lf 4094074909) (lf 3355738145) (lf 4094074909) (lf 4094074909)) (node (lf 1135028616763703452) (lf 127556503011396) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3162419)) (node (node (lf 810733705035423876) (lf 981897979403911246) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 118211393167559) (lf 1071938084704993300) (lf 118211393167559) (lf 118211393167559)) (node (lf 140203907735759) (lf 1108000964973576242) (lf 140203907735759) (lf 140203907735759)) (lf 3342691)) (node (node (lf 270361) (lf 9371846792941266337816) (lf 270361) (lf 270361)) (node (lf 14027448521) (lf 81367216242708) (lf 14027448521) (lf 14027448521)) (lf 2039929) (lf 1144003925214478352)) (node (node (lf 1482805) (lf 8043681230626878980140) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 9224281848650087874586) (lf 5973401685) (lf 5973401685)) (lf 140204310388927) (lf 981874339568369694))) (node (node (node (lf 1155085) (lf 100066497495094) (lf 1155085) (lf 1155085)) (node (lf 4228341815) (lf 1098993765584617505) (lf 4228341815) (lf 4228341815)) (node (lf 761945) (lf 135253487173706) (lf 761945) (lf 761945)) (lf 3506497)) (node (node (lf 14563877013) (lf 1144031964036055126) (lf 14563877013) (lf 14563877013)) (node (lf 8560262142083443769540) (lf 15973073006) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175194321) (lf 1099005865715728488) (lf 16175194321) (lf 16175194321)) (lf 3375481)) (node (node (lf 127555698294953) (lf 7822194198753371848744) (lf 127555698294953) (lf 127555698294953)) (node (lf 1089990970954113218) (lf 8781532965983954173972) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 9445854497302812360888) (lf 89620398833688)) (node (node (lf 1499191) (lf 7896107282434980642868) (lf 1499191) (lf 1499191)) (node (lf 14564368537) (lf 3355787300) (lf 14564368537) (lf 14564368537)) (lf 3350935) (lf 900827139132686376))) (node (node (node (lf 774704907479523460) (lf 954870335869190202) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 17114325175) (lf 7231790286609372577804) (lf 17114325175) (lf 17114325175)) (node (lf 62129453998121) (lf 137455463252086) (lf 62129453998121) (lf 62129453998121)) (lf 3457357)) (node (node (lf 981871590655615114) (lf 6346382606463792283672) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12249052440094493458444) (lf 1071984264193359976) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 66528305913909) (lf 3473789)) (node (node (lf 1360147564766560303) (lf 7896107275837910876200) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 134704470319301) (lf 945840589646364698) (lf 134704470319301) (lf 134704470319301)) (lf 139105067032763) (lf 878297595318222876)) (node (node (lf 8120639529) (lf 9371846809433940754486) (lf 8120639529) (lf 8120639529)) (node (lf 121510733439179) (lf 134153707094052) (lf 121510733439179) (lf 121510733439179)) (lf 3424537) (lf 837764099630121004))) (node (node (node (lf 7674638256168252850316) (lf 1080973872671359048) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515697) (lf 13288701964) (lf 1515697) (lf 1515697)) (node (lf 7449960491) (lf 1126034055449444394) (lf 7449960491) (lf 7449960491)) (lf 3359067)) (node (node (lf 121508719730829) (lf 6862999526919656341528) (lf 121508719730829) (lf 121508719730829)) (node (lf 1071971074416656582) (lf 108861583556628) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 69827109511255) (lf 774708755769425936)) (node (node (lf 7583703057) (lf 6862999537914772619308) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 1098962979258712090) (lf 1761367) (lf 1761367)) (lf 139105067245789) (lf 1134996726765027356)) (node (node (lf 67623924949019) (lf 1135023662652096588) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241869909) (lf 15972810794) (lf 6241869909) (lf 6241869909)) (lf 3440927) (lf 878300895061114926)))) (node (node (node (node (lf 598041) (lf 927840490224205876) (lf 598041) (lf 598041)) (node (lf 8389107741) (lf 135247849357345) (lf 8389107741) (lf 8389107741)) (node (lf 6376087583) (lf 137452107808836) (lf 6376087583) (lf 6376087583)) (lf 3326259)) (node (node (lf 954862087519248516) (lf 1144027565989544014) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1646665) (lf 1071941383239876634) (lf 1646665) (lf 1646665)) (node (lf 139654084813006) (lf 1108019656671526962) (lf 139654084813006) (lf 139654084813006)) (lf 3375473)) (node (node (lf 1319065) (lf 6715389547731715719196) (lf 1319065) (lf 1319065)) (node (lf 14027399313) (lf 1125981278890704916) (lf 14027399313) (lf 14027399313)) (lf 113643749955258445145505848) (lf 878294296514854936)) (node (node (lf 29140480991253) (lf 1144008871808434220) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385289) (lf 9224470999834437779482) (lf 5973385289) (lf 5973385289)) (lf 1153061708850118846) (lf 1135014319085289502))) (node (node (node (lf 42334217805837) (lf 981884785264377910) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228309039) (lf 9530605580) (lf 4228309039) (lf 4228309039)) (node (lf 1810649) (lf 134154512400466) (lf 1810649) (lf 1810649)) (lf 3195205)) (node (node (lf 32437673631771) (lf 1144034163059310682) (lf 32437673631771) (lf 32437673631771)) (node (lf 1044953874766045380) (lf 13288718378) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16174948529) (lf 9224444004624952574026) (lf 16174948529) (lf 16174948529)) (lf 3473785)) (node (node (lf 32438747504683) (lf 783718699239850024) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135158341) (lf 7748542319452104507412) (lf 64327135158341) (lf 64327135158341)) (lf 2056315) (lf 963859940656201752)) (node (node (lf 16577405111) (lf 9371900851529957670964) (lf 16577405111) (lf 16577405111)) (node (lf 9150562459341049888920) (lf 107756703334436) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3547567) (lf 954855490918711336))) (node (node (node (lf 113811198828687) (lf 1080966176089964602) (lf 113811198828687) (lf 113811198828687)) (node (lf 516157) (lf 693631311247785996) (lf 516157) (lf 516157)) (node (lf 1621357445551554600) (lf 909834881834975274) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3195219)) (node (node (lf 15944730714125) (lf 6346436649659320827928) (lf 15944730714125) (lf 15944730714125)) (node (lf 12322920488879407095882) (lf 1126030758256787566) (lf 12322920488879407095882) (lf 12322920488879407095882)) (lf 1675405039931916340) (lf 3383707)) (node (node (lf 130854635831471) (lf 954855485617045544) (lf 130854635831471) (lf 130854635831471)) (node (lf 119311307415701) (lf 10335174682) (lf 119311307415701) (lf 119311307415701)) (lf 1144052860663513274) (lf 837759151358033948)) (node (node (lf 12416639129) (lf 9371909859828724056118) (lf 12416639129) (lf 12416639129)) (node (lf 121510733373595) (lf 1098993765584617508) (lf 121510733373595) (lf 121510733373595)) (lf 3244315) (lf 94568939356204))) (node (node (node (lf 29139004497941) (lf 1144024267454660680) (lf 29139004497941) (lf 29139004497941)) (node (lf 1630403) (lf 134149814779916) (lf 1630403) (lf 1630403)) (node (lf 16980517037) (lf 1071964470836232242) (lf 16980517037) (lf 16980517037)) (lf 3375457)) (node (node (lf 8117414157133615939724) (lf 7896017195049270280216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1071970524325265550) (lf 1125981278890655764) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1684415537923154006) (lf 837759150552727568)) (node (node (lf 16174686383) (lf 9297969755648862617644) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748167) (lf 945840589646479386) (lf 119311441748167) (lf 119311441748167)) (lf 16980549853) (lf 783715955963707422)) (node (node (lf 138001394393243) (lf 9530515492) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241820749) (lf 13153894450) (lf 6241820749) (lf 6241820749)) (lf 3178789) (lf 95668450983982))))) (node (node (node (node (node (lf 1335429) (lf 981880387217866798) (lf 1335429) (lf 1335429)) (node (lf 137451705688218) (lf 9932382228) (lf 137451705688218) (lf 137451705688218)) (node (lf 8389369885) (lf 15972810802) (lf 8389369885) (lf 8389369885)) (lf 3326245)) (node (node (lf 1243039680132481045) (lf 131952334995532) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 178125984563269) (lf 1098955282677383180) (lf 178125984563269) (lf 178125984563269)) (node (lf 1957999) (lf 127556637229106) (lf 1957999) (lf 1957999)) (lf 3514795)) (node (node (lf 10671579279) (lf 8043600154838469885976) (lf 10671579279) (lf 10671579279)) (node (lf 5436465169) (lf 111060607123476) (lf 5436465169) (lf 5436465169)) (lf 136905775308983) (lf 927831143100301328)) (node (node (lf 16174686377) (lf 8043600165833586163756) (lf 16174686377) (lf 16174686377)) (node (lf 16577667287) (lf 9076680874462378754074) (lf 16577667287) (lf 16577667287)) (lf 115457138711704186634747998) (lf 900827138461597726))) (node (node (node (lf 4899282969) (lf 981891933230809140) (lf 4899282969) (lf 4899282969)) (node (lf 12685058221) (lf 15570108449) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 16376184948) (lf 6375989279) (lf 6375989279)) (lf 3391803)) (node (node (lf 12215107736) (lf 1117009266760155220) (lf 12215107736) (lf 12215107736)) (node (lf 114912455614661) (lf 1163306) (lf 114912455614661) (lf 114912455614661)) (node (lf 1974385) (lf 9224281871739832057924) (lf 1974385) (lf 1974385)) (lf 3506545)) (node (node (lf 160532187643941) (lf 9371720694350722990108) (lf 160532187643941) (lf 160532187643941)) (node (lf 185823237144659) (lf 1044916484390141972) (lf 185823237144659) (lf 185823237144659)) (lf 136905775456473) (lf 810737553325326360)) (node (node (lf 93091568025198314593337364) (lf 6863008549512073887796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120901657) (lf 13556596772) (lf 8120901657) (lf 8120901657)) (lf 2105599) (lf 878297596123529256))) (node (node (node (lf 95117487743109) (lf 900822190994817082) (lf 95117487743109) (lf 95117487743109)) (node (lf 8523341855) (lf 1071934786035892236) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 135255500439656) (lf 1990851) (lf 1990851)) (lf 3244363)) (node (node (lf 1270064576834273307) (lf 1144050655733727352) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1486246157188972619) (lf 130851414065202) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 16443662547) (lf 3244411)) (node (node (lf 1417261) (lf 9371756729744811786280) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632852) (lf 9003083046053221351444) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13946297033705294348346) (lf 1144003925751349272)) (node (node (lf 3825655849) (lf 837769591349788726) (lf 3825655849) (lf 3825655849)) (node (lf 52232909840411) (lf 137447141163044) (lf 52232909840411) (lf 52232909840411)) (lf 3490065) (lf 1116985077504344104))) (node (node (node (lf 1187857) (lf 109962102145096) (lf 1187857) (lf 1187857)) (node (lf 96718788214909369626001440) (lf 909804095509135372) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 136904835670185) (lf 130855172161578) (lf 136904835670185) (lf 136904835670185)) (lf 3391829)) (node (node (lf 86322065875085) (lf 9371702677753190219800) (lf 86322065875085) (lf 86322065875085)) (node (lf 131405666967751) (lf 7231817312605183361044) (lf 131405666967751) (lf 131405666967751)) (lf 136905641074869) (lf 3539327)) (node (node (lf 3288719401) (lf 8043735271623384268840) (lf 3288719401) (lf 3288719401)) (node (lf 134704470204565) (lf 127553684439066) (lf 134704470204565) (lf 134704470204565)) (lf 68727732084797) (lf 927831143905607708)) (node (node (lf 12416524441) (lf 1144016568389828666) (lf 12416524441) (lf 12416524441)) (node (lf 138003407790235) (lf 1126034055449444388) (lf 138003407790235) (lf 138003407790235)) (lf 3391773) (lf 963864889196724268)))) (node (node (node (node (lf 106663500660868) (lf 1144009973803499566) (lf 106663500660868) (lf 106663500660868)) (node (lf 4094124061) (lf 1098959680723755028) (lf 4094124061) (lf 4094124061)) (node (lf 16980353237) (lf 13289160772) (lf 16980353237) (lf 16980353237)) (lf 3326251)) (node (node (lf 117108525703317) (lf 139648916504652) (lf 117108525703317) (lf 117108525703317)) (node (lf 109964384813188) (lf 9076897039547911536652) (lf 109964384813188) (lf 109964384813188)) (node (lf 62129856700463) (lf 1098989367538040882) (lf 62129856700463) (lf 62129856700463)) (lf 3228003)) (node (node (lf 855771900802187406) (lf 7822320290746845429784) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 7583965257) (lf 134150351650836) (lf 7583965257) (lf 7583965257)) (lf 1144050661371822262) (lf 1080953530431176720)) (node (node (lf 168228903354419) (lf 9371783753541599313964) (lf 168228903354419) (lf 168228903354419)) (node (lf 16577650887) (lf 1126008768829538330) (lf 16577650887) (lf 16577650887)) (lf 140204578889967) (lf 954852741804097566))) (node (node (node (lf 10403045515) (lf 1144013272338382900) (lf 10403045515) (lf 10403045515)) (node (lf 16980091053) (lf 1098986069003108385) (lf 16980091053) (lf 16980091053)) (node (lf 778321) (lf 127556905664586) (lf 778321) (lf 778321)) (lf 3408193)) (node (node (lf 1253401) (lf 1080981569252753494) (lf 1253401) (lf 1253401)) (node (lf 128107668906183) (lf 13557153866) (lf 128107668906183) (lf 128107668906183)) (node (lf 111225898279995991730552880) (lf 1126010970805583946) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3309941)) (node (node (lf 57727649128485) (lf 8043735265026314502172) (lf 57727649128485) (lf 57727649128485)) (node (lf 981902380739748034) (lf 7453367392674450538516) (lf 981902380739748034) (lf 981902380739748034)) (lf 136905641238713) (lf 878304192119652376)) (node (node (lf 134153036562613) (lf 7896044232040197341236) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564384921) (lf 16375513124) (lf 14564384921) (lf 14564384921)) (lf 3187075) (lf 837761900606865448))) (node (node (node (lf 774698310208405636) (lf 927843788759089210) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 17114325179) (lf 81373255860236) (lf 17114325179) (lf 17114325179)) (node (lf 1908841) (lf 137454926381166) (lf 1908841) (lf 1908841)) (lf 3375437)) (node (node (lf 120409073885339) (lf 6198817656675055681552) (lf 120409073885339) (lf 120409073885339)) (node (lf 981897982089117834) (lf 945866981952340042) (lf 981897982089117834) (lf 981897982089117834)) (lf 2007157) (lf 3391869)) (node (node (lf 12684992653) (lf 7379535391378320605224) (lf 12684992653) (lf 12684992653)) (node (lf 121510330785989) (lf 84665214205978) (lf 121510330785989) (lf 121510330785989)) (lf 140204713140411) (lf 774708756574732316)) (node (node (lf 3825639449) (lf 7822320307239519846454) (lf 3825639449) (lf 3825639449)) (node (lf 67626072629275) (lf 1098986069003108388) (lf 67626072629275) (lf 67626072629275)) (lf 3326229) (lf 810742501865848876))) (node (node (node (lf 114910844559503) (lf 954873085252239432) (lf 114910844559503) (lf 114910844559503)) (node (lf 1564833) (lf 9395585036) (lf 1564833) (lf 1564833)) (node (lf 136355079848104) (lf 1126010965704917034) (lf 136355079848104) (lf 136355079848104)) (lf 3424599)) (node (node (lf 103914386137229) (lf 7895981166252251250712) (lf 103914386137229) (lf 103914386137229)) (node (lf 113813078204559) (lf 81366679322644) (lf 113813078204559) (lf 113813078204559)) (lf 1117027414004367540) (lf 734173610343907344)) (node (node (lf 3288702993) (lf 9371927866530652176424) (lf 3288702993) (lf 3288702993)) (node (lf 9002984002601856041108) (lf 137449289236506) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14020102025499227422780) (lf 981874339434151964)) (node (node (lf 1531963) (lf 9371927876426256826426) (lf 1531963) (lf 1531963)) (node (lf 1126020867820175514) (lf 13556596778) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3522845) (lf 1116987276527599660)))) (node (node (node (node (lf 107762072780933) (lf 900827139937992756) (lf 107762072780933) (lf 107762072780933)) (node (lf 8389107765) (lf 8657453092) (lf 8389107765) (lf 8389107765)) (node (lf 6376087639) (lf 130855037943876) (lf 6376087639) (lf 6376087639)) (lf 3195187)) (node (node (lf 954848893111279748) (lf 1080977171206242382) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 113263121064130) (lf 10335928346) (lf 113263121064130) (lf 113263121064130)) (node (lf 140203907735727) (lf 1126015363751493682) (lf 140203907735727) (lf 140203907735727)) (lf 3211625)) (node (node (lf 270353) (lf 1143997876692156440) (lf 270353) (lf 270353)) (node (lf 16174948559) (lf 882786895388819476) (lf 16174948559) (lf 16174948559)) (lf 66528440393833) (lf 734172511369134104)) (node (node (lf 31339638579237) (lf 9371846803936382615596) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973401673) (lf 9002956948562189631514) (lf 5973401673) (lf 5973401673)) (lf 1153061709118619886) (lf 1080953531370700830))) (node (node (node (lf 24740957921293) (lf 927841589735833654) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228341807) (lf 1108019656671526945) (lf 4228341807) (lf 4228341807)) (node (lf 761889) (lf 137452510462026) (lf 761889) (lf 761889)) (lf 3522881)) (node (node (lf 14564139161) (lf 1080983768276009050) (lf 14564139161) (lf 14564139161)) (node (lf 1044949476249747652) (lf 16375726196) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16175194289) (lf 1108013064970485864) (lf 16175194289) (lf 16175194289)) (lf 3408249)) (node (node (lf 15570698409) (lf 7895981175048344272936) (lf 15570698409) (lf 15570698409)) (node (lf 1744981) (lf 9002893894868871446548) (lf 1744981) (lf 1744981)) (lf 9445854497302812229816) (lf 927831143637172248)) (node (node (lf 65425170161715) (lf 9371846808334429126708) (lf 65425170161715) (lf 65425170161715)) (node (lf 16711885001) (lf 13287899172) (lf 16711885001) (lf 16711885001)) (lf 3449251) (lf 92369916100648))) (node (node (node (lf 96217938927759) (lf 963872585778118714) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819226783) (lf 8781316788803793485836) (lf 12819226783) (lf 12819226783)) (node (lf 66527500509225) (lf 107756703334442) (lf 66527500509225) (lf 66527500509225)) (lf 3359055)) (node (node (lf 981886983818403978) (lf 7600761203478323494936) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12249052440094493409292) (lf 1108013061212389480) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 68727329169461) (lf 3506557)) (node (node (lf 131403519221903) (lf 8043681228427855724584) (lf 131403519221903) (lf 131403519221903)) (node (lf 117112149942421) (lf 1098962979258662938) (lf 117112149942421) (lf 117112149942421)) (lf 140204578857179) (lf 810737553593761820)) (node (node (lf 8120639513) (lf 1144014369366573110) (lf 8120639513) (lf 8120639513)) (node (lf 138003542139091) (lf 945866977925742628) (lf 138003542139091) (lf 138003542139091)) (lf 3473689) (lf 878304193461829676))) (node (node (node (lf 936845490254913678) (lf 1117002669690388552) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1515681) (lf 111060070252556) (lf 1515681) (lf 1515681)) (node (lf 8255266891) (lf 108864805044274) (lf 8255266891) (lf 8255266891)) (lf 3391835)) (node (node (lf 6936696433977169445004) (lf 7379508360984463310872) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 936862535504150670) (lf 909808493555646484) (lf 936862535504150670) (lf 936862535504150670)) (lf 69827109511223) (lf 783715955024183312)) (node (node (lf 11879702701) (lf 7379508371979579588652) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856315822162) (lf 1107970178647670810) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 139105067245757) (lf 1144003926019784732)) (node (node (lf 67623924883483) (lf 666609719321985036) (lf 67623924883483) (lf 67623924883483)) (node (lf 6241869901) (lf 16375513130) (lf 6241869901) (lf 6241869901)) (lf 3473695) (lf 819750800632234030)))) (node (node (node (node (lf 598057) (lf 954862087988478004) (lf 598057) (lf 598057)) (node (lf 12685107381) (lf 344097) (lf 12685107381) (lf 12685107381)) (node (lf 6376054863) (lf 13557612618) (lf 6376054863) (lf 6376054863)) (lf 3375413)) (node (node (lf 12282224793) (lf 963886879429279828) (lf 12282224793) (lf 12282224793)) (node (lf 5436416069) (lf 1125984578768420890) (lf 5436416069) (lf 5436416069)) (node (lf 139654084812974) (lf 1126034055449444402) (lf 139654084812974) (lf 139654084812974)) (lf 3408241)) (node (node (lf 1319057) (lf 7379472334386467536924) (lf 1319057) (lf 1319057)) (node (lf 16174948497) (lf 882786895388885012) (lf 16174948497) (lf 16174948497)) (lf 113643749955257345633878072) (lf 774708756306296856)) (node (node (lf 64324987412517) (lf 8043735273822407524396) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901717) (lf 344100) (lf 8120901717) (lf 8120901717)) (lf 1056895) (lf 1144003926154002462))) (node (node (node (lf 1206988891270283277) (lf 1080963977066709046) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 4228309023) (lf 78074721157132) (lf 4228309023) (lf 4228309023)) (node (lf 1810641) (lf 135254024044626) (lf 1810641) (lf 1810641)) (lf 3260741)) (node (node (lf 50029859676187) (lf 1117024659922944112) (lf 50029859676187) (lf 50029859676187)) (node (lf 1663051) (lf 111060204470314) (lf 1663051) (lf 1663051)) (node (lf 132506789224625) (lf 9003056058540317540434) (lf 132506789224625) (lf 132506789224625)) (lf 3506553)) (node (node (lf 58827026571307) (lf 7379508369780556333096) (lf 58827026571307) (lf 58827026571307)) (node (lf 46734814781461) (lf 9002920916466635718676) (lf 46734814781461) (lf 46734814781461)) (lf 69827377979483) (lf 981874339165716504)) (node (node (lf 16577454263) (lf 8043744285419708792884) (lf 16577454263) (lf 16577454263)) (node (lf 1794139) (lf 13287964708) (lf 1794139) (lf 1794139)) (lf 3326221) (lf 954870334661230632))) (node (node (node (lf 783713206245908618) (lf 1116994973108994106) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 516145) (lf 693631311784656908) (lf 516145) (lf 516145)) (node (lf 1621361843598065704) (lf 945863679390810154) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3227987)) (node (node (lf 85835946946058649289785356) (lf 6420223625954293252120) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1504262754990161999) (lf 693635708891643924) (lf 1504262754990161999) (lf 1504262754990161999)) (lf 1675407238955171892) (lf 3408255)) (node (node (lf 130853696299150) (lf 963862685006004264) (lf 130853696299150) (lf 130853696299150)) (node (lf 134704738771093) (lf 107762474844186) (lf 134704738771093) (lf 134704738771093)) (lf 1144052860663316666) (lf 900809546141335580)) (node (node (lf 16711622839) (lf 9371927874227233570870) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139035) (lf 1108000964973576228) (lf 138003542139035) (lf 138003542139035)) (lf 3277083) (lf 107213927055404))) (node (node (node (lf 46731190542357) (lf 113260637044812) (lf 46731190542357) (lf 46731190542357)) (node (lf 1663171) (lf 135249326424076) (lf 1663171) (lf 1663171)) (node (lf 2064624) (lf 1098986069003108402) (lf 2064624) (lf 2064624)) (lf 3408225)) (node (node (lf 8117414157133615890572) (lf 9371756720948718764056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1712209) (lf 9932455956) (lf 1712209) (lf 1712209)) (lf 136905775538391) (lf 878304191582781456)) (node (node (lf 11879686313) (lf 9371756731943835041836) (lf 11879686313) (lf 11879686313)) (node (lf 135804250415315) (lf 1098962979258777626) (lf 135804250415315) (lf 135804250415315)) (lf 139104664395965) (lf 810737553727979550)) (node (node (lf 138001528610971) (lf 1163393) (lf 138001528610971) (lf 138001528610971)) (node (lf 8389369941) (lf 1622066) (lf 8389369941) (lf 8389369941)) (lf 3195173) (lf 927837191689322542))))) (node (node (node (node (node (lf 1597573) (lf 1080959579020197934) (lf 1597573) (lf 1597573)) (node (lf 1548349) (lf 882786895388745748) (lf 1548349) (lf 1548349)) (node (lf 14832853205) (lf 16375513138) (lf 14832853205) (lf 14832853205)) (lf 3244331)) (node (node (lf 1243039680132513813) (lf 136350381572172) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 178126521434181) (lf 1125976880844259340) (lf 178126521434181) (lf 178126521434181)) (node (lf 62129856929839) (lf 134153707094066) (lf 62129856929839) (lf 62129856929839)) (lf 3539297)) (node (node (lf 12819095707) (lf 9371765728147973521432) (lf 12819095707) (lf 12819095707)) (node (lf 5436448841) (lf 115458653700116) (lf 5436448841) (lf 5436448841)) (lf 140204310421719) (lf 954852740864573456)) (node (node (lf 16174686353) (lf 9371765739143089799212) (lf 16174686353) (lf 16174686353)) (node (lf 135804116164807) (lf 9224254827052323602458) (lf 135804116164807) (lf 135804116164807)) (lf 115457138711704186634616894) (lf 89620801486878))) (node (node (node (lf 9597722763) (lf 1080962877555081268) (lf 9597722763) (lf 9597722763)) (node (lf 12685058205) (lf 135247849472033) (lf 12685058205) (lf 12685058205)) (node (lf 8523603999) (lf 16510402678) (lf 8523603999) (lf 8523603999)) (lf 3506491)) (node (node (lf 14362591384) (lf 1135023665269669972) (lf 14362591384) (lf 14362591384)) (node (lf 119310502125765) (lf 1163314) (lf 119310502125765) (lf 119310502125765)) (node (lf 13577380161132323209296) (lf 9224317900536851087428) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3539313)) (node (node (lf 160532187676709) (lf 954848888547278876) (lf 160532187676709) (lf 160532187676709)) (node (lf 185823505580115) (lf 1098959680723894292) (lf 185823505580115) (lf 185823505580115)) (lf 136905775456441) (lf 819744752580083736)) (node (node (lf 134702591025301) (lf 7379517383576880857140) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384981) (lf 14093533220) (lf 14564384981) (lf 14564384981)) (lf 2105597) (lf 810740302842593320))) (node (node (node (lf 95118293082253) (lf 900827140340645946) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819325111) (lf 1098956383800164364) (lf 12819325111) (lf 12819325111)) (node (lf 1990819) (lf 137454523727976) (lf 1990819) (lf 1990819)) (lf 3260747)) (node (node (lf 1270064576834289691) (lf 1144052856904466556) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 119860593516738) (lf 127556637540456) (lf 119860593516738) (lf 119860593516738)) (lf 16846348531) (lf 3277179)) (node (node (lf 26941055131685) (lf 6863008542915004121128) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400518164) (lf 9076897043945958047764) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 13946306040904549089338) (lf 734173611149213724)) (node (node (lf 3825655833) (lf 7822257256844736544822) (lf 3825655833) (lf 3825655833)) (node (lf 67626072694859) (lf 909834881834975268) (lf 67626072694859) (lf 67626072694859)) (lf 3178773) (lf 1134999476013858856))) (node (node (node (lf 10035389090458612408332) (lf 109964249628744) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 1564861) (lf 945832893064970252) (lf 1564861) (lf 1564861)) (node (lf 136355549880520) (lf 137452242026538) (lf 136355549880520) (lf 136355549880520)) (lf 3424597)) (node (node (lf 103914386186389) (lf 6641602569237720039448) (lf 103914386186389) (lf 103914386186389)) (node (lf 114912858267791) (lf 7748326146669990330388) (lf 114912858267791) (lf 114912858267791)) (lf 139104664330421) (lf 734170311808974864)) (node (node (lf 3288719377) (lf 9371900844932887904296) (lf 3288719377) (lf 3288719377)) (node (lf 9003002018649834406084) (lf 130852219371546) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14020102025499227619420) (lf 954852741669879836)) (node (node (lf 16711622825) (lf 9371900854828492554298) (lf 16711622825) (lf 16711622825)) (node (lf 1126020867820241098) (lf 409642) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3440925) (lf 981879287706239020)))) (node (node (node (node (lf 10000375941) (lf 819754099167117364) (lf 10000375941) (lf 10000375941)) (node (lf 8389107771) (lf 108861986971674) (lf 8389107771) (lf 8389107771)) (node (lf 14832803997) (lf 111063828348996) (lf 14832803997) (lf 14832803997)) (lf 3457327)) (node (node (lf 117110136316053) (lf 954876381639639118) (lf 117110136316053) (lf 117110136316053)) (node (lf 954873085387358340) (lf 9933275156) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61030076637231) (lf 1126010965704917042) (lf 61030076637231) (lf 61030076637231)) (lf 3260771)) (node (node (lf 270367) (lf 7896107267041817853976) (lf 270367) (lf 270367)) (node (lf 5436416017) (lf 135249863294996) (lf 5436416017) (lf 5436416017)) (lf 1117028513516011702) (lf 1116982327450206224)) (node (node (lf 168229171789875) (lf 7822320301741961707564) (lf 168229171789875) (lf 168229171789875)) (node (lf 1108004270019068102) (lf 8781559990880253329434) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 140204578889919) (lf 954870333990141982))) (node (node (node (lf 13624270987) (lf 837769597188259894) (lf 13624270987) (lf 13624270987)) (node (lf 16980091037) (lf 1107993268392067105) (lf 16980091037) (lf 16980091037)) (node (lf 1056863) (lf 130855440597066) (lf 1056863) (lf 1056863)) (lf 3440961)) (node (node (lf 10330573028833030774804) (lf 1117010366271782998) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 128107132035269) (lf 14094024786) (lf 128107132035269) (lf 128107132035269)) (node (lf 13577380161131920359472) (lf 1126015368852095058) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3211639)) (node (node (lf 7046766629) (lf 9298113862040845713436) (lf 7046766629) (lf 7046766629)) (node (lf 1089988771796639938) (lf 7748515297854340235284) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 136905641107641) (lf 900809545872900120)) (node (node (lf 134152768102548) (lf 9297996781644673400884) (lf 134152768102548) (lf 134152768102548)) (node (lf 14564368585) (lf 16509747236) (lf 14564368585) (lf 14564368585)) (lf 3252619) (lf 878304193193394216))) (node (node (node (lf 774704907479523466) (lf 927848738104918074) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819292335) (lf 666609713483513868) (lf 12819292335) (lf 12819292335)) (node (lf 66528037642313) (lf 135256305746036) (lf 66528037642313) (lf 66528037642313)) (lf 3391821)) (node (node (lf 120409073901723) (lf 6420223621556246741008) (lf 120409073901723) (lf 120409073901723)) (node (lf 42336231399437) (lf 1071967771518943306) (lf 42336231399437) (lf 42336231399437)) (lf 68727597867093) (lf 3416479)) (node (node (lf 103365905588364) (lf 8043618178033072422952) (lf 103365905588364) (lf 103365905588364)) (node (lf 134705007206611) (lf 84665751076890) (lf 134705007206611) (lf 134705007206611)) (lf 139105067229403) (lf 878296495806578716)) (node (node (lf 8120639541) (lf 7896107283534492270646) (lf 8120639541) (lf 8120639541)) (node (lf 104576584825608357357961242) (lf 111063962566692) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3375385) (lf 878300894926897196))) (node (node (node (lf 114910844559501) (lf 963880282359513160) (lf 114910844559501) (lf 114910844559501)) (node (lf 1548473) (lf 9395650572) (lf 1548473) (lf 1548473)) (node (lf 8255299691) (lf 1098993765584617514) (lf 8255299691) (lf 8255299691)) (lf 3473751)) (node (node (lf 121506572181645) (lf 7379481339386699038744) (lf 121506572181645) (lf 121506572181645)) (node (lf 131405532717199) (lf 81367216193556) (lf 131405532717199) (lf 131405532717199)) (lf 1135041812513849524) (lf 756694357259911184)) (node (node (lf 3288670225) (lf 9372062974519473537064) (lf 3288670225) (lf 3288670225)) (node (lf 9003002017000365523092) (lf 882790193923702810) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14020102025498824769596) (lf 1080953531236483100)) (node (node (lf 32439015923739) (lf 7896161336625625464904) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126020317460381850) (lf 14093533226) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3359007) (lf 1144008874291871788)))) (node (node (node (node (lf 335889) (lf 98966985867316) (lf 335889) (lf 335889)) (node (lf 4094009373) (lf 115454224138273) (lf 4094009373) (lf 4094009373)) (node (lf 6376087631) (lf 134153572876356) (lf 6376087631) (lf 6376087631)) (lf 3277107)) (node (node (lf 954862087519273109) (lf 1117005968225271886) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 117661167575234) (lf 84671925141530) (lf 117661167575234) (lf 117661167575234)) (node (lf 132507191861423) (lf 1099005860212703282) (lf 132507191861423) (lf 132507191861423)) (lf 3309929)) (node (node (lf 1319071) (lf 9371900836136794882072) (lf 1319071) (lf 1319071)) (node (lf 14027448465) (lf 945837291111530516) (lf 14027448465) (lf 14027448465)) (lf 66528306077785) (lf 734173610880778264)) (node (node (lf 33538661834789) (lf 954857684640301100) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120901719) (lf 9224317877447106904090) (lf 8120901719) (lf 8120901719)) (lf 1153061709118619838) (lf 1116982328389730334))) (node (node (node (lf 42333143965709) (lf 954863187500105782) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228341791) (lf 693632417336082444) (lf 4228341791) (lf 4228341791)) (node (lf 663585) (lf 127557442535506) (lf 663585) (lf 663585)) (lf 3547567)) (node (node (lf 972878685320454292) (lf 1117012565295038554) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1044953874296258756) (lf 16509943926) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507192074449) (lf 1108016363505369198) (lf 132507192074449) (lf 132507192074449)) (lf 3424633)) (node (node (lf 15570763945) (lf 8043555127638289121320) (lf 15570763945) (lf 15570763945)) (node (lf 48933972369477) (lf 9224254823753788719124) (lf 48933972369477) (lf 48933972369477)) (lf 9445854497302006923448) (lf 954852741401444376)) (node (node (lf 11437512784544570728498) (lf 963869282075770932) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14564270233) (lf 134148203560996) (lf 14564270233) (lf 14564270233)) (lf 3482023) (lf 107213658619944))) (node (node (node (lf 113810124972175) (lf 981886984287633466) (lf 113810124972175) (lf 113810124972175)) (node (lf 17114325167) (lf 9002677717688710758412) (lf 17114325167) (lf 17114325167)) (node (lf 1621361844068098120) (lf 111055640870954) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3457359)) (node (node (lf 981886983952621706) (lf 8855139800492854706200) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1695823) (lf 1099009160492515438) (lf 1695823) (lf 1695823)) (lf 1675407239156768852) (lf 3539325)) (node (node (lf 131404458745999) (lf 9371846801737359360040) (lf 131404458745999) (lf 131404458745999)) (node (lf 134704470319253) (lf 1125984577425539098) (lf 134704470319253) (lf 134704470319253)) (lf 140204578660539) (lf 878300893853155356)) (node (node (lf 12416639157) (lf 9371900852629469298742) (lf 12416639157) (lf 12416639157)) (node (lf 121510733439131) (lf 1098989367538040868) (lf 121510733439131) (lf 121510733439131)) (lf 3490073) (lf 900814494413422636))) (node (node (node (lf 936845490254913676) (lf 1135017068199903304) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 9445588753034933305504) (lf 115458116829196) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8255266859) (lf 909834881834975282) (lf 8255266859) (lf 8255266859)) (lf 3440987)) (node (node (lf 8117288054694580748428) (lf 810731500911099928) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1071971074416656526) (lf 945837291111481364) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 66528440148023) (lf 810737552788455440)) (node (node (lf 11879702697) (lf 810742496027377708) (lf 11879702697) (lf 11879702697)) (node (lf 1540295949653041234) (lf 1125984577425588250) (lf 1540295949653041234) (lf 1540295949653041234)) (lf 16980599005) (lf 756694358199435294)) (node (node (lf 94905178124558541550665754) (lf 882782501436162060) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369947) (lf 16509747242) (lf 8389369947) (lf 8389369947)) (lf 3490079) (lf 837765199141748782)))) (node (node (node (node (lf 2751668241) (lf 954870335466537012) (lf 2751668241) (lf 2751668241)) (node (lf 12685107373) (lf 1318954) (lf 12685107373) (lf 12685107373)) (node (lf 8523604055) (lf 14094483538) (lf 8523604055) (lf 8523604055)) (lf 3391797)) (node (node (lf 14429708441) (lf 963886881576763476) (lf 14429708441) (lf 14429708441)) (node (lf 5973286981) (lf 1163300) (lf 5973286981) (lf 5973286981)) (node (lf 131957436039342) (lf 945864786552963140) (lf 131957436039342) (lf 131957436039342)) (lf 3441009)) (node (node (lf 29140078370853) (lf 774704902915325980) (lf 29140078370853) (lf 29140078370853)) (node (lf 1080978823360086160) (lf 108861583671316) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 136905775554793) (lf 878296495538143256)) (node (node (lf 64324987412501) (lf 9371900847131911159852) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973385241) (lf 409636) (lf 5973385241) (lf 5973385241)) (lf 1056893) (lf 774711505823563816))) (node (node (node (lf 1207006484530069517) (lf 1116992774085738550) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8523341879) (lf 78074721222668) (lf 8523341879) (lf 8523341879)) (node (lf 1777873) (lf 137453047332946) (lf 1777873) (lf 1777873)) (lf 3293509)) (node (node (lf 50031738724379) (lf 1135039058432458864) (lf 50031738724379) (lf 50031738724379)) (node (lf 50033081294923) (lf 130851414065194) (lf 50033081294923) (lf 50033081294923)) (node (lf 9445818464106941382832) (lf 9076870068527682142312) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3539321)) (node (node (lf 1342130966160048171) (lf 810740297004122152) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 64327135158293) (lf 9002956945263654748180) (lf 64327135158293) (lf 64327135158293)) (lf 69827377979451) (lf 1080953530968047640)) (node (node (lf 135252682408119) (lf 9371909858729212428340) (lf 135252682408119) (lf 135252682408119)) (node (lf 51133398278171) (lf 111055640870948) (lf 51133398278171) (lf 51133398278171)) (lf 3375377) (lf 963862690173468712))) (node (node (node (lf 927828394321764490) (lf 1135009371618508858) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 516129) (lf 9224065668171392303116) (lf 516129) (lf 516129)) (node (lf 136905372803273) (lf 1098986069003108394) (lf 136905372803273) (lf 136905372803273)) (lf 3277139)) (node (node (lf 85837127663781805736280084) (lf 6715371531134182948888) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 114912858300615) (lf 84672327663636) (lf 114912858300615) (lf 114912858300615)) (lf 139104933028083) (lf 3441023)) (node (node (lf 130854635823246) (lf 981877083783921704) (lf 130854635823246) (lf 130854635823246)) (node (lf 134705007206597) (lf 13288816666) (lf 134705007206597) (lf 134705007206597)) (lf 1135045111048782010) (lf 900827138327379996)) (node (node (lf 12416622761) (lf 7896107285733515526202) (lf 12416622761) (lf 12416622761)) (node (lf 138003407855819) (lf 1126015363751493668) (lf 138003407855819) (lf 138003407855819)) (lf 3293467) (lf 927836092177694764))) (node (node (node (lf 46732801155093) (lf 116559171977292) (lf 46732801155093) (lf 46732801155093)) (node (lf 1728707) (lf 137448349712396) (lf 1728707) (lf 1728707)) (node (lf 16913399980) (lf 1107993268392067122) (lf 16913399980) (lf 16913399980)) (lf 3440993)) (node (node (lf 1302559) (lf 6863008534118911098904) (lf 1302559) (lf 1302559)) (node (lf 5436465229) (lf 9932521492) (lf 5436465229) (lf 5436465229)) (lf 136905775538359) (lf 900809545336029200)) (node (node (lf 11879686289) (lf 7379517379178834346028) (lf 11879686289) (lf 11879686289)) (node (lf 14564384979) (lf 1125984577425653786) (lf 14564384979) (lf 14564384979)) (lf 9445872513900345000124) (lf 837759151492251678)) (node (node (lf 104466222637210) (lf 9530515506) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241820701) (lf 13556596786) (lf 6241820701) (lf 6241820701)) (lf 3227941) (lf 954858789453594670))))) (node (node (node (node (node (lf 1335435) (lf 1116988376039227438) (lf 1335435) (lf 1335435)) (node (lf 4094124085) (lf 945837291111456788) (lf 4094124085) (lf 4094124085)) (node (lf 16980353243) (lf 16509747250) (lf 16980353243) (lf 16980353243)) (lf 3260715)) (node (node (lf 86321931657349) (lf 138549404860492) (lf 86321931657349) (lf 86321931657349)) (node (lf 178126521466949) (lf 7453367388276404027404) (lf 178126521466949) (lf 178126521466949)) (node (lf 69826572574799) (lf 135253218738226) (lf 69826572574799) (lf 69826572574799)) (lf 3162467)) (node (node (lf 105014032031887) (lf 7896044216647034552344) (lf 105014032031887) (lf 105014032031887)) (node (lf 7583965261) (lf 127553281785876) (lf 7583965261) (lf 7583965261)) (lf 140204310192311) (lf 963859940119330832)) (node (node (lf 8855234388183685070992) (lf 7379535393577343860780) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134471) (lf 909835986715361306) (lf 14430134471) (lf 14430134471)) (lf 115457138711704186097745982) (lf 107212987531294))) (node (node (node (lf 10403029131) (lf 1116991674574110772) (lf 10403029131) (lf 10403029131)) (node (lf 16980091061) (lf 945863679390810145) (lf 16980091061) (lf 16980091061)) (node (lf 778333) (lf 16778838138) (lf 778333) (lf 778333)) (lf 3350935)) (node (node (lf 14362787992) (lf 1135023667417153620) (lf 14362787992) (lf 14362787992)) (node (lf 128106595147973) (lf 13154500676) (lf 128106595147973) (lf 128106595147973)) (node (lf 13577380161132323209264) (lf 9003083072441500418116) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3178869)) (node (node (lf 1384489) (lf 981870486714155036) (lf 1384489) (lf 1384489)) (node (lf 185823505596499) (lf 1125981278890770452) (lf 185823505596499) (lf 185823505596499)) (lf 136905775325369) (lf 878301993096364056)) (node (node (lf 134702859460757) (lf 9371765743541136310324) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564384969) (lf 15570108452) (lf 14564384969) (lf 14564384969)) (lf 2105593) (lf 819747502097350696))) (node (node (node (lf 6346382602072256233604) (lf 102265520750650) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819325103) (lf 1107963583054921740) (lf 12819325103) (lf 12819325103)) (node (lf 1597603) (lf 134156391448686) (lf 1597603) (lf 1597603)) (lf 3293515)) (node (node (lf 102815008792731) (lf 5756068777307456864272) (lf 102815008792731) (lf 102815008792731)) (node (lf 113263322349706) (lf 130855172423790) (lf 113263322349706) (lf 113263322349706)) (lf 16577880275) (lf 3309947)) (node (node (lf 24741897609229) (lf 7379517376979811090472) (lf 24741897609229) (lf 24741897609229)) (node (lf 134704738771155) (lf 9224470996535902896148) (lf 134704738771155) (lf 134704738771155)) (lf 140204713140467) (lf 756694358065217564)) (node (node (lf 8120639543) (lf 7896044233139708969014) (lf 8120639543) (lf 8120639543)) (node (lf 50033349713947) (lf 945863679390810148) (lf 50033349713947) (lf 50033349713947)) (lf 3277077) (lf 1144006675268616232))) (node (node (node (lf 97316511015053) (lf 927851485340483656) (lf 97316511015053) (lf 97316511015053)) (node (lf 1564857) (lf 1098955282677268492) (lf 1564857) (lf 1564857)) (node (lf 136355549880488) (lf 1071967769371164714) (lf 136355549880488) (lf 136355549880488)) (lf 3359063)) (node (node (lf 121506572230805) (lf 6715389545532692463640) (lf 121506572230805) (lf 121506572230805)) (node (lf 131405666967695) (lf 9002704743684521541652) (lf 131405666967695) (lf 131405666967695)) (lf 1135043461982863572) (lf 878285499884830736)) (node (node (lf 7583703087) (lf 8043744278822639026216) (lf 7583703087) (lf 7583703087)) (node (lf 8117540287063797563540) (lf 134150754304026) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 14020102025499227619388) (lf 954870333855924252)) (node (node (lf 16711622809) (lf 8043744288718243676218) (lf 16711622809) (lf 16711622809)) (node (lf 990912328639266970) (lf 13153894442) (lf 990912328639266970) (lf 990912328639266970)) (lf 3473693) (lf 981891932693938220)))) (node (node (node (node (lf 13221601413) (lf 837768497676632116) (lf 13221601413) (lf 13221601413)) (node (lf 4094074925) (lf 294945) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 115461874925636) (lf 16980353181) (lf 16980353181)) (lf 3522863)) (node (node (lf 117110136348821) (lf 963883580894396494) (lf 117110136348821) (lf 117110136348821)) (node (lf 116561454579844) (lf 108861584424980) (lf 116561454579844) (lf 116561454579844)) (node (lf 69826438094895) (lf 1098993765584617522) (lf 69826438094895) (lf 69826438094895)) (lf 3309923)) (node (node (lf 270365) (lf 8043681219631762702360) (lf 270365) (lf 270365)) (node (lf 7583965201) (lf 137448886583316) (lf 7583965201) (lf 7583965201)) (lf 1144050111280234678) (lf 1134996725959720976)) (node (node (lf 168229171806259) (lf 7896107278036934131756) (lf 168229171806259) (lf 168229171806259)) (node (lf 1777753) (lf 9002920919765170602010) (lf 1777753) (lf 1777753)) (lf 140204578824383) (lf 963859941058854942))) (node (node (node (lf 13624369291) (lf 900819991971561526) (lf 13624369291) (lf 13624369291)) (node (lf 1564735) (lf 1071967769371164705) (lf 1564735) (lf 1564735)) (node (lf 778273) (lf 134153975529546) (lf 778273) (lf 778273)) (lf 3473729)) (node (node (lf 12416393365) (lf 1135024764781297750) (lf 12416393365) (lf 12416393365)) (node (lf 128107668906181) (lf 15570419816) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175194345) (lf 1071984267951456360) (lf 16175194345) (lf 16175194345)) (lf 3252619)) (node (node (lf 12349472937) (lf 9371900838335818137628) (lf 12349472937) (lf 12349472937)) (node (lf 1089990970819895490) (lf 8560172037099036901396) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 9445854497302812360920) (lf 900827138058944536)) (node (node (lf 134153036538004) (lf 9371783757939645825076) (lf 134153036538004) (lf 134153036538004)) (node (lf 16711885013) (lf 16778215460) (lf 16711885013) (lf 16711885013)) (lf 3318163) (lf 900812295390167080))) (node (node (node (lf 774704907278172292) (lf 954865386523361338) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819292319) (lf 666609714020384780) (lf 12819292319) (lf 12819292319)) (node (lf 66528037642281) (lf 137455329034356) (lf 66528037642281) (lf 66528037642281)) (lf 3440973)) (node (node (lf 837756402579759242) (lf 7379481334988652527632) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 51132458639373) (lf 1071972169565454418) (lf 51132458639373) (lf 51132458639373)) (lf 68727597867061) (lf 3441021)) (node (node (lf 1433647) (lf 7822320299542938452008) (lf 1433647) (lf 1433647)) (node (lf 121510330785941) (lf 909811792090529818) (lf 121510330785941) (lf 121510330785941)) (lf 139105067229371) (lf 783715955829489692)) (node (node (lf 3825541145) (lf 8043681236124437119030) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608357357895706) (lf 127556637229092) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3408153) (lf 819749701120606252))) (node (node (node (lf 936836693155233932) (lf 981894680869027912) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1548465) (lf 107761535320076) (lf 1548465) (lf 1548465)) (node (lf 7449960523) (lf 1108019656671526954) (lf 7449960523) (lf 7449960523)) (lf 3539287)) (node (node (lf 121508719730837) (lf 6715425574329711493144) (lf 121508719730837) (lf 121508719730837)) (node (lf 131405532684431) (lf 882786895388770324) (lf 131405532684431) (lf 131405532684431)) (lf 2023543) (lf 878294295977984016)) (node (node (lf 7583703081) (lf 7379481350381815316524) (lf 7583703081) (lf 7583703081)) (node (lf 9003002018649834291348) (lf 945840589646413850) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16980599029) (lf 1116982328255512604)) (node (node (lf 67623924949035) (lf 981901273039798348) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810525) (lf 15570108458) (lf 1810525) (lf 1810525)) (lf 3408159) (lf 810743601377476654)))) (node (node (node (node (lf 335897) (lf 107214463926324) (lf 335897) (lf 335897)) (node (lf 8389107757) (lf 130849265975329) (lf 8389107757) (lf 8389107757)) (node (lf 8523604059) (lf 135253084520516) (lf 8523604059) (lf 8523604059)) (lf 3309875)) (node (node (lf 954862087250813060) (lf 1135020366734786638) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 117661570228418) (lf 108861987078170) (lf 117661570228418) (lf 117661570228418)) (node (lf 140203773255855) (lf 1099009158747635762) (lf 140203773255855) (lf 140203773255855)) (lf 3285391)) (node (node (lf 1319069) (lf 8043537106642709839900) (lf 1319069) (lf 1319069)) (node (lf 16174948553) (lf 1098959680723828756) (lf 16174948553) (lf 16174948553)) (lf 113643749955258445950812216) (lf 756694357796782104)) (node (node (lf 33538661834773) (lf 981879282807177260) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973401625) (lf 9076897047244492931098) (lf 5973401625) (lf 5973401625)) (lf 1153061709118554302) (lf 1134996726899245086))) (node (node (node (lf 42334217707533) (lf 963870386754863158) (lf 42334217707533) (lf 42334217707533)) (node (lf 8523341883) (lf 78074721107980) (lf 8523341883) (lf 8523341883)) (node (lf 106390194915959185433296928) (lf 130855977467986) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3178821)) (node (node (lf 1269787) (lf 1135026963804553306) (lf 1269787) (lf 1269787)) (node (lf 1044953874766045382) (lf 16778379386) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16175145169) (lf 1126030762014883950) (lf 16175145169) (lf 16175145169)) (lf 3449251)) (node (node (lf 127555698294953) (lf 7379481348182792060968) (lf 127555698294953) (lf 127555698294953)) (node (lf 51132995625029) (lf 1098987170662613012) (lf 51132995625029) (lf 51132995625029)) (lf 9445854496202495295672) (lf 954870333587488792)) (node (node (lf 1396180759832100919) (lf 1144013269854945332) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 16711884953) (lf 137447141097508) (lf 16711884953) (lf 16711884953)) (lf 3514795) (lf 927833893154439208))) (node (node (node (lf 113811198713999) (lf 981891933633462330) (lf 113811198713999) (lf 113811198713999)) (node (lf 17114325151) (lf 84671790792716) (lf 17114325151) (lf 17114325151)) (node (lf 1621361844068098088) (lf 134148203626538) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3162451)) (node (node (lf 1286173) (lf 9371648634557661675544) (lf 1286173) (lf 1286173)) (node (lf 1504253957957607498) (lf 1108016359747272814) (lf 1504253957957607498) (lf 1504253957957607498)) (lf 1675407239156768820) (lf 3359103)) (node (node (lf 104465417232526) (lf 927833887450169384) (lf 104465417232526) (lf 104465417232526)) (node (lf 134704738771141) (lf 10335109146) (lf 134704738771141) (lf 134704738771141)) (lf 1144052860663513306) (lf 819744752848519196)) (node (node (lf 12416639145) (lf 8043744286519220420662) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139083) (lf 1126010965704917028) (lf 138003542139083) (lf 138003542139083)) (lf 3522841) (lf 900827139401121836))) (node (node (node (lf 1220629) (lf 1135017070347386952) (lf 1220629) (lf 1220629)) (node (lf 1614019) (lf 127552744914956) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 945863679390810162) (lf 7181262891) (lf 7181262891)) (lf 3318163)) (node (node (lf 8117414157133615939732) (lf 7822230218754297856024) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1071971074416623758) (lf 1098959680723779604) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 69826975031351) (lf 819744752043212816)) (node (node (lf 11879702673) (lf 7822230229749414133804) (lf 11879702673) (lf 11879702673)) (node (lf 1540295950055702615) (lf 909811792090644506) (lf 1540295950055702615) (lf 1540295950055702615)) (lf 16980598973) (lf 774708756708950046)) (node (node (lf 94905178124558541550600218) (lf 1071933684510367756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869853) (lf 16778215466) (lf 6241869853) (lf 6241869853)) (lf 3522847) (lf 900815593925050414)))) (node (node (node (node (lf 4899151889) (lf 963869287243235380) (lf 4899151889) (lf 4899151889)) (node (lf 12685107357) (lf 1056810) (lf 12685107357) (lf 12685107357)) (node (lf 6376054815) (lf 15570878568) (lf 6376054815) (lf 6376054815)) (lf 3359031)) (node (node (lf 14429905049) (lf 981901277938794580) (lf 14429905049) (lf 14429905049)) (node (lf 7047028805) (lf 9529802788) (lf 7047028805) (lf 7047028805)) (node (lf 1144046262788145326) (lf 1044943978355294276) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3457393)) (node (node (lf 1315079681447624741) (lf 7822194192156302082076) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1728595) (lf 909808493555761172) (lf 1728595) (lf 1728595)) (lf 136905775554777) (lf 783715955561054232)) (node (node (lf 64324987297813) (lf 9371909854331165917228) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901705) (lf 13153894436) (lf 8120901705) (lf 8120901705)) (lf 1056889) (lf 878296496611885096))) (node (node (node (lf 95117487743115) (lf 1135007172595253302) (lf 95117487743115) (lf 95117487743115)) (node (lf 4228243487) (lf 108861181755404) (lf 4228243487) (lf 4228243487)) (node (lf 1153042465383121056) (lf 130857453863016) (lf 1153042465383121056) (lf 1153042465383121056)) (lf 3342661)) (node (node (lf 50031738740763) (lf 1144046257687216240) (lf 50031738740763) (lf 50031738740763)) (node (lf 1486246156383649867) (lf 137448483930154) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16577896691) (lf 9224480056511715786868) (lf 16577896691) (lf 16577896691)) (lf 3187075)) (node (node (lf 1342130966965354539) (lf 7822230227550390878248) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 64327135043605) (lf 9224317874148572020756) (lf 64327135043605) (lf 64327135043605)) (lf 68727731871803) (lf 1116982327987077144)) (node (node (lf 1515577) (lf 9371927873127721943092) (lf 1515577) (lf 1515577)) (node (lf 51133398212635) (lf 115454224252964) (lf 51133398212635) (lf 51133398212635)) (lf 3408145) (lf 981877088682983464))) (node (node (node (lf 927837190414786698) (lf 1144016570873266234) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 499745) (lf 9395535884) (lf 499745) (lf 499745)) (node (lf 136905372803241) (lf 1126007667169984554) (lf 136905372803241) (lf 136905372803241)) (lf 3293523)) (node (node (lf 85837127663781805736280076) (lf 7822176175558769311768) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 131405666967755) (lf 693635709294297108) (lf 131405666967755) (lf 131405666967755)) (lf 139104933028053) (lf 3473791)) (node (node (lf 1450033) (lf 1144006672785178664) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 111061009776666) (lf 121510330671253) (lf 121510330671253)) (lf 1144052310303523002) (lf 89620667269148)) (node (node (lf 12416622745) (lf 9371846811632964010042) (lf 12416622745) (lf 12416622745)) (node (lf 120410684874907) (lf 1099005860212703268) (lf 120410684874907) (lf 120410684874907)) (lf 3326235) (lf 954857689941966892))) (node (node (node (lf 46732801187861) (lf 116561319460940) (lf 46732801187861) (lf 46732801187861)) (node (lf 1613893) (lf 76969169731596) (lf 1613893) (lf 1613893)) (node (lf 1966252) (lf 1126007667169984562) (lf 1966252) (lf 1966252)) (lf 3473761)) (node (node (lf 10551960982613844549658) (lf 7822239225953552613400) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 5436465225) (lf 107762072190996) (lf 5436465225) (lf 5436465225)) (lf 140204444672215) (lf 900827137522073616)) (node (node (lf 16174686381) (lf 819749695282135084) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415303) (lf 7453367395972985421850) (lf 135804250415303) (lf 135804250415303)) (lf 2089087) (lf 878304192522305566)) (node (node (lf 137451705696443) (lf 130851414220910) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369933) (lf 14093533234) (lf 8389369933) (lf 8389369933)) (lf 3260709) (lf 954870335063883822))))))
set_option maxRecDepth 524288 in
private def p28401 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x361e1098dbe9a9b044c6d94d2d87ee371a4b6c5a11b0d16a613b8d4c8b4b07746b2411783ba34ca03ac11b00e901be08d806e80e7046c03940f7822e03da145c277051501c608d807081eb045c07a40f3822e03ca07cc11701f10b1e13d82c6897b16a425e428f84ee0a3a196c27d06590cae13e832a8b4711dc160428984ee0a2214ac27905290a4e13c8292865f09f4197433184fa0cc2162c27b058902d608c80b4859309ec16445378b4e14da2ccc5a30b3114d62d385348a67169c29945318b4e14c2297c5a70a5d042e08a810a8b2f168c2cb45958b4616522c9c5a30b2515f62d2857c856b046c15a46c3831e185409f463384c610dc4b686328c5318a413146af84c618d431946159a5a1852345c10300b90a5e13c82ef052d197e2208ce50d1e1a2c33b86af0cbe1b0c6ea83269baf00ac6eb4de7878a05761618d2b064d056e0ad826902b91a7e18784370cfe1a8434f8d869bcb17e40904de389921122363c3bb19a9191e2a286c70c8d35d60818d74823f066c08f466d8caa1a8433646c58d2e1b12678ccf1031935e60cc85aa8bf311046bc85f8999711b42c08cca9bc311cc1e582c29997151466586c29bbf051c09f4ddd86ce139a6edc10301511a3634683269bb311d46614dd782060182348c6910881375627b8544998311dc660460588ee18126e9c17d00e10ad618d818500e50ace159843d056912ae2d084aa9ba30c640384dcf82ce12a207dc11701f5373610c856a9b970e9c188843e9b930a0418282d29b37043417e8d67886e366c080462b842616740b08d670c5636fa6e3c10f041602f406e4dc5872e02b26e1c113006a10040704dc1821e085401980e09b7f16741fd84d30ad92c760cd819f163936f6261827d06aa0cba6ddc1d30746170621b85c1015936e60068d909b6f04bc2334db58d46170e34185c29b6705c418780648b6f043c10c84030b6e36726bbc10f1aed36c608881d3074602b46d0851a9b5f1b4c2f4c6830bd1331e25f84488c571b2c31545f784f2130c66345b98b7217da6d6c44f03a2347e68f84ac9b5707cc09f4da984f211226d3c219080615a46c085169b4b073408783a300f202b22e8c6b70ba118b631682628c3f1b6430f4da3821e02ec20c8d439a86037a6d0c6bb0bab1a0c2ea4d9f805a002a6cec21901c136162678d849b3717b433c45c18ba21adc33e45b58b6a170234cc6990bdb1b642f64d7b9af619926ccc27700220a3a309c6130d5b1b043564d9788ca04c26becd7d0509365604784e69b270a1c667cd7d024516b622081eb0d1616b46674d91804e002a6c7c637050d1a1e34384409983110466082be8bc7178c36685ce9b1b16d434f403f807e002a6c5c02900153626017800a9b0f05c418784ac9b0b084c2b64d838432100c28d856d1b031acc365c6cd0d9535fe6bf82868b5711042d586869aff18fc30181249afb180431ec6770c7935ee35b86ce8baf16e42eb4637888218dc6bcc6bf0d0d35de201821901ba16de2f485b70da615b26bac02b01a935ce08180d09adb0e1c6b14605827a18142d6868b1ad935c6015800a9adf067c0924d6d88ee11026b5c5a3087d35a622f85369acf08e40e082629acb05ec097462d8b6618b26b1c279052d35866a180e09abf009c0254d41886e35041a24d5b886e356c2c24d5d886e34946adcbdd0cf1356608b8409087d1b5e36b86d90d91355e6a483e69aab09c413381569aa713042244d51875a0da26a7c2770622353421f83ad051d3536202828e9a9718ac1314d4986560cb426483ea851b09dc1464d3d9a7a098a6a3c49b05ed3516262850892db16e434246b58b36167c4b645b38b661ad26a1c4370bc61b3433d434187e2104c1a041a1846206821a0c391064210dc1a08d418cf6198e36686628d0316dc34084369a7f070427b82631a4a34f63148bdd8db21b5a5ebcbdd078e2f5a0d0c207038206241318d3d03411876366861c9a7b1874366862a9a77031432d85d98d5e176269cc4630a6d34de0bd8223029934d626284489a67088c0d54d31848a07f2697c5db1a5b1a5c3034cdd99ba04fa695c6430cb51b1e33b86c6950f09dc13d8a86859709ec16545898b3610742c44d298b16143a310c6d90c41349e2cd84210b1134962cd85889a471b342f14d218b4212ac68fc2630d3e1a843174d1d8cb61abc36146678db2199a329c6d90ca516be32f84db0b5e1aaa344c6890881182e16a8cd48b6316c430546438d5e190a68dc6370d7e184268cc605024216b42fe4d17867233fa301c5b10c0516ae2d585f90249345630285ad1a27196c1924d118672343e1928d0d850e342e66986569a13004400545c58d7e1712683c0d9018534161b8832699f3063467c83249a0719dc32f468d8d1a1102680c4d319ff1104192868d8d1a197634b865c99fb0a9c2324cfb8b52169423d4cf98cbe19dc30b4ce5888233940c74cf78d1a110267ac19b19d233ce0928cf18c2233be35f85f899db33a4675cce5088133a60cd818c998333043214ce788820634672c68d19c71a5c30a4ce1998a04fa66accd50585337e66d82c299bb182466dc6770c8d336666a82c099af003c6684cd59996190a669c6bf0c6d3346012800a999f181409f4cc38882330c0a04ccd8d5e1812665c5ad19931a2c2204cc7870e0cc2662c44119871814660c6af0d15) (q (ReplayFast.packedGroup 6 0x35d4792c0cf081203ea01ec2cd00793c8e0b8830f09553c8612984930b313c7e11f81009e3b05d409b4f1b83a6145a78cc24902153c5e1d683a505293c5619c8d0b8646342c1424f1384a23bd234ac63d0d293c4601682eb058d3c3e1d382b89e1b15bc2ac4f0b85da0b1a784c25702153c1e18a80749e0b05dc02b80709e0715542ca4e6b84aa39aa780c2510b293bfe16682829dfb0a7c1414efb862e12f277cc50b0a1e0ea429b4ef783c6028a1eec3dd1c453bd628385989de705ec10e82029de30c4c24a817909793bbe1d2827499cb11d46724eed8b161422775c3dd05913ba611480f69dcf00b41644e398a0638e2772c3a90a693b8e1c484c70659189e0f286269dc301e434b4d4b846207046a54edf880600e476ec0df1db736bc2b54ed9839a133c28b4ed784a2141c2ca4ed5876e079c05a4ed3830a01d2768c3a7076a029a767c00d01213b362f180ac9d970edc29b4ec9855e11aa763c4af1d8a095424c4ec5895e1272725c04f009205f40394e29895e11fa67dccfb1c9537d667d8e289b9733ec6fa4d5999f6372a6a7ccfb1a9d10fe67d8d5884eb33ec21f420399f609d2100c1ef03e62b820d7c20104ca080a0d6c1af04da06b26ecc1ef1bb13b0e68186aa9d8339c42554ce783de339a667cccf050934161dd8d049d7f0cf467f4d5b884a090c6ad4ebd8486161a75dc19d19d53ae65ee85869d6f0ca41f34eb5888a155c06685589d67037c6a685b50bcd3ac60e983a30a323abe2558d8d0d713ab666484410c863aae68182c305aa34146b1460b86e2182c6b1468b80561a2a754c38b03793a9e1e383249d4b0ce41424ea3804e038c0274ea1801a038c04c4e9f85720a526a1c219006a350a74ec01105153a6e08782150072350a74cc5ed01fd3a5e07f85b9086d3a5633f86869d27067c0914d6f828e35ba748c47719853a3e1c383309d1b11b42204e8b88ea04f2744c2eb1cdd3a1e03a805c9d0b0ce46d34e838f821f1c24487a09d03202c24388049a33346409f4e7f8d9619e24b6c96d1b6a353273ec02b019e010402d4e7b8c6e0a1266fccdf0c1133960f78ce49cf30f14193468d878a1a32675cceb031539de1c58d629ceb0e2c14a4e738d121a1422d4e719b1a1b7a737c029058d39b632a86de9bcb051c6f246c383de1b0a735c4970b3139a607a80f9044a025a733c40d043e03e2732c40507d5398e129810a9cc3078c05a4e5f89920f8419744578a26115a72ec24d1cb707640de4e5980ba05dc03a4e5785320a5272aca75004a2ab252bca57004a2a4a729c6cb1a95394612481fc9c9f0f847114e4d843607f26c8c27d1b21392e111817304e93926289845a9c8f1304272855c9c8b144c26b4e4386722c2a69ecd3d0b0d39061e38cc90882190c6818d689c7f0dc46b14d1b86460a641b8829480a3346c0c6404d80a200040264e3d85c6385271dc55904a2166271cc1db0a6538de09f8e358c2a0632719c351051938c61c382949c5f0a9c1454e2d869e0cba22ac51308a936b614c8dac9c5711a423281e50a6538a61e9843e9c4f003c1454e2586a20cb2711c4c90661388666982829c3f0b0c695cd2b06493876116855c9c370cf41914e19840e18ca01ec283007a16ec31f4e1782ee056270ac2a30525384e15382929c2316cc36e46258bea1892707c6550cf9383615382949bef37dc2204e0b88d211940f28e09875214ca6fbcd031bee0a22703c277089138160cd818a9c0706f4700c1d9014937fe6df85869bfb0ccc1474dfb8a2613626d3cda7088137e6081805a9bef0ccc1914df583f207ec13a4df3876e025a6f8c40f045a03ea6f7c6b30d9615a26f6c67f0c2136b66d682929b6304b40904d699ad20b0c1b88db09bd70f1c149829505aa0dc41618d2b1ad137a668186009bab0a641414dd385de0a4a6e8c1991b8d373e68c813c9b9b13042b8855c9b93066c6e3ccf303153716013800f04ee002a6cdc23f1b3536fe34086e09b770a64149445589f211542bf84a3093136c616a8d629b5b0b5415f4da79a060c8a6d1cd2b0581343668683229b3b009c07180d29b0b09e46c84d83878e0b0a6b4c3c7064d35860bb80729a930d8c6cc4d3f847a34fa69cc16f1b591b660878d608d9b16746d346c1822236ea35fc59d1b051ade1fb8da28d5309f46a446a78b42373a350c59f1b611a5e0888dc48d270fe46e446838b3a373233bc59f1b0918d60878d9c8b4f169c6b446278b4e34e228dc59f0a3514662cf851881bf043c06f40dd821e037206dc10f01b5038608780e08b0b166c2c245878b36161a2c1c59b0b05145e2cf85168acf16742b3406582260192253c5a1094d12962d084a4895b168425640ad822202b22b4c59d0ad115b62ce856c8acb16742b2456b8b3a15aa254c5a10951183e31a860e8bd718d42f545f58d0617d230cc6270c31177e31385de8b97189c2e545bb8c4e16ea2eec6770bb9172633b85c88cab1a8432a46518d421942306c6a10c1919ae35b866a8ccb1adc33246738d9a19ca326c6cd0c99188e36686228ce31b64338468f8d2e1aa22edc6970bb5171e34b85c68d0b1b04349467f8d7e1a9a220c68f088110de34284368cfb19fc21b467b8cfa10da33cc67b086d18c633c843684c718c4131462f8c5e098a66bc27719ad03fe08680fe82030434080411b8236374a6d9c11b1ba1) (ReplayFast.packedGroup 6 0xbc802508181c6033a83fc1df0355334613c8cd0a0fb08740fe507b8ade155a7cdc339033613641918f9b031541e614c8d0a9b3f09ec6cf5077895e11927b6c4711ed941d62b7847ca0e70494838c56120df050c24050358ade120265bc3a50a1932ae25f851d09cd31961998cf718c7338c362818d206a150a630cc61195611dc6324c6188ea11cc6304ac9959232dc2388c64959311d42368c6295732ae423a8ac8a0db0f24655506b88e633da834c56f08f5419e2398e1ea0cb06040394d69878e19843248d68a0c70c6415c5061895e11a282fc4730d21417623b8c28a0b7075c0de505984ae166282bc4730c1541560a1847ea0a7155c2ae824b03f941462b784eca09f1534240504d83d63ce2825c1ef078a197a635cbf708da2fc2633cc6b08da319a7aac339202d0f6616e827507b20b2270fc3c51c3e3d52755ccdb1d553376166814719b9346e19c8d1a8d1b199c1bb460b878a182c3465049878e30ca70fc2d51c3d18b63168516999707cc6654d059a0a0b2a823c2eb1ac540868108508a08b33340a18ffaa0872eb425f8baaa083349481fc101207b16e4371503b89d613a42b88366a07307bc5b5503789da139c0f08ee4a06b158481a4bb783da07c45db5035832213b2079c22901e52f460ce8bd0a067095424b8596a06311bc348502f867e2c52801c12d200540b61728274a0570f8c7b0502995460bbc5f8502788de1102812c3e305913e8e2388fa2a04707bc0c74d3b9a760c9280bc6610c7e346a7d1c33b202e0a647d150218a1a09442cb501f87ce157a80ec6510cf9401e80386909fa711dc7e9501b85aa018280cc1ed1ff6185630a8ce8a02f0cec73d50158cca0d0a6d1c3c71b46404e19c8ea6a023162c2af46c98d9215aa7ffc1ed1ffd402619d9008a01f051c679500d83322952805c19b03322c5a364c6c90ce20f3a804c339162d401e3019002a00b0f8c16550038332048a800c1d503513ffe304813e9ffb0eec6804ffb83da04fa7fcc1f119d93fde00b80829feb10ec1784ff382ee080a7f8c3a506cd3fbe3008dad8c7a336c6d682829fdb18f46818d1b9a360a127f5c0e301253fa616e82c69fcf10ec7254fe582fe06140254f8f835608940494ccf853e333a31bc6371f1d333e0968cce9fc70e941b74fe1843606aa7efc1df01253f7607680929fb711c43484fd9844207f27ebc24504053f5610f80f69fa707b46764abb9fa62b342388aba9fa711bc23b8abc9fa310ec21e836e9f9f162c2ab4fc9865a3f241984fcd81da02627e5cac303362b527e4c40506dd3f1e12a85969f8b052c0a482029f87195c6778cd30cfe048c142845309b137b66f684da9f830f1c0f68cf89f7f0f1c1604fbd83d633a21b6c47706d93eee1bc82949f473e8c14a4fb985560e0414a4fb78c02048a7dac40505913ece23b82c29f630ba46b14faf85d235b27d6c00d012d3eae1d580969f5300a416f82c69f4f0df4196436d888218f47d1836c9f4b11cc2fc4fa386e2369a72bc2d51ced0db672b828486d70db421c836a9f431a3c2ff4f9f878a11cc67f4f9d83de11d46764f9b86e206c4288850c9f330ba41634f9782f2055a7caccff07760b2269fc59b1a7d1a7e2d0869e9a3f044c68f4d5b821a356a74dc4011d3534e62cf8d389f0b08c47c24f7782263dda323c0290c8d352e1038d4a8d83167c3604db582e236d27c1c1671f053b860e58ee09dbf085c76f4d778b3a35da7bcc3a31ef13d961878f649e57100c795413580220d8c1464133826a09c40994f1b87463c6a798c02d1e613a8e0068ea29a5313146944eed898a3bb2341c4030d0518d620186348b4f07942d34f47875e3d1a7c9c2570b29189e1d986269d97079c7654e39875238e2769c31b1da53c0e1258f029f230ed47304f8f853e0a127c6c4af08cd3e2e188828a9b6b0c3c0328db51ec93e261cf844d0a313e1e0b981568a9f08842a7857c9f0b081c0e0862e9f07122c2554f8182ea3dfe12681569efb09c413781a89ef70c441634f7983a614627bbc20902d61aba282c50508913dd623081369ee712442cb4f718ba202b268fc171061e347a7b7c3f50ac916be0cd85af06453db60a385aa9ed7151c23d4f69895e126a7b3c2ed05953d960b884a89ec7215442b84489ec300a41644f5f8a3a11927aec3c519b13af62128ebc9eb737bc28d41b58c52187c0da4f598cf6353e33583728c8f003c73782c91a9e0a2a2c0c46f03e20f2c6f085810c8d3d5e20480f69eab0a4c6b18f5385320dc46854f519ea22bdc19d8bca9dd310247744f5186720cf45774f4f828e048274fcf3f1d3d3d360ef808d076202d2511c12d14452896205822d011603ea50cca25033628627a5c0c91e93102407c4f4783c2138c29b4f4582fa01d27a1c3b106c93d061ab835d04e93cfe14a83111ac53cf611181a89e7708ac0b9814c9e7313042b7855c9e6f0a7c0968db108b21a142fd4f35862612f2754c3531b3135ce0008d729a3b0ce46fd462588e21102139c00f051d09ae23983c5064a34742a141f7846a07dc31280fe82330a9c234411584e60454135811901463aa40524f338b161262798c2eb00b933ce679818c9e5f06640c64cdd8b4611dc66e4f2d81ba03fc2f685e09e5708642b44f05862a3c1200cc5c90c7a020c00c82849d6f101475b4f2987920c9a793c02b0206))) (q (q (ReplayFast.packedGroup 6 0xa6c1438b9b17ca066435b84e51a1b41bc09246b78b562fdc028829b0cff11142e3c56f09d116be06b829d000e07ac05e867e8b572e6c5f28199050e0ccc2d585c719c602142d7818c8b57001c164906b17d50a762d58bf705360a1c5cd8be5053a2bec0cc882109ca0ccc240814304463cf409282670c0207fc2e48855010a16be06b86b68b570a6c1438b9b17ca0a7457d8199104213941998a1d1c8e07ac10d8cf903522fb40ef81dd069a0d1c39d87bf04ea008c43784f9862e11ea14ec05111020a1c00382c917d60a6c50e844506c62f9c1668a6b053a2fdc2b78f3909d212042ab81a504963f1214ec29b050e0d545f68333000e0b247cf8bea850f014400382c917d60a6c2228003051e0cbc27384eb17ce2fb41138287059a29ac2b78bf7078a227c19d8afb053a36742d58353849207fa14ec00705922fac222832f17da0a6c02884e70ade2fdc1e285af17c90a1e22280510536139c1978bed000e0b245f5888105070f142b78bf680a30a6c5f28003050e0a6414e828f17ce13e40c884e11a1a2204443828306a60142686c4f903c20a6c2708003053a0a3c5f382870766001c1648beb143a0b34535848108f63cf418b82750cb303b420844f9888a0a741978bed00060a3c5f3800705922fac14d8be5173613b427c82cd14d615bc5fb83c51042066457d8ea10b5f2d5c0d7909689f3111414e832f17da001c1648beb11020f142d78bf6853b001c1648beb0536132c5f28b9b0666137c271829d1102221c40a83f50332064c0ca8afb06c60d545f38bed1a1a0f141e385690d9e1b4c2e885e901ba1d7c04586970e610a7614d84e309be0a1c1d98a1d053a2bec1b0847b062e09d214ec333000e0b245f5829b143a2f945cd84450332208441482bd06a6206414e8bed078a0f1c0c686170c22172467780851dbe049214ec331069a3562143c00705922fac14d8a1d17ca2e6c222829d075213e45f6832f1b7a0a1c1a684df09c62bec0cc882108f60af440c8613862609d227cc29d06e2144400382c917d60a6c5f2844521322fd484d83c517ee196419183330ade13b42ab855d032215fc0f584f90c26063232cc00705922fac84d83c517ee42645fa829d06e2144414d84450cb21ab427c857f20f5426e5f2829d06e22e6c001828b17ce001c1648beb0536132c193888110de195c14082cd19de227c53584df09c6120445b88210286066409085b70ed601140108708a13339d45f4509783e2215284ac46b212711940c1812ea12314b41db908f814e0294846c24f0379422e14d8be5173611140c8819909d60d6c57d508984364002843c4e909ce143411281d5011e06a27cdc1af1b2707fc12480d08d6f2f9400381eb03e219fe0698b56850f0a6c5f28b9b088a0cbc6de833306a22bec5f38199050e364c31f81270b96020c096802317de2044271846a8b5f15bc14d45ab800e038c068429b800616ac5f3829b051d0d4e0f584450ac214fc2ae8bf685370a6c5f686b706e20ccc191867f0cad0a6e2d58be70d6e0a6c5f28b9b17e6066c50e8003000e0a3c194834b06a60b246ac81ad17d6206441082bd102916ae14d86b7074e0dc414c85ab17e6287422280031e2a2fb42d78333067e0cbc57d82750812101c049809903be342e0d58223090116be5cd8be517e60a6c14c819b050a18fc31d86030d1e16ba35bc29b05322e6c5f98be503361adc5f3908717da0ce468582850c7e18ec30c865d0d1e3e6c26c5087a10e06b42d58a1d088a0cb41a7834904e9421e5cd86b717ce0a6c14c85ab17e62f940cd8a1d088a207c8438333075a0a1431f863b0c32197434784d91f362fb4198840504e93e6e5cd8be5033611147cd818b09ea2fd2843cbe51736066c222832d10360ce45f646b78d6e3912838c1f117ed3ef60ea81df014d3916001828e8d6f2f945cd8bf30336000c00386b70b520d7c206834b1f6a06b45f68beb10420f1c33f8b570c223ef406946b785360eb42d58a1d04e919fe1998b9b17e62f940cd8cef0cfe16be092907109b50a6e14d829d852a2fa214dc5af0b562f945cd8bf3033611140018be905162f9c14d881b06720cfc5f68afb065e0de421f809885372f945cd8bf3033616bc4088003143a16ac5f4829305162f9c14e829b143e001c1d28275081a102c7da84050ea620a440a8beb104208641668a6b0d6e392c02480550ef516be0018be9052a0a2c5f383711c8a2fbc84281ab04de2fcc097846b075214cc1c285af17d942160ee81e108d539167228be89f87089c0d54e4597e62f945cd8003052a0dc41c38bed1c8a0a2c5f34e4583360ce47e183228b5739145f985ab05262fa27d0c4b108fd16ae7d08beb17362f940cd831308fe050c2d5846f17e20b8c5f44fa1800e0b1c16e8be89c8b001c18882c717d60c5c7d08bef08762fcc23f847b02861584115857d17362f940cd85ab024a11bc2ff8bf10d1e3ccc7228bf49f433e841548be89f433e8421e84b71c553e865f9908517d1135e7d084d6a10b000c1548f3f070a0a2c1b88bed0b5e2f9a839c26f025d16be5f28b9b03360ce480b85af0c0641ca817c339205d420e17590049b37108c6cd4d3f883a34fa1ecc02f07b11a7e089869e9a3f168468f4d5b8b36356a361c4750d8516de2ce85b69b5711d46d54f8386023e0a712c4c31c4940960179024a00b) (ReplayFast.packedGroup 6 0xa9c15282a31f320b2413a840708f612047d2c17f1df53d9e0168f669ef7040c6ed8f5f814a3cbe0ec80b49e170b1c000828a85830f141604eef828640d26f3c02d1e15168e16685a2926f11cc6f348db828e4062466c937119a007c46d4e71828e338271ac00700121122510c023010504f623b813c822b045451048c9804600844644cdf99be04f26f9c12f08d136262628fce995b03440fe435986b20d7c13a4ca9881e03ea5c5c3af1be52e261d583b106592e1e0c08074942f07cc0f78b4c93ef0e94205827491af099c13281a891ab093c05348d38a1a165236bc54b1f25068e0e08189034514f620e853d0b0a1b5c2b448d185160d9a463c8c7170e41b465448c7918e32b41e58b88918f0f1c1e28b8a8cf309ec6c4449f857a0fcc33c8673079d097621a826104ba10bc24384ab1ce2161a08dc10f0222234c46b8113118e1474038811b11aa05dc4688487093e27dc0a38a168e43360438ec71d00161c6c09c871e8e3b1c7409c87209b031ca4395800a946308a40a64a2b849a3fca513c17d02991dfe3be877f0015282e6c0851a940f165c284451d86361472502ca05144e281c19f8a30940b282c502833d1455282e19c833b141532961a6829c994708fc07f4ca183aa3f5a5ebc1ed1c6a3fea5c2cf39080a0f9a5c0c091012e103407c4b5196a22dfe5bf83c70792328a5bfcca5079632825a8cb8517020f145bf4b4f97ae2d545a883c5169d2f5e5eb83cb07922f4a723cc4b16ca0f2c6164e439c8630f45b083cb1851390e72183c9078a2d7a721d04916d536f667c8c0f182a0cf457f4cf999f2390c5824cf9867e0cec61c4cf183be028a30fc2070c3d287e18d84bc8c87103c07c461f839218a2307c60f0dc514760c28070853b130c197429b849a05e41014283876614ba0dbc4af034b11fc23d822b010b102c2be40518536069428e808509ca0144095c31308f5048e00382c6810b048c028cbe900a202145f3851d034a0ccc79f838505260dc483c8bec824701445cd808517ce14740d28333053a0a6c188831310223d7c4128bef08a22fa40918f3f070a180c80b8bec80a314740288f3f17d10146042851d087a01440d28405000e0ca41c68ff105063fa41f240858a3a10f40d2829b00060d447c586431c2a0e340d2829b06a21474001836306662f9414e805107762fb467c8afb064a198430c818b04622e6c32b85c5010a082c04181c519de286c50f84ef036e187c314812b17de2876156828a825704ac0914643853a2f940d2829b06a22fb41b18afb00a20eec19983250cc218640c581b10cae171404186138156029a308c0ab0149147602881a5080a287413a8f1717d10c9e2028eee834b01441dd8a1d034a184c1b8861117da0c9c32b8cef0a3a09d420386428a3b01441dd861306e218445f683270cae33bc67881a5053a0a6c5cd8dbd0246049c23584690a3a0c4c149838c9b7b01441dd861306e218445f683270cae33bc14e8b9b062e391a308c051034a28740038dbd07a209d47bd8b9b143a0a745f280511b7a0f7c5ab80071dd62fdc0f8818d0c2233bc091812719c606941e8827519e211a467b84b518d536f650e81a500a236f45ab83d504ea2e6c14e8f2f024a048c0a181271f4a3e9e18b847e9f4b33c425b84689e5f2fac0288dbd16ae0f847d28bf69c8f41540924dbd97d6111402883bb05362f9405b8dbd17ee0fac23981f1080e318c2ff86429b7b287467881a500a20a6c6fa84b720d133c63098cf117da0e1c5f44d0d89ce089c0d44cf197362fbc028861306e20a741dd83270cae33bc35bc12d0245190e14e8d0d1735184e0d2805105362874222800317d23cfc14a82750b52101c27382b908ba11ea2e3c1db014d16be0ea80a6834b0a6c22285af09ce06942758227035207540ef80a70b8e2fb4222829b0b5e13ac0d284e7044e06a457d8003074e0a348428be717de0a7c19d88688b8f1114196837917d106962228fa70b5e0a7402883bb17362fb40d28371074e0c9c32b8cef0246049c235843f825a2fba0d2c29b0006111421f81a50b5e139c21c80510b8e14242a483e90162024c06480a48b8f02c484745af853616ae1d4851f212110fe6f984ea853b0a6c5f28b9b000606440cc8afb053a422c1ad8df2853b16bc5cd8be503322bec0c88051143a000c003829d058e0c4413a843f1f6a026214ec5af053a287400382c707b22fa214ec5ab17ce0a745fb8b9b17ca066457d805105362d5c0d781f11086171c4278281108d171e202835507d116be14e8b9b17ca066457d8051053616bc202835507c916be14e8bf717d611cc5cd85ab17ce2f940cc8afb032201441dd829b088a13b420383eb19923a843218a6b059a0b022d5cbe51736066457d829b00060d8c147429d97362f940cc8afb03220a6c2229051050701441dd829b143a000c0038333080a0d8c1aa835b17ce2fb4687856f08f60a0c5f582cd14d609d41f3831b050f038c02442838c260b1a028c29b088a001c1648beb00a20a1c14e85ab15f60d545f683c517ee0a0c0c885c68507001c1648beb053a0a6c14385ab15f60d545f683c517ee2f945cd8445050615740f5906f19e50a0e00382c917d60a7414d82870b562bec1aa828317d916ae2d58bf7053641342d785c90c2e2e6c7978be48b5f2e6c5f28199050e0ccc04285af19e2)) (q (ReplayFast.packedGroup 6 0x20a43a9909d080a0d4c41080b7017a404c407509d80ee18d440d84cd00f6209c76a872286a718d44148445000e101441084812146101431a8753000e087480980d106a63b7e31a8815105208641f7853903f23b7c34187cb0da637342f4803101bd16b61b086350876111400385ad213a0ccc7da8405214e04740cc8c0516b22ff42748f4101a60344240847b08ee2fe40f5821d049205fc09f81ff040618242ab852b0c7a12f4142849105320a4c5fd50a78c6a0fbc222800710521d4c41082190ada1b4c2f480df0062051c3e58dcd043a428e2ae880f01a614fc5b5509d80ee18d422284ed16ce30140cc881b0c6a1114276908f80060a3c20883d51b7916b61b080770c6a111405b85ad033207b43a9880f01b206bc80984ed103629e4139841107a636f2809c1af088a10142ab824b1fbf07f476dc21d090116b603b8635088a001c60284ed09d20d347da840517fe2ff41e3876b104201e476a873a86c318d42d68cf91b463454602836115f9368e222800309da02645854d1583da33e400383331f6a12040a18cdd16162c0c1a68477160a3fec1e38d1499bb10140038fb519f210ec1b08359069e305461c8c2f078e1dac45b8cdd0b6d33e631a80030902050c67c8afd01322bf431a843b07de001c7da840517fa0d641a7847717f22ffc6d19013078e0b3432d876b116e2084666821101c236ac76d4cf9828618d40f6819b211e203c0188fde8b5b18d422280070b5a425c2408dcd043a33e4202855d01a62dac5ac81ef0336203a67cc4cb0c6a000c04c828f08222b7457e8aff07aa066c67c881aa12f00c431a8003000e013c23d8143029605fc8478b5915fa3a84048840501a2034c12480af0405423e31a83ef033620a43a9821901c217a4369868303de11d430ac615027d16b60018007211e013c0a18635088a001c84b8b0b15ba13b47da84051606034c23b85aca12f18d421d8003000e02641b0835906663ed42028c1516ce30bc069847703d604fc304863d00360a12847c635088a001c8478b0b15ba13b42029014a11f18d4001800701320d842028b67202b12040698fdf843a37327eec7c51aee1d1a7b7ced3093939366d78f2a96f3001c10d8f9a950b296c54281ed14b9296e0f981ef14b5193e08180ce8c6b18d4327848096df02f45c9833916f22dba5ccc85d10b613344274b93817a2e645b881ef16f52e3e5c78b93078a2e6231ac6350006089c2078579035a3f7c0d546658eca0a043af4659806600d43ec464f8cb215e43274659844618d400181ad1a6609c40ef8fdd0299193e1118635088a139c0f081a90c9e0eec32c8dcc8c9f199411184450c6a139c0f081a900ee132c72683ef00060a3c6e680ed0eca1d7c23d90150c9e1d6a332c223088a18d427381e1035201dc2658e4d07de000c7b788b7114a16a4443847b202a21d4327c39905021a4c1a286650c9d405621d843908ba0ae27b7c5b71c9b088c018814d04e205fc0d5857908f538b620983210722405433d4635881618d40188e4d0446373623d817f029918d62028e2d211e103420580071f6a10ec21c80030c6a120423d84cb06c2138c79e822302fe099c0df81dd03be07540a680491b9a1dac3b887130e8e1dbc84b83a31ede1b3c2d9851b0896114c15c875a9b9b132c21d83ef088a001c0878f71213a221c45b88c10b3e0e8c6e681fd03fe02dc06885392146155a6e6c8b7000e373484f509d89960fbc10c856d0d9e1b4c2d985e901be02dc0fe8dcd213a20e445a8f1b09de13cc2ca88b8a13b02dc7214f718006001c39d8741043215b436985e901be02dc05e81fd1b0118d60d6808d00ee1014716840d0816001c7da8003090211ec1118d3302fe099c0df81e1029a01247b890a1213a1cec3a086350bd21b4c34185390a7e42960ff8d80a14322d446086350bd21b4c34185390a7e07fc42d509d821e10ec22280070b3e0e8c84e8887116e428429c85570aba07f405b80d12147426484d8896a14322dc00381ff213f034c721509d9d9a18d27b8c43b07de1114003876b0ee21d7c389876f0b3a04441d190971ee21b3c2b5820d0eb207f40ff80b701a2155c84c87632137015424882f4a133105417e849e9ee30e8c7b850978a7214fc0ff87589c5b11147168ca50359423e21d8f4106b206b2845c1eb0ab93936205848095ef09247264a2387023c5c14a83b3076a04cc3ce8a231da20a541da871b1ac63c5c21e81d5014a093c57b801d0de12bde0018055021601cc037826f1fd606a2511c1330f3a1c6c3f587df088a000c3e584eb012e134403e8af7025a2d02507c44b1446283a83dc1d1089e146283cc05500e541b679f82749e5f029405483b11e5d41ae08180a4a09b034410f81fea093103c11680f6a0231314808502d865a39941984ff38af213b27f8c055062a3ea6085826900e52e561e28cd496f32e540f78b788d433ea46c086a110b53ea67d4871d02721a843f54fa98e3e1a84403486586220c5c799486390c621942244a2b9f520f5c13a4115822a28aa1acc11506b127de08a89f68537045414d4327822a0c9a650c11519410f6608a83d89faf04548164fc5822a3f127a0c1151e81191e08a86469de704547794cfb822a33ea6fac1151be9372e08a8dca9ab304546ac4d6b822a35aa13ac11504e9080e08a82029f9f045414782890002) (ReplayFast.packedGroup 6 0xc1478635081e02642228407065e169c589887d0eca001c0a18039009e03c2074c635088a13b40618bab000603a431a8099017a030c5ce819d15d103a6222863509da02f40618003051e03a45dc8bcb033a03b457740e9888a10241978003051e18d427680c301de03b4589887d113e0b3407480f18822299a074c00708120b24061844501e203a41e94411817a030c524819d14c103b658c80ec81df001c20482c9088a18d427680bd01862ef45ea819d08f61204579817f163228c2076c0ef15bd02f620880bd01d910460618635088a000c00384070816103c14782c910420cbc40d8099162615c42bd80e7969e16b406940bd818618d42228003000e2b84276881b017a102414782c910420cbc58980e701de0f4e8298b4e817b18d4570881b088a13b40618003013202f45a884110b520f4c589441195c210425a8c6350006026440d844509da423c0d740bd8c6a000c57080991036111427680c3101e02f42d48b1307a60f5450bca170a7d2c4e7a88bc717b20cfc57a453f97862edc5aa40bd8c6a203c3a9882901861114003882101a6157405e853f16a92b860618635088a001c202840d15c2203c58980d30aba07b40f78b5495c318d42068753080a2b8259dc445000e034c2ae8b4e967336bc06e4b198c6a000c7e64b13901e1d4c4148445000e2084069855d017a14fc5be4ae7879607cc42a40c381860142505cc57033e2c422d3c635088a3fca076c6350006282c2d3809901da03bc2078adf9b9a12022d3c6351416111456f8ff30b4d2b7e31a8a0b103610ec21c844500062b9c197828f1bea0f540d7880f16260cfc56f8b1903e22c42589cc5318be07c45b64ae78c6a282c40d8e4515c740bc62d833d1625282e31a840b081a10143a98a0b15c32d442404a0b90421d4c4148445000e203c2ae80d3017a14fc5ba45a7888a169c6368ae1065e10345054ae198ae18d421d84391bea0f540d78c7116e207c44074a0b8c6a1d4c222800708161014240882116a2203c2ae80d31725169e31a8445000e169c7da840b081a101463484810ea620841e28b510aba31c22d3c635103639141a6d00918b9030e1a6863507de035c2068409081e11142768481028611ec0bf8a31006203b402280e90186000c147832f078736f440d40c3800e0b24222832f00060a3c061819f03362c8458d8b1f15c20f1c19c889e8187001c1648445065e0f0c2d380c3191e066459e40c3878e030a2d3cae703322dea1e1cb3b0332322a061c8b7113e220438482130ada0c24368865105a20b4c23b833b164a2b9c7fd81ed0c121774061434d8786282c571834d0c6a11142d3840508f612040c18b51167213a40f2845f02612d46222821d0b5a155c1258cdc967318d41e18a0b15c6169c1a684810286101441080071f6a20a40938445101e157406980bd0a7e2e4c5c88b7d08ee17e408f45a794162b8c31a83c310520d3421c844509da391440d8b5102f62ce40a6826d026211ec40a85a708c2209c40884cd0502305235fc39d03a6133435f4b398c6a206c22284ed105210e4018847b1672169c5c74b518c6a0f0c40d844514162b8c2768829069a10e423e87cb16a2169c0a38b8f8e46209c03d84cd0b6d2dbe0bd8b4096a318d41a68003013210e47304b41843a05321e1ca0b15c60f0c23d4b3983c6000c0038d65009d0f0e1a6818315ca0d340c1812f14160f0c571874100f2000c31a8091069a11140f284e9161601e40cd8afc87870d340c18a0b15c618d422280030786112c098826704da07940f184e901222d045a884cf09a6228c2028481167242825a8c5b71aee2c940188147016e07b40a681fd0fa12d061f7819f00f201fc39a840509023dc459cc0311b990f0e1a6818314162b8c31a844500060f0c09881e503c613a40488b23964606640cf8c9496472d040cd8b22878716741a6818314162b8c22f8461167221cc5a88b6f0da21b4c32888850bd20844087843b07de0c143408b8f05a2037c34983c31146101445a4b8f806200d45c3870c96df361c34188a30a72101445a853f19f2216a5a8c34d07422b9439f4b3987de19dc1cf83a30e5a2b960f1812e94170d3431a83ef0ea62ce457287711416112c22f84610ede1d6c1cf8676941704cc1a64677839a19dc2678a0a967311ec572c00308160a3c3b286350132101c222832f0af236f21a6c635088a001c1a6840708160cbc1648ae30ea61d1c3b58575023a1d2c11585ad213d2b8e5a884070aea2b8c11085ac95c718d4001840b013215d4203800701a6000c205828f000e101c1648445065e15e45b78b2704022ce44278855171e2b8c19c8ae4964f2c9c0cd8b469673080442a83cb07922ce25b7c199033e01fc6458c9b16f60f2c44f4b518006102c1478635000e101c1648445065e206c4108d1501a6203c2ba8b510af22dba68ac407044215d42d64cf99db616b266ec1fd016e3b7a2d6c0071f350d8617e82bd05b10d4e0b98158869b18d41a987a50f8a1d1c1a687b900fe134c6d1434d8c6a0d4c3d287c504261d1c21d83ef000e3ed420287b30f7e0d842b686d30bd216b40cc8c0517fa3d041a68bf917fe0b341e380de8b5b0fbc31a83530f4a1f1410983610ada1b4c2f484050f7e1d1c7ee8d151a5a337457e4361880a001c0cf8cf90336425c80a8b5886a718d41b085ad033e)))) (q (q (ReplayFast.packedGroup 6 0xc44216c6ed003e1eba094c0db0a5a2e4418a831106c604a2214c31106c504a606d831505f6079c2b640db8a4214b426580bd088a07940f081db03ce06fc13380db084e10a413a8129085a1e943db8421083610543e387bd0f7e165478185490a721eac27687c5040e0ca42b4838d0d9e38542e8836700ee02b2216c52d017a036c13a842f085a109c29084cb088a07840ed81bf04ce14ac40688190842106c20a882b103e20842ca8f030a9214e440784ed105208c410683290ad20e3436a82930d5e0c640b686f48a57099c0df81e703b607840f284cb0a56148406d81290a5a02f4387827493e70ca4276470f8046007430e86d908421054387831918ba21e443781891e06210a387c6f70e221c240c48f030df11b6643383190e0518765ce812d180104a6217842d084e000c00387250e461c5c3998421082a1d0c39d85951e06152429c8d810e82062411882070ad22e7436a81290d5d036e0f380db0c3a1b9439983030adb15b439846d180421cb22b6c1e70dca079438b81e10e46076c39284cb017a000c00381bf04da09c4133856d09be025c39a8b930da21c6c025811d01f614fc52446d18006001c23c856f0e7a07fc6c081890462081c68f812d173915b6372816d04da09c43a0821307fe41bc38d814d006215b436885b500c9187606d852b0a5a132c0f281e103ce09b4138861d0e1e1e943db86ed06062f540a6879d041e1ecc01b86d909be2f2a36cc7a5017a000c04b87b901f60e7403e83f90e8e27cc36c4bd583ca1c3c3db80db0dda0c0c30e87b30062079437681e10f4a076c3d381110a5614b42658003000e06fc136826700962f2c26f856f08f21ee40ff87c1073a0fe43d585a102e22f525e5c47b18e21f12387c61d01b614ac29684cb0006001c0f081db037e09b41388267003a1bdc37a8703179600c4380804b05fa316c26f870f08f631c610983ff062e15b415c86d104fe19441694c5b8dea044422284ed0e0a15bc23c839d07f207fc38586f90b4205bc5eac2311c312f2e37a814d0de204745ce81890df240d40ff4b8f907220840c488548c3b036c0f2861d06c62df600f86ec8c3b07943d78363803a008c37e40db8a4214ac296800303c2076c0f380db012e0d541b1906318b5036e295852d017a07940f38bd5179631c406d87170c3a137c634461d97961cb405e873504ea0c6c39e873108a20a0460840db8a5a2f545e584cb017a11140f281e103b606fc136827104ce2df40a1814d008a39bc0188c8303fe325426f832f07d602dc6458bd9193602b42e78d230c3a036c3ac8b8f040e068a06dc21101b5326e1ce83a110d1325605e8c68990702f42b78c6988f60c6c13a4b7d97aa14b42958bcb18e20a4c29080bd088a07940f081db03ce09b41338c6916fa07f41f08e5f09be155c13a85990636028c0818d5509392df6133826d03b607840f2852b0a5a2f545e5829318e231a42228b7d07c2397c26f855c98d307fc6458c690f4e1ebc3d5818918e7320c14f8c7298d331a4011884298d3317401181890faa04745ce4b7d8a5a2f2c05e81e504da03dc5be875b00461d1a5bec1110a5a2f2c0f281e103b6079c0df8b7d18d201e403d880d0f4a206440788110f96206c0b4823107420bfc26f88290b3a100c3194c6995d231a4645c7a500462042638c0031c6531a66348c5f1aaa014c0514c6998d2047401187d498d31e9c3ce87ab031204e45884c5f8f4204743e44c5d8f4e008c4174bd58a4214b40ed81e717aa316e149838d014d2f6603e80790ec92f562968bcb817a2ede18c8274972702f4018814d01f61c6c01c8712972302f413a4b8f8f9e01143ab4b7d84160854108897092c325841fc895a96e303fc81e858496db16840b7862896ab107c21288b096a313440e68516969b02240d44b4b815202941228e5a9677001c0d7824720992c667cb84988bd311142f44ae1888a0d241964adb817a0a541c08fd691af3df446b815894c3076412881bc8d930e042df46358a9211ea2f4c3ad074e0cb22f3cdf5096211ec2a484988b7f02f414982e385c609d22d4c0a51cba02a22d3c01f003a20443d2846388c604ca184c30907fe01942b586cb0b7d15ee6be81248ae30c8451483408a7f01fc03e87128823230445284d110510fbe22281ad03be3432078c133076a078c84940ed8f821f0c22687ae81d31cb438b80210dc9039e46a810a818708840ff40bd81ce102c05e80ed090102f6073840b080a030c222855d01d203c41f780bd15ce0f2c5d88bb710a902f60738405194a0d3c0038fb5017a030c5de8af3033a2f521f7c0e7080a03a4652834f088a102c2ae80bd01862f0c57c819d17c50f4e42f848f0fe903c6073840501d232941a78007081a034c05e80c3169a2d4c0ce8ada81df0e247c940ed800e039c7da840d0816101405e843b07de1114001821d0b5a11ec6e685390aae00c4024824b03fa02dc06880ed213603bc3b187710ebe0af420a82130d9103be07680e7081602f41f7821101be179c2f486510da61a0c4438897057a0bf416840ed81ce10342058405017a0fbc45b876b04263b72074c00701ce3ed4206840b080a030c22280d30aba2cec42a8a170a7e2ec40f88b4a81cf030c31a84450006001c0748407081e0a3c164832f0132169c589889f01da1f7c1158575000e039a076c0e90186) (q (ReplayFast.packedGroup 6 0x26144bd89a1133e26644c58993133a0624190828118ed246e48d891d92fa26344b9898f130e247c4c8491b923623ae47580231265246e2cd841d12420c1448d8077123a239e182859b05020fe449188e7130604441a04923883a166c11e84f7145a357248dcca90062246a490c995132e25fc4c48975123f0c8427b81891921246e20e859b060a246c48ec98111d2266c11e84f702220fcc6ae491b860a281434983f92039246648c891d1236025449189271242247c11e8305140a41462cd841d09ee3572270c1e109c206aa726c2430b09037e72680dea07b06d4163502f874e0ea483b42a385460a227e6c4c120a13b3e2638fcc853b0d4414e4e1585ba385274ac0e31d9d37ee74a8dfa9dd30124774804a93e7130c2a889f2a02f0c4418c805ca02b0b84163501398ba35d410f80fa972b11cc5ca5009817a0a5479f8ed104e9358618a8d609abf3ccc25081791efd339e23a8ce68e431c8412980ce809b01342408d5f20913fee15a847e9feb10f41794ff381fa0dc40544fcd870a352e1988c8f865a3cfc2028f1704e931ee0cc8c8f067631ea311c2070312352c31181f49f9705a41078262817702ec06e4ca1843632826a1c59d05fa350a2f1c07904223b842f180dc9e2b15246a2463b86723c540cd8285202e18ec30c868f031613d426c4cb7875e32da7cdc26504de055a7cbc2a71d39358602b8d609b8f066c0a38dc69ce7144c739413d828e04f27c7c1d5037a3e0e13281aa9ee30a4c15282749ea319ac36e4f3b81b606e4286455387ae154c13a831709313c0e7c780969de709bc13881aa9dcf3a5426c4edf9cd2024a76ec3ab0125102682480f70812156a4f7c41d13dd2f2e20e8bca9db7060c0eb8202994b01ec1fe8ca49d9b162c24d42db85fe0b6a2e0c11107fa01ec2e04d7d89a235f22a0c59b040e150469e4e5d884a123c820460f9a4a183c0a845259f0608fc2924cfd882e08f427985851c22146252ec2f11dce0bda06fc4030432037a52dc23b0846040252cc2550b29125652c8a5b14b90d2e1a58289065610ec21c829104e60a3c1978e5d0002132426382c91fea33f424a8e6188f63cec23f4cfd88760a447fa82f319fa3b4c03a849b04d2165267ec05b1f263da208cccfd023207947048e0c9cbb0adc1444e359c6a3e62719c3a704e938661228ef29bff130c1aa832c9b5f108417f8680860f166c24483071ab911860c184611df535061cc82811a81361e157828c9afb073428d4d7389be14da696c2c707cd3456251847e9a1b09942bb859699f3105c6ff4cdd8a5209d2652cecd01b927be278858492ef137c29948e593de239403d897693df01fc03c88e8925709b4839492793de24ac49283f1124d24ae1f983f9125527be1fe840107ee27ba5a8c39b16a131c6086830318e1326e19084131eb131c62118d668083010463880b5087210f407d8c8384de01d2638c27104da01d421d80fa98bb35cc6b84bd5876e079c2994bcb89ee1612254c30709510b6e20d82da970f04441d1868090cb13fc70447218436091c10146d1895e1262276c315170d06d61d9831104e9036e06d81b5017a079c2768275062a0c441b1c3630da21b92387c5b11fb51b5e3fd88930912226236acac103120f4a34ccb8f1581148600180070e41036e06d85208c0b081c109885c8b4f124c0ac45258d32040206dc1b503c2079c06d87230b4e008c37a83191021036e0da800703ca076c0f386d50e1e2f2c0a78d5517aa0c6418b805d0932036c2928007058e014436b8189173a2ff408e86048daf1b5c00e88648daf001c00186d71b01219637c86d78dae11ea06dc31903ce076c0f281b50daa10f406d8003000e09b4133852f0c3a21940c481ff0df2316e00e8d8097ab1c3c0f381db03ca06d436a843d01b609b41338c3f0a5e18740c48bd4987f12d42344bd597aa008c1b1884306363ccc0ff4bd58006001c3968d81004207fc372831b1e652f2e38781e703b607940da86d5087a036c001800704da099c296849d094214bc30e831b062e162c0c4836321491c3e0f381db03ca06d436a80db04e2099c0ac870f0c3a06245be8bcb10ce2f5438f872d0916008439e831b0dc92f5601183630fee0c6c245887090cf1ccc0118866979701445be84710c3a001c18c805f17272a746768ab296fb30fc0968ba88e1f0794138826702b2001c5be831905521c3a5bec00708d20a4c18d870f80be2aa236ac72518ba007418c86f68adb20ec4b686f68a5b12d424e452b8206028a0dac1e503ce1c5c08881e10f4a076c3d380db037e09b413882670a4210bc3db852b09de14942968319062e1bb43d987c102e216842b684ff0f7a0e5c36787ab031208c410381b48d9f07f40ff8555016e14e484c87be8adb1f043db80070f8e1264243815900be3f2c550452d8e2e10bc3db81110f4e000c14987af0742007c376831b0f821ecc14585a118e606243d581fd03fe02dc29c90990f7e0334051452b83ca079c38b8521085e1edc27681e10f4a076c06d827104ce14bc29581590b321e843e3848f0a5a11a43d7831b16f914b6003831900be2ac2295c44b0e2e04443d3826d04ce120c25a849d0f8238ac6aa80a30b420c6408186ed03fa05c479187ab1b1a3e12290cb9109db079c0ed81298752029a06dc0bd03ca079c29680db02521c5c13a842f862a) (ReplayFast.packedGroup 6 0x149e36e866b06ed10ce27b8432842f085c4bc82091359085e10b8213041a25c2207c2c5058e00bc1f443c189a601fc6bb426b84d60f041fd83fd12510f061358925080627c2135c3f907fe1004496413783f2156208dc0531cc500263ae85b710ed001609b84e10fba001408d8b8b076e0ea423c800904d606140398075009e41ac824426b82360edc1d987dd04d60f04377801f0e310f0601080230dcd09ae3d886ff003a1cba0edc1130d01046e13a85750fba002423c8277000a09d4207804f04fa102c2708099080e04dc13c82b103b6046c3d887bb0f6a1e7c2e3874900fe00e452841db80120014027827d04ee09ec409881d102e1f343aa882307320c14140803916fe27d45438a8907823a6a08dc7dd000a09dc13e840b09c209d42078099080e09e4158827b08f2046c3f087d70e3a1f9c3a6807f16562cb41e28b3482371f74004847904f609dc0028275081e013c13e840b023607ac2b0811d03b621fc3b3803914d229941358a6283b709d420787dd04fa0014270811d04ee102c04c85791625046e08d85310fba09dc13e811b081604dc13c82b109c200147658537012e076c2938dbd1039102e26f840b06c91c763f082810fb5171e3dd82810f6914c62bc8274826f060c09b411b8a62046c1d490908a63046c1db83a90b8e14c2293c27704f21c7463985270e4e0624395471d84fa09dc6de886a8a4f09dc13c8c7300461eb40c487a8823713843ee800517160ecc1db83af0752147c293857102351bee23c822d1be215f40268fe50b16287a08dc009087211e4002827d04ee09ec08d857d07ca08b402780d311ba2124769871d16260d340a38a85108a1cac00f86fa8e3b21ac39b80230f75046e13e843904f6110c2af83e7016e3be41c782790aee0a6c472811b20d63fd208dc479000a2124004827d04ee128425e81851fca017c6f8811b0fa61c741a6889d0ece1cdc43f881d0802178a38ec209000a002438e81390f461d443f887ff03923292424c27d04ee36f43f0411b8236286a3e9c7d3108a2124430884d10a21bec01b84fa91cb060c25e8203037634a23eec1a109c3089c27041a1834202f4001852f171609d22a7c82b10321dec2a787ee8c67317c08e87770fda1f742a7c23f1cb914be0d080db11ba11e4001852f0a9e2e441d483af076e0ecc391871b0e2e0a5414685890e59153e05e854f04e9162608e854c8a9f0ea406d854f01560ea42b8c501014d14be0d080db11ba11142b886330b122e441d783b30a3e0cb429788e380060a340118dbd10d114be001828d0f4a1ee43d7807d0a5e1eca2c4c5710a061622470c07900f6206a319c1a1017a18cc1db82748c67068406d88dd0e2e23840c2863311c614da470c1a101b6237438b85710b12140c0dd88e10c6602940ab853700a6238e1d983628b13036c05e84450b123be2470c57108f2036c22280030a0606ec31982030a6e08841d78521065a1cd446fc28f069923760c181308c6715c405e85898a3e09d22b8c0db1dca14d42a7d0910a6113ee17f859b084213ea2a6cb9f053e2f3a0b4c16902c625ba27ec30507f235020f3c3990742237a0f2c3b703ce14d209bc1e5026d13ee1fc83990cfa194434944dd975604b4620434d95c60d3463641a18342112425f84fb09fa13722a3cb21164a0ce458d452f85020a5459444dd9d96029a26ac321086b2bd459e819b164110ce11e8588868308f46928f5106e50c8e08e8b128507299c8068a828343068429884dd089106862b0851104e209b40df81e703c207940ed84bd08f2120c22484dd050614bc21c838f07520ebc2be854f051214e42a384c90a9a23941918341034226bc4a189b3136e26fc4d389b9137a08241188169060a0fcc1408413064228a431941a1886a06844e889d313b62754482843313b110d64af896b12ca25544b488e308670c14140807d0ae106860b4811d086606844f289df13d627a44f1832105022f1a0d0c1890462284c5dc8bc10c46068419f80b700ee01e4824892e886724444898909122a06241408bb88683044448288fb11c6242408e818914210c8e473832308660d0421a84f7143228ca21ac11111ba23fc481811d064228521a0c20f083a166c21a81691a7e13544e489c3138a23f4182828100fa0d0226ac59b046e3ae430f44358b3610d42c386e10dc61abc0b084d50a8315041f983f912c515064ae83f112b113562cd86811b5e0c144ab8ef1127110d611b823d128910ce20e859b09aa161c37084330a82250449e83f3060a1a02219c111086610d447788f511ee0a04491454182d2107426a85870dc6166c3578209004623c226ac237047a268a191c59b09aa05a419189bb136a23e44d5841707e60c140888237041218ca26ac59b1292256c4b088e112ce08f4182811119f10c8e1078169023a0c8c4e389d7120208dc20b81110a810c8e2cd823d0646279c4f08907082e0fcc18281110c650c8e0c48bb917822efc19c83231d861352473c59b11ce27344d889ed121a27744a8811100fa05a408e81a091cf166c20e88e7134a26a449d88f3047a08240b481111a79239e473894b128e253c48f895291cf083c0b4811d11d6239c4e588e9121523ae4e7890f11d3044469f48e7883a0c845ed8a1509ee270411b854091cb249c48d8919123a2394475892111ce23a40118930924f))) (q (q (ReplayFast.packedGroup 6 0x1e646a284ef017a111c29c825d014a0edc2f783dd0a4e06d413a8313060e1e344548d57016e1ed23c6c0a5076e036c6b9846902ea04ba293c4ef088a143c6a2879904ba093405283b70bde0f7405e80070a72157c263822103fa02dc06887b50a4d17be05e82fb04e90f76222850f1a8a036c12e824d021a1e64277853907ba157c11081fd053602dc3da88b1117222fc2a7c39107e2168464d43dd888a0ccc1968d4504ba02941db8b55021a064c3cc84ef017a14e42a8827506260c1c1f380b70f6a1eec458885f117e0fe41c882350b423a5a183c2df05c2056a12ec1931a8a1e6405e825d0ae602941db8ecb036a09d4189892b08d109765aa81930f32351406d84450a1e13bc00385390c4e09741838551048a07f410180b701a202940af854f0f6a22e440587c7047e3b6c0c080ff117e016c38885ef0be60be418786730b6a0aec03283cf00620fc451288a8860f09746a287990326189c06d84ef017a000c00381b5052a18cc13a8313062a0a2c02d82f907ba102c18387779aca11fa3b9c3fd07f21d7a183cb55021a1eac3e387bd0f421ebc3dc87c10f6608d41c983f9060d09760c980070a9e35143cc862704ba016c18a80bd04ea18ce1db80a48c4f3b3418984af0009153e0c98d45017a1c9a293c8a909be1176045836884bb35143cc819304ba049c06d80bd000e0be417b903d087a11a429b8d730011109e140858c84bb0c4c002845d052a0bda0c9cd450f32138406d84450a1e13bc00385391ac609742af8221048a07f405b852700c2109c2a7810d16aa1ed44058ac1047e03fc2f685f503261f1c0e4862708f21fb431989f91f95189e0e4880b047e128436b8627032a2a820c9c4a1048a080c0af8e191db61fb436b820f13fe064c5504527800e045414d805d1e66056a213c7890f36001c25080610ef2123c558425d888a143c0dd825c8327064c314425d8f3215446a284e101b6111428784ef0a72109c12e8b550a4e1a34277800710be20ac3b987c7046a081c11681c90c4e11e414d87ed101601843198139153d189e08688bf16da17b4080452784ba1e646a280db088a143c00385390c4e217c3b9822d04063b6c0bd81751e661b5c3f6880b00c2149a313cb5509de1a3212ecd450f32138406d84450a1e13bc00180070a721dfc3c7879b0e8a1e243bd8237083a08b42c2820317ba09743ba8edb02f605d4799877700c21b5c3bc852782722af212ec15f0b3608dc30f8113141e097437581850f25109e6a280a50f32154427084ef0006001c29c80d7021e109c293859b0f1a10743d6877f046e16145ee8ed50c4e02623d6c4ef0a721a36121903f1c99189e1db80db09be35cc046862708ba1dec3ba879302de187a293c7990aa2351405288b10f36217c20f8235041602e429384311e5a01dc76a45278aa2217c05c82351162107c07f85f10cd613bc1bb4427884e22c43cd885f10f2107c11a80b9072603fc1bb866b0be1109e213878d0a4e210c34687808f1b1e3c429868d81721ed2293c003000e0e4c346877f046e149c2c2468d8726149c726442b81961e32213c4270856107421087ad10d918c61c982ff0d1a18c23ddc78511161ed65aa824316e116263e088710fd2162441246d78dae3a04247848b117d1eb6447878911320e4c6ad47999a8a036c22285590a1e09143cc848086471f1c45487ed064620aa3cfc2e704e91e6610e8fc51b991e3610f81fc8ecf0ffc20087708ebb16842cf88ba8b1b15340f0c12d18210026260856f09ce002483481e1062611242b2c0bd0f3d07868348fcd206a05fc260856f09ce078400482230406163465082490ece0c6c12587830892128405e856489f711240a687b30f6e1ee43d787c7006213ea2c6c56f098215642c6858f0f0e14a425b875c8f0f12f421e85348f07095412385588ecf13042b784e71f9a078481a82230ece001c0018dcd00922d3405147678982002422447618492033408545b789162a42256c301095915e60868113119513f612281bc89f3095c03043998af22ba2158c76d0eb61d3c3b1848b08a232ba004cfcd206a13042b784e703c209ec13c827704fa1eb43da82b1001215742ac83e7087210ec29a847b0b160d160bf84bc856313e41584009a06a1eb4004824920f90026260856f1f9a139c00490891daa028a004c56f1f9a40d43d68223099614e40fe8d3104d2092c0a6803100ee0e6408680a3011200241a288a7118a22242cd842509f90d162db8767068a1d821ccc78d0f321e1c3c1834587320a041a247b5898215bc2739069095e14a4655827d04f21ed42ac8e3b071a416405447b5a06a41a42b78fcd0446130427381e102fe080c2948cab0492328413e8279071a02a23d8cd6508d11eb67e69035044613042b784e703c211ec3d4c56f098205fc6e582030aba15642c7858d07b6159421e84b70a69159666e84bc85630ecc158434587f60d146bd85648f3f16ac13a434189ee0d023aec275017a11223aacf7907461d466d080ac869f0f541a7832a8e9b07b40cd8ded19d11d261458737875a0a3a397c719058d0a0e141819d03362922395c5011e011c9e0da82948e3b18f46818d1a898f131c19847199b323a7418883588dff05d412681588ddf0b740088359051d1b9e2b7828b206a3e9423d45c784fa131c2244579825a2c1a298c12d1645) (ReplayFast.packedGroup 6 0xc36d8061046a0c6c18b8479009602fc38488810fca00dc51f40bf800e018421880bf0f2a1e143c087890dd6167c1f981130c6102fe1b382b10b3e216c05f8a0c846b10c400380d505920bec12f8319046a0e5445a879510b6201c44a8885117602fc15e848b171908d63ae800700c20354292879110aa224445987091006220411a848b18e22b3c55d83f919fd1496003806105621e143c487930ef20af41dec48b1599097e3ae800700c210c406a8367077a097c15887850f021e243c9877907e60af42458a2f0c610ac608682b1109621ec05f823507e63a5a158c10d05621fd43fc80bf093d0ef60038061116a1e54158880686cf0e541c988728563043411f8d67152e0efc1de8aca84bf1e44448886f11660d9c401425985621d1a105c43d05f611142ae88b71182064c2cf839509d21e5c08680bd110e0fcc64d88a506ca0da438c86db112e366c404408d810202a412880a503b206f4280878d0c660f3405e80070a7215242aa820b011a096406b80cf04bd0d9e226852484b315a405480a503b20bec12c8797114a1dc44608887021a107c1fc82370b3e19ec41485b316a109662b480a9014a07641b38259083e10c43ca874506260c4411b87930f021dec226867684b302a405281d905f602f40038259016e097e1f3812b058d096622284e71a160d9c12c810d04be1e543c5877b1db213346f74569872a0e444514431883e106c3c442598b3a0d9c21b867b0d0216e42d986d304b21e5476c877a84b303fc12c8235173215a21b3c3fb07fe21f2046c43d017a1114003808d07ce033c045908706d1023621e80bd088a001c1b3808d09d21cbc1b24367887a02f4001800706ce3e2c163420b810215542a480a904a202940ec81bd0a021e3431983cd063e393c771820b086219ac3a28771083e1dbc1b986670d623b647a687528cd702940458f2e886302f40018007072a0e4c3b7887301160c6477480f484170bec3be820b0f1e107c05c823501fe17c4335837308623cb403b8f2e8f1f043c17d87950f2e167c1ca84031eb2106c3c4831306220c543c287930f021bac226803512d91df6087877d10b6217420f859f072a100c7ac478d810213bc0548a6101491c560bb81568c6718cc05446dd899a3d6a36dc00702b2056c0bb805c8d7b388c2f48df48c6738040408251017a111400181bd014a140413a80b1076a2e241d882950c230fbc14680f109d6163623584bb0f861e943dc87af162613445918c7b053e2cca25dc44509d6000c14684bb1626153443444bb873211142758003051a12ec2988810897711142758c730b1a066440d8827067e0cec2298cba879b02f422280a5097609d45c483cc897702040548251014a07640de858b0f1e09440de84ef0a0222b43088801047e167c08680070976080c09782050f7a07440ed86af0d7a187c31988ab1f121a3480b886c8c67287c77d85a68c3f11ac18b84668977187c3de86330d1a12ec233468d955e19d60968a9c8c67001c035805a8c3f09bc76d817b08fd1846003815b0dfe05640bb90170f7a169e383802110d908de2228225035236540d541db82c605bc40085a71155064e003821b169a32b2040c05103b602044588243046e2d540c984450a7216a405480a51002076427e855910a607b409c80ff0fc617d423c86e1115612242c34081810201422f7c80b09e2201a2c2c85f09e2216a040c193088a02a405281d909fa15642b78193015202940ec81bd04d208bc27e85a9046e02040ed8b55021a2f547c78527025e17bc2cd84f110b6201c3e181ed0b0917be086885f1016230c3e381ed0b3e16160b18e990c3d15462a8819903362cda2a8cbd115e1149e41584f1104d131e27884f510810f7646184f7107908de052823717f50f362228003014a02c41d883b5076e0fbc44d828d09d636f212ec31b093102060c98081014a08dc643408183262d2c1e68080846f0a541da825c810314e40c981db00a208dc1ee8007175a2da406780d7098e29ec0718b0d0332062c30b85c90c220202263cdc7001231321eecb5503da1a3442f4237815211141ee855f077615641e6833303b6064c29c80a503b20ec40de8977045e08dc2b08051175a1d342b78c4c846f2d543da80ff1162230c2f883950b6619ac11b837287bb064c5a543cd836202a212ec0bd20d9076e0ed878b0f361e3c20e8193088a14e42d480a9014a1de40d881d90762090427e85590abe25dc1dd879509e20e544f786dd0b6619ac1b98c07046f0c9433086190316073428b819b1759076e0c98445046e076c5a5855e846f064c2228b4b0ab1076e3c7879b0006001c29c85510efe08dc0ed879509e227bc36e85b316a21dec052822703be15bc0d541db832602942b78bd48327111400180070a7213bc2878d450f32064c12e878f0f3610742cd83dd0f160e441e685510efe08dc2c286e10c6602f413a878505f60c541fc81db0dd50f361c8879b083a111429c855f0f22088412281fd07e20c8405b83cd1a9e19d21eec25d0f361e3c20e81930f323514222850f09de02f400384df075e0f742af84c7044209140fe836901a2022c05243dd875e137c2cd84e10ef602f400180070a7215443bf81b504ea1e141458237040e0c4c18a8fd10b0a1e4c37580770db61b8c0b881131a461abc6e181cb0e8a022c38a425d8326)) (q (ReplayFast.packedGroup 6 0xf320fac7010073196401c86f0839b05dc23d41c38de2007c38d41a3830204ba0bbc0bf0b16020412b8f3f087a1114003831306360c5c0ab805f1e1202dc72784b904c2080c6e581c30a1a029c05d80b501ca034c2a481a30f7a1bb43d987b70f5e1d1c3e2839302261d9c0bb41a3800e020418d831304ae02fc2c5815700be3c2425c82611b96080c79f8e4f038610f405380b501ca034c2a48205016e0c5c29c81f5044612dc0d141c3800e0c6c18982570b16055c02f8f090a02026c0e141a384c210f4222850d014e14dc05a84cb00ee068c0108843039a2042130c4451e7507d605f858b0102095c0ab84b9000e0c6c189805f1e12393c0018317051610f405e84b7206a12041b285490a9615dc069820308be1bea0e1c003062e02dc145843d017a1114101812f0c3e15dc2408223045213a4048836509761ee43e2874707821e920abc17902b102fe0409059096202fc06d81571176070c13682710102416424181f508621faa0fac0bf01b6055c45d81c3010241642418885006e36d20abc08120b210f40ab82e703ea179c71141f5817e070c13086a30b8610dc0ab845d0102416411a82e70226036c3ae81f504da09c4241843d05f60e6c73080311a9a224c169841b04bd11761368271115635340188037029a1f8a1cdc0bd072a0e8c1cd88ab0e72226c6a68369006200d401b808b029a1d2a0abc2610d3a16cc040825720b207d405f80db04e23cfc21e80bd00063c240ab8e4f093a0c44232828b02660d9422f81ad08ba12ec1ca87bc88bf000c05780a703aa025a22ec465035a12ec3d280ed1afa1ee221bc1c3017e020482c826d04e2120c82a87d9110610c60a680311b690fd63db82db0f5d0f36063855c84c3070c0409059090609847b288aa84c3070c040905909060e541308f65110509860e180bf01b61d74040905903ea09b4138848304c23d94169c6351165098608982fb088a0eec20983f3066219f4328905507e610f417d80bd1eca1fa40a6803105a60b4413f82bd06ca224c4508311050221c20e1c0bf01b61d74040825720b2070c24182fb0e0e1c2c386839508f61c042a4870908260fcc1e686a309521a9c25282610de61134735825f0db10f3606d870d0eba0bec5c386e503b2078c30f83cd0dd9070e18d81c283eb15bc05f80db088a3ef427440bf8102416405f83f504ae12d40fa83ff040615cc23d43ff82e605ec2968311187d068e37b86f50df2081c0d142b19062220c42382b1102907d6040905903ea02fa1fcc4b508ce11940ba83110a590fd625a843d0a6638ac233820b062205d424e41f5896a11fa0e1c3150386014c24e41cd83461d5c0e6883e834708c40d181890c3618840fa43619066224c4258819056316840edc2310c4502fe0409059096202fa0bbc41b1a8505063de87b70f661d1c3ce841b1d3502fe0408257037a02fc7848e4f016e10f429a90591e7e0bec29c875d0282070c0bb883b11761c2c27a83950226076c7358f8711261fa420d888321323a6c45980c90ed9076e21e853511761274188887102661f042298c4282ef070c21e853502ee1c340d9849d062211fc43980210f8605ec09841c3862a1c5424e4177887a14d40bb844f038604cc07641c3862212740d9cf8708fd05de21e81bd0906000c0bb86f71e461a742d981b3093a0c441458831105e070c0e881330f4d070e1ca80bd0a36132c1b288350502327a0d9c39502ae3e6c7c381750f9e1e9c0e8851b099606ac406811d179d05de27a8ad282831d7441b88ad028204cc3de4141838e22ac24182fb089e05bc2558141093a0c4418a85a682831a6c36586a501023c2412b81571f0e05dc3f187070282214c1188f768283020429c854b018e22bc3418768817f10f429a808104ae06f482c848305f603f417382190262080c1028235029e3c840298251017e20dc45687bd11561c1c0e381db089e0d8408981b2817f1d7415880bf107a22ec38681c3028106ce69081b30c39070e089816f0386001c16383670c5e08c40d980511d222ff21b3cd8d1ec9050644a8007058e22140288c0718622da423b82bd03da050469780c4817f0f3405f883306ce224a1e6c6f706ce1c2a05fc007058e02fc4188367110502fe089841b072a0bec05e853904be0f342a483e7063e0fd427a883b017e20fa1fac3951eb20dcc1ff8667117a1ac483d43cd907222cc1b3c4f506c3113c62142b18eba0bec29c87c30f6e1f0437683950836044c3d980bf0f8a097c2a487be84bf0d841f98e0e84a3040c040423585ce001c02f831b09390866173800702a601ac02f420b896a36da0e6cf2b08062ce20c9c17502b102fe1ff85a11cfe15aa05dc0db08be2372046c00700b60c5403040818f1a18cc79f843d05f60f3404080bd088a14e405480a504a207640de858b0a02023419880bf0aba082c0c9859d09d202ec3c888b51042043420f83951db2073426786bb0d9a1a043b583fb08ba227a05dc43d05f6001c20983f5046a02ec1ca839106ce097c80b85e102b617b478f8806817704341fa84130b3a02f421b867b193617ac2d9825f1db2206c1b4807701161d4c10c80ba84bf0fd405e88a3104e0da41098077011602ec3b742358f2a1dec1ca82131db2133c6f740bf800e0b2412885390a9602fc189831505f2016c1a9847e817f001c06a82c905f6) (ReplayFast.packedGroup 6 0xfdc2f145eb8006025c1e145e780061cda0a0c4f1007202f413a83ad00060a3c0a045c39686325c0cc8be08b4f0eb41e14141800613c401c80bd01b6050413a83ad012e393c2d385b9878616de2338dbd0f72228c450844f16462e9a2d3c081020609b4138814d0072000c003847905a6392a29fc7170f7a1e942f1874689e300e40408141020613c228ad02505e513c61388073034d11762cf9098880721cc011873e842f209c3a98829042e206c1fe86dc8647036c0df8765114a228c20184cf1eb505de29f8bd90e6905060eb80a6817f09b413384450ab2155c06681fc8073000c01c83170516001c189831b017e3cfc21e82fb010202f422284b7097212c41e684790ade15dc02581771d96142426383dd20fe117413381e302b2017c0858ad3016e393c2c180af06ca0c8c01b84f10976166c54585150281117605f8039096e0204189831b09620f342b781771d96111428484c707ba000c0038479009615dc25c82030492094c2af805f020a3d2401b8a4682ef020405f803906260c6c25883cd0aee15bc0bb85af03550f36222855904920f320bbc039096e0c6c0018317026612c425c828b062602fc79f843d010202f4003856f02ee099c06d815903d2017c0738e4f0b060d9422e4177807215dc25c808111aa080a01cc17701b600e418c85a7034611a22d3c17701b610f42d3403982ee036c21e80390896169a299c58320910f3622280070ab2155c06687611ca2017c1378158807302fc0bb80db087a11141e6850f20d214ca01bc03700721f621e6c17701b610f423f83cd0622359423485a7a0d214da1e6c081017e05dc2b4824f08fe0d4c06d809b037a13bc17d8003000e14e416386d700be042c727858308f615bc2bb84e1079a080c048828f02be10a65668003000e012452185a708520b342db8bc91662329c0cf86f48853222c4418421085116de166803517922cc4653819f0ea5169e3b18703006a21ea2c1c4450192031c2af4569893612641738253036505de04080bf02ee111428484c71e7e15a22b5c05902b515a61ee84450a123092296c87910e212243fb44c7849e396a1eec4c707ba22b2278c82709cb15445604177888a02fc284808102ee0c6418a84650932139429286d716fa1f1c3e187bd01da13c465e452584a6385a0bbc445017e1424040817709cb10dc05344c7898e22c42798836886f093c82d419384a6064a214cec10b0505de05f8539034e0c4421481770f8e1bb43e087bd0f6e107427884870b060d9c36f417782ee1c2c00e873c82ef02fc0d383110852126414c8467088a142422784e5003a1d0c0bb84370e65139638887070db213c421bc487197910a6386873f003a1f0a1cbc1f51176114443941f5889e114c43841a786c60e6a0bbc7390e8613c439f40bf810202f4001800704ae02fc277858b02ee07d428081a7072e3c2404d8261086e10a416a84e500be05641a9826f009603e228dc1d30ea910de37f8437063206046cb4437800e017c188842f88ca04ca214c437000e139428d805f085210ba28dc0bd02b20164137851b00ee03da214c0070852017a272c06900d6127e518847e886f1ccc188831508ca04cc07443978102040c1cb4431889e3ac21cbc1a701020b4c116800701920b2472780b702ee02fc0fa85010eba162c27782571e7e10f417d80bd000614e404d82f904c2080c218817d02f60c7423382b3051e13941b480770a3612ac1cb87390e7e1b9439d8731072a10da1cbc75d022214944568885116a0e5c20d849e8a4b073c3aa844f003a1c2a28dc8950e66224c3db81d1089e1d52272c00308ce1b9a255c7c30dda1c5c3d987bf074610da254c15b07321f043d085b70f6d129600180070d41069e05f81f50a0205dc0d3861f03ae1dda0e6c0070949069e0e68177017e162c04082570006001c0d3843106a611ec14585490a960c44069805f1e1112962a4854b01a5069e79f82b3034d00e601b80390e95069e05f81f50a0205dc0408445034e388c04d854904c212946ff84e91e7a11f2252c003087a11147e480911a6611f20d3c1cd017e07d428080811e7e10f405e8003034e0d9422e81d5035a026c781445d8006026404d8133077b12ec1cdc6ed0f5e007c38b41a7817e07d42808081087a111400181a72076026c04841a782ee02fc0fa8501010210f400181d501360e6c0d381a90126139423e41a7817a11142b981a71bb90e6e0e681f50102095c0ea809b0266132c05f858b000e0d4c79e856f00ee04ac02f8f09016e0d8c7ee41cd873615240e6439b82ee11ec05f808104ae001c2a580d31e1209840358577040507d60e685490736029c2228331017e143427080db087a000c1e68099016900de01b803303e900de37480370ebd0e6e00381cd0a920b242228331017e1434270854b01b605dc2c5808104ae3cfc29c822d0406057c1cd815b1e120be405b8699084e1684218817d079a0d84560845d08be044c1589099057a0ef440083910ff9117e37b81890df1117640f86f5102a206c1c8843782264262218c17708fd0d86381811306c1109e41d8859104a0624560439b817e02040e681030735102e0018fc500990f3606d843d000635cc50e840a8737111428680db04ae08b4101864302920e6a1e0c003051e1c0437e84270e090e6e03580070006012a169c4450192))))) (q (q (q (ReplayFast.packedGroup 6 0x8c3e1453f9e361acc365856710ea008c3e2452f8e7e1c7c39687130e2e1cf4394810f061608cc69c45158ce6206a26ac08107ee01fc2228539008e00e405e827501661174286809b09de0ccc33988270e46135409980bd0896146c09788e104de03dc3a944d5808e020401c80bd04ea14e405983f708ba19cc222850d01360ee427585af1d92169a22ec3b70ae10fde29c8081008e00e405e827501661114001850f1a8a026c1d983af0a46147c14683c39e0606b41e182598266000c146855105f902ce222908d20b2029c7689009076e2e241d880b107de02cc078846b09761ee43e187a70f7a1e943e38b51047a38445e541f990661fcc247884080ff0204081808100fe40942c1825704b200e405e8275008e3fd417a9009022b162c0de407f807202f413a8047010201fc08a83b303f20946776852e83f3094401c8259204a0bd20d0c45d0935045614a825900720204081851480ff01fc01c80bd04ea011c08a80b11e79045601c80bd04ea0ed414a83b11c9e000c04c83b1088a0edc2758003076a0a34078858c80ff09647278039017a09d404084450c36040c1fb82f307c604541db83b5076202c407883ef08d613ac25d87b90f7a1d1c3d287bf00fe135208ac0070c360204081803904b20fdc17983e301a607e417b8105016e02f413a838f008e111c00180a7037a13bc7768d890c4e0ecc1d7852309c206847c08115051a162432885a10a7e207c408881b10421bd418686328a7f000c0498177073218843a383fd0a7d0fde0408103020a186c12c8e4f007202f413a8047088a000c14a8f1720120a941da83b3012606f43398eed09d617ac1fb82f48ce711140d681a90ae6139a335c01f0ded1966389871b00661b9230dc259007202f413a808109ca186c1da829504ea040c05882f3205603ea30dc0810b06095c02380c70192096405b8039017a09d41c785390cb20eb4128861b014e3ee451181bd09de162c2b582f5057619cc335813900a119ae429884f0cd62152339c80110061ff4335c41307e20ddc1e786730cd1194608986508cb3020406380c904b20a54081861a8ca30444372461b808e00e404082f7202214be84680a684b30204081825889cb08b41694173800e05f40b9805e826f11142b9813688bb111423c817f1b96156212ccd631c9e02dc01c80bd04ea011c0408445000614e412c825708ba0edc1da83b10162026c14680f107de047423584eb018e0b4c25d822d0f4e1f0c3d287b90f56080c2cf8a0502be076a22ec08104b2095c02380a7037a162c272852f08ba01dc79e90348b8300e405e8275097a3df41ad800888bb00e402382590102095c05381bd0b161404272852f1ac602f413a845d07720d6c547445d81020964053804704ae06f401c858b09ca14bc05e845c8a5f06ac6998d0d0901139612c80470102095c05381bd0a0219fc12c80470102095c05381bd0b1614042778d631c9e00e405e8275071e000c29783ad012e186c272875d103e209c391881b103220940e9811108360c042e0875301922084319c3f11935186e2308003075a025c15a85af055e186a2d7c003051e0aca297c08104b2029c0238257037a140405b80030a7214bc74a80910192039410185af0a3a3b6c1b187c30f6e167c25545af88fe05f40bd81a68a5f000c727808104b2029c0238257037a140401c80bd04ea100c1dc4259807202f413a8081088e111400185830b5e143c6a2851f1abe0edc29183b3075e024c0d682590a5e0ad41e642598266000c049815b1ac61b5c12c8b090c5f05dc47087228b5f02042c18e4f007202f413a8047211a0472201c28b06d504766b184450006029c76883b7076202c414680f107de11ac27584bb0f4a1d1c3dc807f0aa2151a059c4ef076e131c1ee4047808e00e405e80b304e9011e1388039014e075c2d780471c4e01d40d3404781b6011c13680a703ae16bc235829503aa19fc01c80bd04ea047457080f705fa0fd42a887a487eb0e641fa872d102201e43ad43f5804615342988722823b036c01c80bd010209b40238e5104ea16bc1dc8267014e075c00181d50cfe09841c7844506d601dc0488b810c5e0f9c2af8599023a18c217ecc730c3a1eba08ec483037e09c408e87170f7a1ebc056801f0b9a1bb4329907907e9047606d846b052a09c41b19079008a219c201859f05fa008c2a6811d0e350bf6222886d0e5a218c437841b02220bf412f463199161c8a317c047010209b405381d50006036c33f8039017a09d42d783b906d62e040eb82711cde41e40d345af81b6011c040826704da394405381d50cfe075c0858039017a09d422286bd0b5e157c2f383e700060eb404b8007058e015430dcdbd0c4116be13382610b320204133804702160a5c05381d701b63e3405e8003007209d43a482b289e3209c391882910361afc3a94047807202f4278804708bb00240a0c3ad04e9011e2d7861b205600e427880bd0102036c13a81410bce000c1d68097071e393c05b80070a72011c2c180c9009611fc84d8dbd0e6a228c43e888d113e044422e462387e20c3c71646218e6a1ee400e8704808f186c04081410006001c02381031ff5186e01c84f1017a020413a81410bce000c1d680971c9e09b413880fb0bd605dc0818db3006e0a0c52743f79c9e02dc1f183ad1b7a226c39a8765113e) (q (ReplayFast.packedGroup 6 0x1c246da88b2850f095c04e8651016e040c7c3849d0b320e2c34c8427055a0ac41b082bd050d0ab60b381710de50a1e158836107e6105416883cf0ce2192a0b7c007017a00e46ac83a704ea0b1c18b800302de012c0e7c0db007202f422290691f8a38244328249020a0e2480f416f81b6023c01c809d000e02f46ac83a704ea0b1c18b82fb000614e423d906908fe39842bb8e0910ca14dc0a6849d00be1b5c277844b055a09a40af810b0b060244214408f807202f41d38275062e023c270847a822f138406d80391d6a0d0c432408f8072027405e83a704ea0c5c6ac8003000e0a1c23d906908fe089c0d68ef31a66045c03b814d04ce06fc01880490216023c02f81cf09060f0c0b7862087871cfc38b873d0dca113c4b6416f873a02b42e98d8d02de1bb47b287c082df0074386870b0e0605bc22784ac850f0a1c01c80bd074e09d418b8375a0d206b2143c039017a0e9c13a83170006001c1ba8ef308f611fc113828702990dd601c80bd074e09d418b90688687000c27184e105a6024a0bbc17705ff18bc3a942d789fe1662128c4ab0f6d037e3a080df0e25073e12981588397028401c40b380060a2c7e8408185ca0a4a03fc4eb008f12ec12c87a4807302f400180810072011c13a81cb00fe0edc1d983af014e0a54146824f037a148c28f83c280ff02cc01c80bd04ea011c0408eed211a01fc05880a680ff020402380b31dda423401c80bd04ea073c768807e839f020402380b31dda423401c80bd04ea111412885730352073c2754251888a073c273407f8102011c0598eed211a072c03f8039017a09d4128811d01ee412410f80810166072c03f80bd088a15642ae8f091bce0f9a128c1cb016601fc04080bd088a094416b85590aba3c2417683e685af0944040807f04923f7a128c07f010209441248fd884a306b414a8081008e02cc776908d039600e405e8275000609441dc828d01e211ac25d82fd0f4e1eac0c487a484a300e405e81d384ea073e1d880a6839702cc01c80bd04ea011c0408445065a2e241d78250816700e405e8275071e011c04084450a7202cc27781cb063e388c1968b890bd20d1c57083af1e2e06b42848f150aaa073c0e9882703eb15440fa8c8483a706b40e988af103e214c76c820d099e1acc365856683a706b40e985710aa207d658e8bba83a73c6c358866706e9073e0d6873f0e461d0426785511909072e29c8081008e00e405e8275016601fc2228003039e0a546b18f1705560ed41d980e70a123c4402a83e70ca2074c2cf81cb00ee3c0c04b83430996170439c87350dca1cec311873c8397111429c8081008e00e405e82750166073c14a83b30a1201fc1da80e720120a9478b84ef0ce613ac2d381cb0805074e22285390102011c01c80bd04ea02cc0e78295076614241da8f170e7e0d0c33981cb104d073e29c8081008e00e405e8275016613bc03f844507ee095c784845d0a1a026c230807709aa0d0c1d6835b039e15240e9841310e5074e28d844b0266074c0fa80ec83a7001c0ab84bd030a297402f41cf80fe02041fb8257088a14e40238039017a09d4059845d0a1a026c230852f09aa0d0c1ad83ad00ee3c24277838f0aba0f9c15d81cf03a6146c056844b0baa04cc35d82d710ea1ebc76c81f510223bcc25e42d78896113422987c10f8a12f476c8ef30f49073e03b88ad10e6073c05685cd0ca60b5c02a83f085af21cc44a82ff08360b5a0e7c1cf0a2a1f0a297c00303fa087c10d80908827000c2098fc30121104e05e822d040603e403383f1803e1c321a1c0770102111429c8047007202f413a80b308ba143404d84ef071e000c78184cb09ce152428c8321916a228c1f888ad08260c841a1451983a61d4478d44d580ee02042228539008e00e405e827501661174286809b09de0e3c001873909aa0eb478187350996139c2a4873b08260c841f8834386e60d0c331866889ab095c04d80bd04ea0ee41ac835b0a2a1cb439f846b0e2e114c639854d09aa1c8c0d58fe1011e3bcc1028159097a14ba26ac19b1961118604083f700fe111429c8047007202f413a80b308ba143404d8f0909de13540e5873f08060ee4396851508d61c5c1cc84530c3a06640ce854d1e822f7a201c73f032202f42228003075a1cd42758b5109a21ae42e185b508061bfc230871f0e7a122c39980550dca35340188d651cd21962201c73f075a1cd42688191088a13ac38b8dbd1d9213720e5c047007202f413a807f0a72020405984ef1e121174222850d0136100c29f8007039605dc03e80f72092087c310855d00aa34b20e5c1cb071e02b42ea86bb0b122d4428c87b908960e622c4c191088a13ac45187c31b7a3b241cc453f83960e3c05e812f026635941378181089603dc0bb80ad0a36173c69188a30ede1c343f583fd1b81100e05e827501661174784838f075a100c28ac12f0266060c232440389de1114001846b0a2a1ebc1cc80790eb6412484384028a2b008c3e187bd003e1bb402a87b708360ddc33786670bae1ac47708ed90e8e41243e244d581020fdc2228539008e00e405e827501661174286809b09aa14541d6853f0e4615c64088023003e1e940d186f48a7f00e405e8275075a02042228539008e02cc22e850d013613bc0d49089035a3df446b8205044a089c265812f08d61704297853f10e6) (ReplayFast.packedGroup 6 0x1c0108055007202f413a82c70632014c11a808100d20c6c222825705ae4164232809d0712040c1f3811704322bdc2ae8227144e11fa128c52100a108660998003051602f422280912076234402341178006008405e827506320a2c22280f9044a0b4411684e906c9008601c809d0041023e326869280ff1bd44b688248043023c01c80bd088a008403f822504a2036c1d4811709c209d457b855904ae0b5c784821904050946047807f02de076e09981a682df421484a407f8042023c00181cb007202f4143822d00fe160c12b82ad012e0b4472f81db04a209d41a1858b205e04cc0f482031f8a12cc0c3816f1cd60a4c25d42518816094421781e886870e0c82c41db84ae0ea40ed42ad804201fc2c18257050e08b404781cb007227dc156834301b621921a1c251061b0d8c0b74251897212dc128820280ff0084143822d011e00e405e84450006412417f86431f5a01fc12b855f0ade08e203fc039050e0084116864320923eb44fb83a505fe023c05e84450006042c156823900fe389c2af831d06ca0b9c1c49058855b15bc14340df8e2e037c3e142878042023c01c80bd088a0b4c14383a504ea0ab427480db05fe156412b8f0905ae13fc10c8535025e30fa17fc0bd049214bc7ea42ad807202f4169844500060ab411c85570aba095c2974239874a08e2156c039074a02f400181c2850f000c05e809701ee09bc1368179825e069a010c003000e012401040df8746146203cc4450006024c27381ac8043023c01c80bd088a000c03c802115ee037c0d68edf074a05e42ae823986520a2c1b24179807202f400180790042037c0d68edf074a09d404784e1044e06ac133810b016601fe00381788043023c0e580390006024403f8021047205dc004817308ca03a4128c13303d105ce06d83a902e508e60018091011e00e405e83a501be070e145836e82e737cc29b40df9dde037a010c003012201e40478039017a11140038021074a09d418982c70516234475b836f02e613a42b98e510abe3c241c48f2100bd05ce01c8007017a0e9413a8313058e3adc22284df0aba155c1248f1905ae124c02f40218012008406f8143011e000c048817705fe01fc0b98267025e00dc1418c8a82e701e405e8007021605cc13a81798626017c258815682e700e41c0817700060244580407f8006024403c808f007202f4222800704d2042c0b9818302f2017c1898adb04ea0e941d4837d08d601fa0b9d05501bd03a628a846b07320e6a06fc079011e000c01c81c301d2037c048826902f605fc085846902e62b6c11c83a507520df41de4239817a09d409580b320d20a1a0e1c08f0385037e010808f029a09b409783630859008603c808f0ca2072c29c87250e5a1b9438980df0e3603a439181c1042200840a68b4104da15dc394812f0e8208c438b859d0d0605b4729402182f6008438b40e984460534779817f20d1037e06f80e9017a000c0ee8515025e3bcc7be84e31dbd037e3728713006605ac0a1872d061a194439183630e2e037c097826d01b6394439f87290b3e01942da8f8481bf09bc0ba8e510a421ca40c48a7e80f3023c0e580df01b6045c03c87250dca1c4c39181c104220d8c38b80bb025e04cc0ba873d08961c7c11c8d1e80f3023c06f811700720ea403c82511d6a15bc143c0db0a6e070c23c87b084a300e405e83a904ea036c04784ff04ae0b5c0e68535187e12d46b2847c822f00e41d480db022e06b427081a909c63ad41328e5f03b713fc16b85bf071901e606d857100f2050c01b4079800602440ed801f00f21ba20edc0790eb5037e047800304a20a1c1cd8515030609b40ee814d0122070c06f872d0eb61bf4408803300f301e452540df81be0fc439f40df8396023c0018539016e0944143839b0a2a06fc0ee81330896060c136814d03860ab404886510b3e0e7c1a186e50cb21c8c0b581db0e52033439d8cfd0e86073406f84cf0e810d0e00f86e90dea01e40288a4b028e2ba217fca4f15da051c58842ad8cd61c920e1c1c30fa90a1e047836284a3023c059416f88ca04cc1cd40b380061194099803908f641a423f8577029a3bcc048839b073205dc05989f6811f00e405e80070a7235641d38275062e02740b7875d050e0ab404782ff016e034c23d847f1cc2152c5b7849d0dae187c5be825085ff0ab41438039017a0e9c13a8317000e356422283431ca2157c17f8f08868702f41d38275062e3564003826502160bfe730805e811f0ab4143808f0072027405e844505a20bfc07c8e671c390bfe01c809d050e0ab405e83a704ea0c5c0b78d59016e040c272875d0a7211fc0a6817b0c3e1a3412842d1817a000c734809709ca03ea156c039017a0e9c13a83170c6a0ab2158c3291aa10ab601c80bd074e09d418b847f017a00e46ac83a704ea0c5c24c83cd050e05bc047809d000608ac0a6867f1e9609a40bd81730122187c08584a907c20da414785b705fd0a1e0478039013a001c05e8d59074e09d41638317088a000c024804b045211ec14385830a6639447d68eb70abd0a1e0018007007202f41d382750096052418b847b009208a4018816f0eba023c04e865105f635640e5853904ae152c2a4820303d20a1c085805f0326120c15682d11b6a22ec39e88930562220a168c6510e1a1b94381870105630e8c20a825e855b))) (q (q (ReplayFast.packedGroup 6 0x38aa03fc039016611e405f80bd00fe3564232846901b6359208bc19b09ae047a03fc021000e01740ad80b308f2045c36b8ac315422af405f844b004600c40a180030ade39bc56a80491576066c80c807f1532038c0d64117816611e405e8275063a001c05e8039016609d42a5802100ba02fc23c8023006204dc1338ef5022d04de01c8d6508ce41a443241178552112c06d861f0b4a109c4b68148817f008405f817b0262075c77b40bf816611e40118031007202f422280bf022e05a4133856f0a6e34cc0b78d59072e04dc123824d02b609542af8ef91fae01fc2b6838d065218741e0818912da21620b7c021017105a608b80bf06a604da0a4c6f508be2b0209bc021000e016c3464117817e008405e80070d1a03ae3cf805c817f02cc23c802300621bb43e080bf090636d205fc0b308f21f043768021004600c401c80bd000e05242b780bf0f420d4c0ad826700ba14dc4b68d5901d902fe3e086ed017a25b46da848b0f6e35640b980ec8167008c0188021017a000c003853904ea11ec18983170092017411484b1096e056c05980bf04ce04cc05680b90af21f143d987c30f5e1edc075859d073e1b3a075c6ed0f421f143d987ab02ca083418440bf88f6000c0118007017a09d4024822901660084189805d1fca12c40ad84b7006214e411b813101721bb43d087c50f661e940b28213061102e6003805d0d1902ce05e82750046001c0018fe5096e12c418982c70072111406d87870a6e13fc00487a91d6e155a056c4450aae10ac2ac408f86fe09d2011c021007202f42228007004611e40bf8dcd168228c4132826d0ab202b4047831b0a3a09d403083ab09223c4c05140ad89260d4a047c4450ab215740108039017a001c02d808f058e04ac248827505ee0dfc2cc408f8042001c0678039017a0f9c1c48599096212bc13a813107560e9c0d3402388f608ac0a68271026e41a401c80bd0006008c13a89f707520eac1d380b301033c0c07d4023a0d211ec115814d1de605ec13480211cc2001c09b805b007202f4011907d01f20204730817b04e202f4346861f08d20ffc55888651ab21b5a040c7750dda1ecc3e087a50f561d1c10380b9080200d47594023887a41a423d822b029a05ec13880211cc204dc01c80bd004606840338d590dae001c02d8ab080cf001c02d84690a6e019c035c68d1d05019e2348b7d08d2001c02d80ed15a1008e01080070a96152406a40218042008c033851d00d601b609b847a80d7008401180670a3a11fa033c06b0046019c3b08021039600e405e84450006001c047827506320c6c163806d009e032408d810b1e123adc04e82650ab2020420484e11f5901b6003806b004202f40478275058e0c6418d8023039601b408d8f09039e0202036c02100d600e405e808f04ea0c64149806d00ce072c22283e1071a041405685490456142c06d8202815b023c64a8020811f019c0118003000e10f404780c91c95023e21e80231f520082035c0211fe202f401c802100460c5413a806707c601aa033c0bd007200840118067062a01bc13a8f6100d70e047fa4067804202f40358c690042008c033806b1d6a095c38a80390706166415a849c80d7008c01082b50042023c03580210046019c0e680451ff501ae03380230042072c05e84450abe092438a806b04ea0c6418d80ad00da372c06d8080815b008418d808f826e11fa035c021004610f403780670b06000c011843d000e392a033c023088a042c78482490abd008e01c81cb00420154029806b017e045c1d3806703d2152c2a4802300060ea405e8007015a119423584790a2a013c136808e815b008402a8007017e07a42a482cb0a9600e403583ab074e000c14583a9074a0e3c29c8133015a1f0c3d787b70e2e1ee43d587b30f7e167c0888281057a426463a81ed18b102b601c806b074e045c0e5802100aa014c05f806703d2152c2a4802306fa0a4c1d483a509763ce40d6408f820603da011c03104ae0e9c1d583a9074a0e3c00180770126025c075804502de080c09981bf042e094405680230b9e21cc451808f1109008e2cf8111015a1754011882f10861f540b482310412098a10bc7c30f5e1edc38b87b30f7e150418284150d8107a601c806b06fa0eac1d2802100aa02f42228003000e07a404982d305fe34b42ae41e9807201ac1d284450752139c1d3837d0042015414981ad03d21454235804683d300e403583a5088a0ea427381ad04320eac1d380bf04ae0df4001828b071e008402981cb017a14e413681bf03d204cc225810301ee07f40bb82170c0a0c8c589834d0a8e066c2524219807201ac1d283a90042045c03383ab017e095c0e5804500f2086c10181e9043204ca10dc03900d600840038055058e0df405e8445043a157408183e6843340bc1a1418595d60d34805881a826f08ac51341178042015405f803900d6095c02983831ede166205fc02100aa014c250803900d60e9c001843d07560ea41d281cb000e02040c28ed3097a11ac0b785151f5a02fc2998479009d0206222850b09420a4c23286d7043101ae010805300aa072c01c80bd000e09d418c831b00d6020411a82c7022e1b5c14380db02e604dc0848202826f00e405e84450ae604dc2ac8557043627cc1f34287888a1194285821982662df43e387a70f8603b42798cb2822f) (ReplayFast.packedGroup 6 0xeac07b404d81f200cc2418021007202f422280030a7238e423586c9015a0994133858f049a09142ac849b0942157c189804d064e027c03f8f571cbe011a056c039000602b404f809700720e9407bc033004602f47d08274815b00e405e8003015a0e940e140ad8072027c0198e3908d602b43d287c30e2e1ee403e84d1161502b601c809f0d9202f41cc84bb02ee397c82480f7015a09b408a407f88d605dc1cc8ae90f4a1ebc3ba87c70d6a1ee43a38b230542079c08684251d7a0ff46df40379032123c3f74033806e09c401981d700fe00e471c8023017a11fc25e8e3308d501fe01b803303b2075c011806508fe0c5c0d34037807200cc7898023017a00dc13481bd070609d425c847e806f00cc0118039017a1114001807f040609142ac855f006e01340a281371f4e038414941458072000c194809f1e0504de21e81bb0719013613a89f707563c0a01bc07f017a11140198203048a157c04080391c72008c0018539006e03ec23f804d00f604dc50f4037817a000c01b82b1047100de23f809f1c7202f40bb803704ea12f41d38137825e11aa074c425020100de23f8003000e013c0328317006d01fe0198081007238e401080bd088a000c0038265037a027c1c1838904ea01fc110822d0abe033c04883e706d205dc1638d59062a03a2040c039088a3bcc0ea8f8f194206ac28382270ab100ce04080bd007200cc0018023000e012c18a8275075603e601080a2810302f401c80331ab203e40408ef302d605648428f82810314e401c80230066020407c8145000602f409b8090828b3c1400180bd1ab20a2c0d680371fc605dc09bc3ab01c209d201bc1ad006e000c1458a4d149e29545298a4914a211c41418cf70f961bd44088753102a1a3c10a814505020c2426d40f9807200cc05e8023004203e409b80bf04ea0c541898186826f02f46ac847f062604dc79a40f9804203e457280a281f3008c0c1847e810302f401c80331ab2008c0108007010213b4099813b00b603e428a80bb08fd03e601c80bd1ab209b406d80f908ca409418982f4827705d4097826702b1020601c8033017a35640a58081075214dc13a831308d1020600180bd007200cc0a580811ab2008c235816b027608b4240413b806602f4011802101f2409409d416b8066008c778847e81030c5413a8075074a0eac1378080829700cc05e80230042099c138826d02b203e48128f070277001c02d82f501c30c4c23f40338046008401c80bd000e00cc0ad805d01c2019618d847e8067008c010800700c204ec05b81a102961f243bc87fb0fe61bcc086823b08460c0c0b580ff0be617b42da806500661d3c05181cb0fde083c0e08629140227f40cd89f8829704ec8028021004614e40a581eb000e01840b78a9c8297001c0308a9d029602dc06781730396028a0b9c80f10321dec0b987ca8397089483f41a1800e00840308039017a01ec08b41738846082409c81f682df2acc0038061154a2aec676414b954a066c559413b800e00840308aa50296001c0108061004604ec0b7805103da2a4a0b7c7f5109612345c9413b95322af45508ad503da066c0c687d10fea338c09d8cf682d31b5c558414b8042008c01c812308fe001c03080030296013c28e8037147a291451b8a3b146a3f4c520414b817a000c003821f1faa07f407c826700963f8418d8275074a3eaa0a4c00700c2000c027851d006e28e2070c275017f0eac051407f8902008e01c80bd00fe008c03dc3a7176d008e07080230266359408f826701b641dc0ab4023804601fc0708d61017e01a401c80bd00f604de235810f875209d203dc02300fe03846b080bf00d20a4c001828b008a05f401c80bd088e111403d8a1f06a60994133824704aa1e0c2b7855f02e634cc19380ed013209d41d5817707ea282427d407b804601fc0708d61017e01a4001828b008a00e405e81370e8e1ebc3d9810f04ea0e941d483ab01261ee4076871700f60a04597410f804601fc02280e1026e1d1c0878d61017e01a40be8039088e111423c84930296155c19384fa826f01fc6b080bf02aa008c0348045007202f42228003026e11e42498fc50aae09d406d83270756024c03c8177073104de011807f00d2011401c80bd000609d41d283ab01260e641ba8176817f02fc0ad40e180fe04dc011807f008a00c40108039017a000c29c808d04ea0e941d483ab012603842358149073205dc03c81ad08f241a20a4c00301260a2c3a387b90e2e1ebc3d9807b05022bfa070c00307560e9404983a9071e0a2c0998d650b4a047c225817708f209ac2788aff01c221cc33b887481c309ac332821101c20c8c2f282810b6635f4442413782fa01cc18a8116823f04cc6b280db08c9045e1498aa880ff008401c807f087a0ea41d583a7022e047c09b846b1aca075c0514137800e053c02d8133068a03b4557411f807201fc1d383ab023d045e01c807f074e0eac1d48117023f02cc0d34117834e04cc6b2846504ce055c37987f7003e1c7a076c39701d902fe2228f870f06163c23c8498816740bc099407f8046050c0108039017a111400380b30ac211e405f807f01d6047c0a78f8704aa3b1c123856f05aa35642af85bf08d211941dd8a2b024e14440a48051026e30bc08b8bfc82932f345d9813788ee337a08fc039017a12747668d5920d2)) (q (ReplayFast.packedGroup 6 0xfbc25d4193804602f417081408277001c030824d0db5042e01081af02161fd405e8fc710be080413a820b1096064c18d831910b204ec24387ab08d22df20c9c021035e082c08587f50046000c003805d0df2064c04e820d98b61eaa105c0bd040209d401081af02161fd47e3885f0006001c18a83130ad61be442c877f041a35342de85ed01d1080601081af02161fd47e3885f040205bc4164201804206bc08587f5049a028410586da8217008c01080bd000e053c08580a100c202341008d5915b60df41b482f084170ea41d283ab017a35640118021035e000c56d838306fa06f482d81d50f5611ac04b84ba8217053c0118021035e042c39483ab013a080605e808d04e9042e01081af105a008c05e80ab014604242cb885f02de042c13a416f804206bc1c083830752216c2798c24821700840d7885f029e008c05e82e707d6215472383d30912212c189885881cf0c2c2268eb0804705bc1b5816f057a02f40118d5901ce0c540d3402382de008c051810b04d2099c0974023857a02f46ac802302de039c18a838b0712069c0eb812f04d2416a073c0bd04ea0dbc1c58022811f0e0c0de402382de0af4100808f00463e1c070408f857a02f41058021057a0804819816f011e039c2d4420182de0af405e820106d6082e10582f2811f02f422282f3011e1c9c284420182de080415e831306ea111424d82f91d1e05020b7c16f152508360188e6082df00840d78051006a07b40b7837510aa008455583cb156d05be01a805103da0af401081af017a1114001838b063e2e24106827506260c44183828b108e216442187f5154e0a04427832910a60e4c1678f0902de122442f42cf806a01440f68021035e0af405e844507162e2413a831110860834423800305162a9c140884f0652214c1c9831310b20c5437c82dd000e1dfc20f83910736112c4b682cf0d3d0e6e54e8035004206bc7658f471bfe203c0cc8a8e8723210c42c885b08ca1134557416f806a01440f68021035e3c2404d816f10bd0e2e01080bd000e0da61f482c8857b0af401a802106d207b40f88abe86d3008415e8035152a07bc54d42bd800e0b1c15e4343804202f422283e9171209d215ec021017a0fac01081af1096215415e8aaa8537056c0118b188403008478481f3814a3b5c05140f580a200d401080f48393056c7cd8d55053612620b7c16f1059050601083ed006a06bc721805110aa03d60f69038806b2a941b481f3004202f422283e907220b845c4838b06d202f401083e903e60e44222832d028206bc00180070736015401a88431b02007c37c4035817a0e2c1b4802107d207cc1c882e115c2000c1a180f5088a0cb41a381ad0402072440a8753006a1bd21cdc38b014900ce019814f027214841cbc84f00fa203a1c5c1f306d202f401083e907160b9c5524391824607ca1c5c37d04e90506003831102810dfe1db80a286d307cc106c007059107ce1ba8369004202f40f983eb06fd07ce01083ed035e2ddc0f9820d10a90af615e884686d30da401081af16b22b9c028437f888a3a3c64041f386d22ddc0f98c5486eb008405e83ea84030dfc1b48a0b03e60dd4100437f8042285c5d84375833e2dea1b7c44517120df41b5c0e701490da60108c0886cb3834709837105aa24da1b0c3391dcd0d0e0148ee886830c4c18b8f0a864f07c40c642e185c209d2191cf351e150c263428456860b3d7c05442ff84ea0ea41d786a8853b130c81b840705390ba60108d52858b12dc70542919f9e385419382c9058a0004148828a85cf00b480a42d79dae3e4c05142d3805639646eb42d19c263ee47eb42b994da297c53c819b0a26073c09685fb0bfe1a14347845b0563136414c833305110ab626482ab84ee0084224428784fa00846f142839e7e0a0c14a41e183c22e7a135cfaf050e0ba416282931f620e9c207843b080a09ac7e782b885431ab43428454850f0ba471a82c505d20a4c7d883a70aa509ae1748ec50da212bc1358a591ed638d2141c2ab04e909ae17486d104f63e647d880070a09098e1538dd282532f5409441419f6a050212ec71d0c4909461b88dda849300bc77542478e3a110211cc0211a6908c623b82cd1fde3d3a10dc39320a1010e3d187a1001500fe38b88d9008600fa10cc0272101085e13d8d8a842b295c01580271471084e1528fba842311cc756420f9bd2386a106c20d19260f2c644420d878e0f24646420b870209d2104c3711c35081e0cf8f6c83fb11dc6d585b11ad107de46688c9119e007447641e987a209d20f3c33300120d320e7c19b0d6d073601082791aa5072e2cb84c50b310726542849514fe07c454041c3865223420e0c2410c1d06861348720830f0e443194185970a00220b9c20d0a7901361b5804c82df10741a0416b83923f2a0a5c39d194905262398f5c80ff0ccc03f414587f2082a09bc27b198d03a612180e8822b095c2cb80211a6a416207cc31920c903de13b8d08807311dc619402384a609340514021804640d401040338f961c6c03e87de804303dc01c8021016600ca03fc07f0822133441340ad85ce09740754081874a3b72026c1ad030a2c42010c03300460084222804d010206ac7f08225044e156423e849109260522040c04d01020084678404d807201341d380bd00463e9c13a407f89a61042026c04d0072) (ReplayFast.packedGroup 6 0x7fa011c227044a01e200fc0371055007607a8023004202f4222801f003a00d4029859100ae08d413a838308ba234a02bc01f00a61114003849700ae0b1c1ba83310281015e01081af003e014c24b884b0926216418085a1003a00d441684ef0906008c05e8003000e13fc42d81c700ae1dfc02e810d084608ec03d88431f120e7c35886bb0ca617b434082d901fe0aec1df83eb10a9015e0108053003e125c00380ef058e0502029c021035e00d4416801d09de007c2418023088a000c003885f0a1e142c2cd80ad047a036c3fa815302aa080c102805700a6027402c86f91b02212c24c8d2701761eac32881c50dc605b43574057804206bc42f80ad0fea00d4222801d0a16143c1d4882d047a13bc00f8483004602f400180070efe03ac21280571a4a212c37085f514b500d600e84ef003e120c01081af0006001c01a825b01d2216c0738ed70142217c3bf84252081039e01a801d003e00840d784450a221424073903309221fd40b3885881cf00840d7884b003a007c22285110a12214c1ca803509de120c01180bd000e06e408088430216039c052901702370ed413a410b82be1fd424e81631eea1eaa073c01f004600840d7849300a621640b886f8806b0074277801f090600840d78003000e042c42f8ed70a02214c42d8035013636040dc80e7092e124c425885906023ac4225844f1e3a1eaa073c395003a007c2778483004600840d780bd046a09d4073884b0202210c2f48de70281040620d82db0cda0dda073c1110b3e0074277801f0906008c01081af05da124402a837510b21be442a830f01ce061c42183ad109d00d601081af003a042c42f850110b63b5c42983950046007c14b80bd088a001c01a80a5020208d4030805b04ea12440d18b8907620ed405882bd0f56119c25d4101803a13bc00f8483004600840d78007092e124c425805d10b2068c18087ab20f6113c7574035800e00840d780030efe0074085885f0a02216c2cf8ed710a613bc00f8483006a06fc0ec81d503ae360440787ab020208fc3fa84970926212c42c83010861040620f810d020217c42f685d10c52065c34b410b803a13bc00f8483004206bc2228003000e15fc074850901421dfc212810a81d3007428180e88217090c82040e98046008405e8445000e03a4198832d07d60ebc084c2e1058d03a6011801f004206bc05e83e910aa3d9c72140ad8afe007400f8023004206bc05e8003000e053c11a84a109360bb413a80ad01b606d405d82ff076e0ebc28f87ab1b023c0c47140ad804206bc00f802305da0dd442a80bd04ea0bbc00e84450a120dec463401d803e008c01a8021035e02f4222801d1f26217c05687f5046a1284120827505da01541c783750df22154089816501d220b4050908d10a640b40df80db03aa2d3c42d8585032a203a074c021035e00747c9885f003e02b4250802305da0dd442a84170fea015437c8165046a120c05e81c1028213cc17f885a815b00840d7801d0046014c37c8003000e02b42638437041902b601081af003a008c02c884b1f26217c00f8483017a20b405682751da2210c0748853086639b416d40e9804206bc00e8f9302de217a056c021035e00747c9885f047a008c02c884b00a61be418181130842007c24c859b0906001c18b8843058e211c1ba885507e6097c10d83a110a60274394401d804206bc00e885f14b200840d7801d10be001c001877f003e008c3fa806105da12441ba885910aa059c20c8021035e1fd411f801f090604042f9860d02a100760038021035e000c3bf801f0906008c2bf8425048603a42f985f50c1a1b842c3801d0fea018424d82ed06ea215429d885d08f21f440b08150803b001c01081af00061dfc0118109015a20b407485f10ba217d4121859b021a007c12685a902a606f482d809f04da036c0ea87ab1b02216c407816b1b4a00743e887590df201140a640ad800e00840d7857f003e008c05e84f709e6214c42d83a9015a09d2084c007004206bc001877f0486109400f84832081007e011810b003e042409d80a8821300840d7811b0b26217c08588530212161427b80db211a20b2084c11b0042164c085801f1ac606bc4258023021232d442f83d3090e055c42c411b89de00840d7801f0216008c2228003000e064c28785090276026c6c0822f02361bfc10586f8845f00840d78023003e064c42f810b10a6212c20d80bd000e1fd402f83d30482349436f865505b6210c18c8201876609d20c9c021000e165c7e384f8803f042c0118021017a111400f81932042143c819859704ae02341bf8274832700840d7801f105a08bc0c98023017a0b3c1708200859f042c1db80a6845f0084117823d0b2e217a0c9c021035e007c42d81930e52042c429882d09ea071c1ca8023006a02f4054805900aa1fd437c8113175a08040b2819505c20af44074201821600842228200857b0ec405883ee832b167c0cd81950c59064e0858612803f00840d780230006001c0c98055049e1be404d8d81003e416c105c01d0f55007e01081af0216000c00381930136360401180550df202f42229021036a007c42141938042042c01180bd088a064c7019021014a0edc1708201a05a05020c9c021035e042c0038023088a099c126808d00b602941a181a306621eac0c983b1076a0edc058829508d6)))) (q (q (ReplayFast.packedGroup 6 0x1594002801d004202f422280070afa08b411080d304ea0ea41d7832d008f0b1c1f24005803a008405e804701b60154029804b00d609d41d48057052a41ac05280a70afa0bdc7cd908d0a023da4002849a80d7038402a80530096008405e8479045615f402b8275062a047c0d340578b56011a025c12b00960154029804701b602f4001827507520ebc14a80a5014e024c84685230a3e04cc12c81ad0c61012e02580bd00de011c1d48275062601aa025c0bd00de011c1d4827500ae012c02a8053000602f40378047075209d404b84e10255012e02a8053000602f40378047075209d418a831301b6007400380fb0096047c23485350a06028c0828fc480df015400e8053014a032400382c9008e036c02a8053003a0294053908d0a0241ac14a82f305f20c4c2b44055808e02f40da4053808e0edc00e8021017a000c0038053013a09d4189831500aa0124067812b08fe088404f4055817a011c1db827506260154035c22908fd015602380bd076e014c13a8313013a000c145847f00aa39840a6808d02f611a40f284ff1cea2a9c033829f183d019e24d84690f5e14b45be4055808e0edc00e80db01c602d2029c047076e02f4033805509c2014a033c047076e02f413a80578626011c010812b09be069202ac0471daa0edc00e80bd000e3a8413a8313062a01547308df880ab011c76a801d0006026407280211d42036c189847f1cc235940a6846904d207940ff829506260154277831506260bec222832d008e008405e82df09360f94280846900060a3414a82fd171e1a343dc86ed0f821ef4089854e80ab11a4010859700d63082029c12b04e9011e0298057008e0eac14a8066809f01fc03d881a808f01bc027805700a6007400182b51da6015456d906b01460e941be8feb00e6011c011900080e7075c28a406f80ae10f4029801d00de0eac1c080730a2a075c051810301660bda045c81b101e1fbc3e58139069901ce02b806f00a60eac0d3404788d6111400184eb012e011a037c04f00ae10f4029801d088a0a54033906b014a029c17b84910a1210dc0d3406780ae014c222800317120ec40588610809f015c02984450006119403380ed00de0a540278b89076202c415e828d09d612ec3dc87a516462c4a027c04f00a60c32037c053009e015c1d5830c809f015c010808b009e0eac1c182d6809f022c010804f1e023e4c054404f80a60a54010806700ae10f4222850d204206ec05d8ff5019601cc052806f02fa007400180070592032402740cb88ca11140018b89076202c415e828d09d612ec2db87a48177007401080bd088a001c02a906b05da2e241f2904d01a9022e02b844501160e0c284408b80a6019c076846501162b6c60f408b80ae10f4029808b07560a546b08d468117015c03c843d00e63584134849b037a0bdc1c080a680f310f4138807280cf014c217405780a6007401080bd088a015c082827506260c54186809d0136234c28683dd00f2078c02980bd003a015c13a8313062a0c3404e844501361434082802111a60f74033807988ca03b4621405780a6007401080bd088a000c003805704da00d406a827506260c5418681d9015e077c05481c300f1015e029801d017a001c02b80cf04ea0c4c18a830d016a039405e805704ea001c00e80cf0042111405a8b4d011601e6275857d0255019e029851480af014c01080bd00ae09d4189831508ca01e4051806702620226134826f03fd019e00e8021088a02d405d821f0112032c04581ff167613ac125849b00cd02ee0108003000e012423f821d013f2d0413481fe80f3119404f81da80af008405e84450152091427e81ff0a1208840958d6a80a702f41888275017a356400e80b7004211140018007071e0ed41d68ed120d60294082807900ae075c82d80f909de14243288f73015a014c456873f114602ec06680c900921dcc073876f1a6e178c4134053803a02f46ac83b520d6015c06f8ff5071e0eb40528ed103ae03e4082905b09de008422285091ee602b403c80e900a603341d683b5026604bc6b280e708963df439a81770a3503a600e800701920b22073c5e9075a0ed401080bd088a04cc097844b055e09bc7be84eb0afa0d3403f80330949037e05e8283026502b63ae8651003a000c03b80931e06032426580bb0a321ce439e873b0e6a02b437240bb8eba22b445188bb116a1c34056c30f030d015e00e80bd1ab20ed405281051da20eb41c78021088a000c02b81d5037a13bc28490211ee6120c0118203035206ac0af80770126132c06480df0642074428b85190d721cf46c6844f094d015e05e8d591da200741da906b014a041403c8021088a015c01a81ff09fa087411085091ee611f203cc021088a40cc6aa85090379015e1d6844509d6007405e8d59076a02940828ed10362008402b8f730a124234136857d00b3016403c807b80fe104426788a280f3111428484eb0006025c03e80ad00f201ec2f78800815b111428484eb0006025c42985850e520e5c5a2407d962e315c0cc8bb480f704e4602802103de2f8c6e88b4680f3008464c8cbf03de31ba02cc81f101e206c3f78527105620a403f823307f605ca02bc3ad088a13ac00183b5012e17a42f385b880a70074010800701a616b401a9072806700cc29087fd00fa1fba01bc0db025d00d6010826704da) (q (ReplayFast.packedGroup 6 0xe242c98168808f008c002801d00a6375a021c0030096001400e8021017a001c24c849d04aa16541c482c707ca0132001c04b004610f4002801d004202f40038d6301520c140ec8047202e0c5c1638003093212743958f7f028a00cc15980d51d520f92001c023062e0c64003901703b20084222800315ca118c1348a070379000e002815b0042000c05c8ab108ce1cac36b4003800a007405b8003000e010c37687c10f6e1dd43de848b08360d9c2f98ca2808f012c05480051ac600840038047009e13bc2d480511e02018436b8ac6808f00140118007063601740028046809f012c0548023000a013c028849d0376015c38a831c80af001424e8023003a014e34580691cc1013e02580a9000a008409d815b009e06ec2cb8168809f001409d815b00423c0436b8ad6809700740818005013a011e6b18aa88047008c05e8047076209d2023c023017a046c0278445065a00146b18023009602f413a83b7057a02c4078846b09ce011a028c0050042127424c8f930b51013e05e8023075609d2026cb3b01a9011e25d806a8067008404440238066011c011804b017a09d41d483af014a007401080c7019a2de403c4033809a011c01180db017a1114001804f025e04cc6b2817504ea0ea41d785291b0e0cc478180331615013e05e8275009a008c1d4800507660a4c1d7801d000e035406d8021000635d4053872b211a072428f852309423c0c0d6806b04b2007c5be404d808e008c06d804b000a007405e8003021e01c40648275075e0164049811d211a147c0d68078808f008c05e8047009e132c01180db0096007405b802100063c0c02c81ad009a20a4391881b073a0fec0298b3f162a2c842b181ef101e015c3a980dd0bc2199c0378051038a052a037c0051032036c71c84fd103e13bc20d837280af007401080c700ad014e26581ad1036000c19c8053051e2c6a029c4cb035a016440d806f0006014c46f406f80422c3a029cf9d00422bac57c8ce715d90136011805901b6132c0018f03009e012c05e804d00de014c577406f817a000c0cd8b1b00a70804146404d8996008421a8005000e09fc19c804d114a014c0cd8b2708ea0b1c0378b1f078a227a037c3bb0996340421a405380422be423a8ffd00422be400280070596227c1e28af2809f132c01180050042001c03b81ad009e0164029881b033a067c5e18bbf058e3e7c5de40538046013c19f833d0046014c02cc0bd088a043c1964053804602f413a800500060ecc149828d19390146406883f09a620d2027c0bd008f0ebc13a402380f601c4029804b003a111402c81b9008e139c011804f161605dc063806f00420142023c02100f6007402c81b9017a09d400280530096001c1d68073035a3df46508237068e011c069407380f600740388103049e01cc38a8f81034d01ce002807b00e20284029804b088a13a4010824f003a0164284859702061274039806b056a0d8a039c07300f5016605e801d00e209d403d80a1020606c4029804b000a00842228f93086e423414d8271006a075425084e900b20eb4235806b097a1b5c5be407b80e2014c025801d004202f422280a704ea0e9427381ad009e01ec0638b0b00de01460288c4e80f7111427381ad009e01e60bb8da2808b08a40228a2680e30074010800700e2034406a8057843e015a038c005004202f400380a504ea0df40234033835a022c019807c80a301440f78c0480df0e5c394406b835a00146b181f50f49014e00e804b00a6038c0728ade80af07fc12280a280a702f413a800301260244002808106b60d240298f8f0239014e779801d004202f42228007196e328403c80d2809702f4035807104ea01fc1d689f700421654025800700de007402980cf00ae034c2cb800504c2040c046807b008d02360028021017a15f41378f9b20ee127409882b5034d01fe03580bd00e200842ca800700de007402980d3000a3b8c0234023804606a202bc4450756026c2864053817a09d40258021088a08b42be8057009602f4035807104ea00842ca822d0afa165c222807f196e27dc1d6835b1be2098410184b300e6014c0d3407f809602f4035807104ea00842ca822d0afa0e3c2cb844509d60e0c2778005003a111428681d50352080c83580a50966127438a80ac80f301e41f2407b888a17a41bd8b89068e0ee203cc005024501c6222804b00f2142c002808d017a01c413a801d00d601fc1d38103052639140378c2500422a94553808f00f601440f78ab6811f20d441782811061023603f8445065a01e40258005004202f40538275057a0474275822d0af901fe03c80bd13ee074a03cc07100d6012c00e80bd011a075c0ec807f020609d41d68079034d023622281bd0142142203fc021017a111413681d509d615f2038c06b00de012c00e8021017a111400380cf045a15f413a807113ee13ac03f81d5011d01fe05f807080f7216c279885e80e311142848e03015101be01080c280d702f413a806f00d601c41d280a480e301bc03580bd004209942be826904ce012c00e8445000613ac0d48feb00f601fc038817880ff01ac001801d04ca099c02580bd004215f422284eb03523fac0378269000a001c743407b874e0292037c105003901ae05e802104ca15f402580bd088a09d402bc3b1057a13aa02ac13b0145014e022847e8097) (ReplayFast.packedGroup 6 0x11dc53d904b14f9019e0f7865e80c3110431e8e7b1d4a0ccc0048a7880a70b3423b8441198218f416a8dbb1dfd013e5358bf7059a052200fc19d1bf5001e0018a7500062e945f682cd028e36b47ff4003870e000c8238053003e2d7c00f8bfd01d6007c0278003070e0a5c619800717463fe4617405380063b3c1c38279020600ac036906b1bb607640de8269049a0914030805b1cfa0b9403a401f80ce0e1c001804f052e014c00f40eb809e0e1c00184c30bee37fc1968e6502063cba074c68719ee33bc671832701cf2ebc35b8c4480cf0aec02780031d9e0e1c14b80e71f72019c6b68fd705aa03a401180eb1832304c2c08c1681d731fc63c8c7d0042314a074c34f1ef5039e15d80e70006013c1c3829700a6358c10982d51fae1b1c1a540e7870e000c14a8e9f08723c5c1da906b0d5103962378bf081c32e7c60a8fd317cd037e6618cd5029e406a01cc4750071001e0298006809b013404140db9d8a296436840d381be066407040cb81a6168a003c0e518ce11c465c4003800e000c1358aaa8007000c0658001070e3cfc71882c907be036c0f4407996ae29ac0348afa80072a7455880e7009e2adc03c800315462a4c51c81471fb616c46d540e7800e2aaa072c47518cd03860ce8baa81bf2ba40cd8b0a81bb12bc08c40db876a0daa06ac47708e62fda003c04f01aa036c00383870d22180c5528aa7153a38940e78ab281b7007c06ac473156d007e2208cdb0c7a0e1c14a8d6d05320b54142801f0585034e32082cd1c41034600786e6819f0aa416240cd84ce0682064cefb0645001e0038aa280a711cc2378c4a80430f2c6654007954a0aec0038023070e35b401082d5153a2adc0f68de10c8a338c6748ab2800f0e1c5528477000e2e9c62281ef00a630440378e2514ee0324620405388ee014a003c38705763ee46b68021000e032e1c38f3f05ea35b2064c1470c29001e17183d5036e001a063d017016502f619980bd1a0d030e0cc833b199d02fe23b8de4817b176468940bb9c82008a05cc37105320a842fd40b78286345203dc03700f501f60a382cd1afd01ee03d840d00f902d6153827705a20f6c03d840d051102ce08182d2815b003c71740a9859a3442053c00f00d50296006806a80e3003403840a39e4a0352050c27d05d1027e0d88ff2813b0a9c6f5409b80fe01f204cc00d0005025e1aa800881270cf46fd4091825a401a044c025012d00ce0c281eb0111008e5af80230122024c019804316d62d9c1e284731d7e2b740088dfd19fd025e006800a81272d6c5af809116d611cc0118033063e0f141f680931a2e2d9a049c4bf16d60f145ab8b59035e07bc7b1403396c200cc011409180461314025827916b9023e26282aa811b17e40e7408b8332062a044ccc9199a3bbc09f4035898a00d2040c00d00ed000e001821680ff000c07b407d8006404a03dc00318b901e6001867880ef000c66840738006367a038c0031b2101be0018dc480db000c6b8406b80063612034c0031b7100de0018cd68017000c005402396be008c5b0803716d6390c1088b5c806f00dc5b4805116ce01a45b18b49025a144c5ac819b039e17ec2ff86850d1e0ac4724402380d22d2401b82ad16ba008c5b38b5f16c62dac82f8603039e2d62034c03716be01a45b0806b16d60d945ae406b96ba09dc1748b6700da2d94237806a80db0a9c6e98a9280d70a9c67b865d1f2e0a541048adc80d32d7401b8067854e38c2032c0031c0d014613b82e88047008c712403796b600dc0288b5f16d611cc3058b5c80bb2e5416a8e3f1cf101661998f9e80af0dc473c4055859a363a028c03716be01445b08b5716ba014e2208cdb1ada0e1c16a82951f660a641dd8e7b0666001a028c47308ee2dd2025c003089100de5ae803700962da413c8b6316922d6c5ac805105d22d9a028c339033634747f686aa809f13241c38d4a8097000c13c8de316c100de5af81cd009e00dc5c18b9706720db45b9403796b62d7c0e6804f006e2d245b28b5916ce18ec0228127009500de5ad846f00a233dc6718b5916ce066c01b8e0480a3091c5a9404f850e2d82026c3330011012e14c9060808f000c25f8da8808b0ce40cd8fed1f6d010e0018277198d00fe75286951c9100de74284f506c100d60018da88067000c2e34023870a0de41a8829d054609d2010c4c3191e17da00fc3330776001a00ec003026d001e1c3832a800b29dc15c8a7a8007008c00384b10046001c18d8003062e069c0198005003a008c003831b0d160c5c149815b154a00840c1812f03ae077401a81f9003e062436a884a806700740118007063600143458ab0800f000c011843d05f6001400e8447008600840198319052600dc0238dd70dae012c0a1804500da04cc5be8caf00ce001c01f87470f661f043db87c701da0e8408884010b42108412080db0a6a13bc6ae404b8066019401140478066010c001800502b6149402a403780460c642348465030200da019c043000a0074345815b02d20086010859704ae00ca021c005003a126424e82550066040c0d94033800600840f9400782b611a40028293100a1fdc3d084511589000e025800300460c6c18b8007000a017400281168007012c011843d000a007400382c7000603540688035006602d4071849e8007010c023815b0006001401080bd07ca))) (q (q (ReplayFast.packedGroup 6 0x9ac554405d80ba2ea207dcbfd19ea30ba07cc4c901f23f4419740f989920cbc4fb8e2281ef09e411c800481eb0ccc19c800917e503ae70a80ea800f000c0038c2881e30ccc19c80ec81df1a442e581990676401c5108e7a81db308c0048c26810b385404280eb9e823f3a012c0251ba60a5c71490171e1d03a617681530939039e0a38dce81c340bc1c640df88e60b0206dc02b018d034e76a90771f223e3202fc26b05d63cc402f825306a5031e0818dd305de031a027cfb9009d0346175802f058d032607180271b263672062c27900d9026e0088a1d018a026a061c0b7056d026e00880c2810f09dc04d406180060182020c0870081026e015809a818b0d7c6cc408584d63f3c14881a51c1a0324049826f0109030e1ac8d8704e9024e23d8341012502f605e8abd08ea2b6205ec47108da2afa05dc27700d100fe23a803e80f311d403c40338bb6338c019403f83de00fa033c47500cd02e623a8cc500f100ce32e81f107923ca4019818e809f00bc02740b785c63dc2052c477014902a61e380a8814b0f1c0048333064a196c8229034813f04842988124812712041a2847a80f700940068857001501e60f78dde80c301845df4075828e36aa02ec48300ea2a745ce8b9b00ba2e845d2809300f601e415d802303da11c413c8d690c32063417480d280f33c4403c407b88e2024c5d0805d1e22008c03081ed174602741e3808f15d22e9c5d6807b01a2002405e8a5e81272e7402e8ba101262e6c788806104f20ba45cf825d1755024e5cd8ba100ba3c4403080b515d201bc0478471174e2eb403d800906ae0d748348fd71da61a2a03dcbab01a6024a03ccaf31f462f1202ec05d00eb000c5d0405d953a01745ce4061800e2f4a02ecba100ba001c7888bd280bb2ebc5d08f1120ae2e8a02bcae906762e7a027c3d9058d013617586471c2a02ca019c09f0189005e13d8068802b00b40844005802a001400b803308e611bc0328c511892130406e4033800a005c00a80071c1a384c019837105aa24dc6284033800a0aec00a8017000e027401180b51569005e002801708ee2fd200bc005188604b400a808d200e31346a48b0c800b005400b8e0d1c260b541b88005000e035449b80071f2e38341b88e1305aa0a9c15d8279013a05740118ab7077601ec1444017800a001c00b80d5006500fe0a38e368067066415d84410d2203a48038ceb1a06180c011812d0362039c55782511cf1005e002801501aa001c2208d0300ba0aec13c8ab7161e004403680ba800b00140cc8015000e005c19e803308ee3aec6d384f51dcd00ce003833d0066383470983711b4e11bc8144033807e00ca00bc005033200540038057009e11dc8038441002e13742e4804c80af0a9c70683711bee11bc0e680dd188d013e0288bf2806710fc8034005800a066c00a82bb006611dc7e98687004633bc092806f028e085403f8a4a8067001400a80331f2e2bea019c033007f11bc5518bef17e240a40e78dd301720a5a019c08d17dd001600a8033000a3e5c0e68b0a800b11dc13c81cd161613745598de50112001201ec2971ba60cec7a940218b963fda00ac0150576001c13c802101aa390422080231fda0cec01e8dad059a29ac51c8a7d042a040c0f783c501bd00f606a8cf70d8a1a4430c85b1006201a403c8a03161e07bc1e28ce51bb204fc0c6862b0a85008600a8007004211dc0e68bf517e6011400d863a80430aec00a800704f239042208023014a3fb438e80211b5a0b341408060804301a41748b0a802b2f9c23b82bb002a001c13c803d183207bc5538021011229bc0a381fd0d8604fc01181b10c12376c681805680433ee400382bb15fe06640c686170c32340c6b48e790042008a01ecbe708ee0aec13c82e901c23054011819b19da012c34881eb0c062a9c0928d750286413a010c3711ef500560038015004200f423b84410c7a00fc53b8de500363bfa01fc4770d121a143488603025a0a7c0468db108b2379453c8143094641d403a403d97de2fd4027812d053e00fc019c1cd17e500865f381e1017e29ba00ac279002a001c01084770066110401e80a58332024619d8018807b1a2434286910c062c1c1cc829f1b6202dc22c4033800e0aec13c808100d2008c0f683c708ee110467f8cd519b2330c2ee89fb066e0cd46cd80c480432fbc0618afb01022a8a00acbe703c211dc8038aff01122a9a000c0011c5d001e0018ba5002a00840038033000629d40a38477155a00ac081807f160a066409285fd199a04f409f814f03d6375c02d8f2705ca320a019c015014e001a00ac0210066000c6078a75028e08c400d8015007900ce0038021014a11dc01980031af22c12019c00308ee303c0528b050332050c0198e29186e3f6c3128619003206341998dbd03de002461e40338006024461a402180062fb2003c003174a000c15d802317da001c23b800300660a9c7138a7511b6051c61c802117ad00ce0018c35025a1a1c6f28cef1caa400c03f8b048043066409a8b04800f000c15d802317da07b4019802101b611dc556800701022c140cc818d0c2e00640238dbc81b7000c6074021800609e401082e91fa630e2010c003187630f40108c37155a0bbc06d40338576008c0018bed026607b423b82bb1fa630e461a8033025a0fb472181af1299007e19e801e80eb) (ReplayFast.packedGroup 6 0x3792063c00b1ce5030e0058d18817b002c75540b78016318a058c00b1c8102a60058d828147002c68b409f80163efa042c00b1b1d01de0058cfe80eb002c6d34073801637aa02cc00b19ed012e0058cc8808f002c15f404580161512020c00b027d00fe1e28d2b01bd00e60018c22801f00e40208c0d008a00fc0078a72807f002c5d18bfd007e2d7c0238059185d00fe0238c2f174600fc60d40479746010403a8c0c808b30ac0208c0d008a2e8a020cc1b00ee2e8c0208c2f183601cc01f8b5e8083306c13c804b00162fac13c8ba30982011c6198b5f008201a47388a7280ef027c5814075805201146158c1b054e0b441ae8288808b002c0228a7317d6051c09680e71a32053c0f5807516be00a4081802b00fe028c137810080eb002c0a3812d1a3207b45fe400f801e38bc60d40459836003c03b8028807f0114581807500de00fc6064075808a2c0c53980290056031c616820717d50116014827900d229cc5fe819b000630a4015807f181a2fac19c8045028e006c2bd407380162ff4014808114e62e8c02cc8db17d5011e0058047186613046178bfd17d6016453988db1745016622180890051011e5fe80330c0e00a40408a7317462ff403c8bea808307bc5fe403f9746002c0018c2901de2ff201ccc290006306a014c03f154e00a40398aa880532aa401481cd156d00a60058039155a2a9401f8aa700522aac1e28aa900e62a7400284bf154607bc6328e1e807f010455b8029155600e4556803f001e0164147403f80822adc0238a8d14722a745528199007e2a8a020c051156600a455580a9155100a654e800b199233340428aa7008202c455b802f00522a4c5518075147102160588085155102c655180b700822a9c54e80b114722a9405e9025152502f600588db155203ac55940b7801602c451c8aa5153a00bc5498aa303da39c2058c0290082191c553406580161a1a023caa9154a02c405b8aab00ca011c55940b781621bbc73b40b1956a02c46a48ab2816313bc0058aa900222ad47178aaf05160a6433a8e7281532a94032c4cb00e62a9c0548039155a019473b84c505aa2e5455b40a9800a2a7204fc33b012b3fb402f407380e62aca049c71d00bd01ce0058039048e2ab2020c00b00722ab40208a8d06763e5202fc00b08810106554800b154a09ac558809914722a746648aa3199a01e47b68ab703360734559403d80163e5201cc003155100960058cc4802b07b4838401380062ffa005c0130016005401280390126000c614803d021500e6020800b021900960398015802a000c005828718c1005600a847717ce002c01c802508ee2d5c02f8015008211dc0f38ea70cae334c14282990026002c0498dd30215017e00581088083002c08f809500be002c04f8beb14e6051c020409f801600e404a814300be0054012847717ce2d5c535809f095e0a1c83a810901522fca04fc05f08ee29ac00a8be7059a002c01c8095028601045f7812d053e3bf431c863f0d0a180c22c84a320ea2fcc0e78be48083002c02040958016010402f800b004a0054011809508ee03541438be7021229ac16683c701ea343a04ac00b004a008c089803917d607b407d81cd012501ce00a800b1819017e005809300160204085401584ee002c00a82891b32004c0398009047202540018e3d054e0a940d680b700be15d40a1847b094602c4020809f000a17ec30e8c01180e0c2460240b182662e8c5818c2b185e30a40cf812d067a24fa04ac00b0127306c23b8be8802b0054039c00b0071005613b800b0472005423b8b9b0222044a02fc47f090212c42ba80c2802b00940058b5f04ee0ba41998ba3185e2ff45f5874d03da15848378cf48027047c005c00b002609ac6f38ab88027002c05e800b1e222b22005c013001600b402f401384d6002c0168aa88017002c13d82c9209e012a005c00b005a004c2388aa904d62ac2009c02d1545002e005801302fe11c400a8c21058e0bac558401584d603a4554400b8016005407f805f954611c455840159cde379c1758c2108e22fa2009c2c717d20bac551400b829a0874115822304da0994518814304f63bac09780e507760f5c0058073002a10f47a2805f1bce056402d8013047204540de85591da21304094846a802700940ac809300b60acc00980fd016202540fb833301ee11c40678b9a81ef2d945f88c37180607b469d40cf88e212145f78f3717cd002e1eb802504f62aa4135800b019e024c0098fe904ea02c41c0836a819f0f5c13d81cd1f7208e414180cf04e90396165855b0aba072c13582ed15510096087802480db05f46fc4025804a01065d184771735009601c802517d6044c01280f717d10096089811d08ee00940a180e5185e03ec6e481eb0362306c555852b04f200ac177806d0c9e010434540e588ee00e40e68c1a804b043c072811d08ee306c0128aaa81cb043c0728aa3004a2fa2088c00517d1043e088810f02362fa2087c10f1592034405e410f821e0446088826b1bce2aa2088c1170221047e08e80e581ca2faa08ec47108ee30b2012c02b0206031c01b80248237420c551411788e230848418ab082230444635411397fa11dc5f2411188e211d4625410f84d62fa201cc0d500722faa086cb0308ee2bea085caa308ee2aaa084d05d17d904160ea8cf08203375c7838df881ff)) (q (ReplayFast.packedGroup 6 0x2e001800700262ebc0f78ba5173e0f14051801b001a00fc06f83330c8a02dc671865d0d8a410c0059022801b000c0038013175e07bc5d28b9f004a01040a182cd14be003402b805d01aa38a45d3400b9cf20f1427b8044800f00045cd400580b2197401682eb1a0a411a000c001001600240028021001d0006001801517da2ffc0048013000e00040f78018802b000c00a8bed17fe2d8400481ed000e00660728029028e3a2453a40178066016200ac0150016003a00ac2bb004602c40044011800600dc059843b07ca021a002c00f078e0f140028022801700d4004c04b199a2fec0058be917420024538807903da007a005c00914e22fa40758ba08013000c0048003001e002c605801d1839002e323800e8013307400483c5078e007a001c00317d2000c0088ba100060a1c0058c27017229c2008c00317420a1c005800304fa2aa40008089002e339a005c00317f500160098001804e2ebc6138005187a0044014800117ed001660c8baf187a002c008800f059a309c002803916d50016008800f0062309c0029027156e036c625400b801629f2008cc271e222ada005c03b184d00166138c09000a003c1668018800b309c6048bf7028e00145b5801501c900160688ab6800300f401b8a7d028e00445878001001631147068371000a006c1078d6e800b003c0218004801729f40a3812d0186002c0f5814f1e4e09bc015400180222c3c01b8a7d063e003c5b58e4307da000406c8c45026604b448b80f3126900f600780c501622daa01dc003187a02540018c3d06762c3c0408ab6805700ac0804001878e000432480a905aa384c613400181b22fdc0a385bb0bbe16c401d80c1027a018c07e814f184e000402d4005800a302201cc09f0c82334c6ea8072805f02c40114021817a017a00cc00519b6395c02340098032302c004803c803b3d841dd8020801300646058bfb17d200bc7b0801d077600e4004833300ed00e66128f610776019c613402f8032302c5d0802f001d00765d0802f003a306a017cbfb17d2132c0178b01002e0cec0268fc116b900be15d8be917f60c7c0068b5d078e07b405281af07da01ec554402181322c0419d8076803f2d740178c26803300dc55440138026007c01c8bf9005e073400d833900a20124536800d15fa067c00c86011eaa008474940498072007c5fc8049005e073400d801300d20b34027800e802700bc01c801280a300e45ce4049805e000c00f803917fe2fe460080d506660ce40048c04805f00bc5fd403d8146006a01cc02f04f208e4812802f04f20ba400d800f000a00e404980608073007c5cf402f9742007c605802f183a13241248e5f07c2003c1998be9007a01f4538800d1602014c050803901f2422c674403d8336005c04b801a805f007c60585390092003c01780f1007901265f4801f181614e402480ed009a0ccc580800d00aa29c2024c01f1816066c19c807d14e200340748b00803f4094047800f003e0124028800518422fa4554806f005601fc53880171ed90146024801f204a003c0478bfb1806014460081cd02320a9c25b8293016a0bd2028d0310c0636c45f28147014e29b2024c01f011e014400d804917f6301c06e8c010c3a031c032829919de389c6d88a6d028e2f92024c01f055a014400d9025001e023c002804901c201ac069906b005101ae047801f204a003c00280510036026c024c08d183d007e04782ad173a2a745d28ba1175a00ac03f8ae900ba014406e801b003e2e9a013c003184d005e580819917f50036751804904ca00346ce81fb019100361dd804901c6009c035843b080a3a84066801701c6009c0068dd71c95005e7508191001a009c071804900d6005c0a182d51fce041c10c81eb001e01b47d98b9b19e62f92036c6410c9233bc2d8812500822e6a035c0170092099403681fb0432095c05d806b09823c32035c26704ca01c40d5807480930124006806b155101b603883e50191012601380490446040c082820319f601b2024ce9501c6009c32780af043a07fc0248dca80eb3a847a18e948093038c013800d009205f4751406986720212029c0190c2d01360cc804d201e0634538861700de0244605404d8332006c0f581ef184e03b479c833307760c9432b86610b8a1864041808b015606c4295802880372eac01c801b188e0134007826b184501360268c1500be30e45f98c2300a602c453c806916cd013661c80291846006c6238de7001e2fcc14b826306e2137403a80bf066609cc53c401b9846006c00780359e2200a200dcbab184600d401c8c3917e60f1c02680ad14f2006c04e8c148037032c00d8230815b308c0268bab007230e40148279015a30540448dbd20ce313c11c80e6809b308c01a8039187200a41e38279009a29e403b833304e602246de404d89ba2fcc05f8baa806b2d9c01a8c4f009a308c746806914f2033c0144069800630e413c8c1500d236f47f640cf8056033c0a78df900c62fcc5d581471fb603942dd81eb0076035c32740cf97e62eac0a38c4f0e1e3a2a026c029189e2eac5f9803714f2308c0018c39009a003c1b284dd019d03ae0a380e4806b2acc5b38bab1846420c007803501cf0014602400b8016039a00fc00b003d03a600580ee81cb002c67040d5801618da02ac00b00a90236005808c813b002c04e40cf8016) (ReplayFast.packedGroup 2 0x40068003000a001c5d78009153a2e940078b9505aa0044017400780062e940048a9d1e22003c009802e800b2e740018b9f174a2a740058007001e00145d040078006001c5d28b49078e028c00d80a5002e2eba005c00b001e003654e8f111741))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28401 : (runProg 6 (evenMask 217) (s28401,get4 s28401 0) p28401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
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
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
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
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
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
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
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
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h50 h51 h57 h68 h73 h75 h82 h83 h85 h89 h102 h111 h114 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := (R u4 (R u3 (R u1 Z89 1) 3) 4)
  have u11 := (R u4 (R u3 (R u1 Z90 1) 3) 4)
  have u19 := (R u4 (R u3 (R u1 Z91 1) 3) 4)
  have u35 := (R u4 (R u3 (R u1 Z92 1) 3) 4)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s28401 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4398,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6159 u7 7),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2363 48),(R (R (R Z7582 u19 19) u83 83) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3495⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z4602 u102 102),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1723,(R Z6981 u85 85),Z1723,Z1723⟩,⟨(R u118 (R (R (R Z2785 u102 102) u114 114) u117 117) 118),(R (R Z7697 u35 35) u89 89),(R u118 (R (R (R Z2785 u102 102) u114 114) u117 117) 118),(R u118 (R (R (R Z2785 u102 102) u114 114) u117 117) 118)⟩,Z3762⟩,⟨⟨(R (R Z749 u7 7) u11 11),Z4996,(R (R Z749 u7 7) u11 11),(R (R Z749 u7 7) u11 11)⟩,⟨(R u48 Z2038 48),(R (R (R Z7218 u19 19) u35 35) u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3032,(R Z4014 u102 102)⟩,⟨⟨(R u96 Z1244 96),Z5447,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u75 Z2224 75),Z7446,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3222,Z4214⟩⟩,⟨⟨⟨(R u4 Z160 4),Z4450,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u96 Z1549 96),(R (R (R Z6414 u19 19) u35 35) u83 83),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2409 48),(R (R (R Z7601 u19 19) u35 35) u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3589⟩,⟨⟨(R u75 Z557 75),Z4658,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u4 Z1837 4),(R (R Z7091 u7 7) u82 82),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2839 u115 115) u117 117),Z7741,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3830⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5096,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z2084,(R Z7241 u89 89),Z2084,Z2084⟩,Z3082,Z4068⟩,⟨⟨Z1328,Z5502,Z1328,Z1328⟩,⟨(R u48 Z2260 48),(R (R (R (R Z7492 u19 19) u35 35) u82 82) u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u48 (R u32 Z3284 32) 48),Z4258⟩⟩,⟨⟨⟨Z284,Z4510,Z284,Z284⟩,⟨(R u32 Z1581 32),(R Z6893 u7 7),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7620 u19 19) u83 83),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3661⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4722,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R (R Z7119 u7 7) u35 35) u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u113 Z2924 113),Z3868⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5347,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2158,Z7280,Z2158,Z2158⟩,Z3121,Z4114⟩,⟨⟨(R u32 Z1414 32),Z5653,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2306,(R (R Z7519 u82 82) u89 89),Z2306,Z2306⟩,Z3395,Z4298⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4552,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1639 32),(R (R Z6948 u82 82) u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2673,(R (R Z7652 u35 35) u85 85),Z2673,Z2673⟩,Z3706⟩,⟨⟨Z697,Z4946,Z697,Z697⟩,⟨Z2007,(R Z7191 u89 89),Z2007,Z2007⟩,Z2985,Z3885⟩,⟨⟨(R u32 Z1203 32),Z5397,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2181,(R (R Z7416 u19 19) u83 83),Z2181,Z2181⟩,Z3158,(R Z4156 u102 102)⟩,⟨⟨(R u96 Z1452 96),(R Z5719 u102 102),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2340,(R Z7561 u82 82),Z2340,Z2340⟩,Z3451,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4414,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1521 32),Z6209,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2378 112),(R (R (R Z7587 u19 19) u83 83) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3524⟩,⟨⟨Z497,(R Z4616 u102 102),Z497,Z497⟩,⟨(R (R Z1759 u102 102) u114 114),Z6994,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2796,(R Z7705 u89 89),Z2796,Z2796⟩,Z3767⟩,⟨⟨(R u75 Z767 75),Z5011,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u48 Z2045 48),(R (R Z7223 u19 19) u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3046 u115 115),Z4030⟩,⟨⟨Z1255,(R Z5455 u102 102),Z1255,Z1255⟩,⟨(R u75 Z2231 75),(R Z7454 u35 35),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3236,Z4222⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4462,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1559 96),Z6543,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2457 48),(R (R Z7605 u19 19) u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3614⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4670,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1850,(R (R (R (R Z7098 u7 7) u19 19) u35 35) u83 83),Z1850,Z1850⟩,⟨(R Z2864 u54 54),(R Z7769 u35 35),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3847⟩,⟨⟨(R u4 Z1001 4),(R Z5163 u102 102),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z2110,(R Z7248 u35 35),Z2110,Z2110⟩,Z3092,Z4078⟩,⟨⟨(R (R Z1354 u82 82) u89 89),Z5598,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u112 Z2274 112),(R (R (R Z7497 u19 19) u82 82) u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u112 (R u96 Z3310 96) 112),Z4268⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z4520 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u96 Z1601 96),(R Z6903 u82 82),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R Z7628 u19 19) u83 83),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,Z3670⟩,⟨⟨Z648,Z4737,Z648,Z648⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z7144 u7 7) u35 35),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,(R u113 Z2936 113),Z3873⟩,⟨⟨(R u118 Z1137 118),Z5357,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2166,(R (R (R Z7398 u19 19) u82 82) u83 83),Z2166,Z2166⟩,Z3134,Z4128⟩,⟨⟨(R u32 Z1424 32),Z5658,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2314,(R Z7527 u82 82),Z2314,Z2314⟩,Z3418,Z4314⟩⟩,⟨⟨⟨Z383,Z4562,Z383,Z383⟩,⟨(R u96 Z1645 96),(R Z6958 u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7664 u85 85),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3718⟩,⟨⟨Z706,Z4959,Z706,Z706⟩,⟨Z2015,(R (R (R Z7202 u19 19) u82 82) u83 83),Z2015,Z2015⟩,(R Z2994 u114 114),Z3978⟩,⟨⟨(R u32 Z1212 32),Z5407,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2185,(R (R Z7421 u19 19) u83 83),Z2185,Z2185⟩,Z3181,Z4166⟩,⟨⟨Z1463,Z5742,Z1463,Z1463⟩,⟨(R Z2344 u111 111),(R (R (R (R Z7569 u19 19) u35 35) u83 83) u85 85),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3456,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4430,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u32 Z1531 32),(R (R Z6357 u82 82) u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2399 u102 102),(R (R Z7591 u19 19) u83 83),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3553⟩,⟨⟨(R Z506 u73 73),Z4630,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1796,(R Z7049 u7 7),Z1796,Z1796⟩,⟨Z2821,(R Z7716 u89 89),Z2821,Z2821⟩,Z3774⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5020,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u112 Z2061 112),(R (R Z7227 u85 85) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3052,Z4046⟩,⟨⟨Z1307,Z5468,Z1307,Z1307⟩,⟨(R u48 Z2243 48),Z7467,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3255,Z4234⟩⟩,⟨⟨⟨Z247,(R Z4478 u102 102),Z247,Z247⟩,⟨(R u32 Z1573 32),Z6641,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2461 48),(R (R Z7610 u19 19) u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3618⟩,⟨⟨(R u75 Z595 75),Z4690,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨Z1865,(R (R (R Z7103 u7 7) u19 19) u83 83),Z1865,Z1865⟩,⟨(R u118 Z2869 118),(R Z7784 u35 35),(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z3858⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5320,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R Z2135 u73 73),Z7253,(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3100,(R Z4086 u102 102)⟩,⟨⟨Z1360,Z5611,Z1360,Z1360⟩,⟨(R u112 Z2281 112),(R (R (R Z7501 u82 82) u85 85) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3328,Z4276⟩⟩,⟨⟨⟨(R Z299 u102 102),Z4528,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u96 Z1605 96),Z6907,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2647,(R (R Z7632 u19 19) u83 83),Z2647,Z2647⟩,Z3675⟩,⟨⟨(R Z666 u73 73),Z4906,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R Z1948 u54 54),(R Z7159 u7 7),(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z2962,Z3877⟩,⟨⟨(R (R Z1173 u7 7) u19 19),Z5376,(R (R Z1173 u7 7) u19 19),(R (R Z1173 u7 7) u19 19)⟩,⟨Z2170,(R Z7404 u82 82),Z2170,Z2170⟩,Z3141,Z4136⟩,⟨⟨(R u32 Z1431 32),Z5671,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2326,(R (R Z7536 u35 35) u82 82),Z2326,Z2326⟩,Z3434,Z4326⟩⟩,⟨⟨⟨Z403,Z4574,Z403,Z403⟩,⟨(R u96 Z1652 96),(R (R (R Z6962 u19 19) u35 35) u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u49 Z2694 49),(R Z7686 u85 85),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3733⟩,⟨⟨Z717,Z4980,Z717,Z717⟩,⟨(R Z2024 u111 111),(R (R Z7206 u35 35) u82 82),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3005,Z3990⟩,⟨⟨(R u32 Z1221 32),Z5432,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2189,(R Z7431 u85 85),Z2189,Z2189⟩,Z3190,Z4182⟩,⟨⟨Z1485,(R Z5800 u102 102),Z1485,Z1485⟩,⟨(R u48 Z2349 48),(R (R (R Z7574 u19 19) u83 83) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3463,Z4372⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u3 Z150 3) 4),Z4438,(R u4 (R u3 Z150 3) 4),(R u4 (R u3 Z150 3) 4)⟩,⟨(R u32 Z1535 32),(R Z6393 u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2405 48),(R (R Z7596 u19 19) u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3561⟩,⟨⟨(R Z510 u73 73),Z4646,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1818,(R Z7078 u7 7),Z1818,Z1818⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7730 u89 89),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3826⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5090,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u112 Z2074 112),(R Z7237 u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3077,Z4060⟩,⟨⟨Z1315,(R Z5480 u102 102),Z1315,Z1315⟩,⟨(R u48 Z2253 48),Z7487,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3262 u111 111),Z4248⟩⟩,⟨⟨⟨Z267,Z4494,Z267,Z267⟩,⟨(R u32 Z1577 32),(R (R (R Z6888 u7 7) u19 19) u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2477 112),(R (R Z7615 u19 19) u83 83),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3633⟩,⟨⟨Z621,Z4706,Z621,Z621⟩,⟨(R Z1870 u68 68),(R (R (R Z7109 u7 7) u35 35) u85 85),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u118 Z2882 118),Z7814,(R u118 Z2882 118),(R u118 Z2882 118)⟩,Z3862⟩,⟨⟨Z1044,(R Z5331 u102 102),Z1044,Z1044⟩,⟨Z2144,Z7265,Z2144,Z2144⟩,Z3105,Z4098⟩,⟨⟨(R u75 Z1396 75),Z5637,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2292,(R (R Z7512 u82 82) u89 89),Z2292,Z2292⟩,Z3339,Z4286⟩⟩,⟨⟨⟨Z346,Z4538,Z346,Z346⟩,⟨(R u32 Z1627 32),(R Z6934 u85 85),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7644 u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3699⟩,⟨⟨Z676,Z4937,Z676,Z676⟩,⟨(R Z2001 u7 7),(R Z7169 u7 7),(R Z2001 u7 7),(R Z2001 u7 7)⟩,(R (R Z2970 u50 50) u57 57),Z3881⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z5383 u102 102),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2177,(R (R (R Z7412 u19 19) u83 83) u89 89),Z2177,Z2177⟩,(R Z3153 u117 117),Z4146⟩,⟨⟨(R u96 Z1445 96),Z5697,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2330,(R Z7549 u82 82),Z2330,Z2330⟩,Z3445,(R Z4334 u102 102)⟩⟩,⟨⟨⟨Z471,Z4586,Z471,Z471⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6968 u19 19) u83 83),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 Z2775 118),(R Z7693 u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3758⟩,⟨⟨Z721,Z4985,Z721,Z721⟩,⟨(R Z2029 u111 111),(R Z7214 u82 82),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R (R Z3020 u51 51) u57 57),Z4006⟩,⟨⟨(R u96 Z1236 96),Z5441,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2217,(R Z7437 u89 89),Z2217,Z2217⟩,(R u118 Z3201 118),Z4198⟩,⟨⟨Z1502,(R (R Z6115 u7 7) u82 82),Z1502,Z1502⟩,⟨(R u48 Z2359 48),(R (R (R Z7578 u19 19) u83 83) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3488,(R Z4386 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4402,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z6181 u19 19) u83 83),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2364 48),(R (R (R Z7584 u19 19) u83 83) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3496⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z4606 u102 102),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6989 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2787,(R (R Z7699 u35 35) u89 89),Z2787,Z2787⟩,Z3763⟩,⟨⟨(R u75 Z761 75),Z4997,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u48 Z2039 48),(R (R Z7219 u19 19) u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3035,Z4018⟩,⟨⟨(R u96 Z1245 96),Z5449,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u75 Z2225 75),Z7451,(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3232,Z4216⟩⟩,⟨⟨⟨(R u4 Z161 4),Z4452,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u96 Z1556 96),(R (R Z6425 u19 19) u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z7602 u19 19) u35 35) u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3591⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4662,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1845,(R (R (R (R Z7095 u7 7) u19 19) u83 83) u85 85),Z1845,Z1845⟩,⟨Z2840,Z7747,Z2840,Z2840⟩,Z3831⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5101,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7242 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3086,Z4070⟩,⟨⟨Z1330,Z5587,Z1330,Z1330⟩,⟨(R u48 Z2261 48),(R (R (R Z7493 u19 19) u82 82) u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3300 96) 112),Z4260⟩⟩,⟨⟨⟨Z285,Z4514,Z285,Z285⟩,⟨(R u32 Z1582 32),(R Z6897 u7 7),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2518 113),(R (R Z7621 u19 19) u83 83),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3665⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4726,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7124 u7 7) u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u113 Z2927 113),Z3869⟩,⟨⟨Z1095,Z5351,Z1095,Z1095⟩,⟨Z2159,Z7287,Z2159,Z2159⟩,(R Z3130 u57 57),Z4118⟩,⟨⟨(R u32 Z1418 32),(R Z5654 u102 102),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2310,(R (R Z7521 u82 82) u89 89),Z2310,Z2310⟩,Z3397,Z4302⟩⟩,⟨⟨⟨Z353,(R Z4554 u102 102),Z353,Z353⟩,⟨(R u32 Z1642 32),(R Z6951 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2674,(R (R Z7656 u35 35) u85 85),Z2674,Z2674⟩,Z3708⟩,⟨⟨Z702,Z4951,Z702,Z702⟩,⟨Z2009,Z7192,Z2009,Z2009⟩,Z2988,Z3886⟩,⟨⟨(R u32 Z1206 32),Z5398,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2182,(R (R Z7417 u19 19) u83 83),Z2182,Z2182⟩,Z3165,Z4158⟩,⟨⟨(R u96 Z1456 96),(R Z5724 u102 102),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2341,(R Z7565 u82 82),Z2341,Z2341⟩,Z3452,Z4346⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z4418,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u32 Z1522 32),Z6221,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2386 112),(R (R (R Z7588 u19 19) u35 35) u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3525⟩,⟨⟨Z498,(R Z4618 u102 102),Z498,Z498⟩,⟨(R (R Z1761 u102 102) u114 114),Z7034,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2797,(R Z7709 u89 89),Z2797,Z2797⟩,Z3769⟩,⟨⟨(R Z774 u111 111),Z5014,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u48 Z2047 48),(R (R Z7224 u19 19) u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3047 u115 115),Z4034⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5463,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u75 Z2235 75),(R Z7460 u35 35),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3248,Z4226⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4466,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1560 96),Z6557,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2458 48),(R (R Z7606 u19 19) u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3615⟩,⟨⟨Z565,Z4678,Z565,Z565⟩,⟨Z1852,(R (R (R Z7099 u7 7) u19 19) u83 83),Z1852,Z1852⟩,⟨Z2865,(R Z7775 u35 35),Z2865,Z2865⟩,Z3848⟩,⟨⟨Z1002,Z5173,Z1002,Z1002⟩,⟨(R Z2131 u73 73),Z7249,(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3093,Z4080⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z5602,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2275 112),(R (R (R Z7498 u19 19) u82 82) u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3318,Z4270⟩⟩,⟨⟨⟨(R Z296 u102 102),Z4522,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u96 Z1602 96),(R (R Z6904 u19 19) u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2628,(R (R Z7629 u19 19) u83 83),Z2628,Z2628⟩,Z3671⟩,⟨⟨Z654,Z4768,Z654,Z654⟩,⟨(R Z1923 u117 117),(R Z7145 u7 7),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z2946,Z3874⟩,⟨⟨(R u118 Z1141 118),Z5363,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2167,(R (R Z7399 u82 82) u85 85),Z2167,Z2167⟩,Z3135,Z4130⟩,⟨⟨(R u32 Z1425 32),Z5665,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2315,(R Z7528 u82 82),Z2315,Z2315⟩,Z3420,Z4318⟩⟩,⟨⟨⟨Z389,Z4564,Z389,Z389⟩,⟨(R u96 Z1646 96),(R (R (R Z6959 u19 19) u83 83) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7666 u85 85),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3719⟩,⟨⟨Z714,Z4960,Z714,Z714⟩,⟨Z2016,(R (R Z7203 u82 82) u85 85),Z2016,Z2016⟩,(R Z2996 u114 114),Z3982⟩,⟨⟨(R u32 Z1215 32),Z5411,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2186,(R (R Z7422 u19 19) u83 83),Z2186,Z2186⟩,(R Z3182 u54 54),Z4170⟩,⟨⟨Z1466,Z5746,Z1466,Z1466⟩,⟨(R Z2345 u111 111),(R (R (R Z7570 u19 19) u83 83) u85 85),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3458,Z4358⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4432,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u32 Z1532 32),(R (R Z6359 u82 82) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2402 48),(R (R Z7593 u19 19) u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3555⟩,⟨⟨(R Z507 u73 73),Z4634,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R (R Z7069 u7 7) u19 19) u83 83),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2822,(R Z7717 u89 89),Z2822,Z2822⟩,Z3794⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5028 u102 102),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u112 Z2064 112),(R Z7228 u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3054,Z4050⟩,⟨⟨Z1309,Z5472,Z1309,Z1309⟩,⟨(R u48 Z2247 48),Z7471,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3258 u111 111),Z4238⟩⟩,⟨⟨⟨Z261,Z4482,Z261,Z261⟩,⟨(R u32 Z1574 32),Z6701,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2464 48),(R (R Z7611 u19 19) u83 83),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3619⟩,⟨⟨(R u75 Z601 75),Z4694,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R Z1867 u68 68),(R (R (R Z7104 u7 7) u19 19) u83 83),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u118 Z2870 118),(R Z7785 u35 35),(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z3859⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u83 83),Z5321,(R (R (R Z1038 u68 68) u82 82) u83 83),(R (R (R Z1038 u68 68) u82 82) u83 83)⟩,⟨Z2136,Z7254,Z2136,Z2136⟩,Z3101,Z4090⟩,⟨⟨Z1373,Z5616,Z1373,Z1373⟩,⟨(R u112 Z2285 112),(R (R (R Z7503 u35 35) u82 82) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3333,(R Z4278 u102 102)⟩⟩,⟨⟨⟨Z334,Z4530,Z334,Z334⟩,⟨(R u96 Z1606 96),Z6913,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2648,(R (R Z7633 u85 85) u89 89),Z2648,Z2648⟩,Z3680⟩,⟨⟨(R Z669 u73 73),Z4913,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R Z1950 u54 54),(R Z7161 u7 7),(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z2965,Z3878⟩,⟨⟨Z1184,Z5377,Z1184,Z1184⟩,⟨Z2171,(R Z7408 u82 82),Z2171,Z2171⟩,Z3143,Z4138⟩,⟨⟨(R u32 Z1432 32),(R Z5679 u102 102),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2327,(R Z7539 u82 82),Z2327,Z2327⟩,Z3436,Z4328⟩⟩,⟨⟨⟨(R Z404 u68 68),Z4578,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1653 96),(R (R Z6963 u19 19) u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u49 Z2698 49),(R (R Z7688 u35 35) u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3735⟩,⟨⟨Z718,Z4981,Z718,Z718⟩,⟨(R Z2025 u111 111),(R Z7207 u82 82),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3006,Z3994⟩,⟨⟨(R u96 Z1229 96),Z5433,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2212 u11 11),(R Z7432 u85 85),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3191,Z4186⟩,⟨⟨Z1486,Z6035,Z1486,Z1486⟩,⟨(R u48 Z2350 48),(R (R (R Z7575 u19 19) u83 83) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3464,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u3 Z151 3) 4),Z4442,(R u4 (R u3 Z151 3) 4),(R u4 (R u3 Z151 3) 4)⟩,⟨(R u96 Z1546 96),(R (R (R Z6401 u19 19) u83 83) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z7597 u19 19) u35 35) u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3563⟩,⟨⟨(R u75 Z544 75),Z4650,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u4 Z1831 4),(R Z7081 u7 7),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7731 u89 89),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3827⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5092,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u112 Z2076 112),(R Z7238 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3078,Z4062⟩,⟨⟨Z1316,Z5489,Z1316,Z1316⟩,⟨(R u48 Z2254 48),(R (R (R (R Z7489 u19 19) u82 82) u83 83) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u48 (R u32 Z3274 32) 48),Z4250⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4498,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1578 32),(R (R Z6889 u7 7) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2478 112),(R (R Z7616 u19 19) u83 83),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3637⟩,⟨⟨Z622,Z4710,Z622,Z622⟩,⟨Z1871,(R (R Z7110 u7 7) u85 85),Z1871,Z1871⟩,⟨Z2885,Z7820,Z2885,Z2885⟩,Z3863⟩,⟨⟨Z1046,Z5342,Z1046,Z1046⟩,⟨Z2145,Z7269,Z2145,Z2145⟩,Z3108,Z4102⟩,⟨⟨(R u75 Z1405 75),Z5638,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2295,(R (R (R Z7513 u35 35) u82 82) u89 89),Z2295,Z2295⟩,Z3380,Z4288⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4542,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1629 32),(R Z6935 u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7645 u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3701⟩,⟨⟨Z692,Z4938,Z692,Z692⟩,⟨(R (R Z2002 u7 7) u35 35),(R Z7188 u82 82),(R (R Z2002 u7 7) u35 35),(R (R Z2002 u7 7) u35 35)⟩,(R (R Z2971 u50 50) u57 57),Z3882⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z5384 u102 102),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2178,(R (R Z7413 u19 19) u83 83),Z2178,Z2178⟩,(R Z3155 u117 117),Z4150⟩,⟨⟨(R u96 Z1446 96),Z5701,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2331,(R Z7550 u82 82),Z2331,Z2331⟩,Z3446,(R Z4336 u102 102)⟩⟩,⟨⟨⟨Z472,(R Z4590 u102 102),Z472,Z472⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6969 u19 19) u83 83),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R (R (R Z2781 u102 102) u114 114) u117 117) 118),(R Z7694 u89 89),(R u118 (R (R (R Z2781 u102 102) u114 114) u117 117) 118),(R u118 (R (R (R Z2781 u102 102) u114 114) u117 117) 118)⟩,Z3759⟩,⟨⟨Z723,Z4990,Z723,Z723⟩,⟨Z2030,(R (R (R Z7215 u19 19) u83 83) u85 85),Z2030,Z2030⟩,Z3028,Z4008⟩,⟨⟨(R u96 Z1238 96),Z5442,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2218,(R Z7441 u89 89),Z2218,Z2218⟩,Z3203,Z4202⟩,⟨⟨Z1508,(R (R (R Z6119 u7 7) u19 19) u83 83),Z1508,Z1508⟩,⟨(R u48 Z2360 48),(R (R (R (R Z7579 u19 19) u35 35) u83 83) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3489,Z4390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4406,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1519,Z6193,Z1519,Z1519⟩,⟨(R u112 Z2375 112),(R (R (R Z7585 u19 19) u83 83) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3521⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z4610 u102 102),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6991 u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2791,(R (R Z7702 u35 35) u89 89),Z2791,Z2791⟩,Z3764⟩,⟨⟨(R u75 Z762 75),Z5001,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u48 Z2041 48),(R (R Z7220 u19 19) u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3037,Z4022⟩,⟨⟨(R u96 Z1247 96),Z5453,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2229,Z7452,Z2229,Z2229⟩,Z3234,(R Z4218 u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4454,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1557 96),(R Z6525 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z7603 u19 19) u35 35) u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3595⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4666,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1846,(R (R (R (R Z7096 u7 7) u19 19) u83 83) u89 89),Z1846,Z1846⟩,⟨(R Z2861 u54 54),Z7753,(R Z2861 u54 54),(R Z2861 u54 54)⟩,Z3832⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z5158 u102 102),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7245 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3087,Z4074⟩,⟨⟨Z1349,Z5588,Z1349,Z1349⟩,⟨(R u112 Z2269 112),(R (R (R Z7494 u19 19) u82 82) u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3306 96) 112),Z4262⟩⟩,⟨⟨⟨Z287,Z4516,Z287,Z287⟩,⟨(R u96 Z1599 96),(R Z6898 u7 7),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2519 113),(R (R Z7622 u19 19) u83 83),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3666⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4732,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1918 u102 102) u117 117),(R (R Z7139 u7 7) u35 35),(R (R Z1918 u102 102) u117 117),(R (R Z1918 u102 102) u117 117)⟩,(R u113 Z2930 113),Z3870⟩,⟨⟨Z1096,Z5352,Z1096,Z1096⟩,⟨Z2162,Z7290,Z2162,Z2162⟩,(R Z3131 u57 57),Z4122⟩,⟨⟨(R u32 Z1419 32),Z5656,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2312,(R Z7523 u82 82),Z2312,Z2312⟩,Z3412,Z4306⟩⟩,⟨⟨⟨(R Z377 u7 7),(R Z4556 u102 102),(R Z377 u7 7),(R Z377 u7 7)⟩,⟨(R u96 Z1643 96),(R Z6952 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7659 u35 35) u85 85),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3710⟩,⟨⟨Z703,Z4953,Z703,Z703⟩,⟨Z2010,Z7195,Z2010,Z2010⟩,Z2991,Z3974⟩,⟨⟨(R u32 Z1209 32),Z5402,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2183,(R (R Z7419 u19 19) u83 83),Z2183,Z2183⟩,(R Z3179 u54 54),Z4162⟩,⟨⟨(R u96 Z1457 96),Z5737,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2342 u111 111),(R (R (R (R Z7567 u19 19) u83 83) u85 85) u89 89),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3454,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4422,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u32 Z1523 32),(R Z6315 u35 35),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2387 112),(R (R Z7589 u19 19) u83 83),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3540⟩,⟨⟨Z501,Z4622,Z501,Z501⟩,⟨(R Z1762 u114 114),(R (R (R Z7040 u7 7) u19 19) u83 83),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2803,(R Z7711 u89 89),Z2803,Z2803⟩,Z3771⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5015,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u48 Z2048 48),(R (R Z7225 u19 19) u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3049 u115 115),Z4038⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5466,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2236 u111 111),Z7464,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3250,Z4228⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4470,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1561 96),Z6561,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2459 48),(R (R Z7608 u19 19) u83 83),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3616⟩,⟨⟨(R Z588 u11 11),Z4682,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1856,(R (R (R Z7100 u7 7) u19 19) u83 83),Z1856,Z1856⟩,⟨(R Z2866 u54 54),(R Z7781 u35 35),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3852⟩,⟨⟨(R u4 Z1005 4),Z5176,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R Z2133 u73 73),Z7250,(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3094,Z4082⟩,⟨⟨(R (R Z1357 u82 82) u89 89),Z5606,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u112 Z2279 112),(R (R (R Z7499 u19 19) u82 82) u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3322,Z4272⟩⟩,⟨⟨⟨(R Z297 u102 102),Z4524,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u96 Z1603 96),(R Z6905 u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2645,(R (R Z7630 u19 19) u83 83),Z2645,Z2645⟩,Z3672⟩,⟨⟨Z660,Z4785,Z660,Z660⟩,⟨Z1931,(R Z7148 u7 7),Z1931,Z1931⟩,Z2958,Z3875⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5368,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2168,(R (R Z7400 u82 82) u89 89),Z2168,Z2168⟩,Z3137,Z4132⟩,⟨⟨(R u32 Z1426 32),Z5666,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2318,(R (R Z7531 u35 35) u82 82),Z2318,Z2318⟩,Z3432,Z4320⟩⟩,⟨⟨⟨Z395,Z4566,Z395,Z395⟩,⟨(R u96 Z1648 96),(R (R (R Z6960 u19 19) u83 83) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u49 Z2692 49),(R Z7670 u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3721⟩,⟨⟨Z715,Z4969,Z715,Z715⟩,⟨Z2019,(R (R Z7204 u82 82) u89 89),Z2019,Z2019⟩,(R Z2997 u114 114),Z3986⟩,⟨⟨(R u32 Z1218 32),Z5416,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2187,(R Z7424 u85 85),Z2187,Z2187⟩,(R Z3184 u54 54),Z4174⟩,⟨⟨Z1483,Z5768,Z1483,Z1483⟩,⟨(R Z2347 u111 111),(R (R (R Z7571 u19 19) u83 83) u85 85),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3460,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u3 Z147 3) 4),(R Z4434 u102 102),(R u4 (R u3 Z147 3) 4),(R u4 (R u3 Z147 3) 4)⟩,⟨(R u32 Z1533 32),(R Z6373 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2403 48),(R (R Z7594 u19 19) u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3559⟩,⟨⟨(R Z508 u73 73),Z4638,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7070 u7 7) u85 85),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2823,(R Z7720 u89 89),Z2823,Z2823⟩,Z3799⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5041,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u112 Z2065 112),(R Z7231 u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3066,Z4054⟩,⟨⟨Z1312,(R Z5474 u102 102),Z1312,Z1312⟩,⟨(R u48 Z2248 48),Z7473,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3260 u111 111),Z4242⟩⟩,⟨⟨⟨Z262,Z4486,Z262,Z262⟩,⟨(R u32 Z1575 32),(R Z6886 u7 7),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2469 48),(R (R Z7612 u19 19) u83 83),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3620⟩,⟨⟨(R Z617 u68 68),Z4698,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R Z1868 u68 68),(R (R (R Z7105 u7 7) u19 19) u83 83),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2872,(R Z7792 u35 35),Z2872,Z2872⟩,Z3860⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u83 83),Z5322,(R (R (R Z1039 u68 68) u82 82) u83 83),(R (R (R Z1039 u68 68) u82 82) u83 83)⟩,⟨Z2138,Z7256,Z2138,Z2138⟩,Z3103,Z4094⟩,⟨⟨(R Z1383 u11 11),(R Z5619 u102 102),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u112 Z2286 112),(R (R Z7509 u82 82) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3335,(R Z4280 u102 102)⟩⟩,⟨⟨⟨Z335,Z4534,Z335,Z335⟩,⟨(R u96 Z1607 96),Z6914,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7635 u85 85) u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3684⟩,⟨⟨(R Z670 u73 73),Z4917,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1977,(R Z7167 u7 7),Z1977,Z1977⟩,(R (R Z2967 u50 50) u57 57),Z3879⟩,⟨⟨Z1194,Z5381,Z1194,Z1194⟩,⟨Z2172,(R Z7410 u82 82),Z2172,Z2172⟩,Z3147,Z4140⟩,⟨⟨(R u96 Z1440 96),Z5692,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2328,(R Z7543 u82 82),Z2328,Z2328⟩,Z3437,Z4330⟩⟩,⟨⟨⟨(R Z405 u68 68),Z4582,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1658 96),(R (R Z6964 u19 19) u83 83),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u49 Z2699 49),(R Z7689 u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3737⟩,⟨⟨Z719,(R Z4982 u102 102),Z719,Z719⟩,⟨(R Z2027 u111 111),(R Z7208 u82 82),(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3009,Z3998⟩,⟨⟨(R u96 Z1232 96),(R Z5434 u102 102),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2213 u11 11) u35 35),(R Z7433 u85 85),(R (R Z2213 u11 11) u35 35),(R (R Z2213 u11 11) u35 35)⟩,(R u118 Z3192 118),Z4190⟩,⟨⟨Z1489,Z6063,Z1489,Z1489⟩,⟨(R u48 Z2351 48),(R (R (R Z7576 u19 19) u83 83) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3465,Z4378⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z4444,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1547 96),(R (R (R Z6402 u19 19) u83 83) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z7598 u19 19) u35 35) u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3564⟩,⟨⟨(R u75 Z545 75),Z4652,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u4 Z1833 4),(R (R (R (R Z7082 u7 7) u19 19) u82 82) u83 83),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7734 u35 35),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3828⟩,⟨⟨Z894,(R Z5093 u102 102),Z894,Z894⟩,⟨(R Z2079 u102 102),(R (R Z7239 u35 35) u89 89),(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3080,Z4064⟩,⟨⟨Z1317,Z5493,Z1317,Z1317⟩,⟨(R u48 Z2255 48),(R (R (R (R Z7490 u19 19) u82 82) u83 83) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u48 (R u32 Z3280 32) 48),Z4254⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4502,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1579 32),(R (R Z6890 u7 7) u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2481 112),(R (R Z7617 u19 19) u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3639⟩,⟨⟨Z628,Z4714,Z628,Z628⟩,⟨Z1873,(R (R Z7114 u7 7) u85 85),Z1873,Z1873⟩,⟨Z2891,Z7838,Z2891,Z2891⟩,Z3864⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z5343 u102 102),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z2146,Z7275,Z2146,Z2146⟩,Z3109,Z4106⟩,⟨⟨(R (R Z1408 u83 83) u89 89),Z5642,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2302,(R (R Z7514 u82 82) u89 89),Z2302,Z2302⟩,Z3392,Z4290⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4546,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1630 32),Z6945,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2671,(R Z7649 u85 85),Z2671,Z2671⟩,Z3703⟩,⟨⟨Z694,Z4940,Z694,Z694⟩,⟨Z2004,(R (R Z7189 u19 19) u83 83),Z2004,Z2004⟩,Z2973,Z3883⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z5385 u102 102),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2179,(R (R (R Z7414 u19 19) u35 35) u83 83),Z2179,Z2179⟩,(R Z3156 u117 117),Z4152⟩,⟨⟨(R u96 Z1450 96),Z5711,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2338,(R Z7551 u82 82),Z2338,Z2338⟩,Z3447,Z4338⟩⟩,⟨⟨⟨Z475,(R Z4594 u102 102),Z475,Z475⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6970 u19 19) u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z7695 u89 89),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3760⟩,⟨⟨Z724,Z4991,Z724,Z724⟩,⟨(R u48 Z2032 48),(R (R (R Z7216 u19 19) u83 83) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3029,Z4010⟩,⟨⟨(R u96 Z1241 96),Z5444,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u75 Z2219 75),(R Z7443 u89 89),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3207,Z4210⟩,⟨⟨(R (R Z1513 u85 85) u89 89),(R (R Z6127 u7 7) u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2361 48),(R (R (R Z7580 u19 19) u83 83) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3491,Z4394⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4410,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1520 32),Z6205,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2377 112),(R (R (R Z7586 u19 19) u83 83) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3522⟩,⟨⟨Z496,(R Z4614 u102 102),Z496,Z496⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6993,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2795,(R (R Z7703 u35 35) u89 89),Z2795,Z2795⟩,Z3765⟩,⟨⟨Z764,Z5006,Z764,Z764⟩,⟨(R u48 Z2044 48),(R (R Z7221 u19 19) u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3044,Z4026⟩,⟨⟨Z1250,Z5454,Z1250,Z1250⟩,⟨(R u75 Z2230 75),(R Z7453 u35 35),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3235,(R Z4220 u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4458,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1558 96),Z6541,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2456 48),(R (R (R Z7604 u19 19) u35 35) u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3613⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4668,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1847,(R (R (R Z7097 u7 7) u19 19) u83 83),Z1847,Z1847⟩,⟨(R Z2862 u54 54),Z7763,(R Z2862 u54 54),(R Z2862 u54 54)⟩,Z3842⟩,⟨⟨Z989,(R Z5160 u102 102),Z989,Z989⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7247 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3088,Z4076⟩,⟨⟨Z1352,Z5597,Z1352,Z1352⟩,⟨(R u112 Z2273 112),(R (R (R Z7495 u19 19) u82 82) u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3309 96) 112),Z4266⟩⟩,⟨⟨⟨Z294,(R Z4518 u102 102),Z294,Z294⟩,⟨(R u96 Z1600 96),(R Z6899 u7 7),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2520 113),(R (R Z7627 u19 19) u83 83),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3668⟩,⟨⟨Z647,Z4733,Z647,Z647⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z7141 u7 7) u35 35),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,(R u113 Z2933 113),Z3871⟩,⟨⟨Z1101,Z5353,Z1101,Z1101⟩,⟨Z2165,Z7291,Z2165,Z2165⟩,Z3132,Z4126⟩,⟨⟨(R u32 Z1420 32),Z5657,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2313,(R Z7524 u82 82),Z2313,Z2313⟩,Z3417,Z4310⟩⟩,⟨⟨⟨Z382,Z4558,Z382,Z382⟩,⟨(R u96 Z1644 96),(R Z6956 u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7663 u85 85),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3716⟩,⟨⟨Z704,Z4954,Z704,Z704⟩,⟨Z2013,Z7199,Z2013,Z2013⟩,(R Z2993 u114 114),Z3976⟩,⟨⟨(R u32 Z1210 32),Z5403,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2184,(R (R Z7420 u19 19) u83 83),Z2184,Z2184⟩,(R Z3180 u54 54),Z4164⟩,⟨⟨(R u96 Z1458 96),Z5738,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2343 u111 111),(R (R (R Z7568 u19 19) u83 83) u85 85),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3455,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4426,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1530 32),(R (R (R Z6349 u19 19) u82 82) u83 83),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2390 112),(R (R Z7590 u19 19) u83 83),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3543⟩,⟨⟨Z504,Z4626,Z504,Z504⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z7044 u7 7) u35 35),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2807,(R Z7715 u89 89),Z2807,Z2807⟩,Z3773⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5016,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u48 Z2050 48),(R (R Z7226 u19 19) u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3051 u115 115),Z4042⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5467,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2242,Z7465,Z2242,Z2242⟩,Z3252,Z4230⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4474,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1572,Z6613,Z1572,Z1572⟩,⟨(R u48 Z2460 48),(R (R Z7609 u19 19) u83 83),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3617⟩,⟨⟨(R u75 Z594 75),Z4686,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨Z1858,(R (R (R Z7101 u7 7) u19 19) u83 83),Z1858,Z1858⟩,⟨(R u118 Z2867 118),(R Z7783 u35 35),(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3854⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),Z5177,(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,⟨(R Z2134 u73 73),Z7251,(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3099,Z4084⟩,⟨⟨(R (R Z1358 u82 82) u89 89),Z5607,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u112 Z2280 112),(R (R (R Z7500 u19 19) u82 82) u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3326,Z4274⟩⟩,⟨⟨⟨(R Z298 u102 102),Z4526,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u96 Z1604 96),(R Z6906 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2646,(R (R Z7631 u19 19) u83 83),Z2646,Z2646⟩,Z3674⟩,⟨⟨(R Z665 u73 73),Z4816,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1942,(R Z7154 u7 7),Z1942,Z1942⟩,Z2959,Z3876⟩,⟨⟨Z1148,Z5375,Z1148,Z1148⟩,⟨Z2169,(R Z7403 u82 82),Z2169,Z2169⟩,Z3138,Z4134⟩,⟨⟨(R u32 Z1430 32),Z5667,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2319,(R (R Z7533 u35 35) u82 82),Z2319,Z2319⟩,Z3433,Z4322⟩⟩,⟨⟨⟨(R Z401 u68 68),Z4570,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u96 Z1649 96),(R (R Z6961 u19 19) u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u49 Z2693 49),(R Z7685 u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3724⟩,⟨⟨Z716,Z4979,Z716,Z716⟩,⟨Z2022,(R Z7205 u82 82),Z2022,Z2022⟩,Z2999,Z3988⟩,⟨⟨(R u32 Z1219 32),Z5421,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2188,(R Z7427 u85 85),Z2188,Z2188⟩,(R u118 Z3189 118),Z4178⟩,⟨⟨Z1484,(R Z5797 u102 102),Z1484,Z1484⟩,⟨Z2348,(R (R (R Z7572 u19 19) u83 83) u85 85),Z2348,Z2348⟩,Z3462,Z4370⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u3 Z149 3) 4),(R Z4436 u102 102),(R u4 (R u3 Z149 3) 4),(R u4 (R u3 Z149 3) 4)⟩,⟨(R u32 Z1534 32),(R Z6385 u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2404 48),(R (R Z7595 u19 19) u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3560⟩,⟨⟨(R Z509 u73 73),Z4642,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z7073 u7 7) u35 35),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2833,(R Z7727 u89 89),Z2833,Z2833⟩,Z3823⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5083,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u112 Z2073 112),(R Z7235 u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3075,Z4058⟩,⟨⟨Z1313,(R Z5476 u102 102),Z1313,Z1313⟩,⟨(R u48 Z2249 48),Z7486,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3261 u111 111),Z4246⟩⟩,⟨⟨⟨Z263,Z4490,Z263,Z263⟩,⟨(R u32 Z1576 32),(R (R Z6887 u7 7) u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2471 48),(R (R Z7614 u19 19) u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3632⟩,⟨⟨Z618,Z4702,Z618,Z618⟩,⟨(R Z1869 u68 68),(R (R (R Z7106 u7 7) u19 19) u83 83),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u118 Z2878 118),(R Z7793 u35 35),(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z3861⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z5330,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨Z2141,(R Z7262 u35 35),Z2141,Z2141⟩,Z3104,Z4096⟩,⟨⟨(R (R Z1385 u11 11) u19 19),(R Z5624 u102 102),(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,⟨(R u112 Z2287 112),(R (R Z7511 u82 82) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3337,Z4282⟩⟩,⟨⟨⟨Z336,Z4536,Z336,Z336⟩,⟨(R u96 Z1608 96),(R (R Z6933 u19 19) u83 83),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7640 u85 85) u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3697⟩,⟨⟨Z671,Z4920,Z671,Z671⟩,⟨(R (R Z1999 u7 7) u35 35),(R Z7168 u7 7),(R (R Z1999 u7 7) u35 35),(R (R Z1999 u7 7) u35 35)⟩,(R (R Z2968 u50 50) u57 57),Z3880⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z5382 u102 102),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2176,(R (R (R Z7411 u19 19) u83 83) u85 85),Z2176,Z2176⟩,(R Z3152 u117 117),Z4142⟩,⟨⟨(R u96 Z1444 96),Z5693,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2329,(R Z7545 u82 82),Z2329,Z2329⟩,Z3439,Z4332⟩⟩,⟨⟨⟨Z459,Z4584,Z459,Z459⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6965 u19 19) u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2700 49),(R Z7690 u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3756⟩,⟨⟨Z720,Z4984,Z720,Z720⟩,⟨(R Z2028 u111 111),(R Z7212 u82 82),(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3018,Z4002⟩,⟨⟨(R u96 Z1235 96),Z5436,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2214 u11 11) u35 35),(R Z7436 u89 89),(R (R Z2214 u11 11) u35 35),(R (R Z2214 u11 11) u35 35)⟩,(R u118 Z3193 118),Z4194⟩,⟨⟨Z1490,Z6085,Z1490,Z1490⟩,⟨(R u48 Z2352 48),(R (R (R Z7577 u19 19) u83 83) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3467,Z4382⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z4446,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u96 Z1548 96),(R (R (R Z6403 u19 19) u83 83) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z7599 u19 19) u35 35) u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3572⟩,⟨⟨(R u75 Z548 75),Z4654,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u4 Z1834 4),(R (R (R Z7083 u7 7) u82 82) u85 85),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2838 u115 115),(R Z7735 u35 35),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3829⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5095,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z2083,(R Z7240 u89 89),Z2083,Z2083⟩,Z3081,Z4066⟩,⟨⟨Z1327,Z5498,Z1327,Z1327⟩,⟨(R u48 Z2259 48),(R (R (R Z7491 u19 19) u82 82) u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u48 (R u32 Z3283 32) 48),Z4256⟩⟩,⟨⟨⟨Z276,Z4506,Z276,Z276⟩,⟨(R u32 Z1580 32),(R (R Z6892 u7 7) u35 35),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 (R Z2487 u111 111) 112),(R (R Z7619 u19 19) u83 83),(R u112 (R Z2487 u111 111) 112),(R u112 (R Z2487 u111 111) 112)⟩,Z3641⟩,⟨⟨Z634,Z4718,Z634,Z634⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7117 u7 7) u85 85),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2921 113),Z7852,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3866⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5345,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z2156,Z7277,Z2156,Z2156⟩,Z3115,Z4110⟩,⟨⟨Z1413,Z5646,Z1413,Z1413⟩,⟨Z2304,(R (R Z7515 u82 82) u89 89),Z2304,Z2304⟩,Z3393,Z4294⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4550,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1634 32),(R (R (R Z6946 u19 19) u82 82) u83 83),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2672,(R Z7651 u85 85),Z2672,Z2672⟩,Z3704⟩,⟨⟨Z695,Z4945,Z695,Z695⟩,⟨Z2006,(R Z7190 u85 85),Z2006,Z2006⟩,Z2984,Z3884⟩,⟨⟨Z1201,(R Z5389 u102 102),Z1201,Z1201⟩,⟨Z2180,(R (R Z7415 u19 19) u83 83),Z2180,Z2180⟩,(R Z3157 u117 117),(R Z4154 u102 102)⟩,⟨⟨(R u96 Z1451 96),Z5716,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2339,(R Z7554 u82 82),Z2339,Z2339⟩,Z3449,Z4342⟩⟩,⟨⟨⟨Z478,(R Z4596 u102 102),Z478,Z478⟩,⟨Z1712,(R (R Z6971 u85 85) u89 89),Z1712,Z1712⟩,⟨(R u118 (R (R (R Z2783 u102 102) u114 114) u117 117) 118),(R Z7696 u89 89),(R u118 (R (R (R Z2783 u102 102) u114 114) u117 117) 118),(R u118 (R (R (R Z2783 u102 102) u114 114) u117 117) 118)⟩,Z3761⟩,⟨⟨(R Z748 u7 7),Z4995,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨(R u48 Z2035 48),(R (R Z7217 u19 19) u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3031,Z4012⟩,⟨⟨(R u96 Z1242 96),(R Z5445 u102 102),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2223,Z7445,Z2223,Z2223⟩,Z3211,Z4212⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R Z6155 u7 7),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2362 48),(R (R (R Z7581 u19 19) u83 83) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3493,Z4396⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28401 ok28401)
