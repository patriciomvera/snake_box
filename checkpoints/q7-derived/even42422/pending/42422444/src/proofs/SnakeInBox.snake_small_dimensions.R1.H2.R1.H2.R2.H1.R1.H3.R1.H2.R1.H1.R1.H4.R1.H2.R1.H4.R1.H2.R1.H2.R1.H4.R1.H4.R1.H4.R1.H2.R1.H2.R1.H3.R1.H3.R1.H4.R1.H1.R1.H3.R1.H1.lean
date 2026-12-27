import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s41868 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 3473689) (lf 6051171642093026263048) (lf 1335435)) (node (lf 102815948431499) (lf 1116982328389730334) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135164195684672269221896) (lf 7379454317788934766616) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 23757471850) (lf 9371873829932193398836) (lf 23757471850) (lf 23757471850))) (node (node (lf 87420906365067) (lf 3162439) (lf 9224110704167666089996) (lf 87420906365067)) (node (lf 3288702993) (lf 900818892459933748) (lf 3288702993) (lf 3288702993)) (node (lf 44535523139655) (lf 9371702679952213475356) (lf 44535523139655) (lf 44535523139655)) (node (lf 1657395039200673872) (lf 9298239990318203011150) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 1515673) (lf 3277175) (lf 909820593552572458) (lf 1515673)) (node (lf 16711622825) (lf 1117004868713644108) (lf 16711622825) (lf 16711622825)) (node (lf 16443449557) (lf 8043591156435308150824) (lf 16443449557) (lf 16443449557)) (node (lf 140204310192311) (lf 10805690382) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 29140078370853) (lf 878297595049787416) (lf 134151559610406) (lf 29140078370853)) (node (lf 516157) (lf 7600761199080276983824) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 7527172396562072010796) (lf 8389369941) (lf 8389369941)) (node (lf 139105067245757) (lf 11409563690) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 92369178460297) (lf 3227941) (lf 90169080578056) (lf 92369178460297)) (node (lf 97318390292621) (lf 954870334661230632) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035209) (lf 6862972505321892069400) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 7822347328837284118582) (lf 16577781927) (lf 16577781927))) (node (node (lf 9346855575561) (lf 3440973) (lf 747682210068611086) (lf 9346855575561)) (node (lf 1482805) (lf 1135014320561684532) (lf 1482805) (lf 1482805)) (node (lf 14966972619) (lf 8855364982673246896156) (lf 14966972619) (lf 14966972619)) (node (lf 8255348851) (lf 9372081014206750490710) (lf 8255348851) (lf 8255348851))) (node (node (lf 837756402579759242) (lf 3473789) (lf 1108013062017695848) (lf 837756402579759242)) (node (lf 1126004373065261226) (lf 1117009266760155220) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 16577716439) (lf 7896107275837910876200) (lf 16577716439) (lf 16577716439)) (node (lf 136905775554777) (lf 141300398768196) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 127005875314855) (lf 1135014318682636312) (lf 137450362978346) (lf 127005875314855)) (node (lf 1564833) (lf 9150341744470226436112) (lf 1564833) (lf 1564833)) (node (lf 1826911) (lf 9371900847131911159852) (lf 1826911) (lf 1826911)) (node (lf 17114816703) (lf 13557309514) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 1155085) (lf 3326251) (lf 9002776794681489833992) (lf 1155085)) (node (lf 1433647) (lf 918828892922937388) (lf 1433647) (lf 1433647)) (node (lf 120410416455883) (lf 8043600154838469885976) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835670185) (lf 9371900854828492554298) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114908697043081) (lf 3318163) (lf 108861181181966) (lf 114908697043081)) (node (lf 65424767508519) (lf 900822190994817082) (lf 65424767508519) (lf 65424767508519)) (node (lf 7583965257) (lf 7822239229252087496734) (lf 7583965257) (lf 7583965257)) (node (lf 13724918087124272185396) (lf 738678858701897736) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 12684861581) (lf 783715955024183312) (lf 9224137738959569895460) (lf 12684861581)) (node (lf 12685107373) (lf 1144034163059310682) (lf 12685107373) (lf 12685107373)) (node (lf 16711885015) (lf 8043735271623384268840) (lf 16711885015) (lf 16711885015)) (node (lf 68727732002907) (lf 882795691481792545) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 89464347826477860678565896) (lf 927848736091652124) (lf 135253084520516) (lf 89464347826477860678565896)) (node (lf 1613893) (lf 7896107262643771342864) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 8855337970971087274030) (lf 17114587351) (lf 17114587351)) (node (lf 3219847) (lf 1044942872669356065) (lf 3219847) (lf 3219847)))) (node (node (node (lf 112711552868493) (lf 3391803) (lf 9224479997138087886856) (lf 112711552868493)) (node (lf 96218744414351) (lf 900827139535339566) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432139) (lf 9298113859841822457880) (lf 14027432139) (lf 14027432139)) (node (lf 138554572898476) (lf 9150539933640156676168) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 12282224793) (lf 3309929) (lf 891802896508174372) (lf 12282224793)) (node (lf 3825655833) (lf 927851487487967304) (lf 3825655833) (lf 3825655833)) (node (lf 712789) (lf 7600833269868454576168) (lf 712789) (lf 712789)) (node (lf 69827109511255) (lf 1157515273583230988) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14966579343) (lf 981891930814890000) (lf 9002920925262728740900) (lf 14966579343)) (node (lf 4228309023) (lf 6420151563962208682000) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139035) (lf 7379481350381815316524) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067032763) (lf 11140382753) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 128105521160329) (lf 783715955963707422) (lf 137455463252086) (lf 128105521160329)) (node (lf 179226167279687) (lf 7895909108658213191704) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827037) (lf 7600896326860307644468) (lf 1827037) (lf 1827037)) (node (lf 3244301) (lf 1126010965704917025) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 22541666230281) (lf 3391773) (lf 7231763262812585050120) (lf 22541666230281)) (node (lf 837765199679471754) (lf 774711505823563816) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 128106595147973) (lf 7895963151853741735960) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990851) (lf 9371909858729212428340) (lf 1990851) (lf 1990851))) (node (node (lf 113810124972175) (lf 3293511) (lf 107761535320076) (lf 113810124972175)) (node (lf 7583703057) (lf 927840490224205876) (lf 7583703057) (lf 7583703057)) (node (lf 52232104534031) (lf 7822203199355556839452) (lf 52232104534031) (lf 52232104534031)) (node (lf 13577380161131920359472) (lf 8855401042256591503444) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 14564139161) (lf 3449251) (lf 13154598980) (lf 14564139161)) (node (lf 67624059232299) (lf 963883580894396494) (lf 67624059232299) (lf 67624059232299)) (node (lf 1098999269854716100) (lf 7896026211044618059816) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9372063017957968232630) (lf 909815644944941070) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 99517413531813) (lf 837759151089598488) (lf 8560172046994641551398) (lf 99517413531813)) (node (lf 1056831) (lf 6862900443329807499280) (lf 1056831) (lf 1056831)) (node (lf 8389369885) (lf 8043681230626878980140) (lf 8389369885) (lf 8389369885)) (node (lf 16980549821) (lf 1157533967294447658) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 900812294652559497) (lf 3211559) (lf 9076536749378697986056) (lf 900812294652559497)) (node (lf 11611234469) (lf 1080956280485314600) (lf 11611234469) (lf 11611234469)) (node (lf 8560226109437932765320) (lf 7822203197156533583896) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642281) (lf 9371900852629469298742) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 44531361898505) (lf 3457359) (lf 1125984578768420878) (lf 44531361898505)) (node (lf 11363716799950966136868) (lf 900827140072210486) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 122609439662223) (lf 9371900838335818137628) (lf 122609439662223) (lf 122609439662223)) (node (lf 1007731) (lf 9372063002007264231514) (lf 1007731) (lf 1007731))) (node (node (lf 981886983952621706) (lf 3383707) (lf 6272640672762163413028) (lf 981886983952621706)) (node (lf 1548349) (lf 981902377450422358) (lf 1548349) (lf 1548349)) (node (lf 5973401685) (lf 9371846801737359360040) (lf 5973401685) (lf 5973401685)) (node (lf 136905641238745) (lf 111061480194122) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1035927981531652258) (lf 774708756574732316) (lf 7453376411968333201450) (lf 1035927981531652258)) (node (lf 1548449) (lf 7379472327789397770256) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 9372026947921477763116) (lf 6376087583) (lf 6376087583)) (node (lf 17114587327) (lf 17248878696) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 42334217805837) (lf 3457325) (lf 127552476479496) (lf 42334217805837)) (node (lf 34637770743847) (lf 954870334929666092) (lf 34637770743847) (lf 34637770743847)) (node (lf 981896882577490058) (lf 7527172385566955733016) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1117020816129196200) (lf 9150566947541339553850) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7674638256168252850316) (lf 3473761) (lf 135249460641806) (lf 7674638256168252850316)) (node (lf 11437512784544570728486) (lf 954865386523361338) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14027448521) (lf 7600977379558972555294) (lf 14027448521) (lf 14027448521)) (node (lf 136905641320629) (lf 765700456466169864) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1302559) (lf 837759150552727568) (lf 127554355527716) (lf 1302559)) (node (lf 12685058205) (lf 1135039060579942512) (lf 12685058205) (lf 12685058205)) (node (lf 14564368537) (lf 8043744278822639026216) (lf 14564368537) (lf 14564368537)) (node (lf 69827243630683) (lf 1157533966891794468) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 128104447402149) (lf 963877533110681628) (lf 134153707094086) (lf 128104447402149)) (node (lf 178125984563269) (lf 9298239956233342550032) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587295) (lf 9371873826633658515502) (lf 17114587295) (lf 17114587295)) (node (lf 3416479) (lf 1107993268392067105) (lf 3416479) (lf 3416479)))) (node (node (node (lf 918828891648401546) (lf 3375425) (lf 9076437672385918910476) (lf 918828891648401546)) (node (lf 11745452175) (lf 954858789453594670) (lf 11745452175) (lf 11745452175)) (node (lf 112713566560397) (lf 9372062965723380514840) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175128751) (lf 9298140907827865796680) (lf 16175128751) (lf 16175128751))) (node (node (lf 12215107736) (lf 3408241) (lf 1107975678622351396) (lf 12215107736)) (node (lf 8120639541) (lf 981894680869027912) (lf 8120639541) (lf 8120639541)) (node (lf 7718264919) (lf 7379481348182792060968) (lf 7718264919) (lf 7718264919)) (node (lf 69826975031351) (lf 10805673996) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 270367) (lf 1135014318145765392) (lf 9076843009546522525732) (lf 270367)) (node (lf 8523341855) (lf 7526956208386795044880) (lf 8523341855) (lf 8523341855)) (node (lf 138003407790235) (lf 9371729710346070769708) (lf 138003407790235) (lf 138003407790235)) (node (lf 1144052860663513306) (lf 882796790993436705) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 8560118005452542083208) (lf 878304192522305566) (lf 9076843027138708570180) (lf 8560118005452542083208)) (node (lf 8486466157489772093634) (lf 6420178589958019465240) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1826977) (lf 7600959377255090946100) (lf 1826977) (lf 1826977)) (node (lf 3244303) (lf 1157562558757945448) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1188972293469110281) (lf 3359007) (lf 9002650693891923230728) (lf 1188972293469110281)) (node (lf 24741897609229) (lf 819747502097350696) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906183) (lf 7379472332187444281368) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908967) (lf 9372080995515052818484) (lf 1908967) (lf 1908967))) (node (node (lf 113811198697611) (lf 3539273) (lf 134149814779916) (lf 113811198697611)) (node (lf 16174686383) (lf 963869287243235380) (lf 16174686383) (lf 16174686383)) (node (lf 12322848423588720590862) (lf 7527172387765978988572) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16175145169) (lf 9150666041026793046100) (lf 16175145169) (lf 16175145169))) (node (node (lf 102815008792731) (lf 3219847) (lf 16375824500) (lf 102815008792731)) (node (lf 103916399583387) (lf 1117005968225271886) (lf 103916399583387) (lf 103916399583387)) (node (lf 7986733143) (lf 8043618178033072422952) (lf 7986733143) (lf 7986733143)) (node (lf 2039929) (lf 1157559254183215118) (lf 2039929) (lf 2039929))) (node (node (lf 98967590576290) (lf 927831143637172248) (lf 9224471006431507546150) (lf 98967590576290)) (node (lf 466977) (lf 8043492064049366286352) (lf 466977) (lf 466977)) (node (lf 14832853149) (lf 7896125292435443646508) (lf 14832853149) (lf 14832853149)) (node (lf 14093889002893577470014) (lf 1157552658992398378) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 13624254603) (lf 3326247) (lf 7305658325498614562824) (lf 13624254603)) (node (lf 97318390243469) (lf 1144006675268616232) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 7379508360984463310872) (lf 1663051) (lf 1663051)) (node (lf 1621361844068098088) (lf 9372026953419035902006) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 82209907429036952849055752) (lf 3342675) (lf 8560027918612425900046) (lf 82209907429036952849055752)) (node (lf 134702591025317) (lf 963870386754863158) (lf 134702591025317) (lf 134702591025317)) (node (lf 1712209) (lf 9372062967922403770396) (lf 1712209) (lf 1712209)) (node (lf 137455464251635) (lf 9372081028500401651824) (lf 137455464251635) (lf 137455464251635))) (node (node (lf 1279072875734892573) (lf 3506559) (lf 9224119724561060380708) (lf 1279072875734892573)) (node (lf 8389107771) (lf 1135024766928781398) (lf 8389107771) (lf 8389107771)) (node (lf 5973385289) (lf 8043699242826365239336) (lf 5973385289) (lf 5973385289)) (node (lf 9445854497302812360888) (lf 747687708901818404) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 22542605918217) (lf 878301993364799516) (lf 9224281857446180896810) (lf 22542605918217)) (node (lf 2105529) (lf 7379481334988652527632) (lf 2105529) (lf 2105529)) (node (lf 8523604047) (lf 7527082325669036064814) (lf 8523604047) (lf 8523604047)) (node (lf 1056893) (lf 16510099574) (lf 1056893) (lf 1056893)))) (node (node (node (lf 86321394720907) (lf 3375413) (lf 7453367386077380771848) (lf 86321394720907)) (node (lf 11142112670088899641358) (lf 1080958479508570156) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 51132458688581) (lf 8043681219631762702360) (lf 51132458688581) (lf 51132458688581)) (node (lf 7181262891) (lf 9372026955618059157562) (lf 7181262891) (lf 7181262891))) (node (node (lf 14295474329) (lf 3162467) (lf 8560181040999756775438) (lf 14295474329)) (node (lf 12819292327) (lf 1080966176089964602) (lf 12819292327) (lf 12819292327)) (node (lf 16174948557) (lf 9298122870339612098590) (lf 16174948557) (lf 16174948557)) (node (lf 136905641074869) (lf 1157533965012746248) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10551960982613844549646) (lf 918823943845543952) (lf 7305793448880598712356) (lf 10551960982613844549646)) (node (lf 16980091037) (lf 1144050655733727352) (lf 16980091037) (lf 16980091037)) (node (lf 9150562459341049888920) (lf 9298140890235679752232) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 114248139091603013227069530) (lf 1044925284308811812) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 128105521160359) (lf 1080971123422527516) (lf 134153975529546) (lf 128105521160359)) (node (lf 954875284611965122) (lf 5829873772398985314328) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 778273) (lf 9371909855430677545006) (lf 778273) (lf 778273)) (node (lf 3547567) (lf 1044943976006484038) (lf 3547567) (lf 3547567)))) (node (node (node (lf 25840603766799) (lf 3506497) (lf 10335911948) (lf 25840603766799)) (node (lf 12819226767) (lf 981891932828155950) (lf 12819226767) (lf 12819226767)) (node (lf 14027432133) (lf 7600770212876601507868) (lf 14027432133) (lf 14027432133)) (node (lf 17114652879) (lf 9298276015816687157320) (lf 17114652879) (lf 17114652879))) (node (node (lf 14362787998) (lf 3506545) (lf 891803996019802150) (lf 14362787998)) (node (lf 12416639157) (lf 1135017068199903304) (lf 12416639157) (lf 12416639157)) (node (lf 1522279352254513236) (lf 7895990182247599030312) (lf 1522279352254513236) (lf 1522279352254513236)) (node (lf 140204444672215) (lf 1157552656979132428) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1319071) (lf 878287699444989976) (lf 93469628776486) (lf 1319071)) (node (lf 17114325179) (lf 8043465042451602014224) (lf 17114325179) (lf 17114325179)) (node (lf 1126020867820175514) (lf 7822230229749414133804) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1144052310303523002) (lf 909818394999078950) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 32438747504683) (lf 918841536971112478) (lf 9003056051943247773766) (lf 32438747504683)) (node (lf 1035945575865442498) (lf 7526983234382605828120) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1810593) (lf 9371846808334429126708) (lf 1810593) (lf 1810593)) (node (lf 3408145) (lf 6124949611188743929864) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 92919001391241) (lf 3490079) (lf 10335879176) (lf 92919001391241)) (node (lf 11068316686594672508964) (lf 918826693899681832) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 114912455598217) (lf 7895981166252251250712) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023655) (lf 7822320307239519846454) (lf 2023655) (lf 2023655))) (node (node (lf 927837190414786698) (lf 3260747) (lf 8560181039900245147660) (lf 927837190414786698)) (node (lf 11879653521) (lf 1080971125033140276) (lf 11879653521) (lf 11879653521)) (node (lf 14027448463) (lf 8855337961075482624028) (lf 14027448463) (lf 14027448463)) (node (lf 16175145137) (lf 9372081013107238862932) (lf 16175145137) (lf 16175145137))) (node (node (lf 120409073885339) (lf 3375485) (lf 1126007669317910596) (lf 120409073885339)) (node (lf 138001528610987) (lf 963886879429279828) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564384967) (lf 9371783751342576058408) (lf 14564384967) (lf 14564384967)) (node (lf 113643749955258445950812216) (lf 1261601) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 161631833489447) (lf 981891931351760920) (lf 111062083518506) (lf 161631833489447)) (node (lf 96718788214909369626001440) (lf 7379454313390888255504) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353229) (lf 8043708252224643252268) (lf 16980353229) (lf 16980353229)) (node (lf 17114816759) (lf 17248583748) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 11476885643) (lf 3162411) (lf 93467615510536) (lf 11476885643)) (node (lf 12684992677) (lf 819749701120606252) (lf 12684992677) (lf 12684992677)) (node (lf 1486237360290627659) (lf 7896017195049270280216) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 136904835915945) (lf 8043681238323460374586) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 97316511015049) (lf 3424599) (lf 8560036925811680657422) (lf 97316511015049)) (node (lf 16443220149) (lf 1135007172595253302) (lf 16443220149) (lf 16443220149)) (node (lf 5436465169) (lf 6420241643651337650206) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867061) (lf 725156514947497992) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14832345243) (lf 734172510832263184) (lf 7453250307880231714852) (lf 14832345243)) (node (lf 4094009373) (lf 1117012565295038554) (lf 4094009373) (lf 4094009373)) (node (lf 5973286937) (lf 8855364989270316662824) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 11006148641) (lf 2056315) (lf 2056315))) (node (node (lf 57727112241161) (lf 900827138327379996) (lf 108864805060676) (lf 57727112241161)) (node (lf 9445588753034933305504) (lf 9371765723749927010320) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070927) (lf 7822239238048180518958) (lf 14967070927) (lf 14967070927)) (node (lf 2105597) (lf 891820483057057825) (lf 2105597) (lf 2105597)))) (node (node (node (lf 112710479093899) (lf 3359031) (lf 9002902895471056437256) (lf 112710479093899)) (node (lf 97318524477583) (lf 1144008874291871788) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132458639373) (lf 7822347312344609701912) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980222125) (lf 7822347338732888768584) (lf 16980222125) (lf 16980222125))) (node (node (lf 14228357272) (lf 3309923) (lf 9076897040647423164430) (lf 14228357272)) (node (lf 1107989974287311014) (lf 1144016570873266234) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16174948497) (lf 9372062969021915398174) (lf 16174948497) (lf 16174948497)) (node (lf 1117027414004367540) (lf 1157559253780561928) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 105014032031887) (lf 954852740864573456) (lf 8560181053094384680996) (lf 105014032031887)) (node (lf 4228341807) (lf 5756068777307456864272) (lf 4228341807) (lf 4228341807)) (node (lf 8255135819) (lf 9298275998224501112872) (lf 8255135819) (lf 8255135819)) (node (lf 140204713140443) (lf 1125990075454144548) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 101716168319113) (lf 1144003926019784732) (lf 135255500439656) (lf 101716168319113)) (node (lf 1630279) (lf 7379400274593406222360) (lf 1630279) (lf 1630279)) (node (lf 761889) (lf 7379517383576880857140) (lf 761889) (lf 761889)) (node (lf 3293449) (lf 1157562556476244038) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1215997190170869775) (lf 3195205) (lf 7231862344203410636812) (lf 1215997190170869775)) (node (lf 3288719401) (lf 1135014320159031342) (lf 3288719401) (lf 3288719401)) (node (lf 13758931085) (lf 7600815248872875294748) (lf 13758931085) (lf 13758931085)) (node (lf 131956832059566) (lf 9372081008709192351820) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 1261056277933719577) (lf 3309941) (lf 1107976778133979174) (lf 1261056277933719577)) (node (lf 12416622761) (lf 954875284275494988) (lf 12416622761) (lf 12416622761)) (node (lf 7852433477) (lf 7527082322370501181480) (lf 7852433477) (lf 7852433477)) (node (lf 136905775308983) (lf 141297580097550) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1351843) (lf 878294296514854936) (lf 107763280150566) (lf 1351843)) (node (lf 12819226783) (lf 5829873768000938803216) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 8043600165833586163756) (lf 6241869901) (lf 6241869901)) (node (lf 14020102025499227422780) (lf 1157559255793827878) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1342130966965354539) (lf 963859941058854942) (lf 9076897073632771997770) (lf 1342130966965354539)) (node (lf 57729259987013) (lf 6346436649659320827928) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105553) (lf 8043699249423435006004) (lf 2105553) (lf 2105553)) (node (lf 3522833) (lf 7453115184498247565320) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 1597579) (lf 3490073) (lf 6124958618387998687240) (lf 1597579)) (node (lf 837765199746654370) (lf 1134996726899245086) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 99135754527527676485877768) (lf 7527028270378879615000) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990887) (lf 8043735278220454035508) (lf 1990887) (lf 1990887))) (node (node (lf 96216999387275) (lf 3211591) (lf 6272640659568023879692) (lf 96216999387275)) (node (lf 7583703085) (lf 900827139937992756) (lf 7583703085) (lf 7583703085)) (node (lf 44535523106831) (lf 6420241642551826022428) (lf 44535523106831) (lf 44535523106831)) (node (lf 1657395039200673840) (lf 9372026966613175435342) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 1777817) (lf 3342711) (lf 1044928582373933098) (lf 1777817)) (node (lf 16711622809) (lf 1135019267223158860) (lf 16711622809) (lf 16711622809)) (node (lf 14832804037) (lf 6863008542915004121128) (lf 14832804037) (lf 14832804037)) (node (lf 135805189939383) (lf 9530515470) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 160531650773029) (lf 810737553325326360) (lf 135251071254566) (lf 160531650773029)) (node (lf 516153) (lf 6198817656675055681552) (lf 516153) (lf 516153)) (node (lf 6241820701) (lf 7600959372857044434988) (lf 6241820701) (lf 6241820701)) (node (lf 16980599005) (lf 17248370730) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 109961364504713) (lf 3309861) (lf 7231862342004387381256) (lf 109961364504713)) (node (lf 11879686315) (lf 963862690173468712) (lf 11879686315) (lf 11879686315)) (node (lf 128107668906121) (lf 7379481339386699038744) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 9298086854736732602422) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854093) (lf 3457357) (lf 765696608578125838) (lf 26939175854093)) (node (lf 64325255864357) (lf 1144013272338382900) (lf 64325255864357) (lf 64325255864357)) (node (lf 122609439694991) (lf 9298086840443081441308) (lf 122609439694991) (lf 122609439694991)) (node (lf 958579) (lf 9298239996915272777818) (lf 958579) (lf 958579))) (node (node (lf 981871590655615114) (lf 3506557) (lf 1126027460527210600) (lf 981871590655615114)) (node (lf 1126004373065261210) (lf 1135023665269669972) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16577650887) (lf 8043681228427855724584) (lf 16577650887) (lf 16577650887)) (node (lf 136905775554745) (lf 108862456938566) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8486322024707362447522) (lf 1144003925751349272) (lf 9002893906963499352106) (lf 8486322024707362447522)) (node (lf 2105535) (lf 9297915697060171284496) (lf 2105535) (lf 2105535)) (node (lf 6376087639) (lf 8043744281021662281772) (lf 6376087639) (lf 6376087639)) (node (lf 140204578693311) (lf 13557047370) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 24740957921293) (lf 3375405) (lf 107761266884616) (lf 24740957921293)) (node (lf 26941189349415) (lf 918841537910636588) (lf 26941189349415) (lf 26941189349415)) (node (lf 113813212455051) (lf 9371765728147973521432) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117024664621465800) (lf 8043744288718243676218) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 114910844559501) (lf 3375457) (lf 111060204470286) (lf 114910844559501)) (node (lf 65425170161703) (lf 900827140340645946) (lf 65425170161703) (lf 65425170161703)) (node (lf 5436416017) (lf 7600959365160463040542) (lf 5436416017) (lf 5436416017)) (node (lf 13724936101522781667380) (lf 747672307484598280) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 14832345229) (lf 878297594512916496) (lf 107763145932836) (lf 14832345229)) (node (lf 12685107357) (lf 1144034165206794330) (lf 12685107357) (lf 12685107357)) (node (lf 14564384921) (lf 9150539916047970631720) (lf 14564384921) (lf 14564384921)) (node (lf 68727732002875) (lf 1157532867380150308) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 97318121824421) (lf 954852741669879836) (lf 137452107808836) (lf 97318121824421)) (node (lf 46734412161093) (lf 8855337954478412857360) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 7600977388355065577518) (lf 14967038111) (lf 14967038111)) (node (lf 3252619) (lf 1044942874347372612) (lf 3252619) (lf 3252619)))) (node (node (node (lf 112711552966797) (lf 3473723) (lf 78074720927756) (lf 112711552966797)) (node (lf 11745452199) (lf 918829992434565166) (lf 11745452199) (lf 11745452199)) (node (lf 114912724082829) (lf 8855401009271242670104) (lf 114912724082829) (lf 114912724082829)) (node (lf 16913105068) (lf 9298113886230101524552) (lf 16913105068) (lf 16913105068))) (node (node (lf 14429708441) (lf 3342697) (lf 909817295017689124) (lf 14429708441)) (node (lf 8120639543) (lf 954873083104755784) (lf 8120639543) (lf 8120639543)) (node (lf 7718264917) (lf 7822194198753371848744) (lf 7718264917) (lf 7718264917)) (node (lf 69827109511223) (lf 747686058225090572) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 122608365592719) (lf 1080953530431176720) (lf 9076707901557701165092) (lf 122608365592719)) (node (lf 8523341879) (lf 6641512492847125954576) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356811) (lf 7527055302971760164908) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578857179) (lf 11141390374) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 6789194545579406164104) (lf 810737553727979550) (lf 8560181070686570725444) (lf 6789194545579406164104)) (node (lf 179226167328839) (lf 8043483061248158040088) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827033) (lf 7822257255745224917044) (lf 1827033) (lf 1827033)) (node (lf 3293453) (lf 1099005863232700520) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 40133852274697) (lf 3440925) (lf 7305550239107557474312) (lf 40133852274697)) (node (lf 1417261) (lf 783718705078321192) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 9371702677753190219800) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990819) (lf 9371927873127721943092) (lf 1990819) (lf 1990819))) (node (node (lf 113811198713999) (lf 3342663) (lf 108861046964236) (lf 113811198713999)) (node (lf 11879702701) (lf 927848737702264884) (lf 11879702701) (lf 11879702701)) (node (lf 52232104501263) (lf 9297942725255005323292) (lf 52232104501263) (lf 52232104501263)) (node (lf 1974505) (lf 9150548947436481200212) (lf 1974505) (lf 1974505))) (node (node (lf 12416393353) (lf 3473785) (lf 13288816710) (lf 12416393353)) (node (lf 67624193450027) (lf 981897979403911246) (lf 67624193450027) (lf 67624193450027)) (node (lf 1761367) (lf 9297978760649094119464) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 1157536164438687758) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 810742502202319010) (lf 878304192119652376) (lf 9076843010646034153510) (lf 810742502202319010)) (node (lf 499769) (lf 7379409277394614468624) (lf 499769) (lf 499769)) (node (lf 14832853205) (lf 9371846803936382615596) (lf 14832853205) (lf 14832853205)) (node (lf 9445872513900345000124) (lf 909820594022334506) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9597722763) (lf 3227943) (lf 6272640657369000624136) (lf 9597722763)) (node (lf 103915460059277) (lf 1116985077504344104) (lf 103915460059277) (lf 103915460059277)) (node (lf 8560262138234951729288) (lf 9371729699350954491928) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 8043744286519220420662) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82209907356971112272592904) (lf 3539279) (lf 6125057700878335901710) (lf 82209907356971112272592904)) (node (lf 1387172460931514421) (lf 918834390481076278) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 13893165199) (lf 8855401011470265925660) (lf 13893165199) (lf 13893165199)) (node (lf 16577896691) (lf 9372081016405773746266) (lf 16577896691) (lf 16577896691))) (node (node (lf 1286173) (lf 3408255) (lf 91270471270436) (lf 1286173)) (node (lf 4094124085) (lf 1080981569252753494) (lf 4094124085) (lf 4094124085)) (node (lf 5973401673) (lf 7600977385056530694184) (lf 5973401673) (lf 5973401673)) (node (lf 136905641238713) (lf 141300801421386) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1384489) (lf 783715955829489692) (lf 9002902914162754109482) (lf 1384489)) (node (lf 2105533) (lf 7527046280379342618640) (lf 2105533) (lf 2105533)) (node (lf 6376054863) (lf 9372062976718496792620) (lf 6376054863) (lf 6376054863)) (node (lf 9445881521099733975230) (lf 16375881844) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1206988891270283277) (lf 3506477) (lf 134149546344456) (lf 1206988891270283277)) (node (lf 25841409253391) (lf 963864889196724268) (lf 25841409253391) (lf 25841409253391)) (node (lf 981897982089117834) (lf 7600959361861928157208) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117024664621220008) (lf 9298140900131284402234) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 7674638256168252850312) (lf 3490145) (lf 137448483930126) (lf 7674638256168252850312)) (node (lf 12416639143) (lf 963872585778118714) (lf 12416639143) (lf 12416639143)) (node (lf 16174948559) (lf 8855364983772758523934) (lf 16174948559) (lf 16174948559)) (node (lf 134706483601589) (lf 10805641224) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1288081172622204942) (lf 878304191582781456) (lf 134151425392676) (lf 1288081172622204942)) (node (lf 16980091061) (lf 1144046257687216240) (lf 16980091061) (lf 16980091061)) (node (lf 16711885001) (lf 8855401018067335692328) (lf 16711885001) (lf 16711885001)) (node (lf 69827243630651) (lf 909817295487451172) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 97318121824393) (lf 981874339434151964) (lf 135253218738246) (lf 97318121824393)) (node (lf 178126521434181) (lf 9372026932528314974224) (lf 178126521434181) (lf 178126521434181)) (node (lf 778333) (lf 9298113871936450363438) (lf 778333) (lf 778333)) (node (lf 3449251) (lf 1157562556342026308) (lf 3449251) (lf 3449251)))) (node (node (node (lf 918828892453707914) (lf 3408193) (lf 9224011624975863758860) (lf 918828892453707914)) (node (lf 105015105872015) (lf 963865988708352046) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832738507) (lf 9372080980121890029592) (lf 14832738507) (lf 14832738507)) (node (lf 17114734799) (lf 9371927884122838220872) (lf 17114734799) (lf 17114734799))) (node (node (lf 14362591384) (lf 3441009) (lf 1125990077131866148) (lf 14362591384)) (node (lf 3825541145) (lf 1080973872671359048) (lf 3825541145) (lf 3825541145)) (node (lf 745559) (lf 7527055300772736909352) (lf 745559) (lf 745559)) (node (lf 13798732086666477846614) (lf 9396297740) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 270365) (lf 1144003925214478352) (lf 9076897052742051069988) (lf 270365)) (node (lf 12819325111) (lf 7600743184681767469072) (lf 12819325111) (lf 12819325111)) (node (lf 1126021967399051466) (lf 7379508371979579588652) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1144052860663513274) (lf 882796797234806822) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 8560118009301034123400) (lf 900809546275553310) (lf 9224480030123436720196) (lf 8560118009301034123400)) (node (lf 963883583378350274) (lf 6641539518842936737816) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1810649) (lf 7822320306140008218676) (lf 1810649) (lf 1810649)) (node (lf 3293455) (lf 1157562559563251828) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1188989885655154697) (lf 3408159) (lf 9076437670186895654920) (lf 1188989885655154697)) (node (lf 33538124898317) (lf 837761900606865448) (lf 33538124898317) (lf 33538124898317)) (node (lf 119310502125705) (lf 7527046284777389129752) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577798375) (lf 7822257256844736544822) (lf 16577798375) (lf 16577798375))) (node (node (lf 113811198828687) (lf 3162443) (lf 135249326424076) (lf 113811198828687)) (node (lf 11879686313) (lf 981883685752750132) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300615) (lf 7600959364060951412764) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175145137) (lf 9298239993616737894484) (lf 16175145137) (lf 16175145137))) (node (node (lf 120407194837147) (lf 3244411) (lf 16510042230) (lf 120407194837147)) (node (lf 138001394393259) (lf 1135020366734786638) (lf 138001394393259) (lf 138001394393259)) (node (lf 7986667591) (lf 8855274917277769089064) (lf 7986667591) (lf 7986667591)) (node (lf 66528440393833) (lf 1157560353694859278) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1368103) (lf 954852741401444376) (lf 9224480013630762303526) (lf 1368103)) (node (lf 1056825) (lf 9297870661063897497616) (lf 1056825) (lf 1056825)) (node (lf 14832804045) (lf 8043699245025388494892) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186634616894) (lf 1157560355573907498) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10403045515) (lf 3424553) (lf 8560036922513145774088) (lf 10403045515)) (node (lf 11879686309) (lf 783720904101576748) (lf 11879686309) (lf 11879686309)) (node (lf 50033081294923) (lf 7527082313574408159256) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621357445551554600) (lf 9372062982216054931510) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 79724190736521) (lf 3391829) (lf 6272640660667535507470) (lf 79724190736521)) (node (lf 16443187381) (lf 981884785264377910) (lf 16443187381) (lf 16443187381)) (node (lf 5436465229) (lf 9372080982320913285148) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 9372081032898448162936) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020239958028) (lf 3539327) (lf 93469494558756) (lf 10478164998020239958028)) (node (lf 4094074925) (lf 1144031964036055126) (lf 4094074925) (lf 4094074925)) (node (lf 8120901717) (lf 9371864816135868874792) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812229816) (lf 1157516374705487908) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 57727112241189) (lf 837759151358033948) (lf 9076843012845057409066) (lf 57727112241189)) (node (lf 1450145) (lf 7600842263873569800208) (lf 1450145) (lf 1450145)) (node (lf 6375989279) (lf 7600869301964008489006) (lf 6375989279) (lf 6375989279)) (node (lf 1056889) (lf 17248993398) (lf 1056889) (lf 1056889)))) (node (node (node (lf 95117487743115) (lf 3391797) (lf 8560172030501967134728) (lf 95117487743115)) (node (lf 97318524510375) (lf 1116987276527599660) (lf 97318524510375) (lf 97318524510375)) (node (lf 42336231399437) (lf 8855337958876459368472) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980517069) (lf 9298276008120105762874) (lf 16980517069) (lf 16980517069))) (node (node (lf 14295670937) (lf 3195235) (lf 8560199055398266290190) (lf 14295670937)) (node (lf 135802505322663) (lf 1116994973108994106) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027432081) (lf 9371909846634584522782) (lf 14027432081) (lf 14027432081)) (node (lf 139104664330421) (lf 909815644542287880) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671579279) (lf 918841536031588368) (lf 7453367401470543560740) (lf 10671579279)) (node (lf 9298010295745849426076) (lf 1144050657881211000) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1794139) (lf 9371927866530652176424) (lf 1794139) (lf 1794139)) (node (lf 114248065300118170422165562) (lf 1157552658589745188) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 128104447402121) (lf 1116982328255512604) (lf 135253487173706) (lf 128104447402121)) (node (lf 112163609419970) (lf 6346382606463792283672) (lf 112163609419970) (lf 112163609419970)) (node (lf 761945) (lf 9298239972726016966702) (lf 761945) (lf 761945)) (node (lf 3383707) (lf 1157552660871446598) (lf 3383707) (lf 3383707)))) (node (node (node (lf 43432789811215) (lf 3522881) (lf 882790198755753996) (lf 43432789811215)) (node (lf 7010555477762724118670) (lf 1080959579020197934) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432077) (lf 9297870667660967264284) (lf 14027432077) (lf 14027432077)) (node (lf 17114456239) (lf 9372062992111659581512) (lf 17114456239) (lf 17114456239))) (node (node (lf 1253401) (lf 3539313) (lf 909818394529316902) (lf 1253401)) (node (lf 12416639145) (lf 1135017070347386952) (lf 12416639145) (lf 12416639145)) (node (lf 1744981) (lf 9297942731852075089960) (lf 1744981) (lf 1744981)) (node (lf 140204444672183) (lf 1157559254048997388) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1319069) (lf 734173610880778264) (lf 7231889380094826070054) (lf 1319069)) (node (lf 12819292335) (lf 8855121781696298680336) (lf 12819292335) (lf 12819292335)) (node (lf 1126021967331803290) (lf 7896017206044386557996) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2072701) (lf 1044926379994693665) (lf 2072701) (lf 2072701))) (node (node (lf 58827026571307) (lf 927831144039825438) (lf 9076843028238220197958) (lf 58827026571307)) (node (lf 1646665) (lf 7600770210677578252312) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 7600977391653600460852) (lf 1777873) (lf 1777873)) (node (lf 3440913) (lf 76974940848136) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 110511187435657) (lf 3522847) (lf 1044919785072951304) (lf 110511187435657)) (node (lf 11068316686594672508940) (lf 918841537642201128) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 128107668906181) (lf 9371720692151699734552) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892551) (lf 7896107283534492270646) (lf 1892551) (lf 1892551))) (node (node (lf 927837191354318991) (lf 3293515) (lf 9002902897670079692812) (lf 927837191354318991)) (node (lf 16174686377) (lf 1116991674574110772) (lf 16174686377) (lf 16174686377)) (node (lf 122609439695047) (lf 9298059818845317169180) (lf 122609439695047) (lf 122609439695047)) (node (lf 16174948529) (lf 9298239994716249522262) (lf 16174948529) (lf 16174948529))) (node (node (lf 102815008776331) (lf 3391869) (lf 909835986715361350) (lf 102815008776331)) (node (lf 138001528610971) (lf 981901277938794580) (lf 138001528610971) (lf 138001528610971)) (node (lf 16577667287) (lf 7527172394363048755240) (lf 16577667287) (lf 16577667287)) (node (lf 113643749955258445145505848) (lf 1319066) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 161631833538599) (lf 1080953530968047640) (lf 127554758180906) (lf 161631833538599)) (node (lf 1564861) (lf 7600815242275805528080) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 9371873825534146887724) (lf 14832738461) (lf 14832738461)) (node (lf 140204578889951) (lf 13288874054) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 13624369291) (lf 3195179) (lf 7231889363602151653384) (lf 13624369291)) (node (lf 11611185293) (lf 837764099630121004) (lf 11611185293) (lf 11611185293)) (node (lf 1486246156383649867) (lf 9371756720948718764056) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 136905372803273) (lf 9298059835337991585850) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 114908697059465) (lf 3473751) (lf 9076545759876487626766) (lf 114908697059465)) (node (lf 16443154597) (lf 1135014320695902262) (lf 16443154597) (lf 16443154597)) (node (lf 5436448841) (lf 7527046288075924013086) (lf 5436448841) (lf 5436448841)) (node (lf 66528305913909) (lf 1157502079175065608) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 103914386186381) (lf 734173610343907344) (lf 8560054952304818077732) (lf 103914386186381)) (node (lf 8389107757) (lf 1117012567442522202) (lf 8389107757) (lf 8389107757)) (node (lf 8120901657) (lf 9298086847040151207976) (lf 8120901657) (lf 8120901657)) (node (lf 69827377979499) (lf 11007172644) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 31338833158153) (lf 918823944650850332) (lf 111063828348996) (lf 31338833158153)) (node (lf 1614019) (lf 7527172381168909221904) (lf 1614019) (lf 1614019)) (node (lf 17114587355) (lf 7527172397661583638574) (lf 17114587355) (lf 17114587355)) (node (lf 2105593) (lf 891820487016497220) (lf 2105593) (lf 2105593)))) (node (node (node (lf 112711552835723) (lf 3424567) (lf 8560199052099731406856) (lf 112711552835723)) (node (lf 11879702695) (lf 810743601377476654) (lf 11879702695) (lf 11879702695)) (node (lf 12249052440094493458444) (lf 8855364980474223640600) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16913400012) (lf 8855365006862502707272) (lf 16913400012) (lf 16913400012))) (node (node (lf 116560313417880) (lf 3342691) (lf 9224480000436622770190) (lf 116560313417880)) (node (lf 1515577) (lf 918844286085726280) (lf 1515577) (lf 1515577)) (node (lf 8855378520966094717072) (lf 9372080983420424912926) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1135041812513849524) (lf 1157560353292206088) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 122606218076303) (lf 963859940119330832) (lf 9002902910864219226148) (lf 122606218076303)) (node (lf 4228341791) (lf 5829855753602429288464) (lf 4228341791) (lf 4228341791)) (node (lf 12765696389844770185290) (lf 9372062974519473537064) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 140204713140411) (lf 1157562554194542628) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 128105521160357) (lf 1144021518205829148) (lf 137454523727976) (lf 128105521160357)) (node (lf 47834058006599) (lf 7526974227183351070744) (lf 47834058006599) (lf 47834058006599)) (node (lf 729169) (lf 9371765743541136310324) (lf 729169) (lf 729169)) (node (lf 3326217) (lf 1044946175029739594) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1216014782356914191) (lf 3227973) (lf 8560027917512914272268) (lf 1216014782356914191)) (node (lf 3288719377) (lf 1144009973803499566) (lf 3288719377) (lf 3288719377)) (node (lf 14832738445) (lf 7822176177757792567324) (lf 14832738445) (lf 14832738445)) (node (lf 139654084542638) (lf 8855392031758801862734) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 10330573028833030774792) (lf 3162487) (lf 1125991176643493926) (lf 10330573028833030774792)) (node (lf 12416622745) (lf 981896879892283468) (lf 12416622745) (lf 12416622745)) (node (lf 64327672045637) (lf 7600869298665473605672) (lf 64327672045637) (lf 64327672045637)) (node (lf 140204310421719) (lf 738678859104550926) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1368227) (lf 774708756306296856) (lf 108862791794726) (lf 1368227)) (node (lf 17114325167) (lf 6198808649475800924176) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 7527109346167288709164) (lf 8389369947) (lf 8389369947)) (node (lf 14020102025498824769596) (lf 1157562554328760358) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1342130966965370923) (lf 981874339568369694) (lf 9224471042715391262824) (lf 1342130966965370923)) (node (lf 40136939708425) (lf 6420223625954293252120) (lf 40136939708425) (lf 40136939708425)) (node (lf 1712289) (lf 9371864822732938641460) (lf 1712289) (lf 1712289)) (node (lf 3375385) (lf 8559919828922833928200) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 13020446858) (lf 3522841) (lf 6272532570977943535624) (lf 13020446858)) (node (lf 783720904639398026) (lf 1135014319085289502) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912455614661) (lf 7600815246673852039192) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892547) (lf 9371900851529957670964) (lf 1892547) (lf 1892547))) (node (node (lf 113809185431691) (lf 3227975) (lf 91268860657676) (lf 113809185431691)) (node (lf 3288670225) (lf 918833290969448500) (lf 3288670225) (lf 3288670225)) (node (lf 52232104534087) (lf 7379472334386467536924) (lf 52232104534087) (lf 52232104534087)) (node (lf 1657395039200477232) (lf 9372062995410194464846) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 12416393353) (lf 3408249) (lf 1098971777902477354) (lf 12416393353)) (node (lf 9150418326558640242840) (lf 1135019269370642508) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16443482325) (lf 7527091329569755938856) (lf 16443482325) (lf 16443482325)) (node (lf 9372063017957968363734) (lf 882794047180668942) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 160532187643941) (lf 878300893584719896) (lf 137450094542886) (lf 160532187643941)) (node (lf 516145) (lf 6346391609265000529936) (lf 516145) (lf 516145)) (node (lf 8389369933) (lf 7822320301741961707564) (lf 8389369933) (lf 8389369933)) (node (lf 16980598973) (lf 1157532867782803498) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 109962438246537) (lf 3326245) (lf 7305649318299359805448) (lf 109962438246537)) (node (lf 103915460059301) (lf 981877088682983464) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262142083443769540) (lf 7527055291976643887128) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 9371873831031705026614) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898509) (lf 3359055) (lf 10335928334) (lf 44531361898509)) (node (lf 64325524299813) (lf 1144021519816441908) (lf 64325524299813) (lf 64325524299813)) (node (lf 13893197967) (lf 8855392004271011168284) (lf 13893197967) (lf 13893197967)) (node (lf 8255365235) (lf 9372026973210245202010) (lf 8255365235) (lf 8255365235))) (node (node (lf 981886983952629915) (lf 3539325) (lf 1126034057596977268) (lf 981886983952629915)) (node (lf 1126003273486385306) (lf 1135023667417153620) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1108007568621101254) (lf 8855337967672552390696) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 136905775456441) (lf 141300532985926) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1035923583082487970) (lf 734173611149213724) (lf 9076680883258471776298) (lf 1035923583082487970)) (node (lf 1548473) (lf 9371702673355143708688) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 9371909854331165917228) (lf 6376087631) (lf 6376087631)) (node (lf 17114783967) (lf 17248632906) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 42333143965709) (lf 3391789) (lf 108860778528776) (lf 42333143965709)) (node (lf 26941189349391) (lf 927836092177694764) (lf 26941189349391) (lf 26941189349391)) (node (lf 981897982156300482) (lf 7896044216647034552344) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1117024664621465768) (lf 9371909862027747311674) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 6493974569610265067656) (lf 3408225) (lf 127552879132686) (lf 6493974569610265067656)) (node (lf 11437512784544570728486) (lf 918841538850160698) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 7583965201) (lf 7822320294045380313118) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028083) (lf 747686057956655112) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14832607389) (lf 810737552788455440) (lf 108862657576996) (lf 14832607389)) (node (lf 16980091067) (lf 1117024659922944112) (lf 16980091067) (lf 16980091067)) (node (lf 14564368585) (lf 9298113868637915480104) (lf 14564368585) (lf 14564368585)) (node (lf 68727731871803) (lf 891802890870751265) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 101716168335525) (lf 954870333855924252) (lf 111063962566726) (lf 101716168335525)) (node (lf 1459212463857270853) (lf 9371846788543219826704) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587343) (lf 8855364992568851546158) (lf 17114587343) (lf 17114587343)) (node (lf 3318163) (lf 1157552660737228868) (lf 3318163) (lf 3318163)))) (node (node (node (lf 774704907479523466) (lf 3506491) (lf 7305550241306580729868) (lf 774704907479523466)) (node (lf 105015105904783) (lf 918841538044854318) (lf 105015105904783) (lf 105015105904783)) (node (lf 121509793849541) (lf 9298239960631389061144) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114734823) (lf 9371900862525073948744) (lf 17114734823) (lf 17114734823))) (node (node (lf 14429905049) (lf 3285391) (lf 1044925283839049764) (lf 14429905049)) (node (lf 3825639465) (lf 954873085252239432) (lf 3825639465) (lf 3825639465)) (node (lf 745557) (lf 7895981175048344272936) (lf 745557) (lf 745557)) (node (lf 66528440148023) (lf 765700456734605324) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8191210140627843104910) (lf 1116982327450206224) (lf 9224281854147646013476) (lf 8191210140627843104910)) (node (lf 4228243487) (lf 6862873421732043227152) (lf 4228243487) (lf 4228243487)) (node (lf 122610245001371) (lf 7600842279266732589100) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204578857147) (lf 11141128230) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 8560118009301034123428) (lf 819744752982736926) (lf 9076689904751377694788) (lf 8560118009301034123428)) (node (lf 118211393167559) (lf 6198817661073102192664) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827025) (lf 7896044232040197341236) (lf 1827025) (lf 1827025)) (node (lf 3326221) (lf 1157559260223012968) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 40134926016521) (lf 3473693) (lf 7453124191697502322696) (lf 40134926016521)) (node (lf 26941055131685) (lf 878297596123529256) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035271) (lf 6420241640352802766872) (lf 128107132035271) (lf 128107132035271)) (node (lf 1597603) (lf 9372026952319524274228) (lf 1597603) (lf 1597603))) (node (node (lf 96217938911371) (lf 3457353) (lf 111060070252556) (lf 96217938911371)) (node (lf 11879702697) (lf 954862087988478004) (lf 11879702697) (lf 11879702697)) (node (lf 12322848423588720623686) (lf 9297978754052024352796) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1974481) (lf 9298122900026426048596) (lf 1974481) (lf 1974481))) (node (node (lf 14563877001) (lf 3506553) (lf 13557252170) (lf 14563877001)) (node (lf 1414197357364871227) (lf 981897981551394894) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 5973401671) (lf 9371765736944066543656) (lf 5973401671) (lf 5973401671)) (node (lf 9372063017957162926262) (lf 1044923633766301710) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 94569275629730) (lf 900809545872900120) (lf 9224416963235979001894) (lf 94569275629730)) (node (lf 499745) (lf 7600770206279531741200) (lf 499745) (lf 499745)) (node (lf 14832853197) (lf 7600977387255553949740) (lf 14832853197) (lf 14832853197)) (node (lf 2089087) (lf 1157536166317735978) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10403029131) (lf 3260711) (lf 91268592222216) (lf 10403029131)) (node (lf 12684992683) (lf 1116999921246863400) (lf 12684992683) (lf 12684992683)) (node (lf 8560262142083443769480) (lf 6715425574329711493144) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 9371909859828724056118) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 82209907429036952849072140) (lf 3277139) (lf 6272631653468280750094) (lf 82209907429036952849072140)) (node (lf 11363716799950966136868) (lf 927841589735833654) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14966972559) (lf 9298239962830412316700) (lf 14966972559) (lf 14966972559)) (node (lf 16846332147) (lf 9298276037806919712880) (lf 16846332147) (lf 16846332147))) (node (node (lf 1279055281669775372) (lf 3441023) (lf 7231871364596804927524) (lf 1279055281669775372)) (node (lf 4094124077) (lf 1117010366271782998) (lf 4094124077) (lf 4094124077)) (node (lf 8120901719) (lf 7822338313941447966760) (lf 8120901719) (lf 8120901719)) (node (lf 136905641107641) (lf 141302814687336) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 26940786663461) (lf 810737553593761820) (lf 9224263843047671382058) (lf 26940786663461)) (node (lf 1515697) (lf 7600833256674315042832) (lf 1515697) (lf 1515697)) (node (lf 8523604055) (lf 9372080991117006307372) (lf 8523604055) (lf 8523604055)) (node (lf 2105473) (lf 17248977012) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1207006484530069517) (lf 3359023) (lf 135249057988616) (lf 1207006484530069517)) (node (lf 34637770743823) (lf 981879287706239020) (lf 34637770743823) (lf 34637770743823)) (node (lf 1679437) (lf 7822320290746845429784) (lf 1679437) (lf 1679437)) (node (lf 8255266891) (lf 9371927876426256826426) (lf 8255266891) (lf 8255266891))) (node (node (lf 7674638256168252833928) (lf 3514795) (lf 9076680867865308987406) (lf 7674638256168252833928)) (node (lf 135802102669479) (lf 981886984287633466) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027448465) (lf 9298086841542593069086) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028053) (lf 1157532865501102088) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1288081174635479071) (lf 900809545336029200) (lf 135250937036836) (lf 1288081174635479071)) (node (lf 12684992669) (lf 1144046259834699888) (lf 12684992669) (lf 12684992669)) (node (lf 14564270233) (lf 9298122875837170237480) (lf 14564270233) (lf 14564270233)) (node (lf 69827243499579) (lf 1157536165915082788) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 128104984289447) (lf 981891931620196380) (lf 137452242026566) (lf 128104984289447)) (node (lf 178126521466949) (lf 9372062961325334003728) (lf 178126521466949) (lf 178126521466949)) (node (lf 778329) (lf 9371900848231422787630) (lf 778329) (lf 778329)) (node (lf 3482023) (lf 909835981346619425) (lf 3482023) (lf 3482023)))) (node (node (node (lf 918828892453732493) (lf 3440961) (lf 747682209934393356) (lf 918828892453732493)) (node (lf 12819226791) (lf 963877534318641198) (lf 12819226791) (lf 12819226791)) (node (lf 121509793849485) (lf 6346391615862070296604) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114734767) (lf 9298239987019668127816) (lf 17114734767) (lf 17114734767))) (node (node (lf 117659959279768) (lf 3457393) (lf 765703206453198886) (lf 117659959279768)) (node (lf 8120639529) (lf 1080973874818842696) (lf 8120639529) (lf 8120639529)) (node (lf 942167) (lf 7600842277067709333544) (lf 942167) (lf 942167)) (node (lf 13798705064518622036022) (lf 1157532865769537548) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 270361) (lf 1144021517400522768) (lf 9224471005331995918372) (lf 270361)) (node (lf 12819325103) (lf 7822104113566684741648) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253801626) (lf 7527082324569524437036) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1144052860663316666) (lf 1157532867514368038) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8560118009301034107016) (lf 900827138461597726) (lf 9002920943954426413126) (lf 8560118009301034107016)) (node (lf 1035941177416278210) (lf 6862900447727854010392) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1810641) (lf 7896107282434980642868) (lf 1810641) (lf 1810641)) (node (lf 3326223) (lf 693631317555904520) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1188989886728896521) (lf 3440927) (lf 747682209665957896) (lf 1188989886728896521)) (node (lf 26941055082509) (lf 900812295390167080) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 7600833261072361553944) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 7896044233139708969014) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206245908618) (lf 3195211) (lf 137448349712396) (lf 783713206245908618)) (node (lf 11879686289) (lf 981891933230809140) (lf 11879686289) (lf 11879686289)) (node (lf 14027448523) (lf 7822320292945868685340) (lf 14027448523) (lf 14027448523)) (node (lf 16174948529) (lf 9372026969911710318676) (lf 16174948529) (lf 16174948529))) (node (node (lf 102814874558603) (lf 3277179) (lf 16778477690) (lf 102814874558603)) (node (lf 138001394393243) (lf 1135020368882270286) (lf 138001394393243) (lf 138001394393243)) (node (lf 65427317907527) (lf 9150422822457658785832) (lf 65427317907527) (lf 65427317907527)) (node (lf 66528306077785) (lf 90170288537633) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 30239724216359) (lf 963859940656201752) (lf 107763548586026) (lf 30239724216359)) (node (lf 401441) (lf 6346436645261274316816) (lf 401441) (lf 401441)) (node (lf 16980353237) (lf 9371864818334892130348) (lf 16980353237) (lf 16980353237)) (node (lf 14093889002893577273406) (lf 1157562554597195818) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 11476787339) (lf 3457321) (lf 9076545756577952743432) (lf 11476787339)) (node (lf 11879686285) (lf 810742501865848876) (lf 11879686285) (lf 11879686285)) (node (lf 58829174317131) (lf 7600869289869380583448) (lf 58829174317131) (lf 58829174317131)) (node (lf 1621361843598065704) (lf 9372080996614564446262) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 97316511015053) (lf 3424597) (lf 91268994875406) (lf 97316511015053)) (node (lf 12685058213) (lf 1080963977066709046) (lf 12685058213) (lf 12685058213)) (node (lf 5436465225) (lf 7822176178857304195102) (lf 5436465225) (lf 5436465225)) (node (lf 64329148440629) (lf 141302814277665) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10537361549) (lf 734170311808974864) (lf 7231889378995314442276) (lf 10537361549)) (node (lf 4094074909) (lf 1080983768276009050) (lf 4094074909) (lf 4094074909)) (node (lf 5973385241) (lf 7822347321140702724136) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302006923448) (lf 765702107411333156) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 26940786663433) (lf 878304192388087836) (lf 9076897056040585953322) (lf 26940786663433)) (node (lf 2105521) (lf 7379508356586416799760) (lf 2105521) (lf 2105521)) (node (lf 8523603999) (lf 7822230230848925761582) (lf 8523603999) (lf 8523603999)) (node (lf 1056881) (lf 16778215457) (lf 1056881) (lf 1056881)))) (node (node (node (lf 112709673787531) (lf 3424565) (lf 9224254817156718952456) (lf 112709673787531)) (node (lf 97318524510351) (lf 1116999921515298860) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132458688525) (lf 9298059816646293913624) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980517037) (lf 9372062984415078187066) (lf 16980517037) (lf 16980517037))) (node (node (lf 14295670941) (lf 3228003) (lf 9076842997451894620174) (lf 14295670941)) (node (lf 16577454263) (lf 1135009371618508858) (lf 16577454263) (lf 16577454263)) (node (lf 16174948553) (lf 9298239963929923944478) (lf 16174948553) (lf 16174948553)) (node (lf 1135043461982863572) (lf 1044909887320236040) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12819095707) (lf 927831143100301328) (lf 8560172045895129923620) (lf 12819095707)) (node (lf 1564735) (lf 1144052854756982908) (lf 1564735) (lf 1564735)) (node (lf 6376087627) (lf 9298239969427482083368) (lf 6376087627) (lf 6376087627)) (node (lf 114248139087094465260372026) (lf 1157559255659610148) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 97318121808009) (lf 1134996726765027356) (lf 137452510462026) (lf 97318121808009)) (node (lf 116561655931074) (lf 6420169582758764707864) (lf 116561655931074) (lf 116561655931074)) (node (lf 761937) (lf 9372080992216517935150) (lf 761937) (lf 761937)) (node (lf 3178761) (lf 1157559257941311558) (lf 3178761) (lf 3178761)))) (node (node (node (lf 43433863553039) (lf 3547567) (lf 6272631652368769122316) (lf 43433863553039)) (node (lf 1450033) (lf 1116988376039227438) (lf 1450033) (lf 1450033)) (node (lf 14832738501) (lf 9371657643955939688476) (lf 14832738501) (lf 14832738501)) (node (lf 139654084739278) (lf 9372081006510169096264) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 1261038684137005064) (lf 3178869) (lf 1044926383350677542) (lf 1261038684137005064)) (node (lf 12416639129) (lf 1144024267454660680) (lf 12416639129) (lf 12416639129)) (node (lf 5973385285) (lf 9371729708147047514152) (lf 5973385285) (lf 5973385285)) (node (lf 136905775440087) (lf 1157560353560641548) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1319065) (lf 878288798956634136) (lf 8560054953404329705510) (lf 1319065)) (node (lf 12819292319) (lf 9150269686876188377104) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 9371756731943835041836) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227619420) (lf 1044926383820439590) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1342104577880981547) (lf 954852741804097566) (lf 9224471024023693590598) (lf 1342104577880981547)) (node (lf 44535120453701) (lf 8043492068447412797464) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105561) (lf 7822338320538517733428) (lf 2105561) (lf 2105561)) (node (lf 3457297) (lf 7231754255613330292744) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 110512261177481) (lf 3178789) (lf 6125057697579801018376) (lf 110512261177481)) (node (lf 11068316686594672459788) (lf 927833893154439208) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 119310502109321) (lf 6641611576436974796824) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892519) (lf 8043681236124437119030) (lf 1892519) (lf 1892519))) (node (node (lf 927837191354310794) (lf 3342667) (lf 8560199054298754662412) (lf 927837191354310794)) (node (lf 16174686353) (lf 1116999922052169780) (lf 16174686353) (lf 16174686353)) (node (lf 13893198023) (lf 7822338307344378200092) (lf 13893198023) (lf 13893198023)) (node (lf 1990771) (lf 9372026971011221946454) (lf 1990771) (lf 1990771))) (node (node (lf 120407194820747) (lf 3416479) (lf 1126008768829538374) (lf 120407194820747)) (node (lf 138001260044443) (lf 981901280086278228) (lf 138001260044443) (lf 138001260044443)) (node (lf 135804653068487) (lf 7600959370658021179432) (lf 135804653068487) (lf 135804653068487)) (node (lf 113643749955257345633878072) (lf 1261697) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 100617059377319) (lf 1116982327987077144) (lf 134151828045866) (lf 100617059377319)) (node (lf 1564857) (lf 7895963147455695224848) (lf 1564857) (lf 1564857)) (node (lf 16980353181) (lf 7896161321232462676012) (lf 16980353181) (lf 16980353181)) (node (lf 140204578889919) (lf 17248600134) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 13624500363) (lf 3244331) (lf 7305676339897124077576) (lf 13624500363)) (node (lf 12684992653) (lf 900814494413422636) (lf 12684992653) (lf 12684992653)) (node (lf 1486246157188956235) (lf 7822239225953552613400) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 136905372803241) (lf 9371846811632964010042) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 114910844559503) (lf 3359067) (lf 93468018163726) (lf 114910844559503)) (node (lf 1098981675520925860) (lf 1144014371850010678) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7583965261) (lf 7600833264370896437278) (lf 7583965261) (lf 7583965261)) (node (lf 68727329169461) (lf 141297580048392) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 121506572230797) (lf 756694357259911184) (lf 9002776810074652622884) (lf 121506572230797)) (node (lf 8389107741) (lf 1135026963804553306) (lf 8389107741) (lf 8389107741)) (node (lf 14564384981) (lf 9371873823335123632168) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979483) (lf 11006910500) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 57727112224777) (lf 918841536836894748) (lf 127556503011396) (lf 57727112224777)) (node (lf 1630403) (lf 7600959357463881646096) (lf 1630403) (lf 1630403)) (node (lf 14967070879) (lf 7600959373956556062766) (lf 14967070879) (lf 14967070879)) (node (lf 2105585) (lf 1157533969039278148) (lf 2105585) (lf 2105585)))) (node (node (node (lf 95118293082253) (lf 3522871) (lf 9076707886164538376200) (lf 95118293082253)) (node (lf 11879702671) (lf 837765199141748782) (lf 11879702671) (lf 11879702671)) (node (lf 12249052440094493409292) (lf 7896161310237346398232) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16913399980) (lf 7896161336625625464904) (lf 16913399980) (lf 16913399980))) (node (node (lf 14228553880) (lf 3178857) (lf 11007115300) (lf 14228553880)) (node (lf 3825655861) (lf 918844288233209928) (lf 3825655861) (lf 3825655861)) (node (lf 6107619413) (lf 7379472340983537303592) (lf 6107619413) (lf 6107619413)) (node (lf 1135043461982617780) (lf 725157614727577612) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 122608365592731) (lf 963877532305375248) (lf 9224263839749136498724) (lf 122608365592731)) (node (lf 8523341883) (lf 6198790635077291409424) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139083) (lf 9372080988917983051816) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067229403) (lf 765703206922960934) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 128104447385737) (lf 756694358199435294) (lf 135256305746036) (lf 128104447385737)) (node (lf 1468220762757857351) (lf 7600761203478323494936) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 663585) (lf 7379535397975390371892) (lf 663585) (lf 663585)) (node (lf 3178765) (lf 1157552661139882058) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1216014783430656015) (lf 3293509) (lf 9002749775282748817420) (lf 1216014783430656015)) (node (lf 7583703087) (lf 819754099167117364) (lf 7583703087) (lf 7583703087)) (node (lf 8117504253868195217548) (lf 7895963154052764991516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139653413453998) (lf 9298122896727891165262) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 10330573028833030774792) (lf 3211639) (lf 11409768490) (lf 10330573028833030774792)) (node (lf 16711622837) (lf 981896882039767116) (lf 16711622837) (lf 16711622837)) (node (lf 12544308438262711230532) (lf 7822230227550390878248) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 140204310421687) (lf 765700456868823054) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1400995) (lf 878296495538143256) (lf 111061815083046) (lf 1400995)) (node (lf 17114325151) (lf 6420169578360718196752) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 7600896322462261133356) (lf 6241869853) (lf 6241869853)) (node (lf 16980599029) (lf 11408850977) (lf 16980599029) (lf 16980599029))) (node (node (lf 102816082665643) (lf 981891931754414110) (lf 9224480049914646020200) (lf 102816082665643)) (node (lf 57729259986953) (lf 6641584554839210524696) (lf 57729259986953) (lf 57729259986953)) (node (lf 9445732885817342951584) (lf 7822347327737772490804) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408153) (lf 9224002615577585745928) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 1122313) (lf 3375389) (lf 78074452492296) (lf 1122313)) (node (lf 837764100167843978) (lf 1144003926154002462) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 119310502125765) (lf 7822176175558769311768) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892515) (lf 8043744285419708792884) (lf 1892515) (lf 1892515))) (node (node (lf 96217938927759) (lf 3260743) (lf 93467883945996) (lf 96217938927759)) (node (lf 7583703081) (lf 918841538447507508) (lf 7583703081) (lf 7583703081)) (node (lf 43435743043599) (lf 7600842270470639566876) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161131920359472) (lf 9372081009808703979598) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 14563877001) (lf 3424633) (lf 1125993375666749482) (lf 14563877001)) (node (lf 1531963) (lf 1144026466477916236) (lf 1531963) (lf 1531963)) (node (lf 16443416773) (lf 7822239234749645635624) (lf 16443416773) (lf 16443416773)) (node (lf 9372063017957968363702) (lf 1157532865903755278) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 160532187676709) (lf 819744752580083736) (lf 7305793449980110340134) (lf 160532187676709)) (node (lf 516129) (lf 6641539514444890226704) (lf 516129) (lf 516129)) (node (lf 6241755165) (lf 7896107278036934131756) (lf 6241755165) (lf 6241755165)) (node (lf 16980549853) (lf 891806195512819754) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 109962438312073) (lf 3162407) (lf 8560027915313891016712) (lf 109962438312073)) (node (lf 95119232770189) (lf 981891932425502760) (lf 95119232770189) (lf 95119232770189)) (node (lf 7969930299079227113608) (lf 7600842268271616311320) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642313) (lf 9150539923744552026166) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 26939175854089) (lf 3408207) (lf 1107970180258906126) (lf 26939175854089)) (node (lf 1387141674337476644) (lf 900819991971561526) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 14966972615) (lf 9298113862040845713436) (lf 14966972615) (lf 14966972615)) (node (lf 974963) (lf 9298276025712291807322) (lf 974963) (lf 974963))) (node (node (lf 981886983818403978) (lf 3359103) (lf 1126035157108605046) (lf 981886983818403978)) (node (lf 1126004372998013082) (lf 1144030864524427348) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1777753) (lf 9298059825442386935848) (lf 1777753) (lf 1777753)) (node (lf 136905775325369) (lf 111061009776673) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1035927981128999074) (lf 756694358065217564) (lf 9224254835848416624682) (lf 1035927981128999074)) (node (lf 1548465) (lf 6420241635954756255760) (lf 1548465) (lf 1548465)) (node (lf 8523604059) (lf 9371927868729675431980) (lf 8523604059) (lf 8523604059)) (node (lf 17114783935) (lf 15570575464) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 42334217707533) (lf 3440941) (lf 111059801817096) (lf 42334217707533)) (node (lf 26941189316623) (lf 954857689941966892) (lf 26941189316623) (lf 26941189316623)) (node (lf 927853687049044106) (lf 9371783742546483036184) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1080992019110232232) (lf 8855419042361449857082) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7674566190327676371080) (lf 3440993) (lf 134149948997646) (lf 7674566190327676371080)) (node (lf 1396180759832100919) (lf 927843788759089210) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 14027448525) (lf 8855337962174994251806) (lf 14027448525) (lf 14027448525)) (node (lf 136905641320661) (lf 1157516372826439688) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 8117414157133615939724) (lf 819744752043212816) (lf 111061680865316) (lf 8117414157133615939724)) (node (lf 12685058221) (lf 1135039058432458864) (lf 12685058221) (lf 12685058221)) (node (lf 16711885013) (lf 9371900844932887904296) (lf 16711885013) (lf 16711885013)) (node (lf 69827243696219) (lf 891802896977936420) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 92919941079177) (lf 963859940924637212) (lf 127556637229126) (lf 92919941079177)) (node (lf 1459212463857270853) (lf 8855391997673941401616) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14966972575) (lf 9298086850338686091310) (lf 14966972575) (lf 14966972575)) (node (lf 3350935) (lf 1157559257807093828) (lf 3350935) (lf 3350935)))) (node (node (node (lf 918820095555379338) (lf 3350935) (lf 7453124193896525578252) (lf 918820095555379338)) (node (lf 12819226795) (lf 927837191689322542) (lf 12819226795) (lf 12819226795)) (node (lf 13758980293) (lf 9372026936926361485336) (lf 13758980293) (lf 13758980293)) (node (lf 16175128783) (lf 9371909869724328706120) (lf 16175128783) (lf 16175128783))) (node (node (lf 14429905055) (lf 3375473) (lf 1098968479367594020) (lf 14429905055)) (node (lf 3825639449) (lf 963880282359513160) (lf 3825639449) (lf 3825639449)) (node (lf 942165) (lf 6715398561528040243240) (lf 942165) (lf 942165)) (node (lf 65428660084791) (lf 9395511308) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1318945) (lf 1134996725959720976) (lf 9003056033251550101540) (lf 1318945)) (node (lf 8523341871) (lf 7379382255796850196496) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356763) (lf 7822203208151649861676) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204578660539) (lf 17248337958) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 8560081976655523119240) (lf 837759151492251678) (lf 9076707919149887209540) (lf 8560081976655523119240)) (node (lf 127008023109831) (lf 6346391613663047041048) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105567) (lf 7527172400960118521908) (lf 2105567) (lf 2105567)) (node (lf 3211535) (lf 1157560359734657128) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 40134926082057) (lf 3490077) (lf 8559928836122088685576) (lf 40134926082057)) (node (lf 33538124898341) (lf 810740302842593320) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912455614601) (lf 6641602569237720039448) (lf 114912455614601) (lf 114912455614601)) (node (lf 133056343589026) (lf 9372062981116543303732) (lf 133056343589026) (lf 133056343589026))) (node (node (lf 113810124955787) (lf 3490121) (lf 127552744914956) (lf 113810124955787)) (node (lf 11879702673) (lf 954870335466537012) (lf 11879702673) (lf 11879702673)) (node (lf 12322848423588720623630) (lf 9371765730346996776988) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1974449) (lf 9371909876321398472788) (lf 1974449) (lf 1974449))) (node (node (lf 87421711769739) (lf 3187075) (lf 15570518120) (lf 87421711769739)) (node (lf 11585104751533025091626) (lf 1080977171206242382) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 6376054855) (lf 7379535391378320605224) (lf 6376054855) (lf 6376054855)) (node (lf 9372058511608756486326) (lf 1157552657113350158) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 98967322140834) (lf 918823944382414872) (lf 9076897053841562697766) (lf 98967322140834)) (node (lf 466993) (lf 7822131135164449013776) (lf 466993) (lf 466993)) (node (lf 16980353243) (lf 7822338316140471222316) (lf 16980353243) (lf 16980353243)) (node (lf 14093889002893577470046) (lf 1044928582843695146) (lf 14093889002893577470046) (lf 14093889002893577470046)))) (node (node (node (lf 11476770955) (lf 3309863) (lf 7231871349203642138632) (lf 11476770955)) (node (lf 11611234445) (lf 1134999476013858856) (lf 11611234445) (lf 11611234445)) (node (lf 8560262142083443753096) (lf 6862999526919656341528) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361844068098120) (lf 9371927874227233570870) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 82209907429036952849072136) (lf 3293523) (lf 90169483231246) (lf 82209907429036952849072136)) (node (lf 12416622757) (lf 954863187500105782) (lf 12416622757) (lf 12416622757)) (node (lf 8191291231262545068174) (lf 9372026939125384740892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846348531) (lf 9372063014101892137072) (lf 16846348531) (lf 16846348531))) (node (node (lf 1279072873855819788) (lf 3473791) (lf 9076545771971115532324) (lf 1279072873855819788)) (node (lf 4094124061) (lf 1135024764781297750) (lf 4094124061) (lf 4094124061)) (node (lf 5973401625) (lf 7896125290236420390952) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302812360920) (lf 747687700647411745) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 31338833174565) (lf 878300893853155356) (lf 9002920928561263624234) (lf 31338833174565)) (node (lf 1515681) (lf 8043555114444149587984) (lf 1515681) (lf 1515681)) (node (lf 6376054815) (lf 7379508373079091216430) (lf 6376054815) (lf 6376054815)) (node (lf 1056895) (lf 16509747233) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1207006484530167821) (lf 3457327) (lf 137448081276936) (lf 1207006484530167821)) (node (lf 34637770711055) (lf 981891932693938220) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921925) (lf 7896107267041817853976) (lf 44535388921925) (lf 44535388921925)) (node (lf 8255266859) (lf 9298239979323086733370) (lf 8255266859) (lf 8255266859))) (node (node (lf 12147990681) (lf 3539297) (lf 9224254820455253835790) (lf 12147990681)) (node (lf 16577405111) (lf 981891933633462330) (lf 16577405111) (lf 16577405111)) (node (lf 14027432137) (lf 9371873817837565493278) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028021) (lf 891801246032773128) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10551960982613844549646) (lf 900827137522073616) (lf 137449960325156) (lf 10551960982613844549646)) (node (lf 16980091053) (lf 1135043456478969976) (lf 16980091053) (lf 16980091053)) (node (lf 16711884953) (lf 9371909852132142661672) (lf 16711884953) (lf 16711884953)) (node (lf 67627146502203) (lf 1044925280483049505) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 101716168335497) (lf 1080953531236483100) (lf 127556905664586) (lf 101716168335497)) (node (lf 117111747322053) (lf 9372080975723843518480) (lf 117111747322053) (lf 117111747322053)) (node (lf 778321) (lf 9298122879135705120814) (lf 778321) (lf 778321)) (node (lf 3514795) (lf 909835987185123398) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1171471) (lf 3473729) (lf 765696608443908108) (lf 1171471)) (node (lf 11745419407) (lf 981880387217866798) (lf 11745419407) (lf 11745419407)) (node (lf 13758980237) (lf 6420178592157042720796) (lf 13758980237) (lf 13758980237)) (node (lf 16174932143) (lf 9372026963314640552008) (lf 16174932143) (lf 16174932143))) (node (node (lf 14362787992) (lf 3482023) (lf 11141333030) (lf 14362787992)) (node (lf 8120639513) (lf 1117002669690388552) (lf 8120639513) (lf 8120639513)) (node (lf 942171) (lf 7822203205952626606120) (lf 942171) (lf 942171)) (node (lf 13798732086116386258998) (lf 891801246301208588) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 270353) (lf 734172511369134104) (lf 9224480012531250675748) (lf 270353)) (node (lf 12819325087) (lf 7895891089861657165840) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967399051418) (lf 7600869300864496861228) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 1135045111048782010) (lf 891803996489564198) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1400875) (lf 918823944785068062) (lf 9224281872839343685702) (lf 1400875)) (node (lf 1035945575462789314) (lf 7379409281792660979736) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2105565) (lf 8855337974269622157364) (lf 2105565) (lf 2105565)) (node (lf 3375377) (lf 6051162634893771505672) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1188989886728962057) (lf 3473695) (lf 765696608175472648) (lf 1188989886728962057)) (node (lf 33538124849165) (lf 900827139132686376) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107132035269) (lf 7822194189957278826520) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 8043618185729653817398) (lf 15638257831) (lf 15638257831))) (node (node (lf 927828394321764490) (lf 3244363) (lf 9224254819355742208012) (lf 927828394321764490)) (node (lf 16174686381) (lf 1080962877555081268) (lf 16174686381) (lf 16174686381)) (node (lf 14027448519) (lf 7896107269240841109532) (lf 14027448519) (lf 14027448519)) (node (lf 16175145169) (lf 9372062998708729348180) (lf 16175145169) (lf 16175145169))) (node (node (lf 120407060603019) (lf 3309947) (lf 909834887203733572) (lf 120407060603019)) (node (lf 105015911211163) (lf 1144027565989544014) (lf 105015911211163) (lf 105015911211163)) (node (lf 12618104422856315822150) (lf 9297996775047603634216) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 66528306077753) (lf 91270270894118) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 161631296618535) (lf 981874339165716504) (lf 108863060230186) (lf 161631296618535)) (node (lf 1056817) (lf 6420223621556246741008) (lf 1056817) (lf 1056817)) (node (lf 14832803997) (lf 7822347323339725979692) (lf 14832803997) (lf 14832803997)) (node (lf 14093889002893308837950) (lf 13154656324) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 13624270987) (lf 3522857) (lf 9224119709167897591816) (lf 13624270987)) (node (lf 103915460010125) (lf 878300894926897196) (lf 103915460010125) (lf 103915460010125)) (node (lf 58829979623499) (lf 7822230218754297856024) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905372803303) (lf 7896107285733515526202) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 114908697059469) (lf 3359063) (lf 7453232281387094294542) (lf 114908697059469)) (node (lf 134702859460773) (lf 1116992774085738550) (lf 134702859460773) (lf 134702859460773)) (node (lf 7583965263) (lf 9297915704756752678942) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 141303619682337) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12684861595) (lf 878285499884830736) (lf 7305676355290286866468) (lf 12684861595)) (node (lf 8389107765) (lf 1080983770423492698) (lf 8389107765) (lf 8389107765)) (node (lf 8120901705) (lf 7896134297435675148328) (lf 8120901705) (lf 8120901705)) (node (lf 9445854496202495295672) (lf 1157518573728776228) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 31338833174537) (lf 900809546141335580) (lf 9224471008630530801706) (lf 31338833174537)) (node (lf 2105505) (lf 8855247882485865283600) (lf 2105505) (lf 2105505)) (node (lf 14967070935) (lf 9371756733043346669614) (lf 14967070935) (lf 14967070935)) (node (lf 2105599) (lf 17249026170) (lf 2105599) (lf 2105599)))) (node (node (node (lf 95118293049483) (lf 3473717) (lf 8560181037701221892104) (lf 95118293049483)) (node (lf 11879702699) (lf 1135001675037114412) (lf 11879702699) (lf 11879702699)) (node (lf 44535388872717) (lf 9371846792941266337816) (lf 44535388872717) (lf 44535388872717)) (node (lf 16174915757) (lf 9372080998813587701818) (lf 16174915757) (lf 16174915757))) (node (node (lf 12080873624) (lf 3260771) (lf 9224416950041839468558) (lf 12080873624)) (node (lf 16577388711) (lf 1135014320964337722) (lf 16577388711) (lf 16577388711)) (node (lf 14027399313) (lf 9372026940224896368670) (lf 14027399313) (lf 14027399313)) (node (lf 1135043461982863540) (lf 1157552656710696968) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14966579355) (lf 927848735286345744) (lf 7453376408669798318116) (lf 14966579355)) (node (lf 4228341815) (lf 1144052856904466556) (lf 4228341815) (lf 4228341815)) (node (lf 8255168603) (lf 9372026945722454507560) (lf 8255168603) (lf 8255168603)) (node (lf 140204713140467) (lf 1125990074983677985) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 128104984289445) (lf 1135014318951071772) (lf 134155988795496) (lf 128104984289445)) (node (lf 116561924366530) (lf 6862891440528599253016) (lf 116561924366530) (lf 116561924366530)) (node (lf 1056861) (lf 6863008549512073887796) (lf 1056861) (lf 1056861)) (node (lf 3211529) (lf 1157560357452955718) (lf 3211529) (lf 3211529)))) (node (node (node (lf 43433863667727) (lf 3178821) (lf 90169349013516) (lf 43433863667727)) (node (lf 3288719405) (lf 1135002774548742190) (lf 3288719405) (lf 3288719405)) (node (lf 121509793800333) (lf 7379454319987958022172) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654084739246) (lf 9298113888429124780108) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 1261056276323049480) (lf 3195253) (lf 1098969578879221798) (lf 1261056276323049480)) (node (lf 16711622839) (lf 1144024269602144328) (lf 16711622839) (lf 16711622839)) (node (lf 6241820741) (lf 7379508369780556333096) (lf 6241820741) (lf 6241820741)) (node (lf 136905775440055) (lf 88521021964302) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1319057) (lf 756694357796782104) (lf 9076563787469136674854) (lf 1319057)) (node (lf 17114325175) (lf 9297843639466133225488) (lf 17114325175) (lf 17114325175)) (node (lf 6241869909) (lf 7822239236948668891180) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672658288700) (lf 1157552658723962918) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1342130966160048171) (lf 954870333990141982) (lf 9076843030437243453514) (lf 1342130966160048171)) (node (lf 48933166964805) (lf 9297870665461944008728) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777825) (lf 7896125296833490157620) (lf 1777825) (lf 1777825)) (node (lf 3490065) (lf 7305541231908302716936) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 110512261243017) (lf 3195173) (lf 6272631650169745866760) (lf 110512261243017)) (node (lf 97318390292645) (lf 954855490918711336) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595131529) (lf 6715398552731947221016) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 9371846809433940754486) (lf 16577781959) (lf 16577781959))) (node (node (lf 1187857) (lf 3391821) (lf 738675010813853710) (lf 1187857)) (node (lf 8855234388183685070992) (lf 1135006073083625524) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 113813078204559) (lf 9298077833243826683932) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986913395) (lf 9372062999808240975958) (lf 7986913395) (lf 7986913395))) (node (node (lf 120409073901723) (lf 3441021) (lf 1098989370088521802) (lf 120409073901723)) (node (lf 855787295844155546) (lf 1080980469741125716) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967038151) (lf 7822320299542938452008) (lf 14967038151) (lf 14967038151)) (node (lf 136905775554793) (lf 2105498) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 127005338443943) (lf 1134996726496591896) (lf 135251339690026) (lf 127005338443943)) (node (lf 1564849) (lf 8043537100045640073232) (lf 1564849) (lf 1564849)) (node (lf 9298154428528259072156) (lf 8043735273822407524396) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114816735) (lf 13556596769) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 7453250302387237781643) (lf 3309867) (lf 8560054936911655288840) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 900827139401121836) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1486246157188972619) (lf 7896026202248525037592) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 132506789159081) (lf 7896125300132025040954) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 97316510998665) (lf 3391835) (lf 107761669537806) (lf 97316510998665)) (node (lf 1499191) (lf 1144021519950659638) (lf 1499191) (lf 1499191)) (node (lf 5436448785) (lf 7379481342685233922078) (lf 5436448785) (lf 5436448785)) (node (lf 13724936103172250681428) (lf 738665108095639560) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 121508719730843) (lf 774708755769425936) (lf 9076563786369625047076) (lf 121508719730843)) (node (lf 12685107381) (lf 1135026965952036954) (lf 12685107381) (lf 12685107381)) (node (lf 14564384969) (lf 7896161319033439420456) (lf 14564384969) (lf 14564384969)) (node (lf 69827377979451) (lf 17248321572) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 89464347826477860678582280) (lf 927831143905607708) (lf 134153572876356) (lf 89464347826477860678582280)) (node (lf 1663171) (lf 7822320286348798918672) (lf 1663171) (lf 1663171)) (node (lf 14967038159) (lf 7822320302841473335342) (lf 14967038159) (lf 14967038159)) (node (lf 3187075) (lf 1157536168062566468) (lf 3187075) (lf 3187075)))) (node (node (node (lf 112710479126669) (lf 3359035) (lf 9076842994153359736840) (lf 112710479126669)) (node (lf 105015105904807) (lf 900815593925050414) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912724082885) (lf 8855392002071987912728) (lf 114912724082885) (lf 114912724082885)) (node (lf 16107798700) (lf 8855392028460266979400) (lf 16107798700) (lf 16107798700))) (node (node (lf 14228553884) (lf 3211625) (lf 882795697253416996) (lf 14228553884)) (node (lf 3825655849) (lf 927851485340483656) (lf 3825655849) (lf 3825655849)) (node (lf 7718232149) (lf 7527046293573482151976) (lf 7718232149) (lf 7718232149)) (node (lf 2023543) (lf 738678858970333196) (lf 2023543) (lf 2023543))) (node (node (lf 12819095695) (lf 981874338628845584) (lf 8560199067492894195748) (lf 12819095695)) (node (lf 4228309039) (lf 6346364587667236257808) (lf 4228309039) (lf 4228309039)) (node (lf 121510733373595) (lf 6641611587432091074604) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067229371) (lf 1157518573862993958) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 128104984289417) (lf 774708756708950046) (lf 137455329034356) (lf 128104984289417)) (node (lf 179225630408775) (lf 7822122132363240767512) (lf 179225630408775) (lf 179225630408775)) (node (lf 106390194915959185433296928) (lf 7527109350565335220276) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195149) (lf 1157559258209747018) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1216014783430770703) (lf 3342661) (lf 9076536751577721241612) (lf 1216014783430770703)) (node (lf 3288703017) (lf 837768497676632116) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 9297915703657241051164) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 9371909873022863589454) (lf 1974385) (lf 1974385))) (node (node (lf 1253513) (lf 3252619) (lf 891806195043057706) (lf 1253513)) (node (lf 12416524441) (lf 1080976071694614604) (lf 12416524441) (lf 12416524441)) (node (lf 14564368581) (lf 7896017203845363302440) (lf 14564368581) (lf 14564368581)) (node (lf 135805995245751) (lf 9529729038) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351717) (lf 783715955561054232) (lf 127554489745446) (lf 1351717)) (node (lf 9371806279240076607646) (lf 7379400270195359711248) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241820749) (lf 7822257251347178405932) (lf 6241820749) (lf 6241820749)) (node (lf 139105067245789) (lf 11409825834) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 96218878664843) (lf 1080953531370700830) (lf 96218878664843) (lf 96218878664843)) (node (lf 57729259970569) (lf 6715371531134182948888) (lf 57729259970569) (lf 57729259970569)) (node (lf 942187) (lf 8043708256622689763380) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 693632417067548680) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p41868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197428887b70f7638cc71887ad265e1c744828907121a1f243e587cf123623ac4019333188605b407e8007264a2ee499ac289098a1a22999c7b90f6e38d43d680d1019e38a46ed858126630cdc3bd532f85de0ba462180cf1bb54cb619e85890e3a1dec995c9052653247448d5327a42607e2992c5f9076e0ed403080cca6434c841e653238c221912990c87f104a061a98fd27103314c76411931b918221f298cc909123d20163e888048a2314443db87bd1c621eec71986271c3e18a468687b91c6a1eb41d8865d0cb64a5c6ed86b9066e4c641e083cf1c5214cc2c0877b123e1f2c45a84fca6331edc3dd8e330f7a38c43138e1f0c52343431285f90bea17bc284842f003e0372288c7b70f7a38c43dd8e330c4e387c3148d0d0c4a2af455f87b90bf217d432e865b089a4c6421285110f761ee41da83b10c1e1b5c31186cb83120792288c7b70f7638cc3de8e310c4e387c3148d0d0bf218942fa842f003e310c29d82ef003a2ee40b780070d661ee471a869d0a221b2c6ed833701fa1ff43e48853055514463db87bb1c6614ec17787bd1c6213140b786b30c4e1ee471a87ad1c52160407e87fd0ffe200c3e487cb0f9e22cc463890d09fa177c38c83c90a221bbc47dc877121e23ea98cc7bd0f72196c32e87b71c621eec71986271c3e18a468686250bea17bc2f383b50762119c1e786d50dba38a435586ad031215ac0f68e2f08161494716c4dd1c594c5e3008877262b243c46853138b120cf40989311901e1f3c491877a9fd71d143b68feaa61f00cc094530d8c3219d2985c61b25d94c260158135260f054c0915305805a0012920c45324812eae229821101422eaa981c3fb2603065c932c015104e1f5648787d4906320c493283e0a5ff00cc00252fd85761b5a97dc7bd0f72196a97cc7b70b8a17f297bc591022e051a97ac36f02360592979c63d0e6d4bc62be85a325754bbe29687b305c60d7c37283990e364af443652ed877a0fc296dc4cf25b54aee95d8132a5d71edc33b52e98992001438683bb084d4b9e1d185e702c9045608a8004a5cb00b403452b58bbe4ad427e52e18bbe4b843c952e38bbe1e5c970d2ab11854b660b9859125b1249e493892912314b7e0b9834306d60ee2902c3ad073a481296ec07500e62fa296dc3cf084d4b662dc85fc99870eec26485b925aa330c2fe84410a8a0f5a96bc3cf0b2611f296ac58b0b1a0f5a969c441095d4b465f98071184d4b264358398a423180490881f69987132496485fc997f330c03a8073197d330e66180711b794b3e1dd83d4a55b4ab41cc52cd831207b2965c17902f6078a964c407095d1c361de80048e131c24301870ca58f00b403252c58d5e1c12961c7af0f6631a2960c7d1119d4afe3d787b31ab54af63e58906a577177c404891d1189339e686836719cd4ae648e8844854f0d5c15352b782e6166c0318146a56b2314959c91d1165232e3e788cb0bbd4ac62f184aea55f0b7437483990f2e4ab643492ab9252249a951c4410ad90a9e19582dd07324a8c15352a9923a214a953c2ad254b0e64951c853123a21aa950c54b0e693b8632087369dbf0a4c1a381891dc23b7c1dc529f85260d1c0c4823ea53b04cc156880b2537242442a52998d5e183a94bc189252b0d1c15e5293868e0a4c1dc5291899e0f3c217528f901e0e643e78870a51b3e0c7bf83b89ebf1e8433b4f5d9eba3d7c1dc528b86d60c7a944c179055e07140c75287887648fe91f81f88fcf1f9c4888894922f230448b524f8c02493c0cb528580fe4a0e3f48884a503186c307527b867a49ea93fc6190c1d20ae41587e991fe1fa2225c3bf089549f63cc86190e1d217e494885e87d30ef41f447978f5e1e5a93dc7b10b120e64099886b24f3247440452778d0e392e1cc88ed11de21ba68ac91d11d122de49488b6914b24a44524d138c321c2a3a7c5f9076e0ed403080c88e831ee43db87410e861d2c3a78eaa9a1f1ef43dd8d151a1e189c68947418f721edc7258e4d0e82395a725c7490e76392a41ec8c111111f0e3e1883ca4eb092c0fd5273832e0614938d249104d210607f80d88f8f1f1c420526f90820f243e3887ea4db194421f923f03f549ae91a83dea4d31f1c418526790620f8c932c7c71115498e48887e6a4c31ef43dd86430c8a0fcc0d583df032e2224460882ea4bf1844321525d83fa197292dc439089a196a921d2430c01225e47f8896904b1f1c41252598f7a1ee49265257877e11a41eb5255a49220e2929c7bd0f72494a457c8c1115d22b647288aca4a708a432e52518c02493e414891111a54936233865aa49706cc0c25249921e2072923c90f0fb948ee91d843ca41f483c44b5245816600ac04c524391b2489691e843e91ab23549125241887a48be91783c8a47f20fc91ec8c1113548ee44d86010f8a236291cc43f246f0f8c91ad21d112948ce21e9231879a48be449922d921e21da915c1ab032d48a615f819a8f8320ec3e08829032d489e0158004a44b1a7c3005223a41a07ea910c60107c6487e469921d9222220a41ec83d03f1486e300921103f5486647f883ca42f1f0c90ac8d50c01484e3009211907a483e47f88d4a41b20ec905c911105148263de87b704c619da7d6c6a31f59481e1da83a3240b05ec0be8272a4071304143862b0d0d48061da83b1033a07928ffc3e50849) (q (ReplayFast.packedGroup 6 0x4bf46ed86ab0d1214946d58fd31f8a3b5c7f383fb0a26399a325c5f50bf2109c3de87b7076a0ec476c8fc71faa0fec73787c50c9634a49ac81ec8c971ef43dd81ab0c52192c7f247c58f6e2bdc57a87bd0f72001443e865d03124ccc6d58fe48f7f155c35b820125f6113427987bd0f721edc2fc85f50f7e10946588fe51f8e3f546d583f915ea2bdc00287c51eaa21f40c4865c90fb17e42f783ab01be06440318c69256d1f163db87bd1cde06ac2c084f30f5a0f2443e87c5104606140c182a1270203742628019178932c63dd87b90bf217bc9bc86d51bb6182c07f80230e9e02cc65847bf8f761ee42fa85e707620e8c9a787bf0daa1aac9b947bf889a1ef43dc85f90bde3f1c7ea87bf0c0a181c32e80ff000a016c65847bfa69e3de475b86250f7a1eec321864507e606ac0ee8f55079221dc43e87bf0f8a209c44088230332065c1f08185030609dc19b92ee9bb71ef43dc865c9b571ef43db8dab0c4e4daa6d5c7bd0f6e4d9c7374689876a0ec496645578402155c3444b538bbe053c3e988c28d134bec3448b5299b302cc2574b538f6e1eec5a98b5109e617e42f78cb188fa17bc1db83ab264a03625e6c5df12371ffc48488c68d131eec3db8b5316a24bec6ed84f301b1155e2ab87bb0f6e2d4c5a8820125f616042fc85ef076e1a24658833d000a2f3466c80ff123611f402d8055258e00ac9734c69807611f25e6c7bb0f6e17e42f783b7076a31a40038dab08fa00ec22180371df23a140648073179936ae3db87bb0f7a3abc020805b00aa04cc6d58bcd101a0a0c26280b10f9b1f343fa4c698f6e1eec3de8eaf0f5a17e42fa85ef0bce109c73985310982246c23e804100564aec25785b31d09246e3dd87b70bea17e42138e7300763c8479283fb1d791a263dd87b716a62d442fc85ef076e0eac002805908fa00ec0a345578f761edc0b5816d196231a49b280cf1d6e1af47074201a5f613cc3dd87b70bf20edc1da83bb08f20f54100855702da05bc6348bcd003603322abc7b704021eec2ab85291d3e14d463485db0b9a0eec27983d525f611e43db87bb0f7a3abc3d685f90bea0edc1da80ff01ca038c066842d0a2233645e6862506c20a24344814d11ce1f4e49488108aaf1eec3db820116a21ef475792fb08ce0f041dd85810f5a17e42f38fdf0aae246c3e985de92374bec1dd8467040211e42f783b707564e240a3891aa7131eec3db8b510bf2179c9c48ea9271633642d98e8525fe12ba9c5c11d00094e263dd87b716a217e42f385a50b523a1466c84af011e001248dc7bb0f6e17bc2f3891b0ada3aa298cd3191169246e27987bb0f6e13742d48e9f19b222ce07180d88fa712dc2628e85179a12bc04280048aaf16043dd87b70f5a17bc2f388c3118a231c3e987c90f96204440488b312361ffc27e87790d7a1ce4707856b1d521d142ac85571caa04c47958cb10222033c66c8c69029a0e0c07c4fdf8f761edc5a883ab067a0cc419d8cb11caa36ac08a92b6988f177c46187d310220532100c3bb09e60f5497d847908ce0f0422685810f7a1eec3dc87b70f5a17e42fa83b507561adc29984fd116622d43e487cb0ffa2314482891f0ef61dd41c5838d067a0cc419d871d0c4a10b400380fd1fbe1b7436a82bb0c16197411f80ff188e08040024fdf8f5a3f547ef8ef30c9a4e2421d87dd91261efc3ee804ea713120424285dea70f0eec1eb5385807a00129c1c0ff18d54e06141833b0ef6246c3e488e90d094dfe07e933f026523f648888fca6f70edc0d480e9011a4dea9bec3b725da03ac047937b821e4b9a9bcc7bb0f72182436a5377838e4da247dc8fb07954dd601692e6a6e7149416c937181fe03ba9b7c05300094d5e1dd9356a6b73b441ff935aa5fb17d42fc84270f7a1eec3dc864b0c864d6430192fca6db00c4002536b8c5a355a9b4c179031d4d9e3148d28a6cb1eec3dc80d1019e1b729b1c00d1dad4d863dc87b70f763acc3de8eb10bf217d42178e750c4e002c76b535f8f761ee43db8eb30dca3a829aec6d701aa1b529adc3fb1fa54d663de87bb0bf217d41da83b103c6109c30b8642a6af141c1eb5355900603e2429c6b9066e0aac38e8853123a24129a9c2d70e114d4620f83d2a63b4c740c2534f8f7a1eec30b81d30c894d3601a8004a6971f443fc4d15a43e1802422cd1510894a760b5929ca69314ec07e5347857606429a2c7bd0f76185c0e48644a41f1804907843aa6870f249a0d31d03054cfe404891d0ff94cf63e688ec9da33b4476683f91dad4cee485933991de223299bc23b0cb94cce3de87bb0312192a997c7d1106d4cb61f280f0a64b051c719c03b0009387e05887f30f961ffc07d4ddb80b20012621c05b00092ee61f089078796174e91688808a2314443db87bb1c661ef471887b91c6a1eb42fa85ef0cba196c48385d30bb614cc29b853b1c52387c62183cf0a121acc0688c8f067a1dec48d80ff0f924c944748bb91a1b0a2434449078f721edc3dd8e331c6a241c35b86b91c52376c06980d51886323c0b68589067a34343e48809026134363db87bb1c660bbc0b687fd01f1241e28887b70f7638cc3de8e310f7238d43d685f9076e0ed44838c8f02d6162419e932d0ef60e3c17682ef1236248c6868c430f921f3c474880f0d1204cc26084c50082387c5dc801f0199241e3de87b90cb6) (ReplayFast.packedGroup 6 0x3a1207dc7b70f72028c3dd8eb301f6189c73a86291aba00745e7801f1d3a001c05184c50f721edc3dd8eb318d614ec177816d0f5a0e0607e8803119a23c434240fb8f721edc3dd8eb301f60e0407d8ea50f6e1ee46d68bcf02de001c70788cd10061eec7598eaf1aba007c9a48c6a9d5f06ac3de87bb2645383e07d85d51d3a028c3d68e0e9b5b03ec00387b90f6e1eec75983b70bf20ed4064801d0036357463582ed0f6e1ee475b8e790f763acc29d804116aa2d5c002805100a632cc6d685871d5d3ade3dc87b716aa2d5c3fa45db8b063f7a2eac0070f721edc3dd8eb301460edc2fc83b50bb6175426284bd179e39e4064801d0036018402f80411aba31ac6d68cb305da3abe19c8fde9d4b03ec74e80a30f721edc3d683b70bf217d42f383b5084a3a9434384c5096e12f45e78e871cf2032423484ae9d4b001c3dc87b711da23bc9c188011d6a1ee43db87bb1d663a7e17793489d3b028c3dc87b7050e0a246ae801d179d03ee3dc87b727061ee43db87bb1d661eb41778e750a6e001c0b680fb1006233405184c111e21a02741c7b70f7a19ea737c8f10fef23343fb4e5585121314056481182da03ea3fac05500090e0617682ef1aba007c635414f9bb60e0497d87b90f6e2d545ab85f90bde053c283847d000a00ec78f414f87021eec3dc87b7076e17e42f383b507560e8c36e82bb047e053c01c803503fe03240b28dd5179e336c0388ef8829f1ee43db814e8fdf1aac309860e87031edc3dc92fb00b6053e5aa8b57000904b60b780730b6602b43f787f5125223bc408880d029e0e040964e51919a383e478868695ef028c3dc87b70bf217d41da83b103da10b46ae8af71ce91efe0b5833d0b124c443df4e0d82d64c4a6d4c3bd08160f4a68cc16d05de14ec07c8e0f0e3932be491880f919a203a633c6ab0c1d2f2e30a842e969b1ef43dd86150c8921de0be860e90d71ee43db876c903724940a787d18fa2206a405c40b0049202605187bb0f6e39543148d188403186c33a40a38f7a1edc2fc85ef076e0ed41d58b4d16963adc0518caf028e2024405936525f6080400280331d06032442ac40b0045080675b87b70f7a202c97d8b4b0f723ac45a680051d06141c1008e9490170eac75b85ef076e1edc3de80a3195e202c0a38b4b0f723ac45a68005022a4bdc7288feb1d4920264058eb710124bec75b87b70f7a2d2c3dc8b4d0f76215436e85071d06001242ac7b70f7a028c65783ab1d6e17bc1db814716962d341da82bb000a00e411f8dda90132024779480b8f6e1ef40518caf0f723ac43dd8eaf0d6e1ae475e48098f6e1ef42fc83b5076e3adc0668bcb0bde0eac0518caf028e2d2c5a68ed901424bfc78847cb90ee0f323e4c23f0cb917361d583b5047e14463de87b90cc1028e05187c910121ee43db87bd1d620cf42c4838582d604c2054c0d30051029e19e8589014b05ac09940a38f6e1ef40b587bb1d5e1ff40518c670a760bbc07c40a39d6e1edc3de85f9076e0ed40518bcb01fe0332051c7b70f761ef475780a31d3a14b446288130f723ac42c4816b1d6e1eb4053838305c6144407080ff19ae16bc2ef81510152029475d40a7920a1edc3de87bb1d5e028c74e852d118a204c3dc8eb10b1205ac75b87ad1d3e03fc38c86e50a22038466b85af0bbe202c0a580a91d75028e3db87bd01463834482886b0f723ac419e816b1d6e1eec75787ad0bf20edc1da80e301ca335c28882e306c20e6474f80ff01a6033474a8bcb0a660a14140871d1aae36a43128688814721ac40987fd0f721edc3de8eb1067a05ac75b87bb1d5e1eb42fc83b7076a0ba47aa8c670f9617342968e9d01c6039466b851106c20e640a8806f01922f2c05387bd0f6e0e14051815101c6335a053c7b70f7a1eec75787cb0a6e39bc2968e9d0b9a1ff47aa8c6705d221ac40987b91d620cf40b58eb70f5a038c0728cd70a220d841cc8151050a029c6ab801f1d75202e46288130f721edc3de8eb10b1205ac75b87bb1d5e1eb42fc83b7076a1b9428880e119ae16bc2ef814b00de02940648bca8f971edc3dd87bd1d5e0ba43dc8eb10d721eb4482871d0ffa3d5463386250f6e1eec3de8eaf05d21ee475886b905420cf42c4816b02560ed41d880ff25f64b346d581ed02fe0ab442a87cb101604c2966c5f90bea10bc1e780de9eab0ba40b5853b01f13ade3dc87b70f7a3ac43dd8eaf00823adc633816d0a760bbc7aa87b70f7a2d2c5a68e859d0a001241ac80111de20d27efc16d26fd21b61cc80fb10da1ffe48487fe9ef33c840024f55995e16243df933f01f13c9643683989e430edc01593749da31ef49754e1f8f6e19d2486c16d1c3d1fce3ff89090fe51f3e0b6890d0f9e4d5275ece9501aa383275bc0410f7a1edc5a587b91d622d343d680051d0a32bc0b58589067a1efc40787cf12461dec74fc7b90f6e1ef475887bb1d5e1adc35c8e9501a6383242ec7d110b9216649488589d0b1ee43de805900ae1982741c7bd0f6e17e42f783b7076a11f401b803b088603249738e831796335c0398ef89ccf0bbc38c80fd1c1f2434658c8cd100531a601b800495ef18ac9b1487d8f7a1edc30e826f0ced1f160bc80048f7f0cf4099464b8d724cc22abd35b1da23ef41fe8fc484031eec3dc87b70bf217d42f384f325f608042ab86b70f7e109c32586dd0daa))) (q (ReplayFast.packedGroup 6 0x19ec0ff865c9ceb180490f83de9caf11e432d4e518bf2179c708861b095d110e221865a9c6b32fc5de4e118f7a1edc1da83a30cf619d430e827281fb05ac17580fc9c1f0a540644dad8b821492686c10b01b910ae26c829d019510a621485f3085531ae26392d2979f133c2c685fc8d0f1ed43434b4d89ae032248dc27d0d091b4e36985950f1523b619e8778903715ec3d885a902d20cc43a2835b10361de2446c53f0b7e13242fe48378c7618f40124835878612ec22e483182d212cc03b8b5290071d1488a47f58a620f0c200413182d60cbc09843d78cb20f5a3d6c52f01f104ce0b780450b0e04ca344c16b0672010c09945d58f62160435e877a8b9b0bbc29d84c18bbe246c07c43f18d5e1daa0c7c8310331053e130820881f703ec3dc87b716aa2d5c002812d80663c7a07dc7b90f6e1eec75980a3076a0ec407d818f025a053c57b8f0f0c4e18a473a8d5d081607b21dbc4090c850e069a083ca829f04b4783814f106e3c42096c0fb0f721edc5aa8b570f760edc2fc85e7076a0e8c0968381082a032c5e783f10982059407180e11c6a1c249af8edb01424c1477a44c1831e03ec0968381082a0ec41da84c103c62d32288c02f000913063dc87b719b604b407d85f9076a0edc1c0841501962f3c0398e8707ca03c40388dd5033a2d321f8c7b90f6e1eec7598c6b0a760bbc07d812d0702105405185f9076a0edc0658bcf098a0a240b786250f5a03e47288802870304b43dc87b70f763acc0518fa90c523574051818f076a0ec40f687b70f7200745e78e9d0baa001c3dd8eb3003e31ac29d82ef0f5a05bc1c0412d81f60f643dc87b70f763acc0518e750982189c29b83f1080622344778801025a3ad42888c6b05de03f2288c7b70f72028c3dd8eb31cea189c1f8812d01fe3b5a096c7bb0f7a04b407d43f18f721edc73a818f01f61eec3de83b70bf20ed41d8800701962f3c0068d5d025a07b20c7c0fb0f721edc3dd8eb316aa2d5c05183b70bf20ed43fa80cb179e20d40c78e750b9a189c78780a11de24c14796418f8d1203cc41a80fb029e1ee43db87bb1d661ef41f9818f0c2a102432281ab07e23c4478380170fb6219c43f83c90796113435d8e11031219821f8c7bd031e1eec07d86150c8a10241f883f30d1203cc3dc87b716ae2d5400288350bf20ed41db87f501962f3c0bf83a301421444790802f19b609cc0388dd48a2306ac0a787b90f6e1eec75983b107463bb477980170fb6219c43f83c90796113435d85111dbe38420c7c3f10d121ee43db8b5716aa001441a85f9076a0edc3fa80cb179e1eec75980a30bea0ec421781eb1aba063c0c6862901a63c3c1eb80a100b63bc21f8c6890f721edc5ab8b55000a20d405185f9076a0edc3fa80cb179e13140b780fb029e1eec75987ad0bea179c1d19345085e0fc41f28ea10a5a34340b2810f0236038408e8cb31cae1c24755832f11da02849784d0da68a1a243dc87b716ae2d5400288350bf20ed41db87f501962f3c0a787bb1d66028c66d80f105ae23b405080711baa06746ae818f031a18a40698ef100b60f5a1f8d34501f6188c34487b70f7217e41da83b70fea032c5e7814f0f763acc5ab8e8707e2038c2918cdb00e623b67888f0f0e263c4a344c7b90f6e2d5c5aa8005106a17e41da83b70fea032c5e780fb18d6002c0048e751aba23b431181c926c234341f28e83033a4dec3444d0da6fa1a2606c80d7079e1a2428848ed8f6e1ee42fc83b5076e1fd40658bcf02de1eec759853b05de03e440188cd11e220d40048d5d0146131414487ad076207ac3128686906b1fd407d883511da2bde20485cc91db3b340a78ed9106f1ee43db85f50bde142427c8e98906b053c76c87b90f6e1eec75980a3076a0ec476b86290e26357476d81eb0a464d4a3fac17f0f721edc3dd8eb30146001c3fa8e9d106e007400d8d5d18d618a41768af702da14ec41a80fc906f1fd42ea8e9d000e1ee43db87bb1d66028c3d68bcf02de20dc3148d5d003e31ac177853b070120de3db87b9179e05bc3fa85d51d3a001c0bf87bb1d66028c3d6868711da23cc4778875100220dc57b8d5d003e3a7c6354af785da0702447c0ff00411fd600380fb07b21ee43db87bb1d66028c3d68e750982189c29b8403111e233447887f51a1a2f3a3fac0fb0b9a1ee43db8e7516aa2d5c1db85f9076a032457b87f507a52bde05187b90f6e1eec7598627029e17d42f78fc50a123a643dc87b716aa2d5c1e187f51cf117363de87bb025b185432140fb8f6e1ee42fc83b5076e03ec0658bcf0f7a1eec6d68af71c1e185c32187bd0f6e1ee42fc83b5076e03ec0658bcf1b5a2bdc3dd8e0f0c2e1914312812d014613141448eb30f5a17d42f38ed124121a1c0ce88ed1c6a23bc17185cd12164b6c74c85330e361b7c292935e9c1f1edc3dc85f9076a0edc07d80cb179e2bdc3de87bb0762078c9914dad8f6e1ee42fc83b501f62d545ab87bd0bea179c1d18dad085a4d143088ed104e619d49c284ae9b5b04b43db87b90bf20ed41db80fb01962f3c3dd8eb3014639d431388911e1e3b5c0508ef091231ef43dd925e825b1ee43db8b5516ae04b47bc8cda825b1ee43db8b5516ae4db43dc87b71b5a32cc02080a30bf20ed41db80fb01962f3c26282890bce12bc0968e868ff31fe443a88909b5b1ee43db8b5516ae) (q (ReplayFast.packedGroup 6 0x4d549ad5237890e48dc21d42b7a6ee071c15b81a5034e0dcc1dc535f82a602529aac31526a94d6e35687710ede1e843c083b8a6b3134c065535586360ee29a9c54f01b94d4615a8190a69f1e7c33a534d8c3a096c0e181a488ef11dc9c35349814201329a0c2a10db14cd61fd83e0a5834b041f653339e8221ca998c1bd03054c960d5818284fb09f4792531584de0692989c1a9034e09040d581f724ab49540c1477f8d5a1dfc3b75311848219fc33c52fd84de3ab297bc2fb077148be917843aa5eb1f1c979c18325e307dc977c1ab04820692975c02d25cf0eec00252dd87764a4a96dc71325af3a7447e86eca5ab0ef430d929c90630d9441852d3919624c2968c3bd259b05e498252c188fe10ea95bc43b255f0fcc22683d2a53b05e4949c6ad0c1d49ee0168135024d3b861de93049dbf1e343754ea58cfa154c7524e67890e0f8a68cc13501bd24a6342933d118d24761b192ae923705ac95d4911825a21da2e6c16d0b99243e19a929c90a71ec442949098f66399a2edc5350bb523fe96e92d091eb05ac93d48ef90523b7a07ec53501f923b63da891a91bf1ecc68c43d787760f5a3fac4bb0fe91eb60b687ac906b15fc41a48dd8f6223b2325c7b30c9523363dd92f291830be494948678f763b8238ec7b30e391c6e3d9871a825f05ac09747938f5e1e4a3cac7af0f291e3e3d7878e8f231ebc3c840ab82de02aa38cc7b30e3102c60b780b0815b05bc05646838f6a1a0a340c7b50d0103de0b680f681f305b407c40f582da03d23bbc7b10eed1dee3d8877a8eeb1ec43ba47798f621de2342c7b50d09206646688188fcb219c3f247db90ce1f6a3f1c8c10fc51f6646087d8915323bc45448a391de228a427c8ef109d212647788489173242445c48b5921222d242dc90910b522fe48e88be913f247444f4861923a218245ec92911791f8647f87e091b3244446f47d792221f5a467c90f11e9232648788dc8c03236430045df919e177a463c8c90bbd231646385de918723142ef48719186177a1ccc871073121be43783989c3f1ef40968e1ea5430eec913414b82d2052a0a6c169029902be0b780ae82a305a40a84c6b8b7231aa369c7b90da54a5e3dd92a09c1f05dc7074b4d82ee2d322eac3370ba939560b78e54826315f409852878f6a4cd2930c3bb25a9497e2a292daa4a305cc97b523982e24bd291ac4cf25ad487e17c9296819b05dc06640c782ee031a062c1770189032e0bb80ca87a70eec1e940c982ee03220a3c173028d111e1df8446840705f410152178ca210f2901c7b524050f461dd83d087df0ef41f743eb877a0faa1f6c3bd07d911161df8444834b05ec0d24449877e112239bc7bb0e6d069e0bd81a6835305ec0d441a382f6068a39ac7bb0e691cce3dd87328e631eec398472f8f761cba0c6c1790319062e0bc818a832305e40c8416582e20592103c17d040d08260be8208840b05f410247ab8f6e1eaa3c5c7b90f153c460178f10885705dc215520987764d427f5c34d256d3f9e01e844a9f8b18749044833921220ca439c3990bbe4b04439486990d20e6243ac39910ea21ca7d9c153012d3e7630d84ab25d93e2601580b300d13de60d981989d5b00cc7564f558d4e1aa48f04f2d8c9a144c2ac92389e5705f49a64f21a68a04b43de87bb0c8a4d3c9ac484d9252213278fd21d103d207640e818291a323443004f13806a098404e414f82fa00d40a749178aa6490a44dc755122e226a788c17d045e081a785c5d307c13c1e91a843e8f97220448787ca9df30fe4483c90707bd3bb62e983c88dff03a437f80ea9d7b0c741f8c7b90f6e0fc2444c153261d20a6414888891a71ee43db85690d5e1da2444c12d24123d9a414cf9d0bf21edc09687bd0cea179c33b8269095e3c7c75e8fb70f6e04b43de867508fe19dc120888904d220a448888d31dda1a7477a87bd0f72179c32d860118d61d0277ac12d0f6e1ef433b87b924b93b661fc888389f20f2a414c7bb0f6e220c41483e31db2066a444c12d241222247b34ef387f20f12444c7b7025a1ef433a8677048211fc4448f9d1de304b493048899f3a3ecc28988889d7b1ee43db831d1d7a1db2776c12d0f761edc3838705057e142c74f4889825a1edc3de8677048219d423f83e31f522224460882f032e06cc9298f3e8fdb219c3f647eb91821faa76fcf891f220fe47c24edb8e261bb245dc8a911de22ea76cc50b057e1c22766c1b9033124061f186ed110e23964728900922b239448a4ebd8ad23c7a75dc1ab249d3aa67e985131fcd3a8e0c3881d8c024c5440e40a38f761edc0518ea90c52354a723c7bd0f72028c751873f1c8d3ade90588789d6b4c5c1e64e7988a60f32489d217122536ae3de87bb0f7239e26adc83d07c51d2e3dd87b7014636ac6ad862b1ce51d0e0a980f081f71d0c3a580fa91af235c300412d825a3ace303860500093abe92881989ab71eec3db8dab1ab53ab60a9809c9d57082c32e4ea588fe10fa74fd2670335236e46d86009d3b234c3004e858a160f8a73ccead1aaa18b47364e518e9a1d1407d4e118c0a0f4a221c651250d04b6096806f1cf21ef43dc8e5108863842096ce85006e00cc0968f2a9d0b3a1409687bd0f72110c785412d9cf210c40968e509d0b04b473c8e109d070fe41e44e79806a17e401e87bd0f721edc2f3861b095e) (ReplayFast.packedGroup 6 0x486a688c31d1e21244607d8fa483ff07fc32786a91da209043de87b927d21972469c44d041620269cd843a8147234c051478f9da204b43de87b7076a0e8c13984ab0ce907fe768878f02fa20a46ed81ff0e19028e4048e510145234e3de87bb0f72234c728873d1c9e394c3148d1691a71ee472388d30c52354439f8d1091a71eec3dc8ea70e7e39223c7cf930d4a04b43de87b70cea11fc07d8f8d0c9a1cee90a88970ab210fa38bc7bd0f724cda350c0fb0f7a1ee42fc85ef08fa196a2abc7b90f6e38e4735873f1cd1110609687bd0f6e11fc33a40fb8f761ee43db85f90bea496422089111052507421280fb0aae1ce43508e3b0c9e3e447c987131ce21cec739455781f63e642fa85f924b22444a0e842508821acc2f785e70aae1c5c28485251d5250dc72e47178aae03ec768891110523f940c985f50bf24964a0e842508821acc3de87bb0f6e17bc2f385090a4a234c72e8e651cc2397c2d687130e2e18a43c78d1f125a067442d8e1906c60b22469c44109f23e622abc0fb1da224444148fe51f32507422086b324b21ef43dd87b70bea17bc2f385570a1214944698fd31fae13e43898e911d2e3a2c31586e91a86389c0e3920091a749642208911283a3e6407d8e1f094a179c2fa85250bde1acc284847f08623b4412087bd0f721edc1fc83f51e1e3aa4a1b8e8f1d1a3a241f18681110a221c47387e9115a22f403f944d0b6a15ec2ad40fb922220a4a0e925911a63eb407d8e3b91de193c7e540fb922220a41d583a311a60c847d685f50bf24964a0e84250f721edca0f80fb1c7a1cec71d541f922220a44698fb69fcb04b43de87b7076a0e8c13984a50ce93eb62208fad1fc9234e1d583a311a53eb63598fac91a70fc4469831e8d4311043508fe5a4b22444a0e8ed104821ef43dc865b0cba1134105941e9ceb0fe473a4f99a4b23e627eac64f03ed244609687bd0f6e127433a4441888224427e3c1ab0e83082c0c144419c3e110424e8828888312743dc87bd0cb6110439c83ab07463f5419087411bb6113434e820b24b23b44120941d283d24461df87bd0f723f1c6ed865b08de24447db4fd58f721ef432d846f1bb60efc09683b50756511c307817d047d244609683b507561ab494e8911047d3f1e92c8fc7025a1ef43dc87b70cea11fc24e941d1faa3f941fc83df110248b432d92591f8e513e22683c890d73b443de87b924ba21aa76dc69f1db5513635184f909e1512e117802f0409512623f9244a88f05e43075255841649540fc485385d2214aa22d3291185510e9438e6f1ca95106279943fa62e0f2a912d225107d50f69e58634a87700e418e8208a87311042b5543789f23f92a1ac52325d950ce328920ea63f4c7c0c154319d3a236431a526b81ce026a72bd26b08751f263de87b91cae1f22a17d33d125d1f263de87b9076a0eac0bc87c8a85b071c0d2542b8ffe2042a14c44d241d3f663de87b90cb61974226820b03ee1ee43db883f243248f490a92170d3a154c3b44fcb9fb23f2c1fc8fe8a84f142c9d3542587f24d0aa11c03108de111aa10c12b01ad507e41492150c02486498d81f71f0a23bc1e4541da4b220a409687bd0f761ee42fc85f5076a0eac321865d0cb61914213846f03ba08fa40ec21110394e3e9c781969daf0fe476b4eed8ba60f7a76bceed07bd3b1ea0e8ed703663b1aa0ec1b1037a3dda768c12d1da1506e17b8734871f05bc46388c50f9a1ffc057838f1021506606480c70532009aa0bc14706920372a0ac5970686051aa09c37902c950462a2853d07d1503e1f98646a81b0dcca05c2f505b1502604e8097280f0a3c06654058a260f8aa01c7e51139500699492c89d77092c75d53ff80ea02ba9fec6410db14fee1b7831ea7f3184430753f788fe0f8a9fac33f063d4fce05a81eaa7e30d1c14583b8a7df186c1f64f5f84da3d7a9f6c7130c694fae2a99216a68f05e49a3522ba456063275dcebb031a4fa61059210a7cf48543008897107a20829ebc61727ad4f962a18524a7c742fc1fd9006a7c303fc06e53df8cfe18ca9eec48708754f6e07f8022a7b3144c1f053d783920692956d2ad0f294f5644b843ca7a70be40f553d1855e4da2158c2b126d14f3e2698e0ea79b077420a8646a7970fcc28583eea7374e6c44e53c98c2a0fb29e3c41f259d4f1624b9396a7870bdc39953c1892e10341f652b787e606ac9a14821890e4ada3e1c7c310414ade95b83dea77f113490b53bd8a160f829ddc24b20014b061f992c0a773191c32193b786021cca9dac1e10e654ece26a854508494ec60d98ffaa75f49249ca5367a42a180444b931b26cd4eb627283cca5ef00b409a927b0246036406f8315063605c497b53ab87e60fb29d4c6172751356e30084871ab54ea60e882cb034d4e9e41e83e0a74b185c12d93a3839a06929d0c12302e604f42fe539f87924e7602687e510fd4e6e3e381f6a733102c9675397880a0fb29cac1b103054e4e40c8398a7230fcc27992cea71f48340fb4865861a053440c8864a71b092c0cd538b85860b0443953899152231a9c1cd1507c14e062a08732a6ff0c1c090537d8776183a9bdc0ff004d4de616c82f501d54dde12581b9249d4dd690a824b243207da9b9c1b1249d4dae1fc83e0a6cf0f34272843ca6cb092c0fb52d3a5a61e529b1c3fd07c14d8638986c0a6b7)))) (q (q (ReplayFast.packedGroup 6 0x4612a1bc5c328250eae11383ab286e515c0c8545d84820812a2bc33f28ad516e30d8678a8b30c740935457851a0c9aa2ac19105f20632a29c1d926d151461ff83c8a86f089c1d582f9032150d60508014a83f071c9d7541d8c3a09bc0d453f1a38e0fec8de53e98b260ee29d7c18d068e4da29d0c52301dd4e6e01e8446a6b71c1c38785410e6d4d563ed887ea68b028483b533f87f60f2299bc2ff01d14c7631181a8a5f73e3431a4fe9806a098430e8fe9029d4bde104834104094b86129829b03494b7e1318204a5b3074c0d252bb8c3a19f2938c53f179d49be01c831d02514966131943a9fcb188c7f25253845a484618982069fcb06947f28208a40f119420383b8a40300f431185571fd306947f2c20506d60bcc7e94fdd84123f4c1024fd784c618747ec8fd706de48e410281a9034a0b2c7e94fd784c618747ec8f8304120dd47eb4fd98b8e172433e4fd7807205927e9c29306820c9a7e5c3e5095d3f160bb8175038e00827dfc17702e23ef613080949f6f187ca1a4fad889a0f327d4d3af104d3e9640f93949f330d2c32986d3270d3e5632e865f06963e4e2cc878a9f230fe431983df1f1b20f44704f858c460fb27c1c2630c3a06a27bdc5bf07713dde30c87990e093db602680150fae1f7a7b3d20b243a0f8437281988e970334063828f0e953d6e33a808b0ced3d4e37c93c29e9b150439a4f498c224a4a433c30110cd3d0e1ab82dd25913cfe2c480491e6f029465787789e670a0c3424f218b820ddc38087aa8a2305f42884f0f88ce111a642cc85008a01245d44c85990a011c5bf4ef5853a0332778c53f0a9a03ba768c14101ad3b1e99f80f89d7b170c91c4ea98a9e1cda753c6050c893a5e30386449d231abc93f4e8f84c6512a746c47907a53a2e0178e73840a0db41034e718d161844735837b0ce939ae308868b0cf139a60358067052a032a730c68b0cbd39760e88e57859a069a051c0a327e1394e05192f6856f028c15b4e5181464d6a727c0a3274139260519354979f028c5e7488d81462232661c0a31985391e05192d89183028c46045fd81464b7a1dcc0a30bf90c9e05183b8864b0c941cd83269c7b041c4484e3b8446081271cc0a3040a06940d4822305e60ee270fc44d122711fc22348f9a63623e23a9c9130ea5376e98e83ca9b5711fc1ef4d598b6a0da49704d4386d21e52687c5b506d221ca57bc6af10ed2446955879491df01cc038880891a7182c3b4811f0ed52246059802290fb0c74103486b814a3954414c7cd1019202e2ac923a900f06e40cb47f987e60f7a3e4c0331f651ef635286008f77148c16c47b9835619123dbc02f00d11e3e3fc84028e9f114c907474b806a0812350d31b079517e6016813500d517d601e82068aaf00f41044439806211a422343b581a603aa1d8c44d1cad0eae113818c8747071c01341fd83fa201a187c16b0672012495d41fd8fa60532096c8cf11a103ee28392ce8147244405185f51f05028e7e28f6701460fcc07d8e1f08fe10e49298fc507560ed41d881e525f6113476884ab240e0ef4096860f0d3a3cfc3de87b90cba07f41d1874b0bea06cc9078d0f0c9a0cc41ae830f10be218448c892b0ef2172c3ca44398bea0eac7c8855701f6387c25583ab0bea3e447e28f7724a60ed41d881e51ea611fc76882410f7a1ee497d865d089a1d3c21c88952416065c4058ec68beb387c23f86a08883110432e45ef8366065a1d1c3f30f761ee46d5862b0c4e356207dc3a301f6387a2f3c1c703191106105844d101103ee07d85f90bce21f425743a390520eac0518ed104821ef43dc83b5074609cc70f92fb0cba11fc048844d0416202447783bb0f9200121d5c0a307e62242051ced1025a1ef43dd87b90bea0ed41d583a30882028c57b86431052107c3e4865d0cb611e411f934504e6387c04892e88147028c7d4443981f63f7421d84390c9a154c4358fe88883110405185570bde3e4407d8fdd0d43194476882410f7a1ee432e88d30cb517be7688241025a1ef43dd87b90bf217d43228643035617bc790842703ba387c97d865d08fe113410586a126863ccc7788f488d433c847de8ef11ed917be97d844d0aae1e3c9a287bd025a1eec32281ab01f61ee4350865d04161edc2f793430ca23d323dbcfbf0ca23e12350d2fb089a1eec3de812d0c8a3b442ab878f033a4d143dc86a11f0a3d0c75593128d431eec3de812d0c8a1e3c9a281ab0f723aac35047178d3e1802350ced1048217bc93781f68bdf4d0c79b455781f61ef43dc85f90bde376c32d81ff845e11f2051c0a30d4203ec0ff855710d6189471c9253076a0ec47e281e48d433bd405145578bde179c2b58ebd0ad90fc6328921081470eac1d180a3064203ec1da83b107560e8c7d28d432519028e0ff83f11f6e028c07d8ed10f761edc2f785e71c3e1a843c7819d0ad61c247d2855907ca155a350ce1f03fe0fc47db80a30c4a03ec76885f90bce0ed41d884af04de02440f281790e2e4b9c35040a387e203ec2f785e70ad6028a71cc0a31f6d07fe0ff8e390bde03ec2f3886b0ada00e4414817d0e1938e648881ff1a863e0a0ffc91103fe3b4412087bd0f72387c23f8ddb0cb6082c2268e391f2a202632888089c73082c768824124a63f147ad8f7b1c4f06cc0c18d51a4e2065a6a1ced1048219447ec4d178ca2) (q (ReplayFast.packedGroup 6 0x55e2ae6c40f0045572e07f810101ca069c0d4828d03d93dee22594ed1ef557261659337034d571e1b681a8ab8b1e643b455c3839e069aae0c4970d1a516aadfc17502e6035aadec2d7034d56ee14780caab7321fc1e65211805e4842adbc23d046a0c9aadac1430a1156ce8618651217956c63cc8706ab5f098c0d255ad87f60f2aad5c4110a320fbaad4c5090a92035aad3c58b0b261122ad2c10b004d568e2a3872eab43194421f559f8fb6238aacec031092a118c223559b81e6005a2e9c3cb0ba64f62accc1b1272a065ca2ec20b28b9565e24e844729fa112aacac7111eed564e20a83eeab23148c1f7558f863a1dc2ac6c1850d7618d2ac5ceb70795562610585f8ab0f180498d958589c20f2aac1c44d0bf156061fc943ea7ab4f5443d557f857e49f2abec3fb0362376a908c22b242155ee120867caaf311b41dc55778ade54baabad27108950fa62a183e8aae70a4413955638442095c102555f8ca23aea687c7af1a1d24763d7891c8ae715cc101486d82da21b293bc16f24ed24a60b789289ab305a46ac430f8b0e0c3a727c02d1c9d55561ab955484370a0410d554f82de553a1d1cfc507453d0e1958f42a8cb0eeca325207880a481a7f2cfe52639518ea318446a6c31a7c9b045cd8f661732484c16d121154b63089562a94f0a24a964f3f85e6529a3a5d5050e950cee19d8f3ea403480498e4e0d8f623832aadc6cf2abd5476180955aaa37184ca8e54bb8c26546a0f4c5892975079e0f483ad03cd3fa67f4941c9cbb184c72e4fbf806a3efa7ebc1711fad3ef601a8fbca4fb1abc93e4f778d5e3dda95dc26325753d7e30e8f5eaae3194421d53cd8c2a4f329e0c61b278123762c488dc919b0c0446654c9806e5322ab7c62325d952ae30a94aaa9c30df4a70556d8c460fbaa3ccfc528f1219e2a588669d530c0c75443d587760f527a9c5411ea53bd626c8ef490fb00e443e4f679ece18d2ab5c3ff079555a626680c8aacf00f42245565877a05ec311860eaac71a2c322552d898a02b4737952c8ae7081401a8ebc8ae315cc2f085709d7b03fc9b88ebd01d1558631082d70351557e1a582fd0f1617ac39b555d851609caaadc547119955661a2875f0f15555e11d818caaab0cac16e886eaaa70a341b9819d04e5554622f83d30992111a10dc0470435553e196828110e9553640884fd25661ff2aa5cbcd102121b629d82ef10d95526262952caa8f16243bd52778512131493b457b8af61dd2aa2c2290405550e0188448aa83194c33a553f8c42183aa9ec6730ed954ee34593f92a6a1d5c32d54ef8f3253baa9cc61126f954de3ab937ca9ff00d4a7f55358d16184433b55338c32319aa98c4a5089554be0b88173024a3c6aa96c2890d0954ae99e8684aa5332bc0524929851213144945527806211bc22455258d523a8aa91c17102ee0252a90c1dd0319547e2d481fcaa3b1c7c321551b8e3e1912a12c1b328495466243951784962022a8ac3992a27203c1c25511a6521de26a1c5b51a85543e29a80f8858f21a442c82c68eff16343bf550d8422060aa3ad4f928e93dce303860525fd3b561fc93829d873dcc76a81b31d853dce0d881bd1ee5542e13081a4aa1316440a35507804e032aa82c2950199540e2a48508aa03119c22454ff84d20822a7ed30b24e24fbaa7dc2d7283953e61f784c925d953de70784cd29eb136433d54f3869e53c6145823ea9df1abc3b854ed8892131c22554eb8d5a1df43b754e991b2207aa73c23b295e11e47ccc65f1f32198aa72c40b07dd538e27980dea9c317243d554df84ca09541934bcb8bc617949768bcb07d5537620392cea9b7184c9be54d98c2a102432354d78c821092a6ac17702e6019a3ddc3af02e20e840ba80e90f7603aaa69c7992619534615f80eca99f18741318678a99b05dc0ba8022a9970fcc0d58648a99305dc0b8849f012d531e1f980229aa306c46a89394a98b0feca61c1b12685530638f86d6a97f3e1c1fd8ec8a47f485c328923e83fb07f41c254bd8b6a0da40a854bb867a1ddaa5cc7ff01f13ae60bb8175035600240148eb89d9f0ffc1fc8ecea96f0bd40d354b585f20bc40d354b3868e0d2c33154b187fe1c4c1e5948d0c6952be11d8190a95b162c2db856ca95710541f654a98042009c26b8e0ea73f114c9cf54a785e24da2a52c027004214fc26b83b8a947000c14c828d01311fce40887f3015d52861de83bf0b7e12bc2f98524a93f0eec1de85eb0bda1092a4ec3bd293714fc2925499877a0efc26484aea92f0eec1de85e50bc61092a4ac44f08a22312708c4691c21524e2a2853d07dd524611c8233064d523e1188237064d1b4e1a586d2a91b4c6c470548b806e127c22353158c3a4c52a44c77d0ed5521e30b8646a90b0f5c36e54838c424a62a40c4a5088d51fe2a0872ea8fb0b440d443a38c3a071c2f3942d269a4da413683a3014551ee26b80caa8f3071c30b93d726d2179ca3bc1a706e60bc405143a387460bec9b443a380422d341d15475885e0fbaa39c37d28e317240b2546f899a03321d5c227075551b6114865e9d17184c57b43ab840a081c74583aaa8d70dec1b8855687ab152c2a383d4a8d31714a33c3770f55519644685bf07aa14f41dc5463a70e11241e985450b72162c26483b8a8c34e6c7f383ed25da49c62db9270a8bf114c1e454578ab2) (ReplayFast.packedGroup 6 0x43ce87d855921e55c36ad3970cae4b00f4102572385f603a2b8cc1c32e315c76195971cae4316740a3485d90ba24cab8fc59d2896051ab8ec2e510d15c6e14e80c8ae33087c0c6571786e60a4419357158a961cbab89c6ad0db61b542a582fd0e694d3e30d84a7269d5c46345970f8cbe196c1a785950f155c3629e8f7aae17162c29e85b707715c2626a865eae0f181c34b8646ae0b4a7c3235703899a0fb2b80c17b22e15bfe2a087212de55bf69a986d8adf7114c21e56f989aa196ab7bc1430b3d5bd6324864305364b2ab79c72d0a9e03bc07596f186ea0b623a8c5590c9a1d42b77c2f105ee1b5ab76c3252dd70c841b78122add304d409156e78b821dc2b72c68b0ce95b8e30382f905fa19229f4d2cf07a614f49f453b98c0e4ee2b70c1210b7a049ab6fc2d50e0d5b760bd8004ab1f563cb1956a185764da224fc49f2c654d6609a9358906316cc418491d8b5a2472935c61b24d559ee01d967aabcf14f4af349298f6a24a293bc7b524ed35663d78d58829f00d40a7548382f6520a8d6c17b23591efe3d887beac0300bcb005563805e558ab28c03b2ca158ce01d9632ab5700e4b5055938c2a56aaac8c6152b253fa630f95909f7f3efc7f456db81660092b6cc03b007a43b2a45c3bf006e522a1f4c54d07d15b5e3fb80acadab04d409056d385f60af2b68c55302513f1e7e38f88ad9f159422556cd877e4e160be9384ad970ef491356c984c618740d256c782f2319ab62c257064d5b0e3569564accb3efc01a9664ad830d0418f56bf800621dab5ec77d0ed15aee1ff81bd2869522ea45860700095ae61149346a617127498556b7877e185c0bd9292ad6b185c0e981a6829f185c0a74227805e089a8b0d1610ca244f2b59c1dd26d15ac601a8206a91700dc24f948aad5f05ec634c3bf18d1530635594c0ad5b1df433156ab8d16190a71ec4231c7958b677a8098aa171df41178662a81f487490583df281e065a0a7cfbf04c2053ca858205063207447e9562b87f258ac41e931b2c595aa61058662abbb0a84aee56a783c20c1294cc613253154fe362865ca8ef14f438546a187f21a84b1551ef8c2e51da8d6c6ab2a7d46a68d491ef0ca246b28d4c64f0c9a46a2b52d26928b9563eac7943aad471df432d56a1845a5a7e1888206ad3b0a64065569b89ae10bab4cc68b0c8d5a2e36b94532d15503e0d5940ead2f0bcc16c56958d5a21dab49c02700460a640f25691845e599e237865ea4d749ac3459666ad1f1da43b78371063d5a363be86daad17151c39a5689848239aab43c75f0cc55a160d58198ad0715b4a97568183920632b3fc22925bd59f6224952f08d60ee2484c53b1211595630f9654acf7124c24d83b908d6157c22456798356555ab3bc8b70a2d55de1d085f107520c8cabb567584160904713548b87da522c976567389ee13d443953418e224d02b38c22526a1507e7e2941e9fcb098c7f254c98d565322b37c7972aeb05443e8c7d11265532638f86d8a917532424f957529154e3e15d938f268d59b623f8fb6a71f4da410581ab271d59ae38f8704a83f507ca1681c70bce069c9b4828b06e652d41935669895652aaa3bd3d703924da4a3b818c875752d405142278756089caf25667895609bca2d566584c23f927a6c2fd1e99598e1f9944eacc3444cb2fc6a522290ade2f3942d05160adab2ec6a723a53e762918f9cab87082c1c0533b8596570a201c71b2676100aafec4732bf9596e41192c1a63648f496083c8acb315a4a935657849617bab2ac51d094e4bb2b29ccaf11b959462b48448a8bb06cca2e558f8ce615a4ac756278d524732af9c0b300cd57b6af685630aba57ca935cf9d095609bca0e93152ca2589c93556519f3a12ac137941d262a49ac00e83ecabdb112caf68448ac9f09cc33c564d86e609cab25c29d05360092783c4871e0e399ab24c3190411591e0e993149b5736ac9224e8588fe3a12b22c1b32a19590e29f8026ac830844989563f85ae4c4a45ec8bd0ef158d6b1a88d0ac7b0a64ab4563b80422d34013532f900a24920dfc1bf265e23ca45ec919117a156ab1cc2632ac14a1694283deac6f16ec2b75635a45a3a0ab19c569089558c63eb8016ac5f0fec7764913889a244c1ef562d87be387c741562b8366208c417945d830651742f7562983520bcc0d2562785325862b12c0b30041588e0598064ac43071c98a561f8d46475a99fc51b1eed3bb6776933eac3b0fe4813561b85f20792b0cc1a503520bcc0f65617a29206e4895558d837a5632b0ac6a72381584e1fd83deac230ffc0de9342ac1f008c95b8020ac1b1aa4865560b89f20e02b04c6a32295581e35190c6ac0b0fec4835603851e0c9a914c241245158061108206abff113475a55fd88f60ee2afdc3f308fe3e12afcc3f30a1655b2afbd4a70c6557d609a80d8abe700c423183b90926111aaf8c3cd11f21b02af7c5ed0b2639a2af6c49b08c54d66032935900d557ae15e95e986920362af3c5430a7e036402880229bb70ffc6ed5317a62e55aa6edc1bd1bb557960b9817700c9573e1a483472b9e0e9c1a4834701960192af1c7d9104557862dc856eabbf0cfc15e55dd83560612aedc2fb01b1343e0b48d0eabb3050c06c55d788e6030403455d588f6050c03555d385a6574613681a8ab9f01ac2698064aaf30dac193446388c6))) (q (ReplayFast.packedGroup 6 0x7bc08b84d702ce03241d3828f17aa07c45eb811b2515059e0b5816d02de02345ac896f12e205a45e88115000a0dd49828055006205945ed85bd0b8e2f8c5ee84331e4d045e0b6816b011a25bc4b8816917a2070408a80e717c200140b78b5903de2f6401382992aa62f540f88bd7247217942de85c701922f8c5ee83eb00aa00c41ed8bdb08663f3208ac16b02da02344b7816f16b205a45e8897101020012046c11506ea045c046834902ce0bc41938847017224dc0878b5d052a07040f7974312ea05b42f3493782ca17840a3484792ea04541a4816d02de07040f7974306ea059c178832716d25cfc4c5408d92ea04540e0816d02de26045ad817b108e0d0c5b28b87126e02325c3cb65108e0d0c5c34b65908e0d0c1d3898112ea045c08a8375038207bc0b6816f16ca554c4c580c90bca179c5c7c10f02c92d964ba81172c752d6e4ba8117022a2d945ad8b65130225d408a81c102da05bc1a18b87126e24d4046c98b011a00125c3c98112ea04540e0816d010e02042f34b65930225d408b81c103de05b40b78847074e0d0c1a8964d13165c6c06484d30cc1211e08a8b65130225d408b8375038205b40b388472e5a0c9c0878219071a0a3c5b4c28d00412d964ba8117022a0eb41d282f32c762d6e0a9972c8bcf08641c6c38d0bce00124c5cb6116be07c45b2498192ea045c08a8375038207bc0b3834d2e7e0eb479f823e92eb038408a4117822a03840b6816f022e02cc0158937126a001208bc11506ea059c08b805d017e017c4ba832706a2198a4bac1c103de045408b80bf2e86014402e837502da08644ba8005071a0b2c1394975a40a179e4bd81f112fd0e364be81f1130108664c4898b0009045e08a8375038207bc0b6816702de08640108b5f05e6554c5b081f116ca04442fe947302ca0a6c2e3867a822b05b407f8169022a0e3401685e6822b05b40b480ff170e3cfc0b78b5b022a2f9c14a8167069a0c9c1bb8b5d12ea25cc1c692ff29ed04560b4816d01fe25d44b9838d038207bc5c7811517da045c5b44b8f84162e1c0e08f3f02de05a40b680ff16b625d44b9838d02ce062c1a48b5d17d207c408a8bec970f0e3409b8b86822f045caa94b87871a03fc0b4816d12ea25cc08a81c1071a03fc0b4816d03de2e1c5c48be702de2d6c4ba897302ce2fb40f88be916ba0bcc5c78bef169a045e08b930e971f0fcc0134b89869a08fa5c3c16f02d205b407f8b5b03820a541478be717d207c45f6838d02d205b407f897512e604525aec3732c0527a6269847c90670a5411f4117822e00121c6c0ff071a05a40b685e792ea25cc002438d8bce07040b6816702de05a4015838d01fe2d6c05c808317d207c45f683432af220ca156c91f25360ab21c6c5e7005607040b6816f02d227a45ad8b85069a0e324f4c5e7006e00ac0e081ef02da059c0b480b9010a27a41a68feb047e49440a38f3f0b3a17f419383770eda2e1c5f98bf117ea2fdc5f6874516b92e1e00c80cf26d127a60b4816d01fe2f9a2f3c0ff0bcd0e464f389e900090e360f7816f02d254240a380cf01a22e442ce8b87171e2e4c1c6928b17110e3635e85d907220e343a28777123e4a6c15545e782da05bc0b48b5b0bce2dd61a6805d16e217b40a345e782de05a40b68b5b038207bc0b38be716ea2fb40f88be92aa60dcc147827317ca2fac19383490bcd2fae0b4816d17ce0bc42f3c5e717d6060478a4b75838207bcba04b7386860c7a5b8c05d1c1d2da60f88be883833df407f81c1007200bc01a8b7316d205a40b6816f16b65c6c5b894190bda134c0a3834d06a219825b8c16902da05bc5ad971b003a2d34a5483a7028e166c2ce866096d32dcc7be81c1006a00bc01c803d01fe05b40b7837528e605942f085e50b7a171ca0b8147282a0e9c1a880c916ee1db40118b7116d62d943a292351fc210cc5b44b739efa070401a802f007203fc0b6816b02de05a45e88b5906ea51cc0b2971b0bca171c064828f0cf52d762198fe084330084179973e838303fc0b6816f2e9e0dd47be81c11e220824103822d0516059c19382f3043224dcba64219810e5cba0e0cf7d2e9e03fc0b381c1045a08bc11195790432211e0888833a82a037210cc16b02da3df407f89712e9907067be974f01fe05f40b6816b040a5d440e0821912e2001210cc08706ea04442fe816505ee0bcc2f295072a5a525c00241c181fe3df42ec839507220e340b6816b02ce05bc0038b5916be04441a185fd2af20bdc1798b6316ea2d740c08219108e212441989210382192c3148b7716e6167432987b7028d5d460be816d02de0a3c49b8004a6574cac38e574f82da03fc0b489752e9a3df2b8dc4d92e355d360be8004ae97087cba4c1d503195d1e1ba9696ae7f0d3419382932e7d5d1614a818cae870444ba0c34325155cfe14a8020ae7b188ca0f4f9181fe035a42bc1b307f23b5c7c883df120e12f4440888b2492232493481850c6a06640cb833305c61aec155973910ad5cee2738e9cae734cf4476557985e255e2b9bc77d29d61dac2dd858b0ad95cd6136947cae671f6498d8017079603ccb98c4f301b95cbe07f94a8ae5b035c06e8597028d5cae30a860eae53105c32357278b1616ec1dc5273836249cab62c25b039a068a88cc2672d89445e88c8559222d43ee30e92e10ced438e875855921c5) (q (ReplayFast.packedGroup 6 0xcc3814b8d8066048a4abc61d288d1c0e0fa8ae10f8a07fa37fc65103ed1ad6105817102ea3dfc7d08f010ca203a4075850b0d6a0904aa981f71076487447e86ff1cce3e6a37fc17502e203ac28581f501d20afc7d885f7075e3becb6187331f5654b476d8fa68d6b3c040ff81f51f8a3b2c9eb8fa70d6a3e6c3118bef03491ad62fb85e90bf60f641fe84af085a1ad20fac1f5000607fc1d78171074205d407480eb05b21bfc38194469287113491f4443875e05dc1d98175035607aca63818e83eb05dc0b88443012a2fdc23f824103ea1eec1d7817307520ecc1d081751a2603a4075812102460afc28583070aa649b47ae8e9f1f0d07d622187bb1f9e3dc47c5820b02ee05c404a8bf7048211fc47f883b02e205cc0fa830702423ca247fc17102ea487490583e30336142ca68444388863ca42218f0912ae3dc4125820b02e205cc47f937f03e923fe2218f0912ae3dc412587bb1f9e0e84aae817702e205d441d921d24164e340cb82bf035623fc76980ed0a160f84007800d16c123fe0bb81750041110e4ab87bb0bd217ec25783a12aba07fc0bc844311fe1134a6a8edd08a64b9c78248ff83fe1eec1d0955d0bd217ec25789570886082c47f8553247e0c1c77b817102e6048247fc17102e61fe6091952f07520e8418f4443841605dc22184871ede092c3fc89430f891fe63289365107e48f4125848702e205cc0398c6f0ff210f4226804529aa3bba3fcc55302e205cc0918f2288871944105817102e62e343fc844310120c1c1258cc88ff331c40ba817111fe082c22694d5008a3b8c7779365049620ec90e920b0ff131c60b88173190e01c46384b8d8ca2082c0bb817102e62ecc5c68b81049609347b78ccb089a161ca6a8ee308a63dac1e983f307be221490c889703f210fc197951e999705c40b98443060e33260908f1692af1eec2f485fb095e0e84aae81ff1f163e1c77e8cc91f0e121c0bb89570f8933266e184870bd205c40b983a100e231c411d8ee5008a332432c8657199a19ec33c8eb91995370e243823b02ee2ecc0b98c870bd20e8477280451b86196432b8dc70cf619e46e28eb9867a162430c95490f5623a439c95108ff3065c3fc8eb89df717a41d485f107420c842b5952e9a2717a41d485f10742344a0ffc3b3075208fc0ff817702e6019c01685e90be215b45f84ecfa44a07da71ac24b1c4d38ce15e95be83ff07fc1d983a9047e11e47cb4e0f8bd205c40b985f10246048418e856a9a270c7cb414ae18bee17a40b88175077a03a407582d70a4907fe57096cd03fd2fde0bb8171012d07fe57083c10bf617c40ff4bf38d5e57125b6c00f16d91ad60bb81710d692b8602d83c107520ecc570823e97df0624adf4bd38496065a02dc23b00b52bb61e08ae18bee05cc2f881752b7e036415d85088d6b32fc35a8bb100ee2e2a35ac17702e238d202dc05b0d6a1134237865717a51ad61e0820b089a17a42fd85f1086211f411d822f0cae016c35a8bef15c23cd47a38aed1df612bc24388090482187433c4aed82ee05c45764ae197de01040bb81712dba2fb45708aed84de0252570c5fb078217dc2138605086217a40bb8171095e19e41208bf30c8e2fdc4f6894f15da2b8403994a697ef52fc76788091e1a121c7e84bf3835606749a194bf0ca24c4a5f8c5f70bd205c41d485fb074254bc727831e97df05ec38646b58be217ec1e0843108fa195c32c822f0476082c22685e907422fccaae8bf108fe12bc30d86b51e623cd4a8b8efa8d6b082c1d783a907660e845f781e30d6a3d7476494c307fe0fcc3238f8e8d6b19442219571060e224ca979249245a154c0c383cd248613cc150869d0d6a1b6c7d54bf1878217dc1d785fb1cd619e430186190c361cd421294cd17ee2fc43288d1303f20c1ca978553242e48cc91d889309e6492491686d5030e0f2435a8ecf1fc5344e41f883924324c6c924921507920f340c386b51d9e13cc15086d91fc52fde7988f351df654647a34bf38be217ec1e0843108fa016c0bb8171012e11342fd85f1078210c423e823b045e016c105847f0956548c12088091e6a2fbc5f8c3af07520ecc1d08ec91eba52fca614bef84162fb25e9c20b1e962fb47a58bd302f61c3476983c10bee17ec2138fcf07f64d0c0d581bd290e3f6a5f6c17702ea583a5e9ced31e960ebc1d981e31ee2530c1f983ff07f63f6c5e98fce97d7040c28080d897d313fc28183b891f323e49b04be786022f8e14981ea97c3151c9a94bdd970e06a41bc832697b70754ba2802897b30fe45dc4bd788a648ca5e9c6150c8d2f462a480ec97274da47e981909723152c9e14b87834e0a340d44b65a70e10925adc53f23fd262e14c80cc9303062436d49758a7a16541dc497186ea03ba49bc34b0f15249e68987aa917f1d6c3d548478eb653823c7c2dd055517462d6873f0f26249c3bb455b8a6e0034316878f015d124626383eb88fa166432e41c18772153c7bb4167a236156488e411d877e38ca08dc4330af2230c08bc8bf0ab504561ed8490811b17741ca83870ba21a1ca17879480a703fc046811502d605b40b48bd101ce2f841ba896f02de2d644b88005022e2f4c14a8053019255a45a685e509a62f741f58bd902ca2f6c1ed803b023a3f342198be2822f05b40b5808d12de25c40b48bd103820454002816f16b2) (ReplayFast.packedGroup 6 0xf4c2638ccc99930ef40bc952103ba4dbc1f3c41500490e361d282f92e5901ee29e852480a305242e38089099a51cc0b2941307360e741cf837506de032c064937101fe01ec00180510062579c06b80d9295a12bc1dc89750a0a148c1f3876d057a1ac4a23407b899a032c064807b077a1f1471c407b899a0324065850b01fe11fc04f84af077e5b3466496dd000a1f1465d80d901ba2dc40a18e47057a2eac2a086b303ca01ec312838d0432237c569438d9c920e340f888df14a538e607f8e390286035c06c8505057939264bf88df14e93326664844900be036203dd0ff07c622143f4807b214538e607f85190e1a0ee4303840f2e065732719c6a31cce2204443921d245a22b474e83cd086e5132707d267032d371626484d529a52b7656d8add0c1d370eace855d0771344e19f8326875706e4a58405b80b60eaa5aec05b16b933ce02d9118999b016c9f44be980b62fa24bac05b12e9332e02d97169993016cb864cc380b63dea0e0c05b038132f602d97269977016cb854cb980b655e25c9c05b17252f7602d8bdc9923016cb9f4c8780b657f2642c05b23dd320e02d8fe498df016cb3d42b780b60ada5f8c05b2bd9118e02d846297df016cacb4bed80b656da5e7c05b29f92ece02d948e975f016ca484bab80b652925d3c05b29bd2e5e02d9270972b016c7ee4b8d80b63f4a5c2c05b28c92e0e02d920696fb016ca304b6180b64802576c05b28c52b8602d8e388147016c05148ff80b63942477c05b1c91230602d8bce911b016c44647f980b6330a3e1c05b25f11eee02d88c08773016c1dc432780b60c9a35ac4f9246517ee20285f788be0f4a2f8c467270d17a601b953088870184a8243c784660a6c0c643b38066056ca0443af8a2648da1d4c55908790e8610596ac867300dca40424f84221f0ca8641ff88a6485a0fec66f0cbd07d61fd83c683932274ab841a1845206320bbc17d2a7105d60d89265033105c60d8818480b7016cb66817082e70ef4288417180b62fbc78d405b80b605c45f88ee882e3016ca9783a9074205d418f817102e62e320bacf010be2068457681f500b60ebc0bb817102e60ea41d983a10bee09cc0f181751eba3b2479a81b101422e7c5bd8b83172e2e542be83390b52093c0fe4175876606841d785f10bee078c1d082730886072457681f500b654bc183817702ea07fc7988ec111fe092c0508f47172e2d840078b7d08122ec20ffc65102ee05c40b9821103f220fc41c87e3249207fc762824b174e32e4641804511dd07fe10885e902ee05c42fd817501422b849a49331170a2d7c5ca8077049611340ff8f75001e12bc2048c6e8bef17c422181c907762bb40d081f500b654bc183817707520e840bd8f7f06423cec7658651042202840fc8baf107620fc41c92630fc649249a49331089a10cc7d3807d048254ea2f8c44303922bb40fa85e902ee05c42fd817501d221540758021095e142caa98f7f1e023e6c32886b5246d110e5768fa0839317c42fd8aed008211f40d081f502ee3dfc7d08f971e763c045d5845304222fb20d0caed03ea016ca9785f702ee05c40b983a90bf617c41d081a103923f1418f8fa117e23b2c7cb8ee9024600cc23e84531e025a04050842f1f4e0ffc5dd41c982ee05d40e4802103ba110a0e4c05b02e205cc3fc817900061eea0d0c17915da07d41dd818d03420724a9087ba91ff1944243824b24ea23fc41d47bb95da016ca9785e902ee0ea42fd83b307423dfc18f8fa117e23d8c3dd8ecb25fe3ba42578f9b1e0209cc243824b01422eca0d0caed03ea06341dd817900b654bc0b883a9074205d407580e90a160afc7bf8321063e3e847d3865125fe554c221956103423ec4353929d25b63eaa221c3af07663d8c3dd81eb08863e6a636ccf31a7601dc65b4b7d836206e47a84aed80b654bc0b8817307520e8418f8c6d02452b860508211174d016e78d8ae100b63e5c1dd8fa103ea3dfc2a9817102ea3bec576817925fe3c045be9217113222b46428c87259e13cc2838fab0d4613c428580ea990f05cc0ba83cf01b132162a99217112a23640c683d307e606ac32f867f0c7e18cc7d34b7d87761134331875d0efa3eac4ab86a32abe3d8a576cf1b15c23bec02d8f971f4207d47bf8f3b075e05dc0b983a9258e3ba41088aed089a198c3be8e3295db154c0bb8171242e224c44e92470f8e013437f824116fa154c90b889d0f8e1bfc449924702ee05c40ba8f01269223bc7658075197621546358cbc95c315a4570405b9e36016c77483c11efe05dc2fd85f103ea3e8423e8453190a00cc7808aed1e7608445d58bed97da3b2a642c5f10bf6016c1e0847d03ea05c40b981211df61d84331405b805a05dc0b995e500b6019a638c487120d31be0bb8173190a32445dd80431b0131b61d483a1007600f418f4bf788ce0f4a5f7c0391c1d2eb60cb80a124c920ae03e882b032d110e0bb817102ea03a40758021057e142c0ee8442970314ec3e7c2ef0f9e1c625bec03301292de620492ce95c32b840b8817307520e8477d832100760482570c5e92aed1ad60bb81710d6a2b845bc8049170a01dc5d34b7982ee05c40b98b7d00ee2de2570c17102e6011c039804518d91ad60ff804518e107fe0bb8173175a01245c041f58d6a07d40ff8efb02f22b8474847038d5e511a35ac6b51a26))))) (q (q (q (ReplayFast.packedGroup 6 0x10cc589430b945e269c19b830b0cc60d042cf87391e6d167e000817d2dd90c2e02082110b3e2822098cf4b0b162ae430580010ede049c0988a2f1426200c5124131835e06b42c582190aea0c2c54f89ad14fe0cf4098430b8b1606b40d78001024e182c3b795a706162b34886855922290c2e2c58575065604c600081270c161dbc18581310f623d444e587450ef23ed4a004f518f623d1e0b595148263275459e816b02623c74947448f896610cc247430b8616445247ac35511e93ca6345865a867708645428a9f067a15d439c83150676237451a89231d8e203c02080a4957305ec0008ab91e523d1c76383411e96162c09390ee9e97086406f4f4784323c9a794c2190cc63c9e2c980de957308642f585e102f60004643806b0cb608f414b90ef1a32035c2c58123024e0dbc08083268b3f0d0476343e5945e38344d342198432182c55c859f0daa0bf47938f290efe0cfc2c6876906e20c9c1f28f318d1e1972794cf270b1a3d447ae8f310e8a3ca44e5859f0d663832798cf5d1e523c9c2c68f311e6a3d2c0008127159a11ac0bc817d21c608447a34f5d9e623d2c0008f291e4e163479a812702f205f47ae4f519e9600047948f270b1a3cd40938f31157205e40be8ad5167a3d445aa874d1ebb441c10890ea9ea32ae410c8b231e4e163459e8f290c16275426e8b2f1e623d2c02189670082167c36a85ed0bc21bc479087ab29c20e7c791cf2301d13d2e0008f291e4e163479a81270bd6178464390709e8f15648804f319e4e16341f282191e62291a657ccaf03d13cd6000817d1e693ceea8989229e6b0cfcb764f3189ca2932794cab907ca3ca22cfcab907ca167c794c59b0cc5167e10c859f159311d49c3459f9592167c0bc821901b20bec15e833f074e0f942f585e100023c9c2c68127149a2c6c6438f2912be010c84884f920e53ca62f68f229e4f0f9455c86629e4703fc0664f1582a60482564c59f15720f944e5858d0cc5167e0bc821901b20bec15e833f157217b42f585e10c1600042a9859f0ede049cb3e8475222e2b2478a89c29593182c10c855302f20bec15e833f15721dbc2f685eb00021784b3e8ac91e2b13e45684f0989f24442564cb23159204c43a2965295a3447c2ac9124957308640bc834b0b3a1e1caed82bc914329041e18a468af70bb41cc4477803e4b2a236c043008a29021f2c46d0f0e0f92236c347043205e40be9295075a0becaec823e87cb0d1c10c88a10aa60f94b7b8ec687cb0d1c2f585e102f205f41f28c87047d0f962bd865704320d1c30586d505fa22843598ab90bd6181c1cf8275052a0a2c149846d07ca191c39a84771646137433b86f1165d11de0be80a7101a203c3e6892303d21ce43a2832114262b4456084c5001a02c2236c17d12ce029c407892303d21ce43a2832112910f9610c8ab9068e228432b857b05160a4c784846d04ea0e7c2cd85530d6600040be83e5014e203440787cd124607a439c874506422b4409384c51e2a02c21f2c21908ee17b42f585e1164613745978f1b16b60f94a5d85249e130a4c14582950d66181c23a87bf16462d1c4b38a77145e13745978f1b1e122bc40128647001a18ac7fd4f098bda3c245ad4f1b8c0e19e2784cb470bd6178431294bb2886149403a83e5162515ee32b859b1142154c35983470bd617840bc817d190e20cc11f839f04ea15ea450cf091142166c2c689ca91430d1c30582190daa1acc55c857500024e1c763814300ce03644e189bb0cb63c6c45089b69e130d1c30582190daa1acc55c8575000204ac06c8f09167a2c8c2c6926116063b1c033865b1e362bc4450c531078620d427e88b511413c6e2f685eb003618ec2174ec782f205f47634f098f7e2ae61a3857502f205f40208833047e0e7c13a83ad052e0af435987870cb6166c2c6857b15722cd459e895f067a1314784877a95730d1c0be8041253e05e4419823f073e09d41458297075a0af435987870cb6166c2c6846b0af6086406c80011c1a28bc5918a771e362ae40ca8f23024613740718b2e9e4705ec0be831f0efe43ca78dc0e509ba2cba2bdc9cb13aa24e44e78f0d098a15ec784d52b124108660bc817d0b26165410c80411e120d1c763c65b13670a5c11f42198a0a05e4069858b0b2e16542c980012b4e05f4331865b068e4a5490f839d05b60bf44d98f1b1d8e265c4cf80a7101e248c46e87390e8a0c8410c4f1b82fa2ce45a780a7101e248c46e87390e8a0c845694ec782d615d430587b30a763b1c5818b3d145e3c6c39c87691e2e19ac5894f1b967a05ec000817902fa0c840938ad521c643cc19781b11fbd3b1e76380a69e2b1ce40bd81790e8a438c87981b1142526ce2ba860b02fa272c4ea89bb12de274c3d8816d0a763c3478a891f0ef20cc44d983210ed23c5c33589be9e2f169408dc4b302353c5629d94b89e1b05f439c8745064226ca784c5930b2a198a782d65307093c061b793f49dfb18940bd817900a63b0c7978efb83723afa77bc2ed0c521c6a777c54701b53ba614480ae9dcb098c7df8fd70c3a082410281a528fa57245c64ee38b720ee202bc0ff01ae015c1a6972c9dbb000c00092809da7054c0754ecb8422061a764c12306860c82762d6ab293239aa760c6410e1319cc3844eb981fe03aa74fc1cb039e0c9a728c4c71c93105c1e94e398b7e) (q (ReplayFast.packedGroup 6 0xc0417e82f706060eb406e80d70a0e5a6c1f68f971ede179429280ee9edf5a6c066805d1edd3e5e4bb860707da3e2c4c64f8f8b821da27c5cf711ef63daa7c3c4d909a6196a7b7cf6f141e2a040078f629ed705ec7b54f6f9ede28547bfcf7b208641141fc90489ef74fc47bac3fd07fe46e27b8c179204245141fe91489edf05ec0bc8f63001e28f40c096169ec705ec7b18f6ba05a06cc8244f6382f240827aeca0b030228ca7a8ca11001e2a9a7a5c0a515b60ee279bc5c30a493ca64db89c707b626fa793c08b24092c8e4bb819512fd2c4618183010e5a0bdc05280270042135c1dc8b0381de2b6e2e180e895a334fc2bf8d2e935b05ec17989ac959305ecb4b47d1829a1f443c94a9f8b5e16d459946bb8d760ba438c4a9b86d6502a53fc00102fa0c941b68ec894af170433e4a35aae619d24eac103077126b61bb82d892e30a3413948f597d24b3a45ec7590cb5203e30586072a821da2406c0a50c0e0fbc9f785bf092f125c1dc46b982f603aca0680f08d6f05ec0bc8007001600245408a0f0d1319040f3464b898e01a22cfc607099e1344321410d821a03622aac17908520f942aa9023204a0fe429b455582f605e41f281b9225a0ffc29bcaef0c522baa1f2ca291456189c50a430b85264b2a0d7cb1107b62bba0a1c97102c904c61a28320814b050c2c985950262198c0a185970b2a164c2c581af0aea182c1a0859f0cb63b1c39c876900820c2c33580a5137e27544dd84330b4a0cdc45e40a58616050c2ca8593035e15d419a80a5101a203c451892311ba2c0c58984330966116a185c1430b2e16542c581af0aea2cf44e583371e6d04c600081430b2e162c0988127043305e486e41af87ca04c410c860b000205e40be81af0b3616442248a9302720514b4790e2835f086406f82190b16165c0d782190b2e26b42c9858b06150f9610c85950b3a037a0d7ca7f153e182c0008a93024e1dbc4014131843217b42f0800102fa04c4b8081af0286569c2c985950b2e162c2828be901ae0f948cc91950cb6198c14b85370ab243f48d08127024623bc48282ff0216019c7349039011206c450e8433143114de331865b052e0a8c0be970113962cf457d86b908a62ce4843951d060608f4512928d035a23d21f2c17d235e468c1f291b70ab22bec229853687cb05f4331865b052e5c04305876f0ed20d0448283710c960c9c085904103620f9229bc9cb0f7e2cf20a1c219028506be10c81af0287037c0a181450b36167419dcec70cc506be10c85930b2a165c2c589ad035e0c2e19d8662835f2a4c54f860b000205f453f876f024e1d14883413182f205f4098859b0b3a196c331829702862e22098c537061606bc09885930b16198c2aa833b8c1605f41a0859f0ed20dc419d4555843214dc18581af0262162c5498a9f067a15d453f87451e0904c618581af043214dc098860b02f605e40be86db15922a3451a82930d6e08fc34483a503ca3ca410c858d08d6155235bc219151a182c36d8a9f0bd617840208c870cb6233435b4a35843214dc546860b061606bc36d8a9f026217ac32e8a35119a084435bca9b0d6e1efa344c17902fa0a4c344490582f205f4344c341047d1556549860b00021dbc0938f09222d14de29b81af0aa9192e17f800100d6019c14980192595155610c8f270cb514de18581af026205ec0bc829b0c962b4417f84772596079457880190c4a18f44b38b4f098614dc1748967066a15d42aa871d120a49e409986891606195c52b45558f66259c19a857500021aec59195a70b26162c5818067167a0114846855512352b4610c80d68c9704c414d821902f605e4325862515a1192e098829b043205ec0bc864b15a3079417f80d68c9704c414d830b035e086431e863f0c962bbc56d8ad1123e248c3ff8f4b1e4e2c027a5c80f066a17b42ba80a5008201144b2898b000e00644ce8f0d85ce2042568c5d511ba2c8439c85930b162b4459c4adb86160cd40d781310bda15d429585310a722cb4590899d1976164c17f8b3916024b2c00c89651572237439c8ad18e8a3d745694ab9808a54a2325c3350aea192c56889230a6e14ec299880f131a2b8c17f859325962b6c00c813312990c2e09882190aea26b455c81af13aa0c2c312863d0c7e274c4db853715a10c2e0988ab9035e3d2c2c589cb043226b44ea833706160a6c2ba817b02f207940f3839d05b60c0417f80071e1a274c4b787790a7650ac48f4f4b93aa0a6c10c89ad0bd615d4305817b02f21b6c4e188cd0baa274c48f82e90a661ffc568862503ca079c17f8007102225ba185c29b043226b42ba817b02f20e940f286250c7a18fc4e989b70a6e2b4418589d495a30ba432586b926552ae610c89ad026217ac2f0860b000205e40be81af13aa196c32e85930b1a11ac64382930db6270c4e5823f0d7a0d043b7812715a104c610c81310617165406f41af8b2a3d2a098c21915723d2c2c9858b02620c2c54f89ad141e0cf40b581ad035e06cc7a88f5d8b3e0d043314f5184322a7c3d885750c161ce43b487791242249499e88750492296c3368683152d0cee19d831e861704c47a5858b0b260004ad38ab90aea0c2c0d986630c160d04763859f00821ce43b4865b0aea3d444dd89cb0d16473c3358433137d3d4632d8335014a203c49188dd16062cf4345866b239e) (ReplayFast.packedGroup 6 0x537e013802109ae1092a6ad5eb01b953461a482bca99b08bc2fc54c3886a241aa5fd4e90c693f8e01c8fe2a97b0e9c1d682bca97303fc06c80dd026e043c15e94a985e203a2a52c2691d595246a0c8022a91f0c74a7f44138a32104c1f75487ac66594423f844d1dad52062269650a8f720f498d83df1c3f387c1e449139d3a58d490e89129fc756ac7f15465825a1b02785c3f91e163a0aa0bd41701b1518e2a180d8a8c3491c9a4542f851e51eaa06c24103e2080c89d52018b5a4802a05c29b05e60c9a8f7c447088a00ec8f75409867e0dac19153f1a88e08fa9f7c7990ced0b2616f81950591045625a8114a7d31ebc195874d255906fe901800d0c5606fa9ebd71f06494f0e2da80772cdd4dfe17f81e2858b1e4c42e82c4a6df0d842d98150a6a7002c170853910214d0e14780c8a6570c8c192836d04094c3e1bd87aaa61b196ca79865e9dbb3b745f74b8d86d62e3297cc3bb2b52037a969c6a922293ba6457923d09e217fc21e4e6fa50e39bc77452b58b8e16fc0754fb380063eca1cbc6a320950e3e1c78393072e1fca954c6050c8e190c14692a786020c9a948c32506460db4a25528f867a551a946c5b1096a232a938c16b0b12511446e52658a620f0c95a52518c764a5a91cc41b259d48de9828164a44b1b3439b520d888e15b2903c4610ad52f2e2d392d28f5b1ffc3d644a9884e12a45e552018dc21e4a8ffc6cd0e6547be2de8164a0830e9482046bb8a661aea8dbc169097201cc8d7c5b316a5468e2c99125899e0ee2221c4d30885447e2a783030e6512f625e8684822b16ac08a511b82da14ec465427d8f6a09f288cc6f1270122fe1b888be9dd31314774510183024a9a839c64110ce1cd435586daa0830e9c1a5834f0322078a818c73703ce07ac14993469fcb0cfc1b6832690171aa4405473b8d521cea7f1c263041218747c1836b15c13f863118fdd834a069c9b4818d06e6016a641c03919053f6e0c283cb05425cc27ebcf0f2a021fe45fb4fd3ac6650ec2b4831d2a793f3e2348aec9f2f1a9c68a93d89ee3066c90686fe9edf13344c54f6b806a057c0a9809304124bdc1914f518c225a623aac75503f61e34abd41b585ee0c0c58181b48e5b152c26483b8836b06d439680a505fa0c0c7e783b90992131c1e980a50a1203727a5c99b131a2c8e315904891f73e5c7b889348dd7181c3d286748d6f0a1c13f8a508bcf00042f3452f9646261a0dac1b51e95147628e92ec87e324c440c94bc836b14bc17e830307e206d44c186b7001e251426b8a8087e30c0c18086eb0042135c01341b58a5e1cb4000817906020bdc18188fb1ea209047b784cf088e3dac39283f1036206d47e9914702f205f48a691332296194434f921a9fa705e479c8fd19e7a0a9a1f8c001088e05ec0bc817d2e0246048c1912b22fa1a7c0c083f09ed73dac2974f6f860214bc0bd81792e0e26427a8c52f02f605e47e6899091f7261c7a8800909ae251a375c2f7060603bc39682fd0606037427985f30c0e0c04388850b1ede1e34378872f20964134348869f27725ca437583f311f6410a7e6c6070d2219e27e2c15301d13dbe39685f31ede1cbc346930c9edf181c34886748a5f1cb418082fd05ee0c0c507852f1f9e1cbc7b78fd11e953dbe7e7852f06021cb430382f706063dbc2f984c90996191c397452f8a5e0c04181897702f205f417b82db074a0eb43938fcd1ede133426484cb098e12c449e8a151452197c29c82891f893f3639382fd0e5a029417b830301ba03bc378930d01d2170c1dc84d109aa0f4c284452f86020c0c4bb816d05fa283c17b8a1105b60e941ce8f4b1f9a28747e986df0e4a3f5c26b84cf09aa24f450c8a2905121ed498686f1144614bc7ed8a1306ae0cac1634fdb82fa0c843b387391e2e28927ebc9771f9a181c1f68a15001624f426983d31ef53f4e180830312ee3d2c7e68fcf05fa283c17b872d0e5e3f46312897702da28440be8607074a0e74348867914524ee490280e90f6a135c0a9893d063e0a249438a13267a55527a5c30305ee03bc7e7830305ee3d2a7e7c30305ee15040774fcd899a132449e892580162852396c9250e5a0bf417b83031ede132c26380dd0d9a196a7e2c90d008208fa7b7c0a50772171c0744f6b82f605e44c84b1195be135c4aa4991ac2e06c40de917e924b05e40be82fd06060e941d68f6f1ed624d44c884b9124a263c588897b047e018c06b4f71801a2632588c3031ed63dbc4c88935097224944c7830112ee0bf44c18b110e561cb4305860703023f1436d929107da3dc44c64fc586060bf47e2492586060c044bb82fd13060bdc4c386b3124a3f1636680dc924b24d4142816f02f205f416d83a5075a267c3d883370b0a3f144bd823f00821dec49089250f9a21d4056835f00de48144bf4fc5889a5aa27b5cf6b16221cac39682fd0606037428386cd085e3ed626796f89f63147c1dc4f6b81f63daa7d5c1b320413e9e82183f920893e860d9902f07f240c27cdd0252c3a408a7b5c16d1ede2c4439586b302fa0c0417e82f706060b6c1d2839d01ba035c3668f9b1f2e3e9c5538a8115e225343d882851ed63e845604f6b9ed60a9a7d3c60707da3e2a7d0c31f022203a27cdca11141e2854517893d0a720cdc00588110ffa4aa43c74f978012003c4a64f6f96221c8c395872d0c0e))) (q (ReplayFast.packedGroup 6 0x47948c38fbb0c62238c4129269042910062d585ad1a7908562bf83c309763064463818326720614199821508024e2c766472f8afe0f0c25d8bfd180a2fe46058bfb181216c413b83330f5e0d9c1ed88c510e6454445a82a309f917660b68c05180e300c60483c307b63ee22ebcce719ea2b4467487350e5e506c16d86b30f0e0ee468084bb0bae24740b4816d0bb22f945ff8c071816170c1e18fc91811175e3d785d71a8e302c1e1954d1f760ff47e1491d897616845688c390b4230fc6a38cef19fa338c1998277123a21ca568c5310a72301a48ec57f185e341c2db891d15a134062d08c3f1a5a33e46758c031a56337c6828d330a6205b425a8277066624743d788731a5e16dc6174cf78c3233d42a586530c362d92622c61919d20a6c32a861d18a1300660086531a35300630c8ce7180233d468f853502da33a42bf86670caa19943348c4499eb1b34ad14ce985fa1b3c3984ce78a9e0c0c39a4c51860206440f24c4599ba34746948ce919ee30042d884b30f5e0d9c5e6c27705ce2f32620c7af06ce16b44394c3f99ce0d8c1af8cf4987b12ec61cc57f24c930b61998181266530662bf8531118e228c41a4bcd866621ca5b6cbcd16da2efa5e6c00d001231325e5c367278524460d881b3207d177689e84f922690a9e2ee8e91054d1776153955b0c1e1aac75485dd074a0d4477787368bbb3aa4aad878b0b2a167406d42a7854e1cc4362860e854f0e9416d830305fa0c0417b86530caa183c0c586c52e2a1cbc2f585270a82151c3c5955907a21ce43ab875d179a0a9c2ee89111c16381426e8e0892232f2c4888e2f1c5a38a25e5cd531a8e13746a7491184fe06047e88e411c9a137472245dd82da30ec60581811e710a9e60c82a70bba24445e586e91f5d2f2e0b68c3d09ba3102488c3330b5a2f2c13f891d1222385c26e8e1292231ebc1ae89112e392f2e3d78bcb0f2a24c4499887504ee30b4617cc2f0af215fc6a04c2f9a6215dc6964c2d8f5e232c94684bb1a5619bc6754bcb86ba0d8c68145dd8b5a1ebc61c8795126217745e58d0119f215e425d88ca8bbb05b42ec85dd185a30cc61b83c31f912f2e13f85ad18721e5449987af10ea0cb4617800f179530e61ae83631bad2f2e2d68795285624b2153c7af179609fc1538e071bee30e46f285a70af212ec0b6835d065a21ca5e5c7af1a1234bc5688c091a920d8c25d816d17950a9e199827f03020a9c70a8e2b187e0d742d3816d27d10a9e3d78363054e390c71f8c450b4e15e425d816d10e50a9e79c82a698331ebc60c8e1b1bda313c71b8d2102da09fc0c082a698331ebc2d68c191bb2377467b8c3106c60cb413f816d2559306660c8d1f09ba348a60cc33304fe314426e8e1918323132628ce1d18a230660b6891c979b2f346d38da509ba36825e6cbcd1b0a361c26e8d88979b1ebc6bb8c191b3a33946c88da31ae605b4007857f0976169c5e68f0c9aef1ebc2d69741097635dc25d83c30afe3f2426e8d789f9316b43d783630dd23f2497157419b1e13746c94d779aee305c6cf83630dd205b42bc92e2ae7f0bf436782bc995f0da43c940a7995e029ab98c53f0a825aaab95c4d107715ca622f83b8a07b40f41e0901f2e0205ec81f81e7085206cc1fc8a14ad1b1ab4b4657278d52234236ec78929661b72b5ec6ad2d795c7e2228cbb25d95c5e30896e497cf0aec9a396a117ce1b62b86c4f917715c2e09a80d6825b1a7c0969360ae07180c36c554d8a6a553228ec61f0a395be61ce83a506415bde26484d7012d5bb6355871f0e165aa628d969b8a420ee2b4cc3ef07da3944aec569781fe22427e7c0ff01d11cee326873a894f00c47e74497894e125ab48d4e51c720fb2b47c59307715a162cd83b8ad071934243873a8117133404556818b2e1422b3ed4d30cfa0a44b26567b8f4e0b4c9ad4fdd8c063f72135c26b28f959d61b58375024159be7f28379024159ae15a8326aca70fe49ec561d8856032cb0bc4d30cbd583e7568e850e85580e0eb818cabfb00b40945429890e50a49c352b18be64ac29a1c1d3268557b62de94130ade15c401b80930b1a111aa09c5bd28253d0e1958f4310c20c32af5c27f06660e62af3c34302325c825f8c03117e132e619f8cb88bab16e426383b8855b1af415685d4abcb152c39955db851a0eb41cf8b94abb316fc6665591ab224f1c6d494ab0a7a164c2df8e51077157361de972a9fbf16247ef54778a8e51daae5c6132cd54d0e30b81a50776107c904802509a65b7404180552685571623c9208ab7f0e6c1d38272ab6f18649f755a9890e0f7a9b6c3bf26d9565ea2596910cde508a045c08b2b7555ee14681e3073a09caa18c69f0e2650c2abcc2110dfd55de17882d907360af2ab4c623034d555601c954784520684aa0c207040a0644a2a828d1fc922ce08788b2aa7b186c1f692ed080e3ec2a98ccf3287554be17f81eaaa57005c2e68634aa53578c00a552390fa59d4a1d551f836a0b3c385522f88a648baa8cc3cf282d54461e992cf098e2fa25edc3cf01fe21545ed84d300aa03245f4851f2a21544e2338338aa2303fc75c802302c202ec5f4549181fe5242a82c3ef1d7203ac081842eaa030b5cab0941301e151d67789474a9fb0afcb4254f7812a3dbc04e54f3a8fa0b441bc80e8a9d303fca6f54d1ab96037406c94b529a1) (q (ReplayFast.packedGroup 6 0x537c01283031d52339c14e818b0f4e1e1cb4d870e89eb0eec1de8f7e855303341de83bb0bae10942d3860509f60aa475488cd29be4da450b81a7132241247d5902c855303341de83bb0bae10942d38a83158613ec19586050d9a2b9415483010536062c32a95d118a10aa635983bd077610945418aa905ba18241df860526d2285c32986550f0e2b7451f83b9030216848a18f390552451c79e84f52536525227dc0cd077a0eec2eb84250b4e2a0c56180030c0a0bdca0d87370bbe4da450b84fb052e0a4414e8207147e06945308025030207c4a0691290372407a27dc2f709f5177e17b85a70536062c32a82d318a117661dd83bd1f360eec1de8f7a8baf2f842d3c34b05fa556c3678ce90e6e150432a85a7031a0af22d3c29b064e0b5493e44358f5e4b8a066c0cd02f210d42bbc34b2e7d10d606681b5014a182c3038be10e6a48941dc80dd0f4a10d42e180e10e1d10d60da8be10e6a02941dc922501be1e942d080dd0e6e1accb2a8577084a10d45468aa31502278c3d78169187a194c5424577814a0ee4b2a92cf01fe10b221ac0a5077206d439a96550f4a0d449128737084a10d42df86070c161c3c0da868f09f70b540c544358b421acc36f817902f6085432a860b0002181c33e86530efa1a3c665844703161c3c1b685b7025210d427d8b4115f62c6c4fd8ae90f5e05a461e44fb82f2445c8718181114228f221aca31143e285450e8c2f144a277450c8a130a6212cc3a68d5887a33d740c089df14b22f2c52242a78302212a10ec0f301d1085614d81e483171e2419340cd854e18646748cf5188a33dc10a868f0cce194c32a86650cd2186c30e83d103160874066816d05d614e400784fb0bb215dc6b68d751ae210d46b7457799d233d4421800f05d614e40b68cf519d2339c06d88110ff61ff440087ff100a4aac44f92b3267215dc6ca8d9b1b420f0c2bf87f509fa0f6c359947f1b4915de1b385d706561d4c2bb8d7b1afa12ec2bf85de8aef1ebc2bb8d8d097615fc41a88c50082169caf38d988aef0d4425a85b10bbe1e542bf85770e7222ac6c9475386a2363c6cb8d7f097616c42ef87950af21ce44558d9e8bb313ec6748cf51086003c3a9800f0a720bac67a8ce919ce17646fa8e051bfa12ec1b385b10f5e05b406d881106a21fec65887ff25560e644628795065a15e439c8de31156380a2ecc00f0a720bac0b68cf519d2339c2ec87fb0ffa20043ff88052556227c959933901b60d4442483670bae0cb44268df31bbe12d42ef85b10aee1e546fc8739115704649eb484d8f5e12ec2bf88350bbe23140208de10b4e579c6ff48499bf638041e1857f0fea13f41ed86b328fe38222ecc00f0a72176227dcce919ea003c29c82eb02da13ec4248db71b6a36c46d984358f5e12ec21a4849801e1d4e0c087531f3513ee29c816d09f5210e007853902da09fc13c84fb9ace358c6b28d5f1ad213ec25d857f100a177a066cce7019a09fc13c8c0c819b33d46748ce7019a30a460e8c2b184a3034613853105ca1ebc25d83c30afe16c4616884318320d8c1ae8049183e30845ea82f70bf9033667a8ce919ce1d4c4258ec3019a06046098849182d033661b80cd1865212e2608f9b07fe0fec8ac40cd89760f0c26088431092060461d8c350f5e16c460c8041008e03345b148498afe12ec2988c0f1836305417287af06ce16c461e82a510e5210e7a08f6903663f0210ecc450c3233a432a818b19ee33d432983d10c3a186c33486650cce085467387730e221d4c10e47ad84fe09e46b0475399ce009a2efc7af0b62177a27dc5351e1910d62d8857f2a95087610e8deb186236bc6f88d6b1bd2379c29a816d05d609e41b387af096616c42bf92e31186177c43988c71196227c9a5832d115224c43ca86a509f62ed477a842b008201bc22d848f086a1d4a27dc27900124ffa10ec67f108608743d6827f09f51eb66c28ba91b1635846c18d810a6a002403a84b30b6215fc1c744fb8666060426084fb2052409c812862f11c220f49ec44fb82da0b945b680090f5a14d45e28bb1177a2eec27d87af06ce12cc2d888728983408c8aa81b92259087677a8041098209fc10e44c182da0b946c28d8b1b06360429a87af096616c42bf84c0843b0b941998181043a212c4248cb1109a543c732484d82da1ebc43783671b7e36ec6de85350afe12cc2d888ca90870b946118c1118ae312c624827906ce0ccc0c087af11562d9c77a842b008201bc10e88432572213496482511df63d3a455c4b304f20b940b78075008e5b5caf547ad85ca00245e28bb117521ebc1b3833322011cbe0a180ea8c633fbc7fd8ff503660fe47f895651fed176617588108baf1ebc1b38f24891b05bc0b68b6316be2d9c0c08f4f1d7e0ff40dc8f452ada3cba200c7af2559085630c8ce719ea311467b8c0115a233a433f86670ca6195433286690c3618741e8818b0bae17ac2f185410bb208546968d47180e33bc67e8d3519c634fc25d87af06ce16b413b82e707b60ccc43a8c41126622ac6178795091a1ce4218856a842b339c67a85d915a233a4388821519f233ac6018cdf1a6634bc173827706661ebc1b387ad1e49085625d857f0e5e08546a78ce519e233fc69b87af06ce16c45e642158afe12ec200821507b6338469e8ced19f60ccc13b82e7188108561e191e322a2) (ReplayFast.packedGroup 6 0x5a3417e86b30e725ab432e84d1039a0efc00183bd0776254c4ae896d0cd617241be891f0ede1dfc23e83b90ada0104293854f0a963b4c08980ef00ca1a3cb0e8327000e014c194898b014e2bcc5928b15166226842ed85830b5612d41c9891a931727144eb89c9137227043d885810eea16ac25a9444923f2574b5681cd077e25b41be891e92db1df4356876b2d7a16342de811f0ad92576356877d0daa5ab432e84d1039a0ef44a9968d0efa1ab407880eb0a9e25743b5868f19712576379868b2835254e2a0894b2d7a1bc46d6494b8b1a16dc1dc48e38006027404b828f1fc919962a584248c6f5af4a7587a31a250736b56877d0cba134435686d52d1a1994b5e858d11c61ca431d8637077207342de891d8b6e03c2471c91d0efa238c30386ad0daa5a3417e8e910e6913f62c084fd26321dd21b1cca3196631cc6458c8d06c64f0a48ec6ad0efa1b54b5686652d7a1dac32e84d10a9e178c2c6894b0ada11bca0b48e3ad5a1994b5e858d2d1a1df4356876b067e197426886d52d2a252c48e4665ad5a1df432e84d10d5a1b54b4688e30b1a16ec1dc85410e4219944a7c60f02f65bca471c77d0cba0bf4a758371067e238a4a5c56702320ee42a780d8923b0c7c48e892386da19f248fd68d067e1ab43be86d50cba0bf4471491d8b1a16e49514913864e32e41b780ec921f16ac25a87b124e119963be86650cb9238e3478326839b1df435681cd0ace16ec3b58cb9067e4a2c1118f30839b0bf42f196bd29d60ddc3cd8cb928360b6434c81cd0c8d233600788c58982414c0d9902e916b16e42ae8493077122ae9d387bc8153107c9e396b303ba02a2169cfe91f6e148c30a82d72ac23b04ade42cd85a60b3419348a188ce2fdc2a29386909b119c57648498de6519a421ce8d08f252bc11d9557083210745b2801d01aa01b240dc3f91225201601887c490070c6419347c184961f049b247f58c4606923cbc135258d1e1e30a84090c86151c5bc477b8faa4924916801701e63f6a398c4092d311b3e3be865c8d7b0f7c483921d2e75177e923922d009e0f3409594e28bb324b445c85168b4f178c2f5943882cf0a6c0b382a90b4e176436d86ab19ce03722ecc3010d8e151c1c387348ba31114223803b0add169e754951d01b9167635e8e0c886b10d42ce85810b06327a2cec435193a162473b44358afe16142c38ca6870f1864a23927f02f607920b3c2a90c12059c36d87f487070c543b54167aa3a14140b34331877a0efc04484ae858b021ca1b426d8c0a574a0b3c301053616742a383bd07764ecc39a85a72a3a1acc15483b901ae059c00c898b295e07b20b3c7a50b42195c304829b06021764136832904720d040f281ed0ed61d4c0b38b051c1a26f20b3c3bf0ae2064c36f84bb058a1be40ce8053086a0e24198857902ce232c491877b14f20d9c5ab4331959e0d745a142c589760efc2b882c50f621614198877b070e0e0c48f892311964a6c0b382ab1529059e1dd83bd077e445c1fb8166858b2d5c55d8aa115ae2cfc1b182dd0e9a0b12136c7a50b421b7c304860505360c9c1aa85d1199609b41b6870f042a1dac3a985b702fe177c1988abb12d22a844eb82dd008a161c48743318b0a0cc44a589b5008a1efa198c3310ef6246448f92ab25361e5c552878f157d177e5828afd10062b122e8c3550f4a168436f86090c0a3f6433e85bf0b721c3c1b582d303d6014c21a8b0512a629944f88afd158a01c440d4435886a26bc4e689d71392276c4da83370af2174221ac4bb0b0e177c02287bf16622d5c29584348bbf25a44a5895d12da0cf42e845d98c12181456e89b90b2a01144a745a78c0a0d342cb8327077203440b18b710046574c0f54163800612b40b18271013916761dd8609077a0efc14d83010552064433181ed0b4e176436d85932766167423e80d100be008a2ecc301032207b462883bb0c120efc3028ea90e621cdc43380232cf617ac4f4832700be0d4a2d3c301032207b462884fb064e0d0c06f859d8776000c1df859308fa035c00c80648b2b26e43df8af289f718141b595c68553169c5f080cd85520d1406683bb0b4e1954001859509f6167406e830319ce148406f932b022203c42fe82d5199638ec190459d8efa16722ebc16f1195167606683bb100913ee06683bb077216742ca85a701bd0aa62eb884305521e1c1dc42a9819a0eec32985d70b2a17648de88430bae177c06683bd077610944268025053a1df442487350f4a062c2ca82a90ca619542d380030c0a13ec1b983750cfa16e409486cf14e22a545138afd149e2c744fe8b4304f20ccc17284bb0afe14c4687484d819a13d4154484986060bdc5814843819a0eec2eb88058b2a169c3facea901b9165636685950a1117662eb85df055203341de83bb084a169c32a81910c0a1fd440285d90e6e210c148829d034a009442545d986061762421c5d70f0e0ee43be8789019a169c15485df0caa20140c88003077e181439a818b0f4a210c66583750cfa16e409490e315fa0f0c58e48438bae13ec2efc6550b4e03343028301053623346288735031609b42ef81a8900b1fd44028181151e0f0c543480594920f0c52147f594420f0c50d45d9a6d20eec1de94df0bb11d4e00196e08d9f0eec1de83bf222e0fe40b344fb819a181415483bd0776175c212860909ea)))) (q (q (ReplayFast.packedGroup 6 0x199c307817b014a109eb7f83b881db00a4b468053052e1ab43be86d505fa0d1c19380a719720dbc356877d2d1a014c1a386d505fa00a414b8327071e03b2053c77d0d5a029a1c7c37b06da1daa076c05300525a341a386ad0efa1b5417e8297064e1a2c3d0867d0c32339c7a680ec8593033c07440639f423e6a014c1890d5a00a403193f884fb16f41b7811f02c9018e3be865b0d5a1b54014872903120b2413e968d00a6018c17e86070c8e133c1dc836301fa39aa1b1c76f0b761daa175c4b70d0d018e39486250efa196c17e86ad0d6618e43dd96950c1e4a7c0208061190e018c3d1876b01fa0d8c3df89ab127226fc17589ce86c72c4c5a3896714ee0bae03a944285931ab405293f884fb131c2ea87c32d7907361b582d881fb0db405140298efa196c0c4968d00a60d1c35686d505fa1acc39c827d0e6a339c7a697130be6149c0e6895d05920d8c23796331fd61dfc01484fd0f7651ac94f40299fd606ac01482eb090605b400786cb0eea1e4407e85ab096a109c1c78bc881fb328407e8e80871f05b42d58427195a374c2c18075071d1e466558e9b01fb03f499788dc8eeb2f1c6528e931d1239ec26187b10ee91b2e0078b22890706ac014848309861b2c5ef8c5f18c2317462c87b50eeb16ac93846cb898605bc3ba8c6518c61b2c62d4775801a18ac80d42eb9fd60bac2418c4d18aa313c6298c4b02de1dd23bfc29501920c9c01b837d01390bae175836582f6187430742eb82da3fac3bf82eb06fa0b6407742eb85d6397c5df8e591cc636fc66287b50b120d92175c58305d62f0c7368e5b1b82331c3d8836586ca46da175c7b505d62ec45de8b8b096e0d9403b8bc102da16ac5a942eb850e0bac0048cbf098a1fca3bfcb7f1932324c64b8c9b192a1dd626286cb8b561dd2338d003201e06cc80044fd8d9619c45cc8d271a42349468e858909f919c63bf867109861ec4947927112424cf4aa48d4b0b5634e23bfcb9d1736243c5d146cb98f231dc5bd8c7b18fa31fc2d584b502de109a338cd451a9a34ec6aa858309fb16ac494448396de2d645b58b67121e2dda1b1c05301f61e4403180d885930734356877d0daa5a3417e827d0e6a3d340c48671129d0736356968d0efa1b5417e80530cb609f47a687350ed65c4c1648ce7068e073448942c9ad7a1df4356876b2d1a014c36a82fd0ad223bc07d82350f2109f63be865b2d1a014c1a386ad0daa0bf4390879b0efe0c9c3ce876b2d7a0c6c2c6856d2d1a1ab43be86d505fa014c0c491ad0cb61c843bf86cb068e0c9c3ce876b06363facb5e858d0baa0dbc7f28cb906aa1b7c35987390b4216dc48d827d10b613f4294836302d6160c164848319b6375475880770f6a12dc8d744838f5e1e4c4968931117220644658517090612dc0a88cd48593388c7438dc70f26217416444fd8a5213f448c92ab0fa6216445b879312a6247c0b48151084e145c16484831b91247e3d88c7519ae247c66749538f623894647891f1c61216e1a382fd064e0d54359885b09fa246495587d30f2639fc6698dd100ee054242dcdcf19a23a845e58e7c84fb0d1c17e832706aa254c16f89690f2632a46e68e991d2a0cf4164885b02d609f24b4c92b125a4ca442d82c9191223746e549539c5233046dc8bcb1c41246e48d89530f2624ac4989329103213f46858cb718da4dbc69d49539a9e357469e8d57190214a43d8891f896e49c248dcd47196a33bc5e58d348f37118423583b90ac61e6cb5e477f80a60a2cadb47758a52109a31bc9d913562f2c4df44fd8b021dd2213c7b10b02109a0e6c223073e5b020c4d68d0d5a1df436a82fd077e0ef41dd8189039a18dc27e877e8f2317ac2f9847c8eff1dbc3b585bb0ada17ac3cc87348c6f3ed433244fd8d5a1df4b4686d505fa014c0018393031213f41b796c08b2b16d4aba87908a6316342b685e508f913f60e686ad0efa5a3436a82fd00a6000c1c98189077a18141a386b30e720aec18f928b073e0dc411f804109fa3fac23980d912a61c3c67344fd8a6205a407480cf0b2a13f45928b57160a1ebc2edc5b5187913f63df89c509fa26f2298c9f7140a27c44f684fd8a620f0c27e442791864ca43ba41cd8d161ab43be968d0daa0bf4029800307260eec1df86050cb607344c08baf2aae191c267847d0b1a1dfc1b896bc87270d1c111832706321dac4ae8208839b1df435686d50e520624029968d05fa1df432d81cd17da08d46438e710b7218da0e6c77d0cb618141a3823f253e0e7c14586470cee39ac26487c32d821dfa0c4c3bb077a0efc302968d00a60d1c356877d0daa0bf43598739039a196c1c985db12ba50ec0c496a1123e246c31287290c8e2fb4193842708fa20cc13a80070aea17842cd8e6b293201bc4b487751c1a24844e8933d0d0525a65a48e6f12d106261a387bb0312246a4aec37b0145247e356877d0daa5a3417e8053068e073432d83930bb65a841de83bb12a6000c1df943b12362fb423e85eb0ac2166c09180d90e6a038493e491b80060e7c1b8837d047e018c09045db87760efc3be86ad0ed65af418d858d17da11f21c9c77d0d5a1b54b4682fd00a60d1c0e6865b0c0a131c33a865b099e11cc26385f30c0a0bf41c980a30cf10e4e17e879d06f61cd4a1d9704839b1df4356829711de0c9c053c7a10ed5014e356877d0daa) (q (ReplayFast.packedGroup 6 0x262374c69102f605e430393230c8610840f141e983d2162479d40778b0a1ed4a22877880eb01dc4f08075127501de03b80731281087610e89768dc306d40bd81790c7a0852365c3db00ea402a35dc001012a133404e4689898e132c32d4639851e09ca31bc3fb142917660bd81792d25023604680f102f60ddc07582f50f320b622ebc17d2e0205ec0bc81e71446173e488901f037244ea2d8c6070c92135474b45ad82f605e42d681b9037a42aa2d6c17b02f242c40d890b88b072b643708ad288ef144c87f418995a607c453a408d88ee0624289808c87a31b843728abc82672d443748ab6811b062423b808d0c161ae407880eb05ea07343b5877107a2160c53d86e1026629d22c1c17b22f605f48cb80a50c0e092c860867d095a12644ea435d8c0e0fbc2a5835c831306245998369153e1ce46a189311032053223bc47701e1131626c867488ef02340c4873902f603ac17a82d906aa073454f8001222618e40a6812115b2204c067886115460cac18643d18c0e0fbc2a6835c87230db4adf831e86bb029430394f91dc64bb20c4c18913ea281c4fc808d0c1600040be86070d7203c407589e105ea15240e6876b072247fc50086e1233e07c44ef86550ced0626046860b06ba0624197877086bb0234305832f0ed507360bd81cc865f05ec0758a9b01e106264fc8a0700021ce43b0839106ba062450086e1240224b495e86bb13c603ac1a5817905f61df415e4189811a03ac099c77d223d023600086070e721b7c9628189011a0cbc4fc8a070b5a1ebc09989f50a520f443b0839106ba1e4c49884770b7202942ea83b913de12c4266857f0bae24ea1e8c4dd13f504ce1978a0713f216b404681890c0e4b14305870f0dbe00040be81330ee20d141b5831f0246034407541338a8e1ebc0bc857713c6029400087390ec216e42ea8391077227bc1ae832b099613343c989ff127624ac499828902de49e443a813305ce26940688972865f02340c48607258a06d4305870f0dbe029439c83d101d6153c2628583065e16e439683b9099616c431c8b268b6303ac2a781b50c0e48943238eb9051a4b2a197c6df0c0e182c38792c5036a062404683d106e603ac2a784c50b0600040be87390ee20d1418f81230c720cba262c0a50c161ce425883b90b721dc41a28b5d199618e45a584c512d5160e36f87390b0618e459984dd1681160e30392c501d6153c54f8169011a062436f80a50e721d842dc85d50772132c31c86cb16662b645a5857f0a520d6c3da8c4687a302340c4860707a24b1223bc54f01d50f4630393ef09961a2c154432f81a22c9a0b5c3c300a5023630392c5031206d4305870f011a1dc41a2867d1996534a046c6070c161c3c16a81890ec205e430392c50aee06d4305870f0dbe05ec0be873902d6023454f832f0eea1b7c000817902fa2b6458b8aa313b228c41a894d30caa332c52c8a7b013a0f4403b81f121590cbe04681890c0e4b14305870f0e7211dc4ec8351065d11de54f86070c161c3c0da86df02f605e40be8369195e24bc498933d1032054403795530c6e0d44193940b1d7209d414c81e70c4a1a0c4b18073161d02360bc8607258a06242bb81b50c161c3c36f80010e720e444fc8a07134a278c1ae85ad06a21e4c19392ab011a2774197d40b29a5023613a87af06ba5c740b78efd011a24ec14e89fe855b05ec0bc868882d7181c305870f258a03ac0c4876102f215dc36f80010e7204ac0b582ad065e1ebc23b85ad0b620e441ae87932556160c06f45b18dbe05ec0be86070e721dd22c1c54f036a1b3491280d310ce18ec4f189dd13fe0a1cb8e432f8312281c3b08ad906b61ce41978b330b5e2192156c2ad1666281c56c8b1715ea16bc1ad83db0a56053428b88b910290ab62c18477055a18e44f544778c7227e2156c0010a5618e41c889f306ba0f6c2ec87928313181c962860b0e1e1b7c05287390ed61da41b580eb0a9e06242ea92ed055a172c23b85830b9e16c45788b2f14062c4c29583db0bb232ba2e7c9a5138e160c79489b7195e14ac2ec45cb82fa04645b945838b96160a2d8c2ad0c0e02943058769258a1c3c3b5836b01d6153c0c485d525da1b7c39c858908ee1ca42c1c5cf0b5a16c42c18ae68e53181c962860b0ed61da4387836b01d6153c0c480a50baa4bb423b858902d60ab43d786df02f605f439c87290eeb0da4657893110320544037967c8e5327e44f9872913d511de05285d5036a182c0be84cf1182159c18f833f08ee1cdc33283cf0db511de31d94d2855b181c052860b0ed24b1438781b50ed60dac075854f0312175497686df02fa2ccc5038b55162e16bc0b487b10eea0c7cb6083a706520cfc1a18a59154627642c4872915ea133c23b8a3105ca06041568b27079e1424ae586648e5314ac1ed84b50e511dd63d880a50baa2c5c2b3811911820ee44ec8af50962162429583db0e5359dc43846cb93de2c1c31cca9f06d21f42153c17b02f228a45758a51054e2a5a2c1cb0913e62c5c2958d5889fb05e4aef44838ace0ee20c4c607258a06d4305876b0e1e0dac0c48662880312641dc418986822fb476340ed84fe1002053c7b50f662d12029c17902f6212c02981bd03624622029c17b02f2018c82940298d5a1df4b4686d505fa014c1a3818900520a5c19380a706e25af407685b90996) (ReplayFast.packedGroup 6 0x18a43168aea80ef1e6403b4049880601244d4440388ba010c201445d9272011c4dd416ba70e25444a6816b12b1116e30581130ab5100e4a8804988da012449f4395927e002c4bd428382f605e414c801903c502b630586072a3d01de346808d06fa100c03b83ad0c0e17cc052817b02fa02b403782730cf2131c2d140ad80ee06d40568b4505060e941d6860d0c1605f4303839514a64fc402094a6872b01dc0da80ad168a0a0c046837d061e0e54580845b099e167c9438aef097a480c1f24395808e529a056c07705060e5447887f7015a189c03786810e521264226816f036a029c1d283ad096214cc34380411caa2c3c22e85ab0efd1a1e226817902fa4c32340c3a5075a05e40be8b2b1caa0104023823f149514ce0bc817d0a5a14ec2998b2b132a2c6472a8041008a011c068823f1351189e056844d011a0df42018077075a181c2f980a502f605f413986790b4713241e98509020203bc17880dc815b0e541418077011a0df418783a5075a1834305817d0c0e116c0568a4115fe4fc432d8041108e1d64a53806f24f651ca056c8f10fee239c45281b50962181c26384cf0b3e19e4902806f015a12f42d18a22897b05ec0bc84bc815b0e941d6817902fa0a1405680af0082003411f8a3c88b723c43fb8283011a01dc0da83a50c0e12c4052817b02f20a0422d84c7099e167c33c920500de02b405780410086001c0f38153028e269c00689b68b47287408a8a148ab704443b7439585060e54aa48b2a872b0a0c046837d0bca0c3c03b83a5075a17cc306860b02fa181c29683950ab6168c9f88c872a922bfa2d1ca5114824a1c26786271479156e1409549036a12c40bd81790c0e2bfc26384cf0b3e19e45878aeb240a0f6c037855b145212f617f802303cd0e561418077036a029c20183a5075a0e54226954908bb22f459a4395889a05bc25885a30af2231c451839508b7082c32f43958af217cc25880a50c1a182c0be86072a9229449f8804108ba116c1e084330a122c3c58f84c907862baa141c077036a029c046837d0bca0c3c1d283ad0be612c4306860b02fa181c4ad896312ca14b4141893f27e2321c32d89510eb2257c2d185790d0e23c425e88ed0d020e544a08627240a19cc588806f0efd1a1e0da8965014e12c488d893505ea0bfc2d8879b12790a0e4b184b10c0e082c141865f0d0a131c26788e70cf225544a688a5240a01bc08a430f89b20c3a201c77d00ee06d430586d705e20bec0774077811a0df40bd82d900ee1a4428a840328e603bc05e83270f02196c303817b02f2133c32380ff03c5100e046807706fa1a440bd860702fa100c26384cf0cf2191c146815304e5100e04680770a2a0df434884030d0e0c9c3c0865a8d0f0a2c1498fcd09925c1a171c32b05c5100e20180768a2b1a442f986070e664ee499186e909920a3433c44038d22197a187c607099a1a1c043867885c70d5c3c788510513217c18641af86ae3d0a03bc68d02f602341be82d900ee03bca3985f30e6a181ca7c84b102fa1ce405386e70d0e06bc55a8b4512c60b8c372852d02de0a2433982732aba2c3c1468a510b5628a42018aeb099e2bfc78b830f166a044c4e744038a5a0f6c006862d08050a262f98735168a05ec303867914e61324575828914520654316918a851305ec0bc8760835f1a1c2f9873502f60b640bc86070a2a2adc4b281af0cf229d426384c90cbe2bbc1448a2b05260792144c289032a0b7c0df41af92ca05ec0be867304e655741468a2b0cbe133c57781af004a18ac00690568d0f05ec0be8607099a18e433c45158be61cd40bd81790a2a18a4343876107c91a1e0bd817d0c0e132426786790aff557432f45158be61cd4053817b05b212c40bc86070d0e251c0b7928711d64cf495e87750cf2131c26483d315562a9c28a82ed0ec2284228ac52d014a1c7438d86b30a122abc2bf83c3118e14548f147758a5a05ec0bc817d04e656fcaae828d147228441768ef70e3a1acc15e8a7d0302144c8ac46878a5a05ec0be82e30dca43548c591b30e36092c485933d250e1a1c4a0827504e51b9e05380ef02f605e45588b2d0dce288c3b0c0ff03cd1b9e1718b2b0962181c31482870d0e1b9c33c8a6b099213340ca8ae7037e256a373c8e9265223cc046947306fa05ec0be82732aba0a3c525895b0dce2b2c1ab954e8dcf023439c875b02222cbc46e89c680ef17cc39a817b011a0df416c860729f205e40378499017a079419383290e52090433680870ec201dc5968a231656256c314879c80ef029c0bd817900ee1e4455b8b4512ca1dd437387930f3b2644737479382de0a1c16f80010c562bbc26784470f2621bc1ab82c302f605f4b808d1722f91e4e99e95488eeb05ec3ba918302f206cc8a6477582f605e43ba47918f361e4c5568791161d1e6e4a389630dca18a48ec479389621e4c267879b154e2bac3c8c6e50f211e6e14283db0ab51e460bd81790f211e4e0bd800102f2111c3cd8aab0f262bfa3cdc16f0b5614b42f284b1014a1dfc2b6817b02f22acc59a87938dca1e463148775a31645a40d88e6e80ef029c2588739142228ac50e8a29127a14b437285ab02de1dd42678a1900ee28bc3bf875914491dfe247857927111dd650a83e507b647ca3b0c15301191ca624c80010c0e026426c8678817b1264000825d017a))) (q (ReplayFast.packedGroup 6 0x8c17543958efa029a021c0a70012018c2e180a50c160b8406e8975072a0df43b8877d00850e5603185c3014e002c1a8972101ba25d429e800902ca321c346849909b50c164bb8b811455029e00580090046018c2e180a50c1605ec0bc845b01ba14f41dc80a70dae06d4170876b28e61bc405e873503c65c1a170c36f0f35029e03185c3014a14f41dc845b0c16010c3b4876f06fa1e6a021c53d0085002e000800b00ce018c2e180a501b214f423983b8808752b42fb85088017018c2e180a50016010ca0b853d07721a3405384710a11010e03185c30086082c0df411f82fa3c0204cc1e70609010e04c80430016002403b80630b8628e401182e11412047c06b42e1927e28f4261853905c20e5403180a5050a505c48688110a7a012440083b9267a13449018a50837f018c052877d00525ab432e853d2e550266005809901ad010e005800900461dd403b860d0c1605ec0bc817d0c0e1ce44c3898d126a25bc021897b0132260c16e8335037e4fc448283a50f0a26240f1899f06ae25dc3d888dd050a50020dfc27505260a2c14b89770a5e06fc4cd409982fa05e403185c3014a00041a385a3047e0e7ca5e828b052e059401494eb2d46026428085d4808724d44b7802301ae047c4bb88fb0085047e052817b02f20be43c881e3297a1b44a0b400b8016023406b400b8012008c39c8403023e002c34087908b0b05ec0bc817d2e0240741088ff08a6b08447f9400b804628544bb893d134e002c02185351411010e0218ff28a6b195432b8a2f1432161419e8ab911b9047e20180090046182c30381ab11f6192408f85350b6218b44db894d008a010c56e8657147916c64b289d3008a010c580865714a514d600480230c0e06ac32488fb2091100e004802300ee0bae3038643050f0a1c47d8f62850f05ec01181790c0e190c0f38a11142a25dc49e83e514524a1c4788cb126a5047e0bd81790c4d029e0bc86070c1a182c0be865b2d46197c3c293f1297a035a004c0630012170c052853f0772135444684cf02f205f4303930d0cf10026004806301c60004052888d0b8614fc1dc84cf088e182c0338069069a029c2ad85a301ba52b43b840a78002018c2e180a50a7e0ee4267806909aa196c020811f014e038c3ba84b1111a0df43ac828702ca01bc1758535294e2d144cd8b0f08062bfa29ac77512ca24d44aa8951080714ec2d2877e85d7257ca538b34850f0df40bd817d0c0e054caae8678823f06d403180a50b8614fc1dc811f0de21cd49e0949a823f018c2e180a50a7e0ee426a888d01eb181c33a400980c6170c052853f0772133c00484d502f215dc32d408d82f215dc0da806311a6023488c400980c6038c2e180a50a7e0ee426784d509622234000817902fa100c32d96a30cbe0d2ca5e9295243e08fc1ce82db175616c4020806702ca03540378287001203d440087cd0156259449e89630c524122004c009023d0a1e4ce8977133624d43149442801314d407c8801267a002449e954914510026004896512c62554143862905d5100e03185c3014a14fc1dc84d5111a181c0a9817d02aa05ec0bc8403297a593a201c063014a170c29f83b9099e1354b51408d82f21b442bb845b01b101de0738063814a05ec0bc808d00ee018c20183b90dc6153c2a380ef06ea1c8416c46e380ee029420183b900c602347bb86e28f3705f418f8343067e035a3c9cb3916421374596479182f605e430392cb03ce0a6c321478f8a8e1c8639094d48e3b181c38e86768eeb05bc0b689348ec31e041c1471d8c16195414b88ef0ed51ba628080288dcf151c06c46e38d221b2e08180ee8d2305ecb784403811a182c0be85bd0b921a443b4836f068a055c18f40638806018c03b808d014a04242cec1570771100e03183a500ee023405285a30d2204241dc4063836a0e9403b808d014a018c2d186910772100c2a88be90b391ade47d893d124a25da2cec1b5080603bc17986070c92009c1f7853720923d8c7d38a148a6f05ec0bc8f7b13222852246c4a52845100e031808d074a168c34880ef05e201dc052848c80c7100c0318077011a02940ab848d87720a9e2a280dc823f264c50f800912b1046e4c1899312de16744cf4063874a0eb4306860b02fa181c07782f100c65c2c9f84063836a03bc1788077014a02340ab83b90a4e0eb434381532a0e05f41ce817b04e6181c324802707de0a9c08f867d00c625dc5118a15143a282c49e800b0d95018e0468179091a23ec824806308b6035a031c60707de182c0bd81790e72194c3ac83d300c62b9c5778add15d22b7c2d587b30235047e03b808d095e19acb288653023d0a9e05283b90a4e0eb4a83817d073a05ec13981b50c0e192401382db0dc623ec35b8f4b1022200499e8679095e2fdc15385370d051b8e3038649004e25dc50a83e5127a002c82445558efa1b5a29bce9702f615547d085368d23182c2de85c90ee11a1e17980ee8d030be406b46279fe24ec47f7411f874a0e74305817d0ed61da408f831e80ef1a3403b440385e203ba024c403009229022d1c17d27f5167e2bb80d68ab7182c08981110ee114ce303853280ef01dc303808d0a6705ec0be86770cea12641bc84c70afd0f4678f818282670f440998b2c897b0e7c0f143d187a22ccc3718ab088db0dd4564445d88ba2d143158aee88bb) (q (ReplayFast.packedGroup 6 0x40218241012a05ec8199003013204bc03ac06300ee15042a1853d0016182c00081790caa19ac36a86570ed21dac03385cb073a5352021c06300ee14fc2a180230a8200240bd80010c0e010c05e80750c921adc08d9032825f11741f2404380c601dc29f8543004615040048001017a01d4021811b823605bc22e866f012e06ba021c07500c601dc2a1853f004602f435b85410c0e192409785e30be6333429e85270016010410580090a1600048298285050e01bc04b84a5095619bc82d90571012383c226844f008605aa143c28b00c601dc2a1800902f605f4b2680e8850b1adc4a08a5f14ea25fc505828509860bb4486407580c601dc29f85410c0e150c01180bd0c920024000847f012e06bc505807502de01420d7c60b02f605f4303955d071e1e8432a867482df297c53a862d141504be29f85430046178c2f98ccd0a8205e40be8607017a04bc32486b708fe40ec1f6903c825f14fc2a180230a8205e40be8607017a192435b903f0236244480f411b943a282c33783e4817b05ec0bc86072e62079a03bc00b04160024031850b014a182c0bd800102fa181c03b8655017a03e408d82412aba0dec738836d08fe22342df8771101a191c2a98dc3035604bc70791c5023e465a097c17b02fa5c048be811f8ca23b3a08dc063014a181c33c867727de22343e193b9098e5a8a05ec0770caa002403180a502f600040be8607017a03e4aae86790cee4fbc446880d1b5903e604b84ad080102f603b865500c602943058607073a1e8433b86750efa0dcc44685bf0e6e1c1c406852480ef029406183b90d1a030c03b800a814f182c3b485cb0ed501de643865a80170024052860b02f600040be86070016195c32c80c300ee029c1dc8689012e19e41c7955c814f05f40bc80630a7a150c01480a701b252f45c440a7817a018a03bc17902fa0a5441980a717120d1c03b40c380c6182c2db8f8e814f002c32c80a50c160a54269890506c60ee203bc0630a7a037a005c17d02f2002c32a82971d8e24145c483470c161dac3b7800100ee19ac223407780120004090807700c5002e0be817900c6181c986800b0b7e19e204cc07513e625540388a66801705f4305860d0c0e05e432d834f27e20eb4b518063014a002c022c3b912ea150ca6a400b82f205f4b51860b0c1a181c32d834f27e252f41498275073e00249868001050e025405284b100165b040a38099008a029c061811b1276258c4a2816906b61ed407c411b801201d403180a502de046c1ad80711356296c5398a67066a0b9444692770c56297a08dc00900c61ce44ff89e30f6a035c0d780e513c903e6172832b1c961a12061c9e7129201c452e40a782f605e48508fff0362427a022c9dd127a282c50c8a29141e284c4d380710656161c022886a8133018c0528607004a223433c4077a95a037a005c17902fa182c30686070cb60d3c9f883ad261a002c38e40518b5a403a007c0a1273d002e00480010eb61d64094400980a2002405280630b86002c007808d0c0e135c1f685f32e36534c292400f80a2002c007800900c6170c0528001014e0ee4269807700d6044c04c407780a20024031800b01320024028860700c6170c05280a70772135c1f680c3001e01dc305852502aa03e43ac834f0e0e06d419340f980c6029c2e18009014a3e1c1dc40a7801e018c29e8543014e044c06c40ab886a046c07b87fd24f2227c09789b7137620d44e140a780c6014400580090133181c16294730cf901460048051014a018c2e18009001613341dc800f0ad20262007c00900c6170c052800f099a0ee429e854301b2029403185c30012002c00784cd011a0ee402f954301331464958408d8772150c046400f801e002403185c3014a0264469837d014e0c3c1dc40a7801e0264031845b01c614f406c409980160264004875b001e029c93d971a814f0264005800906fa021c78d40998c161dc4004800b06de021c053408d8192031c14c8baa810f05ec0be8638801f002c03185c30c160594a39836f0ee1002e03180770012022404380990156047c2a1853f112202d4170875b0eb201041be853f0a86150429e852702f605e406c80dd0282017c02e8395064e079c16d8403011a03e400787fd15de2c840058b00811b05f4297808c801f1ecc0b680f91962003c5538ac1147a1eb41ab832d0731003e007862d2091100e5158a15143a25dc50c8a25185e12ec2d285cc85c3047c03185c30132150c29e800901120294305800101b2116c170805f241a1dba143c17902fa0d3c419411f80c6026405285430a7a054ca0b40bd8a8614f406e40ab8012022404380a78c0e19f204cc009010e018c2e180a50e520ee2046c5e72e01002603180e30011010e05594430fe22bac58f8aff0017227c41a400980c6170c052860b02f2002c021834901aa00240da8541011a15dc1dc811f0ed60df4a3980bd064d0026004802300860e54005834900ee029430582870ab6047c0a3876b014e02621cac6072dc65bd2143c009259e002c0218349004601dc0bc8029057a0be4b7182870046018c28586070cd60fb429b9043208a412c82482eb89f22f62053c0010caa194c034409980460a1a021c0dd0016010c2ad837d014e0d44004807700c6170c4ba8395013206d488c409980460bac0bd81790d361a5c04c832685d7) (ReplayFast.packedGroup 6 0xbe47f24019803203a23fec22b005e081a3fbc061279d16ce2d9814c8fe700cc04e47f189a6031a3e8c6db0cc613cc7d647af9d3e06923d6c02d2da91e761ff94348f370194033820b12851e5631184aa8edf188c1f68e3907dd1da628380dc8ea31e1432e44a3ab4e151425183b88e6312841dc472985fe52da38ec6a30d52477a371c8252d491b4618386bd8aa653ba35dc36f01291a6e99582068d0b002430d83bd25251a0636b86db0a8e506a31ec713287a3b6a31cc1b907fe5cca0a1c5231f6e3ae407f85c7028518b61fe81b911b23d9a313c693264517de26395d90bb716fc7e545d587360e9c0b285e50191172e26a863b055116c6015820924222e9a254c287079e12a22d6c1bd0309169e1cf966e8b4b13e471944a98bca12a22d1c6051d891656b9b80288b0f1404b7e455b8d3e4b6a29cc3690b2914be30996ec8a2b0fe435e44fdab8a210a26cc3012061135e326880a89a33dd47d343b38bca0eca262cf99032107a619e81e88957102cb48448f80065502239c3bf2a6511763548750874758841d1445b8c225cc221ac3bf1009100e2d382e08663171c19841678c7a059a200c6ab2b950fc630d93c487cb094c87d439989922d6a1c4c6112d550d8e30b96c4863f0bcc5c642e18b1a1752143c5452345074630b92d8837f1874b9a41af8e161704383416d84a638ea0b5c61703a21cac322401d89ae0074b4e415198d20efc00280230062506208bc6150e6103b62a083b88187135c063406383da079c179931c808b0de41b980e8801701144b9898d13264b0c4d185db131d002600480630016178c0df40638012002c03196ac814f05ec0be80a680c703b40048063014a030a076c063014a181c07682c5077103b62f28009001606fa061c4d10772252c2e096bc814f0db4ab94075a07a40ea024c5bf14ad01160b4816d12e5002603180a70012150499f400981860124022800902a201d2061c0a70a42018a053c049008a0024031817b02f205f4303873902d603b403a81510b4216fc2db80c3058a19f414d836d04e61a2c32980a703c903b6031853f0a860124022817b02f2181cb9881e701da19d42ec80231e4e19da076c04500c6150c004829b022e03a2024c04500121e644d6933700c61e6402289ad0b82002402180a502f605e430383b90a2a012434a81e7051a03b433c416b836a4e020a8c0a50002181c1dc816b06c605ec0be815082d7126426280f882a30db44b8411782f605e430382f32e62079203ac075014a0b841dc40ed911a033607f85d8809305ec0bc851503c90116005800900c602943058179008a06bc06680ed057a13f41a4834b0ed603a42a183b90cba19ac33684d1009104363d887b3169d03b602281af00125c8a066c179297a0024031817b02fa181c39c85a10b7e16dc2e080c300ea0b1433e85771fca0db41398653014f01bc08b89ef160e0fc46a140458016002403180a502f605f43038739008a223429f810d0bca16842db85c1018601d405382c50cfa0db414896e50ca60c9c13980cd05b601bc08b80ed1509045e08b816b02a2205c40c88a912621e5458b848f1681045e4f989fb0af2123c2198117114d05ae0b4838906d20d8458b8b5116822af4259877f05ea14ec4d140ed93de29045838a1902d20ccc1b480ec821b018c022853f014a002c1dc84cf2e1101160b5868f050e01140048063014a181c08682c58b7e170433a428782d60eb402280630bca17ccb83880d0e6e0b120b5c04500c602940b58543101a0a1c05383b92e0e3aa4162c2c50a490a1e031816b0a860294303831f064e1e841cc83b90b7e0a1a1ccc7a105c10d8e33b84cb0cf90c7e080816a85c3002c303868d0cea131c32f42c58c16181cad84287924601d20b5c04502d50a163cc935a814f030c1a28074808b018c052860b02f2181c053839d0f420dcc1b5876b0cee19f403a84cb0089029e03180e501ba018c29e80a501ca035c2848063050a181c1e982870e02029c32984712bb219d2143c0630a4a36b42df85b7101d0a1628c880c835f018c305817b02f252f4178957719720af4380834b0ed505ae00480e8823713349ed410d80860ee203bc4d92c2d01d6031860b0b6e5b9a024c001013a01acb8d80990092418a021c54301d1002e0048063014a182c000817d0016010c14a805d00ea223429f84d7077216dc2e080c30ee2048c1a7831f25160db404e80cb003603a203ac009023601dc013810d00ea176208dc00b008601dc06080b300c602943038543077216fc06181af0caa19e2086c00b008601dc060805d00c602940bc8607021a191c32180190a820ee42cf80c2821b002c021807700c60304052865501860ee402e853d021901de03b8043011606bc00580b700ba018c052860b0236195433680c30ed20ee465d94628237002c02180b700ba018c05286071eb6170408d4077808601dc005804300ba002403180a500021aec04e85bf02370ee405ec53d28c501de14a86070856032c266867880eb0bcc0744043801200040218241012a018c03b853f0a86008c2f185f3199a150429e860b02f205f430380bd0c921adc08d816b025e195403a86d50cae19f41f6844701321e64802900b20124004806901120260fe40d98651286105ae81f824b201d046e03180770a8614fc01180bd0d6e150430386490012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x240be90fd25a6193c91040bb801224448868559017611fc29692d3248502ee488852d001202ec2b8910d0ab2103c5858481090a3c7478c92d311ae180491d88ad107a114c258958707c112c61ed8c1909e1103e48880a50c0e156488583ed25da14fc7d8817b02f2103c20681e709623d8c512452d82fa193c3269198869f2bc4156c3db221503e65638b170e7e2c4a05dd109221a02ec48880090c0e15c42ac821916160d3c59492ed2216121c24083db15d2029480c80090ae212c420b841b07722ca40be8325159a086448880f915260ab459e873f168217244fd835b0a5a0ed458d452d82d21ec42d585290b022d4a156c00902fa1b4c9c3865908f22934838821121f903e680c80090ae208641568b3d01f2141c9c388c50cb22932156c0090ae212c43128589144a0ab459c852d10a5162610c817b036243ba258c17b02f2079c4c88a24869f24442ac800902fa0c94566891309622a4c07c8b3d0e7e2d042e08589123503e600480a502f61e2c1a7904101f116260048be908e25c3c26a83d289632c2c004817d064a2b340528607126e2cf439f8b410b82246c27f8be901a603542589397132e272c8858dad0b12121437885cd1671246e05292cf270e14fc8924913801205f41928acd12220294303850701f64e1c29f84cf077217045a0873f167a194c16248c58c160a840c086d9055a289207cca4d0302289205dc9110432244c88685591616443448885590c0e12ac8858487014a429405d8b2907b62ba475c8419083a05841dc40bb82fa181c0bd90ef21fa029400080ff017623141dc85c300922c0c07c8241057e02cc7b88919842241c2489c0090ae1244600491148bf717142fd490f84221f02486c0350f8923ee27c946491e708a426248f18a4603c2476c4450e63125439848eb89aa2fda474c3d3270e507c64285450859239eacf801491bb134cadd48d3899e1092463c20b2691231629f853d259d02ee20c80bb0045230e20c83b891831194b9448b5a73622d4ab348bd807631bc223446b88d611844a58cc2917316dc2df84448ccf196c333860e916f3c84a7080e891631c4ca5f48a988e210641e948a387e63a3237ec51907711bee22684d68cc308a40c844c1918a130445481bd231117ee37e9466893b090490d442f900e4c4445142018f5609cc33e405b80b6127430d85fb088a0fb4985853f0b6e17442f685910b161bec2f88841085d039612d95c9064d016e24e85fb2736522c30d83ed088a15742b1930b0a7e0ee426a82010f4219e407287590cc2016caae48a983621302453d195217e092c8bc48a3837218ca43ad039200e092c81645fb893a186c97685190beb11ac0ce43e9ac060c9a0a2d07d09f241e2072c49d0c3617ec1cd83a7074a21d406e80df07d20d341a181450bea03940cec3ed25da147c89240e58c3612741f4948b088a158c1f6930b077213546e28679040203941398763033a55a243ac49d0c3650441f6930b10ea1114b8f858b080a228a452c4f1113f1a9c88948758c360fb41e7889e8bf7186c43a849d07da22942fd83cf2e3d229630d8875093a5044985889f088a162c451c6850a11227e30d83ed28222f3c14385930b825af42844875893a58cc06e80df07d22fc40a395090b36111237dc49d0c2a39acb8b868b10ea1bec9878edd0eae196c230846b279210441dc46fb893a5c5c1df8bef2616000437d928090eb0b1498548398c3253822d1c5a319e62046392877783c254b22d1d5350f4a1e9ca4c85a3064e0c047a841c38386071419344b98422209497a44b787f251ea25acf5305ee57941f742e3a86257e42ad41e9907e20e43f1931b249201341e4800d0305067e1778810833b09bc2dd819d033e05ec30795650972504c089856103d21acc97c41e984de06742dd956502f6067c30784b92826044c3b387590e720b8c4da81e915ad0b8e146837b064e1d640ce85bb2aca05ec0cf860f04de19b41df87390ce612d417184b6897303a49f280f0896f037c0a281370ad90b8e1df858b00f615b4078811305c62aec0f489b0896b0efc54584b515322a8425b858b00f615b4078811303d226ba25bcaa106522a3c2c0877712424cf47998a37069a037a25ac4b7096a12e46f7801d176d21c629e8bd08f031ab43c086d690df0a4c953486b8b123c12433c037067217a4252858d1d5a02740b0856e84cb144c733425584aa09940518fe52d6121862e287aa90bb232492483ff037a5634a58485b898e11f2352c6a50c9a236a42cc1bd29611dee3bd882690a306cc125924e908f16b4421cf1f26c520d631a8711277a1c2a2e9c4f90ba520660de83fd25f64d8a3d9ce3b064d1de6aa98082897f066c23f84be810303fc9ed8027053202040f2839d05f22e3c06b44bf84823ab2173c5eb282d0a061ff81bd249e236c74e86010fb6209493488d92636005400b93951d9a18cca288281097e0b9c199973906be21ba041c0270042020c1478b4c8e373c84a3492ec8d87121c796443790fe22c4a2686a3275a10dc46d46c180123a421c5c03b0ad204a219bc3fb11050ba63d9844f292a230c95e9329066e1c6c1c582e90ef21b0a19bc6c10d7e0cdc3bc47b38f621ecc35f4817aa1a4bbcabc4815848255e2409c823105e5662407c4532cb65432406c33f2515202e269894a901328345058004900b) (q (ReplayFast.packedGroup 6 0x132c00580090d121b34b8740518016153c05d80a5000205e40be8d1901be04dc02983b90996131c2668051261a4d7a029c0bb001205f40ab865301e20dac1904051801602ec06f80890d6634640da817902fa181c26584c70cbe4c34185864719ce01447be85d70b9e285450f8a29143202343da8c3d022616bc4ee40518c0e0fbc26384cb0c8e014c2f2800b00120294055824b092a19dc2b586f3011a06543158050811b02345124053a59e000452f88090b12014a055c4cb02f640b43038647259e0fbc29b408d943e13745114089801602ec06f81370a9e0024052800102fa447c04480f105aa0c843298129077212542b540898016029405d80df026e00243c5854f02ae017e34483b88017022405880cd0a4e178c2f9827501760024052860b0c0e04cc00380270826002c1d282f305f203a407781530a7a023495886d9008211bca93878b022602aa005c0cd026609d4013805f01620a7405d800b02aa054c33583272c7a04ec0a680bd01dd0536305860701ce1c14236400b82f6017c058829d04ea04cc013817903ca189406680070a4e02ec004800101d603a429e851b1e422b240e683550252100c06e817b02f255dc359800b01ee237c3fd8b5114021f4c2da814c826702c402f80cd017610ac77a81199da614f4afa40b1819a09d40bd81790232150c29e80230162079c3c896e301b902c6066811900be19ac13a85430046146429e8e390a4e181c32486b70cde0374af48f630d6e181c324802302f205f450a8a2b12ee24f45058a31257e3e6c0cf84c304f60d9c400886d0f9a02c402082171366282208cc05f04ea02ec30586070112008c76980eb01de055437e866b0e0a11b4045c6b70c0e1924824817b02fa21d40b740898206033202fc0cd0206017c13a80f480bf0334004808b00be150c28d88b680bf022c06685e30012017ca3394e101e1017e303827507de002408c80cd0be602ec305800102fa1c2c16a80892562040c013950701d6031c1d38295064204cc635805f024d04ce05d80010892044c03540898bc602ec00480a5000205f404484a50ad604be76481288117181c7ad80cd0c0e04bc083808a825f09d406681190212181c32185d90117022c33b41098be60eb408495068233181c13a8643019a00240bd817903ce041c01185d91e4e0bcc07480ef0a36538433b40cd84ea02ec00480a50c16181c08c815502ae0ee426584c7099a0f4c07a80e301c20fbc493870b026604bc17f860704ea029405d811902ae0ee42658643099a03d426383d301c60fbc30580e10e160554004892702660334097c6070c8605ec0bc812f004a45a48c591e923e6417c0d88636823309d405281190b56194c1dc84cb099a040407a411984ea02ec05280010232194c09083b90996133407a8137014a046432983b9000202ec09080090c16033c06886d90f161a22066c275019a1e4208cc0a505da16fc1dc84cb098e133408c432f873e0e9c19041198c0e02ec004817d065e0d0c08c832114fe0dc433b432f801200040be80670cbe0d04182c905073e0c82176c009014a182c0be860701e20dac0e683210e0a0d1434487c284eb02ec052860b0c0e223426482750f860ee43828157065e194a13ac0a5111a02ec293854d0a8a3bc4075815504ea0bcc56486df054f02ec0bc80d929aa044c35987930f9e26544cb84dd132509d605d80a5111a153407581551de21514293860b02f605e430382a705e20b6436f87050cd657a419382bd04ea03643598113060a1e4c17687190f9e242c4cd933d0c521a0a39ec00902fa1c8619f8320854f153415346fd8c1605ec3038673240a1c1416c45cf82f205f42e797008ca702ec00085b90b8e04a2315caa7142218ac55a45ab801205f4b7c4583a84e20ba28bc0ef0e421a4208ac5ab07b6045445d85168b0305ec9bc440fa4ce06621aec51b05b10d3e2df86fd095d0c9633e82ad82f605f43038045146908660758f2101d103e633e817b02fa181cadf9205199619d207ac6070c8605ec0bc802303ce04bc35b90488177002410c87450012086405295e10e7a086407c835d01760004303844701ea133c23386650c7619d207ac0f5001205f41928ac71596086407c835d055a2b0207cc00904320294b1b800902fa0c9407a8acb0c16181c3828583222503d610c860b0c0e1cf43a3840f0b0216f43a680f50e0a1ae207ac0010176111c2c085e30bca181c976891101ea214c329860725da00240be8325069e03e2429c63b08ce10921a7d10b10a61cfc1a78b2e90a72ccc1ed8af48e9b181c207873d0cf9103e00482190b72103a3a3c21900121d1605285b70add1cf610c8009014a58da2c4ca6314d20f0c52f458180120864207c0a50add0866004817d064a103c566821901760004224844b122205ec87e90ef0b12293432c8b3d0e7e2d043398a6f094a092c852440f801205f419289110176103c0008449089a112c0bc85810e8a193c565874d0ce62b643a3873d15aa196451d90dd09ba084475a907108f244223a6c745001205f41928a5d017616040bd90ef0496219c8524745817616040008449089624440bd82190e9a1d14877858910a619cc25290a5049629dc32c8a3290a72d5432c8a588b130844a9390708b0305f487e440f81760004207852d97de442a207c0010176112c285847f1222) (ReplayFast.packedGroup 6 0x39c51e40f780162c5c4f98a89143a039c52240ed93f22ccc5488a4b1446039e0b4814b06d20b9413f93928173002c5898af1165e0266295811481131d0c05d405f8176029402f808901321b8405c81310772150476940b980be06d404480a70176029400080b90a82039c1dc85c3024617f458140b98132017c0bd81b502f2022405381e50c8202e4044836f01d502e604480a702f205ec02f81b50132078c01180c9001205f4190873d1da1029e004817d065d0266044805f014a02641dc85410a8e03ac05d811101b10266044805f036a0424044805f001602ec00480a500ea02643f980ed14fd026603a80b9004e0224005819f014e10ac35b8099200d02e602f800b014a152c1dc80b901ee18ec375810c8263002c05d80090002181c0ad80970fe629fc2dd8f5a821b029402f854b077202240da8109839a2c0a07bc0a50a960ee40da800b0e6a147421640b9814a017c2a583b9011206d4028800b004203dc39a87370a3a199405c82750012182c000817d06421cf41d3834306821b6c5a683cf00d502e602f81b5014a152c1dc80f700ea1cdc0a6808900a2002c05d860b0fe602cc05c8fe5120a1b6c91a866281ef017c31d80a50a960ee4044800902fa03dc13a832081ef01441a0865c811302ec0008089025202942ce808900be15042a380bb000204a40da81790a2d022602f80bb014a03dc08985bd011103de052805f01db03ac073c5b701d901d60ab80ba80bb05e40be834d00ba20ca02fc0510176182c0bc805f00ea044c07386d501ba52a4a6a40e78176017c03a8113197603aa066c00b0176031ca0387f280eb002c05d8075000204a400480cd29c2172405283b90a36182c0bc805100be4d7405694d5026a04dc2258be908fa0cea066c0bb00ea22240058607064901d605d805f026e00240be811106420dac074405f8176002405280d700ea0ee4045873d1e6a057402f408b81760004b70407581b2035c0bd8179017a140427f80752aee1b2a03ac179297a151430394930a4e178c27982a100a2043405d8009014a182c0bd800102fa51dc65c82f10242049c15e92950ad6054c19495bf0002002c223844d0c0e19e4306860b02f605e41c494230bb20e1cb8d87750d6e022c0b78075019a4eec80e407582f205f403a40cd811605bc2f380f70ffe03342c28189041a09241778f24819b05ec0bc8a3d26422334504408b82f205f47fd9027207e414c108932080a302ec00480a50002014406681310116039c1dc87ab0212048410b80d70da6036210bc60b0c0e150c070870a82130294066808b01ce0ee408180a5019a022c07383b900120d443c5850100a20294066808b01ce0ee400487ab06a21e2c293860b0db2146c36f860b0c0e1c2c17882a701d5039e2e485bb042d022e00580bb014a181c10e808b0b860ee42a181530649022e045821d017602940ab86cb0771022e10e80cd00a2002c05d80a501ce0bcc17a827b02ae054c15683b90a8a009c084808a81cf182c0bd860705b2039c382427b8012029430583a505e21b643c5421d819a04c402880bb00120294305817b000204841a8878b04f60ee410e89750db20bb4178835c85db010c10ec60b0c0e087213dc0cd042e014430586070b6e0876382858101e104c6004817d0261085e05d8009000205f4091812906a20c82066c0bb014a00040668217043a0ee407585b7025209d61b58b02843b085c066821d0a7a03aa10ec217019a0294004839b0f160e7c1ce8051001602ec305817b02f21b64afa82750aa209ec064802303c60e5435b82ed06f63c8404c867104390bb6005860701d20dcc33e427b8176085c00582710fe509d629f80ea842f055405d40cd81760554052800907361e2c02880a513aa0e7c05d860b0002014c36c80d10242048c2db836b01e1014e05d8001019e04840918cb91239014600580a5036a014c028854b0772033494b8e71026702ec0ab800902f600040be832105b2247409440cd814a01442a583b90b96067a028c051019a04cc38f82a9014a153c1dc819f80161baa099c0cd01fe04ca0a6c00b01760004b67413380a21b3405280cd0a9e0ee40048ce7259e014c0bc8577036a02ec0bd800102fa055c68c8f5126fe1b84185839f0cbe0c8423e85650251033602886cd02f215dc06e40b1801602ec00080ab82b6025a02fc5b701d5014e02880bb014a05ec0008351068a048409385bd084d01460bc85770176002405280010f160d441a28121024e16f45f083b88017014c028805f001605e42cf868900be02ac029805100160294044c6e70771017e052805f0b7e002c2a083b90112014c02880a500be16fc0058541077205e406e85770d11017e0298051001606d405d80a5000205e407580ef02ae044c348805f29da1e3c1dc405f801606d40298051017603ac07786910de6055c769860707de12bc265853280a7002c052888d00a61cb2028c00b0a9e02ec00480a5000205f402885bf01c60ee426584c7099a017c03381210d12197c1a2830480bf02ec09b800b014a153c02885bf0772131c265817902fa181c32f805f261a08fc149864719ce1bc433b405f826a02ea029c65300a60d0c055405181fe002c2a780a502f202c40288577019e017c055c0bb000202aa058c00b0a9e02ec052800101a202241dc80ab82ae16e40914089898e))) (q (ReplayFast.packedGroup 6 0x4384289808a86bb4424886835d06ce0da688585132222174c2d283f3214a00d4a7f83891ea209a418c830117290d9e353910b0a2643f43288f971d3a235c468911107ea0fdc90e88ad245a3c7478c84f90b4a0f8c45283cd090a1dfa1aec6a7221a00a427983552216144c5dc83f306ba0f3443c921d11fa4fdc046435d889a114ca85907086ab1ab42ca8307005213cc353910d21fa194475a9327089a0e8219dc0011e910626226818882270cec88990ef2212437488783bd040206cc88884f9021a0eac1f9811320310d46353865111b6209488788512c8a000485296cb20e10d36852922720e10cee88991090616443486e833b033f194435388d1245a444427c888307e6067c0d58f50867743bc00083bd0c1e444487e84f9221a1a2c194934f29fe3c448388453079a21fcac9882527820ee43c1865d0cb6082c29893950eda4064a398fce86531a2c3b2875f24ba54d2192c22f2d0e3c42187c69f22210c2e00083bd1e910c160d88eae85df098c176406384c618743ca871b0fea0f9403142edaa6a17ec73542ad89e600a2153c02f01fe015c06b80dd282a080a141c0e9286e03ba13dcbaf1f2a0642048c001263a3edc29188f1000a02442e3950084eb0ff47cb421d85764d1c2839484843303bc0d5959a842f3944257420180024a4a07bc62101ed078e46d943f104a13cc0c282a12991073631095bc836b074c20a8f50833f236c75a8825089a060c0c4c20b1cc105f6289933482f73d445c8952c82f30aec07d801f0ed105be3d29534801b00041dd80ff000a141c9c3884101ba0d24006416980020eec3f7414d800236a49cc83bb17b600120a3c14727b1052e28983fd26c6051e7c693ec8287144c40c408f8002023c386408583ba52ac66493cd07ce0214b8d4115a7b604549bd41338a260baa098d3db26f6044c08ac29905e60792089c0010e1a4dc47e7851f01010436441948d27d904261fd85d281f30004ae640f7835656f207ac5bd1d7103b640c9341108d039e0e3861d034d0346000860e819b487490583e12996066205dc1ab2d4102e6ab58eb7100d02c61f9943e811f148c7db8143011e3ae2056c2af28a5029e000870c814b0b5cb5a408d87125c5c3888ede81170fe476a8bb92e1a193427990e7005243aa044c5130ab5021e300931b1db101d6000936c80bf11fc217405d883a230a02cc00118cd014e2ff805307c2137c27493d50789014e4408885245a225c1e284e3242d01460cc83f92b15006e263968e801b166c02c8146801702fc0e5802080130014000c01b0d1a002c05d817b02fa181c33a867906f6003400081530afd000600580090036179430386750002133c269805101de212407a40518036134c00084cf0016181c33c86750012179498786f101e9003600080090431000602e8053001a006c2f2800b0176002405280010c0e19e402f87c909a6111c2b5805080bf002c3038675001219e41bd801b0bca17cc05d80a502f600040be8273014e04a42b5846b088d014e006801b0bca002c05d8009014a05ec000817d0c0e03c402996f7099e135422386792c9a029c2b5812880a7014c02ec68d0035014e00680f10036002c30385e501760024052817b000205f4044867905aa014cb268087014e136c903812880a7181c0058679003602ec0bc817d0f92134c05b930c801b006c05d815301c2055407180ff00a6029c34a80890036002c305817b02f205f4303870b061e19e4abd955d001a133c32f400d81761e5c005860725da191c75480fb00ba0344089808d00be00345268a4709ba292a02fcf8b129900362e7800b0c0e4bb4305817b02f2017c006884b042218c202fcae715d21374571405d8016006c26d85e5017600240528001240e049a029c00b0c0e02ec0aa8153003605ec0be82730d1a19e200dc00b0c0e017400d80bb014a0004029805f077201d407881290b7603e202fc10300bd014e02f80a513aa029c045805d016202b402f807501e2014c2fe80de8117017400586070036017c05d80a502f600040be85490772034403a808b024603c405385bb2c9a19f2058c05f014a02c41cf83a7075a04cc4ea40b180ba006c005860701621ae4078867d06ee1602058c00b017600240bd817d0c0e055c0aa82008113002c00486070cf219d4a7086b880bb017c00580bb0012029400086070a860ee42e185b70b8204a453f867c8037017c00580bb00120294000801b0a860ee42e185b70fe6014653f81288037017c00580bb014a000430392ed00a215341dc815b01621fcc00d828f07661d0c35c80ad16ba014c3d6813501be0d0492f806a80a3017c028800b0176029400080e7011206d42a783b90b42022c0ad80b102521fcc14185bb0d72002c05d87f300ba01bc30586070dbe1c3c5ae8329069202e43d880ed01ee02644f58af515821cfc29c408981ce017c00580bb014a182c000860701121c2c38282f51112054c75687c90b7604845ae83b90276041c0664089801602ec00081090112056404e408982120dcc044410980be022417a86910b01039e073800b0c0e017c05d8009014a182c0a98ead0d7229fc38285bb13a9039e05385ab00de017c028800b01760024052817d0a9e0ee42d0813102b61b843f9836d0cda3f941908329068202240e686df01721ec407680f701322a044f58af5142a) (q (ReplayFast.packedGroup 6 0x6ac1b743298d164e9413183291ebe58a4101822d064d0bbe43b81e385de3e0a089c64d11365682002c00521dd021e1dd8540800b170404380050dbe44342d185c303c643742e7910f0226137c300923d11a2492474e920b243a06cc88a910b0ab2065c12085ad21fa2084852803528b916b642896452b424294a2490708227443c26f88d124923a7490581b30332065c1af8f1d1e32444480c85ad02264cc20f1c5c3000a078c88645cf8c9a44522e1c0870b8600122e5d20b243a1e640cc8197057e090493e8e850cf9168e00285a3010d170e35783a08b830014043827702d2443488a84d7089a16d6b8893868b5f49240b845a38d560e8213bc3bb0d81078e2d79114810f4424002808725a6078c88690dd222a16bc887864d2e4e492492581b303060ccc74e920b0bde3abc26b873b1e3a3c64885835f04ee0b7422784852ce656020f1d109010e15c4002910d21ba4b4c0f185a3222a16d488685590c9a44441ed910a8b6b44342ac864d077a444435a851108a641c22d7d66d0e75168e96991150ab2193438f86ab0d661b7cb938e9d2492482c43b800316765664484899901fe406222ec78d08b9078e0438005221a078c2d145ab8ab20f6a2d1c5a3222a156417592d311b618043e3923d0b56568490b847f089a39ac730824104163f522d5d0ff07b644122d1c2eb222a15647db8fe908fe0fcc21f8893245a220c88841e3a1ba443438f82eb25a60e24a9683f30356078a2d0c6a307b7180498d88af1106490c1ed944c810f021c88444c389ce0f2a043c4c3000a437488685a1010e168c26f910f0366442c23b8f0907f2530cac0910a8b470164014800309e6443c350910a810f44342d184df21fa19448859111010e443a2d1c02909e6442c8878bd90366142cabf80508b431abc1de80d08987130c002400180024a822cfc0010ccd1626000928082a300040a8458580024b9a2c0c0012a6d15fe000923688e7000423945778002310a2b9c0012a7115460008c68823b000408e454f80025b2a2a3c0012531150e000953a8a830004a994539800249fa29bc00129b514ce00092268a6300049fc452b80024baa293c00125fd14760008ee08a2f00043f744e980024c1226fc6a32221130e00086af0c1e130c12bc0010006494c35795cd0f321a2cb8b953504d2099c12b92b12552168c97444dd83c2008226dc65121f9130e88690fd00021abcae681fb221512f67e396da896b5aa49b8447787f23a0c76b887908fe23649ef94d288d7215c71341fb8ca21e6434597172a6a11fc120940f107622540fd86d1087d001600290ee858f1f5cacd4113854a0a8c13b82c6800b0014089846b08db1ac41d0446ba21a112688a85070df64e1a213c8d7115a109a1e7c115079d10de2058130885f5c540508ba0884f1a9c28988ab272213c220ed2cf07123d4427f93b6879f3f3c9b885c301010ede07987d9002d0d9ea6c83b70f0e4eda061c3bb10ed0016889910d022643741b383c30776001406188a9079e443c0d991112216051c1f98f2b033d0f3e353910f221606cc888814721fa0fcc328881d1d1a41c2061d10f22221c4c88581432031001600081130742443486e836707860eec25581e7079e443c0d9841d22221c4c80c9071000a00d485280a107de5c540618ba087df0f4c1f785f707d90f3e88781b3222243f432883cf114650c21b3c3672225107623c832486cf044c86e910d00020eec100860f06ce4f1c20f84ff07cf3d449da838886cf40640d881172216144c1f390fd065253fc8528265090e2204707924904820d9c9ca43e78ca20f3c4518f96879f1a9c328901920e20f160d8881c8787000496e43a180024df2089d1092226044c87742ab8c9a144c3de88af0555067e28894908227044c0cf9661221a445488582c18c9a235c45685590a260aae7cb84f10786135a0cfd0dd02265984886819f222a19342ac8601247a5becb93924905560b041e283f3221e492c15083a085574924155885d221d0f161ca83ec874350fc27993e0858300041de901b1fda5b2c7ff88510a22405a0cfd10d222a598432683a12e4e49241de819f10ee0b04358419f8c9a0e84b939249033e0b063599019055706c41828171272a493c16082c306660aac13b8f1d1e324a921d0d4ab072b11fc39d43938d1606c49ca81970416090473084911cd50e1e23f93aa86df3d44b318e6086d3538404e434d80020d321b3c20b04050d76105857286ab0ffc2d681bd06a30a84b9942eb8c9a19448834113a212444c175811321ba0d4487790dd06d20afc887835503660664417883d2ca6442a1aac2bf03660664413882d1192239431e911086a31a9c15f910d06ce0d4487b90ed06ba43d427c8651287e4f2c2ad4351857e443c1aa835121f90d560d986a706aa194475743698d5a1df410086812dde000c1c98e7305b10d9e356877d0d0220342ca42eb8226442488990dd221a0bac0cf836905d612d40bd838905e6105425e82d886bb1a9c87890f721da144c27c85d3021219442d28eb507e6405485084532d2e41b21aad0ff08ee441408484372e1a405c93483f306ce06620cfc19f21f90bae356877d0b2a0dacb7782d88227444c08990ef221a0d7404591092216144c1aa910f05d644421aac20100520d5400184f30d42443a1b3c1ab26f5022e35390df21ca) (ReplayFast.packedGroup 6 0x1cd66799649064d1cb635386a323b91c6635191c88e1b422cae290448e0b0c1c93642578d5e095c29842a9857e066c12095b70cfa132c15484af0b722fca37ec3bb0de70f3c00446e787b23d441c481ab06021ccc37381968dd7121c90e86eb0de30fccad446eb8c220f647a883890d160c04399940f0dcf4ac4b4446e18a623d441c480032bb60c04929832719e61e84a9a46dda39e595c8cc46dba94219f236ac61f00b11b4635190908d9b185434583668d971a9c86446bf8d5e1ae630f83a08b2b1ab42ca46b781ae5a0406e46b59ea221bc1c446a18ca208449ba469fad764d54a2846958076029a348c46711d9118603a84608a5b00c42964461823a118486e440f82063b4c074850b057e103a230c55108c1183601b800888c30efc335907108c21834344c4672ca11836230862908c243f485280c30d06443c30690188d0708440d88fa917a511861df9385077e19ac23046718362383a230c66f214a4424061910f0c760efc2a391130a621ab4251911108c204242e9901907e603fc0a8466f877e43f4335c03b0011199eb28887d0cb23f4a31dc5f70076016c88545d78bae18ea329c1b90f3919061fd947a8c7b06e45d6463b918222d231bc1b107f61dec0cb4631ab2a18d2315c6a3237d12de25b88228c5300f4426460f8ac623b2306c4672411181e1df8467094517ee01e962a8bef0efc00445cb8c32172a251c68b261a150a234c6a7239510e62518e1108d210e43fc9542894700c470892570872554425145d78936158c7f34555807a029a061c2111c69022e88680050186018c0a19115061e0f64045864d1f2e4abc26b44db806a09a41024143800a136c0a1451f8c32187487c44db8c32227a23ec5070051050e002814306bb187487741438652443400290dd089206cc30286192226144c23e90fd0286406479590a5090e399c2078e0f11020afc120924906ba060a0a1c5130c06211c0a1814b05421c442aa911088fb06cc302865110a220741a64449861e0012213c0350dc50ca6031910e861f186c88542eb8c3a186c87841cb8ca2180441e88d111921f540de83fd002a2074ad495f68187186487440638c22001600282eb2c72018a048c263037e586497083e510c2533a031c09105d6072c002910d00c6445488596610c9a3a7490a921d112e3efc41090a480c7030c04882eb039600140318f8283db1ca40f640c38396024408b910d01864454889910b0d864292061c0051f7e0baa048c2eb0396024435780c28123072c1e1830f0122072c1758005221a0f0c88591132222144c194910f0e263efc7c190a5057e121c4804091800a024400281cb05d60f0c08b851f04c65864111868f07ca080c9a788bf0cb90ec628380fb270e0fcc1d842eb85d6072c002910d21fa09dc86e842729f611f2213d1150ab202448859561048253ec8528487023e082c1088e6108f241c2175d1130892443426d81cb05d6597c88a8559084e442a23dc475077111268898005221a136c0e5844921ba597c17581170a3e445439d95fb08f5112626d910d0892072a2e1c68b0cb9136e0e58005221a136c88983bb0402227c86e85c321fa194490a8601112e20f432883bb2216444488785131042156c1a682bf2c81170e1dd820121fa19448858f9707e6107226dc4db2225147e2058f8529ca045c07f802329a2147c2668be889b70014b61889f21ba072c2558005221a045c3b783f321fa194423dce9d11b2444480c910f0e2606f431a439590864cc2187c30f2225072e8848395039658e40024395a21a11ec1ca81cb000a445487e95bd05ae55842ac81ab283a429423e8283090e5ad407995a1203222541fd963088f7072c002963908f511f6ade82d70bf6558223dc39503960014a7d910d0d5e43f485295bd05ae5584328848703560a0c28a80f301fe443c80c80d107f6005c2e187d7222221e4441439583960014048910a8397072c884910d072a598488982c122290e561ca800484b309649d14395a21a444c289847b07290ca677283292d7d11ee1308ee5214a000c2d2820122210e5626d86a70c0220f40be8265072a594c8874395a14a591c80c41cba1ba442c0e59108833b11ec0ce41cb88fa072c002910d0bae44547c1871b072a4aea2ebd11305d659842eb91150bee06fc26b873b089a11fc7c2956f07e6147ca1f87ab02ca13cc33a867d2b92494436e80e48bf72e1c141872901fe07b223ec1cb000a11f41de82ee88fb072c002910d05d659841de93a90d164f049d28531037e1ac419387890cb61974226820b0aee484c960847d104617840c187ab035654d4b8b8f51048211fc1f986ff245e41ba2ebd66105d6180496084530a9e41c20e5d113000a175c2fd96650c0e13e4887885920323a3c13195af2b8206ac0e5810d0192182e1f993da8c0f0014b6191108bf70ef419480d08baf001488685d72d8643f432891130bef137c88884f9221e1c4c42c8eb511a204b480c844d119e0a8435f80a70ee6015c33145d7a21a43f432883bd01a21a7400296c30bad179e3c283892a5a19741f981ab0416582a2ecc20b04821bfa2ebc6012636444444183f3275255b49c0838881230ef416b80908b9f321c7c445c38d5e1c7c2ca877d0dae13ec9fa426184c200d4a3e92f715c1170623f83f3011916b60d5817b034d067624b819c8b47)))) (q (q (ReplayFast.packedGroup 6 0x8fa228d211100616c2217c84f10c5107601684791d1a04d420b8e68882b0fcc1f7c0fb08390f4607f970a872723bc1b7c1550f590d9ea55841527b658f49bd423fa6f653f49b841318d824132063c6190f323a94a7740c3847e11840a180c3218a548c86281b3217a56cc06386cb2c0e1a140148087218213cc85f84ed17b1031e40e860111a2418c98d9249005a06140c182a10416031caea85f91a325c2c23c9502818f1ab43be96ad0fa211e485f40c386ce11840a180c70262548c35786190f320e841e8836f0496194471a80c310a217bc10586a309ce13b4277882f2122560c774436f8d5e18641d0839306dd0f46342877d0ed60c1c1b7824b0ca21d321b7d19507a2465a098c0c70d5e0d9c11f8461028604c48cd831d10fa344484786190f3253bc1d0876b0ac246f43be86590caa114c8eb94d315ee13e41de8af925621422098c6af049618643cc83a1237a0dbcb0f91d709f204c21c9c3bd0a7104c632881311d690dbe342877d2d7a471c3b58553090e1c12098c6a126ea1134ac4908e818f0d9c11f846102860dbc0989523018d04c612586511c6a21442f7820b0e5a139c27684ef105e5ab42268ee8818f11840a1823f06ce0dbc0d98193233e0e4c8ce80c7232e0f440a3814b232a0fcc37e9038818f467c8ce8713077a186c2749087021a465425583f103ce40e41f780c7085d043627c810d29620fcc098903887271a14014919707a2141c8ca436fa3b20dbc8cd8039287621f468882410416029c8e384870a263544707904903565cba1b7c6a705d2471c1de84e90d42423a1b3c23f08c2050c86191cf2a46473c0d986dd233220bc4138e3501864c6c924820b211a061415085f91a32113423c84f3079a46ea174c65105490a8e1bc87ac847f0a8c230814305d208fa0c4c4870d1618441258651281e20ec44a818885d31a2c30886250e720d9c36f86af0f32095c0fd85372b6e534c20890bd1efa4654120847f233a13e4a0786a30b4a21e447b850d0a1e0f3422882e886cf0f64345836700720c74a1d887d1a2256ac120826704161ad41f9839306de5c5c23d90c9218e144cb868d51217e107c803447b8d16121c94286eb0292225409485530eb2496a1b3c68b0c220d9c86486cb2b6611ec7cb8e9d07e6482c373447b80521df41e184f30cb657fc85f43678d16184424383670dd620ec44a847b049619440c4c1f7031255c223dc48707b2467c8ce82650a26222c2d29269232a1b9c1dd841f0ae640e4120867086cf121c014877d07861b3c279865b04161134a8b919f232a1f2c132423f88c2050c3458611047e43041de80f90d0a4d3c360869d218e0d9c85f84f92b264f041dc85610f06196c226859b1d6a56cc01c9458847f11840a182a30d16064c11f86af0a721e6412b85372b6e534c07c91b9048256fc23f91970822472427c8441089a39841058577023e0c6c35e4441a46255c2208c77d08025af4a8d8b970cb508fe23081430d1608fc01c831d287621f4ad582670d6a11049a7840d08220ee42b08139024d11063458d112876099c43e95ab0d6a0e4c1f9861106de5c5c3cf91c9088246e42c0841b082e11ec32d44418416582c0d581b12e5e41121c9c0290efa48d432d436f899212bc2b385c724dd08fe230814305461a2c308819306de0ef407c868506ce0e4c125823f28b639c4376423f88fe1104adf86ed0aea0c6c1bc8543041608fc08f802d2da1150e3458e610cba12443ae95fc88831a2ca9a85430eae11021c9c6110d0a1a2c1b3934f077a11848ce919509f2564c9e084e90772421c25187830272114c2c9865d079a082c43c887f2642482c41282a10726036c07f903886df11a48cb824b0ca24dcc35093750c02493c386820b263606ac1b791b88c4f1ab43be838e854b09943538d148547118486182a308c2050c152943b04ce090443e8d112b56095c35a91d307e64f644459269032e06ac0d8972f208d0b0e7e79046854b466412583d903261a2c16182bf271a20bc98d8627077646ec15295b705aa554caae836e854b466415f938d105a2394417883d0496474c28982a506e61922313c6c1067615ccaa9817a85871a2c30881930586189c30486ef0f3253bc38794d30ac2142c446847f0eb73d440d58e0e8ddf474c28986490dda0de473894a101e11bb6345955d04e61b3c2ba46499cd65284536462787b2064c360833b23a6144c2b9857504e60de47388fcf08fe19c48234575851a0eb431395e51ea115cea9a8e6b0a861e7c1a7c4c7095d0b0e345861106360c5416180d10ae646ec2bb8e610cba15d43ad878323a65c5c38784c7069d15deaae86b52a6a39ac3cf94988aeb1a2c367865d23a21d6c2e9953507e64aa2161c68b0eca1d7ca9a955d0cb90a9630882bf03261a9c289940527b21bbc376847f07e61e3438886750cfa1924adf940a854711848618461028647141de833b23a21b048e986151f463e7cac993c10ef64664125868b269e0d9c1dc91bb0aea1e0c27c865b0cba11342bb820b079a4c84846887910f60a8c152920b0fc2066c0cb804f058606b4a8a477ba38a19a601c80a6864b11e4a25822f064a0e84334865e8eeb1c4c40c477387e650c23a6d2230bdd00be845802f0dc50f460d9848707f2215c1e895a88e8f114cadc474583ca58ea39fc3a7297a5cb239ec03f0011) (q (ReplayFast.packedGroup 6 0x6d61ec82eb232a45c43fd83bd09d2421c2298623036a467c8cd86a709ae4684100919d09f21c4caf8933b037e0a843aa81371f212066b78937087db03fc9ed83ed099a506221bd591032610da175c2eb00091e4610587908e070ef430f8702902b186c403480f8366186c16348098ab25bea1b3c3bd0a4e0d9a403c4530ca21804a19931b08fe4eaca2f480588a6135a400c0ff05421ada3ffc21103f10b8e171844d267606fc07f8755026e52cc06b47d391b620743e381ab0fa51fee7f481cd05ae007c9d047f9877a1b0212fc32704be51f23fac3bd1eaa080439647ef858e4b040d5883f0fa720543fa47d1805616342c895f28f9f0c9c3e6ccf30632551201fd4af032208a401f419d97da067433147cb8e7e1d163a2838d2c75002ea79800b064d1ed683d81b91fdd1ec6735930f2e2d1ebe328864f23a91e4e3ae91388f2306ac0c6478fa61a3e4c32e4083a85a071c0418008892755b4ab7849b17051036249840d1f09127624e81a88f0f193c261477f835620aa3bdd36917c6064202ac3bd081636a442a800909a60154a0c44918452089c248946c8ebf194432691a68ebb194432691408eab0c9c12d87ae8e9b59ac0c842e391a248b490795fb079106a631181a9034a0afc0d582e28c5b11fc316470d8ca219348d04085877a021400442ab8d4e0aaa160c6a70581039630e80e48e0b1a8c47d46fd805a4d622c4c6210b11169e1ce85a6871b0bfc1c646ed867a21aa254c545095105e60bc96a08bb713242ed46dd851a2012198c4cd0661006e0bf801a8c5b193c3aa45af860241ca2c4c39d2cf515b601c8584898712e446d447788a65142127c2a5229907ee351916a82c7408405987c88187058c2b640b78c5a411a047c3bd1e5501de1de85888037030c376824f011e1b7400d81fb00ee465484481b30186118405b814280ef006c36e808f018611841fc814300ee1944235921d24164dac3508f7888d721e42618e9c80ef118404786dd0286006c0fd80c3210e11ac03b903883f706cc23b91950ca207ea23bc1b30b5e114c23b8f0b0383144c8cf401b8dba023c00d80c308c2466c8de8651028616bc84781c1209206c405b41c18186054c019801b0a6602cc37e8fb3012a476423f8241038206ac92784ed1c1d070605996db0042525ca4f96f70732070236ec08f07b2006c0618461032646648e791bb03660fe4382908d00561c3423581e70db911ae0a9802b0a6602cc7d9809508fe0904235470d88c24432382d1bb0422582c1c082ad23a11bf63538d150326144c9ec83e307e611fc44896db020a528c0f2408f8186023c376c4610c9117662ff85d88dcf0c740a1464984d250ec0a1428180661612047c08f049f030c230810d8b0a00cc0a1408f8186023c0868f9d2371043604786e70036030c8de9195237247040d986510a9e1a9c40e9088811f1b9c00d80c308c2064c0868281011e001c0f3824f0c3e148ca7c950502a6050a127c1b1000e471c7bd8429049e285c299908a811f030c140801b0dda153c30f86fd03660b1c7f985230c92023a37ec3bd00124124019808e8ddb030c140801b08c2471c12786fd0285093e0d9865108a659141278823060e48f49f594ee85033e748cb410d8dce006c061846103261bb400381b103ce04343288143006616bc382854f1dce424c775908f0d4e0a02382c0071ef61b762148a17001116be32886dc821b06c400d8193233e465c8cd810d0d0a4672140c8d1050216ba376c6e70186118437681430066029c37ec033208a422c07f8153026a19c44488ed3172e048a376c01b018611840a180330dda194405391c708d21bbe0d9881c8ddb029c8cb46eb8d824702287d11f2a59006e287801b291e030a31bc1e12b4915d635184ea8ae711fc707401b8186143c01985850035103e15f960e858f1944407417d854221e4163970a8233040c769401b80360464061850f08c2410c8dd817d232a19440d881fb211202de32881530f5a02dc18382412446065a0fdc81d2a1a1a9c40f85cb238105f635e91b88233006c061850f006604640be857307f601dc3288f970bb2113422981fb036204d42fc80670416027ca94939483f707ec309909280ef030c207908708a658bca62847f04161f247568077280d103e0d88637048202de09a815b0066054c7568095024611fc05b8561081e0ee22b9c50f018615d42b94441889a11022bac6510362143c06185d9089a114c2ba83bd0a9e128a2bad08b02a617e42ba87ac8ae71af48cb417d823206c423086e707f605f48e88883021215cc43c417d87f61df401484f32afa0f2c1508879298248740be91d28dcf143c0618461238a1af61de85268233030c28780330d7a40e432885d9089a114c0a98ff30f5a04d42fc831b02b6019c0918bed016e1584080811907711b7622985d88d7b118482346a18a160afc3a1401b8186143c00d81351c7a19c40ad8c86803700cc7b980a7003519c601981352be507ee0fd90928c9303fc769401b82a603fc75c8fcf08b61a2c16285252b6e1e64a6982cf261a104400d94d482b700cc2b3815b024513ae74e9243243a13ac1f145d9a6ce139c27792328b63482c92495988b030bf43bb457785425ccc4174575860e49522b9c5cb23a5150e23f844d0a6f39ac2ec8e608a1f11840a1447b8d4e467a11fc50b07e6) (ReplayFast.packedGroup 6 0x4e940df83270d16179a424d19509f240e442c83eb233d211e8e888832375211602d85d686cf0d9c85e8845108e045c8cd48478c460f0c8ce883f207244cc1de84490a56421c38986c1233d1c4e05081bd0e261dbc1f988e70c69211624990fc8a33320c86e43678c46045c28c808506ce0e822ebcc830891146628c85d6907f016c042483b85723b42005c0ff2676002a2aac55501090fae16983ea901b03fc99d8c9101ad1d1e30e83a08e2f423410892f110391a063e99090821b49ac7df810c8ba7443c88481332221110627c885883f71a9c0fd429980524722137c0292d5a13cc22041c98972114c0e442358c42082c11a823d059a4c4a0d2c4b90e8d059e2799580821b5abc0d2816729f61cb408691c50532465a086c16704de0694396810d0d0246548ce919f0ba604241fc903903a2466a340c26f0d020a660a186510c3a09bcb149315283a00cc0a98095013a0a6423f8917100d1a068dd91d323a2174c08483f9208e07448e741678c3a09bcb149315283a069435680d100521df40b3800302a6025404e8299099a23bc47f876b0a0232f21edc71707b64c6c2758433275916563eb921d07f6086610c83e082cf1ab42ca877d0d022034adb86d70d1a059a340c6ad0b2a1df418f880d0cba1a2c34043838f0a0e0a25bc4b72661200672e83268e53467c394919c8fe711e49ab41a5834a5abc42147918a261ef441e933520311ca61fe81bd028d09ae8a791a1212a0b8c8ea41a5a4d600cc0d280090e5209aa12cc70d04b109ae3f98790834b069439484e9100109663d79198834b0694274860504de20ecb14825902a620fc13592fd0f5a0c9c20183410bf11fce0a982d71f9d1e460198009077e054c3c841a584de18740a981a48e53181413040df81be162c97c41cf8e5252d40e780271a1a1514a6f43b38b720eca06dc13701b5069601987f3012a3dbc0d24791907e1e4475c48438c3a001241fc153006622240918343064213ec004483ba62a187413780332c320a649af4059877e0162419c6a9234120b60de881c84b3185c12c4815975e197a403c1290bfa048a3dbc3bb0f6d124eb1996510936124a400c1531001146620385192ad9124e2498519118120067898fbd0e9713343a5440b87f6102a3f3c2210409097e9d4861704bd1ede01c96dc8f6711e4746822f289650bc3db4795820e146c76947918b6e15ac2f585248427084c9c9476580765b7210cc50b05ae08640e646ebac66594423f844d2c5d1ade68a96128d3f134c17087c88b234a0c03e41b98d461aa48b6414b8372052a26fccf30f6510de8a384138bee00ec86e405f87fa017c1ef440ba8f618021f6c03b0b090fae30f8fe90a460b5ca3a43e5829201e21b3c2632d92586414983e50eca080a0cec03900c5062e0c5819c843706f41ff933128a20054319821b108a5522187c68b07d63982090c56b0b220482172c4530d3d07b616b81cd170e07b49d041b5848253da0a6c7e700f902160da814d01060ef40da80850d4e1a8c8e991d10c3e5b1a042c1b501060b948be910d077a002401c91990066430c12580850f5e493c3c89374810b06d4041910d077a002401984e9010a473c03b861b2376080435791d123a613e420983ed01fe1adc1f982a111f2220a172d73d036b0b940419147221a0ef427481b5211a4664041801b23aa1aa43d782110dde473cb34937521850b96041917d05ca1a8c35491d12d864752172c083228e45f40da91990f2a020c88686bd01060ef488684e90106188c84682e50f5e130a172c0830c4646ecb6191d109f2104c172882326360f2c1f983ec85cb42341088801030d06d604186692219020e0da814d010610dc0dac1b501060ef400482e5061e102c274803309be0d9c37544dfa0c6557c35186a921224b5484a440b877a020c26f834d08a6135c88a840b0dd7194440744df8ca2092caaf938f09bd0c3e1de8009221200cc85f955f077a1a9c35486eb23850b960da83bd00120214172830f09d200e4843919b08a6135c8d088070c364b54381919d233e13e438995f108262002403c6a325aa4672187c3bd001202141ec910f21fa023c288907108a6135c88a840b061e4a7457b803f2222444c15084f90e2657c2205c3bd09be227c30f929c86cf1a7403b41b587b2112404183bd09d206d41b3840a8fdf1cec84a440b8ca20ef4274840b0fde114c40384d7229e203c3539609229a187c100480f88a64d9a403c4530036203c26b91da8fdf19441de84e920ee423c00d90950d52214435e9062881746f48a190892c8a006c9249727238506d604183d9089206d4205845309ae19a4899801b2341102e17280a6836b0ef42748669210d020e041814d0106564420583bd0f2a1bca041c1b5077a1fbc403882d09d2020c40a86a30d52460496a9184902b0ef427488152109020e1de862301fe020a416d73d21dd201eb9e91788fdf0ef40da80092e7a43bc01c917085cb442401c9194836b0f6417586bd03690b8e22986230ca21fba0dac1b50ca20ef41ec82eb09d2186c17191791eca3d8485a912b210a084416384532582208c41f81872af207e41728245049a0cac434885f09ae0c32171c3bd09d220b43fd861b100e186c32883bd09d2424c35382e2905b1fec41048078fea201a410c65122864224b0a87d2836b06d41ec866905d5))) (q (ReplayFast.packedGroup 6 0xe54303910e83db193c0f6904e85cb474419b91ba85a75aecaf19330811b0f6439682d30a2650149ec847f07e602347bd42d3a3820cdc8ee425fa1fa04b4421425387f6222c43f8e1f2c2507fe1df836483db187410040b18a0e17c200cc0b1228a02c400c83bd229e42bc02d8085228e40842ac82532266097c274907703da450c22981ff1126491c916934928a209ae105914927820c3a0f6c05b00320214311811703da0fc431183a10ede1ac4203935708ea125a12fc0b121b9094e0588518831757d4b698d18816302c400c91cd22163f8c8cb864f04a647142ac825f23722014845813509d218140c580ff00162104b8584f3068e560c919425fa38a04fc845861d04224734327931305ae135c22683a126ae1ac2129d1cd232e589c03a908b0c3a1e1a0f4d56105ae0a0a0d2c4e9031700b409a818b24f61d4c2b585ed0b1a39a20c5c4fb06420d041d386fc82fb098c96f8f832d920c7c2ab412d807a3b92058c019077a02c409690cb02fa430c41086a90c9e1f4a0bec07521961aa4311878720c504b631183bd003204b40be82d32b264ea49d28531037e062c358417d80b604b4058801902fa07bc13583bd05a64ea40d293a5037e14c434583270d621e2437d865a834b07bc31187af07820694169908d04224c4c38d868b2a6a090498681f7089a07a20d2c08510a6411a0bec05b0162006409681a502f906a6a019348834b1ebc354811723761f4c844417d822e470a096c12d00ea0ef4340412d816204b40d2805b0c9e1aa40be81a9211e42340de83ff0ab250fc235923b0e7613dc3eb88d9089e1224a9541a98c461e1a0d2c05b0c9e1aa40be81a5237a20b484441a587e221720bec08510aa411a096c0b1077a0064096909500ea1a0209fc52b089104b68ed805b0422188c3d780852626413c0de82d71eaa2072058c0b1108a42f2058c3bd003202c409f805b010a05f481c825923321564224811709d2465484384532df6224c9e09247025905f609f8623077a0064177413f8162016c1de8681010a188c2eb9087233640e48cc813f03da467a09fc2e5232a1c4c26b919d089a4d5a058c019234204fc2eb862316fa126c5b08253007a10340589114827f00641de91db00b64754042904f027e1a0484a413f85ca470c068c56d222902c6ac9825f077204fc188855f024d00661b38019228a42bc1de80b100b6034434080852042451c8a1907708a65b0c8a584f9079a21ec9e087e1025b231c18740d1a28a016c1de8681010a40848a1914907fe451c328862320ee517c1f5931b0fea1802058c019228a045c1b38019228a02c48a38651107e4084857873922925b0c35f914b2c12453424e81a911aa09043f4921908921bfc105832d01a241dc7468479285e4b92068c0a100fa01e4244835b10c902c624990dc80330d9c058844123720064068908b0d163d7c9d493a5064e2fb43a840d181a24714328861705320692068c0d10a5a422a068d6b7239213e41df861701a21abc09688230b5a5432096d31b0ee60f3200cc0b108820d9c00c91c50ca2471c8dc861d05321754845817d025a073c88583d1047a002a1e8c0290a0217e43cb8c87017e159c47f412da38e46e414c817d2392442c27486090b12472c09682a107a105f68dc904509a206f46ed956b02fa442a2eac65103490a6627984f90531006629680b1077e471c30e8201016211048dc91c909f218741b3908b04221fec0f781bf26761d541d3885f089a594407f963b0356582c1f980232c7a5c6c2ea80192aa619e242fc3cd264221ec15087e101fe508402747fba3724114b088773a902442a220c0b121820d9c22093430ee6422c20e910a8ee7185c1dd820129064d0c822821101420fbc9d483f32bca54b40d59529030511061b380b10882471432891c70776520c23488db0ff61dcc82247fb8ca20eeca418469242a486446d861d104a06fc99d87550f0a4bcc10582110cc611e48454773904a0eec0de950d221613a484544418162119cb28910a81635b0c05842e38ff60faa058c3bd06ce110421880b10ee642fc17188218d02418a3b9d607218e045c21880850c4607b42188085200e43140de8651219250c43e983f31d1a418a340c4e9089102c62208431010a02c41f581170162110421880850c4607b2058c44108620d9c340877308920ef4274872d0ca22084171909109f2564c9d4873301620e22429c431010a410c1718ff28ee710c422483bd09d21cb421880850ca21f4c42988208d0311041b381170e5a10c404284490a561a043b9904d23b2424c0de821101421dbc0c183f32a511dce32888550fa6423c0de87730edd21763b78407092e216623a8503270d125e24b953c89cb13cc27293bf270d215621880850ca21f4c7f946818e5a19443404441877a0d9c360805b23a2474c22091cf0d164f0408b934f237613e4ac993a90e660ee4a9683890f0606ac1f995c30cb91106042904710aa11048dd4855810a411c0de910d0a5642343b7950d07e622c2429d08f2122424c2208ff28a5b596429647618d5a1d82400c25b1001213e0e9817b2d69212e388952c909313cc09a88408b1318743cc858907063a7c72b87548bcf18741e145499a321524b85436786ce465c92c910a86cf0d9c422805b2d8602148999195077a4674424919b290646749d495930e66) (q (ReplayFast.packedGroup 6 0x24485f412d802604247f1861d0032024407b812d02da0724b5a81d10d1605f41b9816b0eaa1e2432e8347101907267f1861d07b2466c8e784870ca2073c0df80ff03920a943aa908f23b213a411a883b1da20b5cab0860906961974336935a82db0fe40b68881243a48b423583cb04b213cc01488470ca2036a0b6c3f92ca656a41f0816d23a506f643f888b03530fe4ac283e0825b03dc7f1861d23764654243865101fe06fc99d8755026e035c15c8575237d04264218091002600641df812d00ea187407f90fd037e4cec0f48755113e444c08483a70c9e58ec88a81d30402174a0bec0a5109d05b628582d726e10426261907081ef0efc3b240918776024407b960d29061b2a07bc091077603dc86188430c3a3f8c85e95b311a24854924921909d2205c83140f7881a4292048c0910d3a1d1a048c0910026103400c87b711521874084852b27ce03da084c61d077609642f3852b2dba52e45f480ff02ae3ae47e78779009103de90a92190e2e4662072d1d10c9a477a048c84300264d0c00c83d9114222a42338bf716ca2fa40df80ff094222e48f780ea811b11e42da4013811a10c4009825f003202449f190bf01ca432c32685592482418c74781a481cb10c480392592b663e5c864846b243a1f5c10c40918026023400c900704be0244865960d0c9a15643009215247a48647f190bd0396568490b8543218902461dd84310032179c92c9607217a56cc0e590c50a8e432420a8f96811b004c861825f0032401c04693e3217e024401d960d2196102c3278ee5217902460f690be811b004c16990c2802700640098487011a097c04880e507f611b448384e70d6d039630e84870862113c827864d0ab258e421f9039113a12e40d28ff28123023400c8013090e097c92c809107f6584c483921d09e600a406d865108d5036e27c919c8123496430e848720720ba432884eb072e58fc105826e811b00640098487086206a412f808d238619343618559238210fc44e87c72c7255840d29195048255e4844408d803249648ca8651090e0a948e087990d5e0e0c30e84eb0d4606fc16b956101ca46fc383872317b9004e0d4801904be18740be808d01ee004c0488fe32332036c12c81a5083a423206dc54104da1aac3be879917e61d843b5827d01ca5582048c3fb2cba474c2898109177213cc0148fe304b1004e30e825f00321bac02c8f550032097c375861d00b207fc048803b04a6102c32087db11c205b4177868b04b605ac009846f1cc206fc5f6401382d607fc1fd81a30142005400981ab01e606fc06d932282db094c3ed83fb037a12dcb5d86330416068c33f9666812318740f1809081ef05f430e91bb00760d7402c81ff23860d8c8e0851301ee4654327810987b23e5c30088d709263dea07bd2df03c6082c1ca91bc811b006412f81a902fa023407b91d105ca042443c859523a503de00c825f08ea1bac38e803b04a6102c3ed882502da0b3407b81a2859b0efc27440f787f6028407b801483474254327908682db18740b695ab25be098c166820b264a068a23ac6eb0d6207fa177d1db0c9e466a0f6d63305de5942046d1bb03da46fc351860111ae20f498d88e5011a0734b1c81ab232a207423a41ed807607b48e1864f1dca46520f6c3bf24b25944b2c9195089a42240508211009a1f7c3f086c1243a23f443d808c82fb410c82383bf007612242a0835d1eaa4134827817d207207b440d87bd11ae4124249c83d11ca0cda244c03b077e18741cb84931036412429884890d620b5cb1c8075207259047f9449380761224827864f1dca40e2244d04b09f20e5c1df96332ca211fc2268ed7079a412443c86c1243a23f419b904c88eb01d484443b18d5247521b1c6a9238506a600c825f03520d8c2f38487076211b67f1870c889f413c361904c86c706a41dd85410032097c0d4847d0c3a113c20691d301f64d5c3f983f3089a0d8c84693d923320844a308880889f0fb482343eb8d52413a1b1c03925be098c32b82090cee533c18b886085db1a341dc425b84b60bb41b141a9835200641f584870862097c7f182590c3a0e84358844f2ac214ac120846d2c7e08443f7446d886209648d090870ab202840a6843e889f10c412c90392c7e14ac29a441d842258fa0d4c3bb29061cb400c83eb04be4964174844f08da0a948ec919f083a128c849844d042206a49ee446d8776520c00c8651233e466c132841d0d16128c0df93a91102421c22693a5064e491c3c28eab26910ba681c82e92099113e0e587288883051c8cf441b890e13aa1f5c25f00320fac206856d2332096430e83a10d6258fc295841184224232206c03b1fad0fae1dd94830d12411c8e985130c3a49648cc84e9211a02841088395239e1a2c9d484a307de11341f995e50f723db21e8c41b2a210d9e345841086cb436c28b90d686bb1ab40ff40db8d921b1c06d832686b7177c44943378a2650142e093d885df113423f8eec82fb00ec0be42d387da097e00c825f214a210c17780b1221240641df807520e20844169910f2d6e150488a91130c9e1e42177c0191086406412f911105de442419b810910fe444c41281cd00ea06aca86907085df097c42181930b0a00c4838821106ba0bbc88a864f26260b5c23642ef8032097c4218585006241c41089019077e07bc36091130a26) (ReplayFast.packedGroup 6 0x41c478e8481090a113422a84e5270e1314a3280d304162ebc38a85cd0dfe057c4188bf48487051438e824304933aec861424384a6539c0a2871d218a0b4c77f8f0320c648542ac923b2432225c9218e9d11ae1134259845509ca121446c88ad07a64e1c26284f107e6082cb87850d0dfe07e433f88cb0492090c184862f0af618ca19bc3bb23520cdc1aec52722150cde38e8ebb21810a960c883bb0012149c02b82a484f708740dc814510b20eec298868b0d6209ec16a8e710f4e2e14a9a837901e108762388e48828b141c9a380fb2d424d5c15d821d0cb205120b5c16b07a64e1c20b8be8865b180c13887a90ced0c962ac921685d32164172c61b07e2125ca4994dc85a73aec86542cd84d20ae642c8e6b2a6a12b472883d10f850ab6007951305510aae0b086110d160b1425680f11ce20b62154c00f05130eec14442a5a6d20e343bd42898a4e022a05bd1c523a602dc8e7427f80ea5cba137d19f207246740a5919683d34d1cb5081e9052654ba136c26d07a64e1c281805c84db119422f805d11e909ae81c919700be466a130c3d50e6d097e10f8317064d02a690495210fee02a212dc18d03ae1bf2129c24b271e1c74aaf424f822e473211ac19126d2082c0d587c080f3193403c42198be61a7a109c00b2af508060dc8b9283f7098400541e985761da2041c431010506e60ed93d0836f05fc00541a5821a002a0bec58d0ade04742b5414d897612c20a2c54b0b5d003e00790ae81ef16dc75c40918ab2193c35488db11ae1cec3e389150c5901e635485aa801f06940be914500b6451c03c80f701220ef430d83c30676016c042914321ba40848a4887d0a3a0ffc105800f20ed02460488079028a19348a741458372016c0429143204205cc83b81b708a6225444987d7248e194c135934880f303dc34280790123016c8a3407980b6022c02d80910c3602140a281fb229e40848998f3d1e7241dc0db85590496028444e814d070e01e20dbd14f2286202483b414580b603dc042800b26ae03ec2678407081214ac3f8805b010a079c8a7902103d241dc24b8559014249845cf40f782fa45140a28461228e051423081b7040202140fd914321ba40848a5907710fa028427c8453041603da100c1d303f606dcb049143101e41da0fdc51d21b906de0a281d1036e19440dc913283d3264481041b98ada43720dbc14508c2050c2b681170c361fe40fd84ab229240849bb9132828b05f48a28219036e453c32681b90e7611fc26b855903d21804457861b25da142c278814508a6450a0f4c173043206dc8a781b90c9a15640f482130e7611fc10084d68427177489a8bd720e9080646d87c7089a10c4005824b249e14dc04287b508a613020f4c431046906de10c81b904021d740db914104963d5c7ac88db26ea486c9279269065a09fc9c6835705be0a2443441b7843206dc0f4414d829a5682100c219086208020dbc73b09ae11fc226938707a6140c202953c80f3028412587db0fda49a43e3801500fa01e49c6936504fe06dc1b082130b65086610c9146846b1474045421980b607a2100c56d011507a68a2817d82fa0696005912a82fb069421b817d03d208048a681d3054908062188143063a4534353851304ca221c01494eb115a13cc2a984f083d3069421b817d03d208640e9820084331e642a996bc83d3069421b817d086207a410085ff0432142c7338887115a0ab427842199eee1c8c93e854105aa000c92984de84031e6430c848708620f6421f8f07112a142c9058f7724fa100415441edaa7e54b20f1d5d52bae12d20e7c3110ff90696005912b039e078c0d281ed031244ca0d2c1a50432078c28985a5229506960e781e3034a1184100914c8433073c8a1420184ae07b6243914b2286452427c8ef883d3154c37394ee83c706940e8c461228d073e005912b039e069419281d1039f06942309147039e07ec20d81d38ca244ca0e8c1a508c2451c0e7914d090e0694230851304ca22143f4814310fa50ec83b82411c1e01f40d580a12e5e40820e7c2770349067e1dd800b001203fc0cf80390e7e107c3a241c9890e490a0d2c43702fb5a0c8a7416dac2602842c8416b88be11940b3cbe924720ee20a4c4670b6904ee243807d10561fa40d588850de2191a096d45f210103de9ce83cc814b3e5c85340199116240c19b400b801604b48a786a901ee451c2ac8149228600648578487027644ccad0889524c6194473a91490d86453486e9561014a090481081a5268a01f2096c00b027644cc07b91470292450c85780190ca2121c86e8515229204b4328824e81ef002c07b90dc8293002c857813b0032059c8a3913321ba121c0b5914f0ab21b0cad0914d0a560b5cab0889520ee0904931807f00fa05240508fcf204105ae899865104ee093a0b3c00b07da437209dc00b1fc64372096c7990d5e1a2ca9a83831ebe2002084c60f00b902463ae87930c9e4592009c3bb01fe54640cf400b825a004c00c8091021205ac865960d0c3a3f8c85e864f01ee430c2ac82ab100a432483180a5001604ec8628167108105ae0968109002600647f180f72b6605ac0e996b5057e029486486cb0a26212c96b416b825a0424009801901223f8c30e80f7218656cc86281bf26761d540b587990d5e0b5c3b0935a82d7432436583db2b020ab48634091825a))))) (q (q (q (ReplayFast.packedGroup 6 0x1540dc8859043a0fbc34581672bca4c8c07b879f035609042b997168153004c1f68193001a006c007805502d20f6405480fb2abe466c8cf919d019205aa07dc0a90326003400d800f00aa05a48e791d323a2052c82380c9915203fc03681ab03aa051c06494c68153003400d800f02d20f6405480fb090e557c8439039233e028413288850fd201f41208e6b01ee085a07dc00d0036003c05481b902d2064c02a9047211a4664050824b10b208740b385e30e660fbca9683f303564c0202ac6ad01f60152036d72f031900760ab807b1165004e006801b001e0eec0c9801d0d3a004c0cf80558a0e05e45f3401d801a006c0078055003a0f6427e401d801a006c0078193002607a413b819d07b2003400d800f0026064c0f48055044e09dc0b584a702de003400d800f094e092411a942908f208ec746955701aa007403640fb8a0e03ecb5082bb27f9067e360872c833b431c803819d218901560068055033e09b42b185e30bc21a4202ac00d0036003c1dd819f00aa1cf20cfc3bb001a006c00786c10026064c0f48177221d06760a590c882ef444c80c814b222105ae137919a80ab02b40bc96712e960c9c18c83bb01fe002402282a72c76487c1014013801a006c007816900261a743968507268e5a843be898080270154009816b02df1944886416b8026003400d800f1d764292009c01321f905a61dd86c1001904be351919c80ab004c006801b001e06e40b5856317ee0fcc2338445270e22e423f85c50b8e0f7c4459269025e0ed402a413f975e0fa202ac19126d22ebc0d58054825f034c94580f081a70e6c15a82008027003400d800f01a600340dc83f32ce2023419383190025034e006801b001e59c40dc808d064e0c6496786612a8a034c02240558332065c15f824106fd004e0d09545035609041bc8373032e160c078400d801a0154b5c800d07763cac02a800d032604bc0d088592aaa1984113822911e611c41c68f95078e004c0f5412f801a01543308115845203463458f94811b087cb014055801a18a402a800d0b0a020601c910c80ab003402a9357089a135c0684063862e5c2c085832680ab023402a800d055a1c74031864d11b60204213864d11b613ac371848700724292040c3bb1e5613ac24390c480c7064c04091db07763cac88a8039209e0ff4031888b2b52432a046c08d05d24d5c22684d7239902360068055011a064c040c12f07763cac0cf80090bca106404081151f9d04be1dd8510811b1c74156800d10b202341729044811b023417291cc811b193446d806300721122031c82524d2566202ac08d055a015428393c701f60fcc20b885902ce03dc120813f208d015604680fb07e6141c9e3800d02ee05a434e82ad077604bc0b7864d2852193402a8f9700c6149c809416f81f6105c1f98507278e18941dd8859059a059c07b8241209e06c40cb882f107a4f64ad48364827f06c49398197054220bc1db80dc825f02349ab844d001a093c2ac864d02ee1a7491d40f79cd61714a9a40a5843a059a046c00d02ee1ac442c821d0d16059c3d2816f2e2e018c2dc85c7007256ac094878b24b9015646d926911a249240ce9598801b003417480f6801b064c046805508ce22842538bf7270e4d5cb87805b11d6003202ac2e904b20154419919707760c2413d408d832604bc28393c70fe605a410e885902ce0eec298868b011a0ae419684ad04ba5c5c2e485bb014a505c9bf952d0e560aaa097c193043a21640b383bb0a62023435884ad0f4a5c5a02ac19300aa119c45084a717ee4e1c9ab970f00b623ac097800d801a10b2097c05508ce4d5c0a440a5806604ba02ac05503da0ab41dd8001027e4d5c2a0844d1eaa0b4c26b80a4827f07b402a8001055a1c7409f8259042504fe3288281221e1bbc83840a58ca2425437791da80ab07b415680a50fe60eec2a08f55027e47543278054827f194402a40a58e3a07b415680a5027e0b4e8ea864f0427473c377908c827f1c7409f865127ce43143779062827f194438e82e9066e21448e340a583da0ab4295910d1d1a0fcc295871d0ca204fc0528619000907b60f68117043a21640b382ad07761844298868b057212b433a82410f4a1ac41f7935707e6107c226825905a6084c8e28f97249e06c482e421389ae0b4c1278f97249e06c483041ed8326023610e885902ce0eec298868b011a141c3f993c703da1714a9a95bf042654b436294f10cb907b63458e711cd6557410981ec811b1a2c1dd8531011a1ac40b795bf29e21e3a07ac8b901ea23b202ac85900aa3a7490e82e5066e0d8422683d307e64f6483486ef21a90d861b086ef20ce135c8354361a1a6135c86b405590a24dd402a821127ce427202ac85104964dd492782110362426402a8ffa814b02947cb885127ce47da006c36107da00321b0c55107da03fc3e54337a1a21bbc83242d38e3a05a47aa427ba17a4f9c8cc42438482583a02ac0ff00a903de13d80f704b209ec07b8243028a46648cb871d07760b4c184c52721f90b4e9f390bc81ef051442c846711422fdc9c3970f11d623b421683b90b7a03da121c7af0485094e193815f1f9d090e1dd827b028a0cdc1218527221a0eec13d8145066e090c29385710e3a539c1dd852703260a940a2910f22220abc15083bb0a4e539c90a9219112e44542ac873b09ae) (q (ReplayFast.packedGroup 6 0x59c40dc8058811b177c4684077808a089cb38955503420e3402c80452aaa442c02282272d72555488781a10452123c1c6967119e61b04aa2827102ed016604687ce808b0164022819302da1c0c13d80772916054432891d323a207040ce84f90756473a0a8d48b077a149c2a781a880ef0544328807700b6070203bc3d90c76064c381827b001a474c88691d10c3601dc27c83ab25a2473c9e081b90d16564c18781790e662ebc33b9717071205541b9932c83830214823415182a23aec85280b9200d0546381819304f6180475d931b214a431c86484f907560f34862844d02a2594422990c283534434407907082db016402281930e0609ec8cf919d01b643f435e80b9217a40e41d5919b03724674381919f0756466c07c86150d1605e496895930cee5c5c8438733048211fc050877f2a5902e634a808480b3011402c80b90532465c328955f0c02430498d910b033a471c98b9045018e39e484540c78476022205cc059086201140c980c70ca2557c40781a902da02e4300931b1d3a48740e094af2aae0abc0d581ed1d5e172c15f960f221e594c88941c1a11e424410b8e74835306740a8418f864e23bc0ac87ac82a34294831823b2a42096a063c0590862011400680c723360fe40a8908708a6517c0de8f0b1dae21e49348513090e487446c919f217a030c30c824f04d505461fc94af2aae0aec0d5919d04ca1102063c19d037210c40c990bd02de0744313919d040207042d2408981661e5a02cc0590aa2011402c819d0326471404480b9818608c2044d1cf07f24744b86850b0a26474c93e82cf031d01660228089018e054402c811d2215016621a819301721ab4b5082bb0efa08c402c85870dae1bdc37a937109b102e61df80b9218a431c1fc86c12e1a144c86440b9877e092c36081a907f202e405681d5023a44420eac1932e1a142c40c8eb881730fe405c90910c7a412a05cc3f909f25c3405c8513209906a61df80090076443a0b6ce9d0c023aec90e931b035243120a8c0450112031c0c991c52186473c12581512d4208c40d5826482a3473c1fc800d23a213e4b8680b90a26411c12791d2818f064c8cc919b232e0efc1fc80c70d5a14e411840c781b6241c23f963321f902260228193037202241df8435018e1a2c29881792a6a03f40e883790716442a063c1e9077e06e40c9868b0a6205e4a9a9717048203f40e8837908fe0e2c838901902da4292044c0450372064c8e2816f03a20de41b986271ce2474423f84f92c0a0b0a022c089008a00341de80c70a4e4422063c00d02a10226022800d032646548dc865103aa06748de80c7238208c48df808902960afc8218fcf02a64422063c00d237a10c430c80c3242a236c74e889724d2487446c85cb00be06ac8219369031a02b411981ed043a32e406340c38f321b0435793472d420aec3be80292d7a08e411986d70ed61414391886f11de030a0eac00d008a05468ca865104fd0116022800d00b646ea022c289054a00340c991b9238246ec45390bf086a0a9c0f48231237a46fc0568513001a09b403680ff056a06ac0ea8e0f028e0c9c23f83f30f4201149ed94f502a10a9e8dc90890a26410c05091092c6611fc2c883e2854b003410991ba851300342a891ba850b465413fcebb217d09ee185823084e30c64137423f9d3a482c300883d1ab608fcad4426face25d2c056832684a759c4ba580ad04a5093e056824f043a0ad416a8baf2e920c9a136c0ad01fe0644a5780d701ba08e45d7972d0b2e142429e815501d5063e357818f043a06ac16a8baf03190996357818e843b1abc10e424f832208e4a5780ad01fe2ebc06b80dd2e5a055416a8597049321c428442318d5a5a8415d877d00521b5c280968b09b1087630c8284831f0fe430c8799031e0afc93e87070a161c4497d936a831f06640c788270a16232431842178b4213e42198ef284270efc360420384e2057c04a41d7ad42075c15d86ad0372184c38f87810f325b7c19342018372064c35786c10f325c5ca9a847f048203f40e8877106e616e493e94990a161d6a0f6c24104e20974927832703564eba0f4d52103ba09fa0e8cbaf2c0609ca0cec1b902d61e845d7818d0322075cb3541798f421d5c5d7865c82df1a2ca9a80f71cd61e8425784c7102905ae02a953481fb06e41b682010dba03f40c64055837209c412e8013975e1d32006c00d003605ac02a8013001a006c0b5c461055105a600d81d082cf006c8a2401382ce016c009816707761834206910a82cf059c17480132aaa442a0b3c16700260ba41dd835c82cf0ba40099197238a557c86040c989fe5372009c00d0036004c06486a72c12021c8a640c98026015600683bb032601540cf40138192003400d84610512004a064c013077614cc00983bb121a004c0b48193001a01541dd852702ce032415282a121fa1944888860111a248f44679113221e13949b041678776004c29395132219032600980c9001903ee8b18651227d032642c821d02ce1e7c25697168027003400d83bb0326003c02a819f0025007635191d08027004c295801c815308c41c98bb2803b003400d800f0026555400980a907da003400d800f03260154863801307b20eecad986c12192144c06490c50ab6052c15f90071f9e4dc400e80088193003400d800f07761b0486485130326) (ReplayFast.packedGroup 6 0xdb40b6c32717665d220b5c467114205245fb9387085a23acb8741558a4e43520a8c6a9212904e630a9593117a31bc2fa411580760454225412ba43a482c25f9612822b15943d8405587f20152069d0950c9a423203bc64f209d01b6095803900ed00ce01c8008803b00cc11380332ce20454036803502a22e9c00e80d304dd0076019806d003a0454b388151006a1a6c10f813882a30abc1c6936882732e9c193815f011904ae01c82252d3d01de679807680db01b4019826f2ce202b4679954506d63af4aa34115aaaa00ca069c20906d6094a061c3731f9d023601a809d0e96025203bc20904be0812036c06d0cc200ca036c2bb006600740c9806d003a00cc15d811480db08a40d08f9505364f4a019c0330bfe007438e8833057608d403686a92c1a1af488a406d803a00cc38e8833001a0d8c03683b12d424d1c00e86a92c4e01dc0ee91db07f2014c229823b212901de35482bb003a413ca5783fb02de4252036c01d00661c7402bc4731ea900ce019806d00ee015c15d83bf003a00348e1864f046a183485f405780ee01b49a382bb0066015c15d94af0aa25a840d5801d011a193c0d1904f2196016c050824b26064732046c551057608d480390a500b600ec20590c080af0efc004803b00ad01b600e800d00ee01b4046864f23850236006806d00ee00cc2a8827e80db00cc00e800d011a154421a81e900d9023603b8033003a023432791df209e016c21a84f9239a068c1fd9605110611fc43c887b222a154490587e10076432c223824b089a231c915408d80ee00cc2a8860126363aec80390c711060fec02d90c080ef19bc019406d8aa20efc00480ff04da01b401d929f1f2a5c6c9ed84d500b610949d982e680ab0fec81f403380ee4d1c11d81510186194401980772d4206ac9a3820b03261f04046855901a604ac056805520c62ebc7579071057e05647e740558ca24d1c10582bb00a904ae32896a1268e082c15d877b05fe035c06e812b09e604e484793171fe504e632884530fba5bea046c1510186194403b934704160aec00e800d212a02348e140c382a201dc9a3820b0576003409c85590c9a46548438055adf6114c1ad403382a2030c328807705765acc0dc96a103564d1c10586b30f82055402a816b100a418c0198baf271e05640da416ba0e2156432884532df6224c44c889d248e24543e3804f1faa3834120845d2a69015603b800d268e082c0a880c32d4206ac32887c100aa42fa0aac1510186194400e800d212a203c8e140c380ee0aecb598151268e082c00e800d027215643269195210e40e422996fb1126491c87e9349018642f20a8d19900ee5a840d59347041600740aa864f0f82430c46d87c703f24434068c30700bd031e3c5865c80ef03440a880c702d601dc0b6823b22221bec2fc416da95e555c15081ab0ab2193cb93873b2abe1804382922d115e220ca268eaf0dca02620b5c151018e01dcaab81ab047651543278ebb0c02236c861883d24d2153c8e2910d033207b420740c782a2034403b8155003a477c11d8651003a13e4aaf86012636432c88a854f018e17e48e6904f089a07d20aac01d23a9054609c80d100ee46642ac864d233a168487e92d1232d04e600e91a0822704d401696eb24f5036e15a82370321034602280db001a00743af80770226034411d955728aa064c75d84d7217e11340158f8927e601a2068c01d00ee08ec06894ae8227003400e91c281b700348ca408d88a6023203bc077003a034c06d801d04b2044c09c908b20e21af475d90628273007412c880e8227471475d90c30d7a443206dc2592342466406d908701fb15645eb4077803a0964069807723a2203c8484077803a096407e8ebb04b2180498d807700f2203c84a4077a186443476c805f00ee473a07ed1a100f24662069c01d001a0964142801d001a470c8ca91bb2212017c29383070c0a024202ac00d232a007402a830700be442202ac00d237600748e18055037205ac735878d08fe1264089830f0aa6445c5d783711111030e02f807782a600cc06980fd0642027404a839f06d61334791405f911200cc0a98f15027215ac2db8eb9076501661ff879d26aa517a022c00d23750076022869d003a0efc02c82272ce200f40cf93472d42087cac7838d0e69016600e83bf008a17fc0cf82bb00b211ec11a85510d950166109801d80b25ae402c801d008a017c96a846880bf016496a80590576007402285ff232e08d406190c080b30074022872d0ff21c6200ec01d00b208ec9a34059803a0114006872d0c560164b0f967904c90166022801d044e01da00ec1552d7205540a88045001a1cb4315801d2c3e0fe4368945f10f2487490588d90c32016402f839682ab0544022819302aa5a840d5816d046217fc13285cb239e423c43c889508a60f3427196fa82df114c029416d82aa0aec02285ff001a58548ca8235018642fa0aac151008a1a74006872d025e18ac00e961f0f3209940d59369031a0abc105821d057e3dc412095b70caa0a5c65c876a82a301140a896b90e5a3a2c001954682a301141ec81b90bfe05440eb847b271e09040ce816e82a3011403bc72d0f3205ac1004059ace202b43e6826e808b0114b668077008a023c022807700b259c4042800d0326555411481a12a8e00fca2a93d319e61a3c248945a80b3))) (q (ReplayFast.packedGroup 6 0x1864308807900fe0fe4044800f22d645b47cb84610c924582044c01b23bd01fe00e9167003647ea03cd1d7003a01e4160807f036610da03fd65311022324916924907f2007421b8183079218cc105844d0cfe197a03cc6a9003a45ac02f91b50bf647e4b41864d21b2109c46d40518c22186c30c807f0d4613e4045801b036602241fc95811db22f640a38051070221e428582bf0416482c2f791e126e209040f98079016e5c948cf40898c361864044809100be186c8cb860500664434055c6052709024600d91cc8113472c27c86a30366006c8e686a50c9a209475a8183089a0224ac4910a81130224845408b803a186c007808b1ee64382045c01d001e13e435186190c0a0fe4b8685130a6641fca1f808b0862022407d916f291e43a2045c01d086d01fe30d861100fe471a044c64d01f901fe00e86110c3201fc8b4801b23fa01e48fb811d224101fe308851300fe006c3028089221e002401d90c50b4a473a044c6051e563dcc891805f220501fe00e800f1ee61544045405f8c9e0132027c339094a17a413484db0ece195c33d404d8056016c026805f00fe236c412802b009e02240d88171103a0704831851d2149022604283bd203213a4055404f809a017c03f88db104a006c015808903624e5440e924f03e2153c846804f21290226042904f208e135c229854f1fe501fe015805b0d52013402f801b005602141f581b100fe583448791150a3a425203fc01b010a0fac0d883b11eaa187c35482c70a9e425202fc02b001a017c28e910880bf0034026802b2112017c85f890f0362442405c904280bf0034015804d00360d8c84486ef237a017cb34904280bf0134006908900360d8c1e2404f8c360242026c01d0056003c35e90dc805701340ee804f0c024c6c03f802b015e022402f40af809a013c46d87c700fe006c015821103ee4dd4120886721810226246908a80ff077401591c5009e006c8e6804d0c02236c39d84d7104a1f1c23f844d08a6422c29b91c710a243040d9924b03060a8410586391f12411202fd0c104964dd4428924f0416168c8e3405791b6209475a943f089a0fcc25e404d80560134029c01b2c4d013e015804d803a4512015c1dd00a6015c015804d00ea485490c85f7007641c4852821126c901362a8802b8056013c886804f009a010400e81f4809f013402088d124921804457923d003600b409a80af009e430c8658eff1e06401c2ac873b064a1214420814d28810136026937500fe1042026d0c3009a418a015c01d00be00ac0cd8532805700ac105808911a24924300923d003617e4027844d208e068c827402b80564c9c18381351e29017e02f891911a2492400e818303660ca202fc01b01a2084484a908d0582424c02f8619060e0242068c01b01a24c9a055cff3101e411a02bc16300a6006c7aa847300a6006c0ee80ab00ae4b4a055c01b0762583424380ab10ae06240d640ab80360ec4b068487049613bc08f405780a6006c7aa81dd00ae058c0ca820b0a82006c7aa812b01561e542e7412b80360f041f5819307f604ac7308879289d065600d8f5502a606541f580b303ae02ac3ca81ed0f9106560958fa48327006c00e819307d610a40f384f50362285a02bc16300a607740ca801b00ad065600d83b102a2114c1089425032a06b635491da832b3d5438f8389256e54b20b1c053032a058c03a83bf0aa219ac838821126ea42920cac1dd00a6058c30088d1263649240d6819523a208048618883009e0fccb4b90468403443401680ae832b07740298163035a010400e819503eb066c20d834c833718140024195803623449248601009e07d40168135015e06548658079218d06564689249242a48640cd81790416060c0ca86fe83eb413c03c904a835b485490c801b035a423410887ff26ea0c1c861805f221906b600d807f009a425403c909080ff3a7490592152432180491e87eb107a092c9ba8487039256a49ee9275271a2f4cabc820f041a01fc2bc85a907ee0fd41ab82df1dd63b9c439416380a6006c38e4053803a10dc00e90dd003a06b483b81dd00a600740078e9d09d611fc0958162835b014c40781dc80a70074209801d228e43740ee81ad003a003c029902107f604ac2354053803a003c0598671089a182c02941ad803a104c0ee801d20ee06b48a38453003a1a9c029914d07e60fe48a4871f071106b600e9608815f04d490a92190c021fac125937524ea082c18380650f5a027c1f2404f83620fec1a88170809b23449248601247a1f8c108881d0e9e114c026804f2df64e540c381ad090202bc2be833510520e120f6c4991c9d07a600783f90a6641ea0eec00d03ba0efc335910883bb06d400690bf003a003c00d91b923760d8c42881892379070612593750302493a0dac1b5001a46e42a891bb0036470c1b188db0e7649a423f91090382054c756904324523f3a0ecc68b0c22116c1628524838306c474e8305249e48740e041d78ae21f44055856a83ab0d0c0bc419b9d3a3abc90e920b0356066cb6d824107e636aa0e8c01d0115070615f8242836b00340d4c01d2285068e32683a883430ffc40784ef2481033628580cc8257487409586a1266902ae01680b3095a02aa0cfc1530119067632690ca82ab0554890419983b20ac2041d1b90106410a0bcc02b2c4505de3ac867a82df) (q (ReplayFast.packedGroup 6 0x1934a258ffc807b01dca258ff8803f01dc07a80eb00ee007c01e812d877e1f1207ac01f01ea03ee00e846081eb01dc00f866721dd007e07a801f00ee007403c40f580ee007c07a81c52d9103d603b801f2e32023caa2826300ed023e1898802803f007c03b80f50036408400d800f006a0034134943b011e136c098822f021604b207ac077003e03ec07a4131a4a6137c1cf8734825b3cac1c6802729be1514a4f9416823f0b3c14140fb81d643bc075808522f6021443e95ab2876099ca9880fb1a2203ac134820b001e46048bf856d2e5e45e40d583f92c1503ee08586ad0efa11f437482b30dae21bca6f40f580ee40b4075cfbf0015007e03b80eb003e40b403b801f00364082075c14f0015007e00f868b0d5a00a4b5186cf0dc208bc91a401f810a184412b81d903f603ac083801f07cd03ae07580ef06ea05ec0f082d8803f007c28740e7a9aa160406e407780ee0074073801b03a601dc00e816901cf09643378259023a193c88a407781ea069407380f50c3a5abc0ff805b00ee119c450840d11d217b42f288eb092a23b433a87630add01de07a80e7086a0e8c07d8077207103ee073805b01ea10d41d1861d077e321494e90430262412c82281332091039e07a80fb023e04b407381a4825b194481c412b83862ebc9a8411f8ca240e40d281c7031a02b4084c2d1175d03ee07a90470c3a03dea0f81a481eb45c432880ed812245f2068c79906cd02be3e88e4e81570fe4638409f834a44a2045c5c31f263982044c0f70f5654d203fc6510099017634595ab0072027c09d82410412081471d944b062e2d3435a400980120034017c02f001201fc0079513005e01fc02e800f0c0a149c0a1407f8012187402e807f005e45f442c861b0c221814301843908ce21340558bf7114200f421688ed0e6223ac926930d02ed01fe218807f00ba1ce401780090c3218740a1808b015e034432884eb0112121c74683f31f2e0a0485d4089815e0222068c61d0ada45c2057c6a70d46463a045c05d08fa0022044c651210a4f9c46d8211011220943e39327030e1bfc13c832b06b20944217830c8113194440e405d8c3618748bd80090112119c30d885926ae0f4c450816b01ea0172044c02f00121864308861d0c0a180c057808b01f603b42898089226240dc3ba80d12321022632686c3011209d4801408984ea022207dd18b225e40d48c986a92d06072c85d8f2b22ed022e05780090c32187404591932d0642ec140851e811702bc01780090c2218748c2864d0b0a022c7cb40eda31a43d436185272171034628380ec81730de47e740af8c3a45f2017c02f0c3a45f4004861d0aa2103487740ab88ce2fdc45081090aba1e0c2cf84448113149c80a402f8c3618748bd861d005e19448b8861d00f35554877405f8c9a4612017c61d0c32002405b860527ce43bc015c5272169002600480af00be01e430d80af001200ac00e800f005e44d432881b480bf02bc004802b00be4652015c0090c32470400480af005606a403cc01b238500ae004802b221100be00480af003a02e48a9402b80560024057801d007200bc8dd86a50dc6450a017c0090c3602bc0158039003a013c00791b90a261b8c44593d926c601e2015c08900130024057801d0c32453400480af0c3200ac8cf801b00be4782015c0af003600ac00486190c221814055802f00a200d401c910d0036429cb41912680a31b8c0de402fa3fa47dcb4181548057002430d861923950026057801d0c360024015802f0036003c13480fa805f186c057801d0c0a00240158051005e3cac007402f8c36184406891c70d4e473432686a5101e00ba068c61b2389014630d80af001202ac015d19700a2006c015864f2399014600e913700560074328864f22ae11848ae4009815e00740288513001203441fc9653177222042799249119204ac08f843700521d72095d24b03660a8431a87112e05047e0689653110248b41fc80af003a003c26d8269023e08bc21b82c10259047e00e80fba8764372068c6050c2202bc00480d1006603ea07ed1db0c9a473a07dc611221d0346177801d0036118489d865122bd002628986a7015e007430886051daa034400d8009239e0b048ed40098c0a184405785130d4e3b540268009007a00ec88140d19f2e1a9c0f4880f086d02e6057801d082502de3539182815f014430d86190c221874057917b22f245fc8c1917d07f2144c5dc82c109e600a48c240af8c361864308861d015e45e48bd917f230643bc1fc85131f2e3c2c327844d2ca24612057c61d2db23aca027c26929fe013c4334091823a43ba028c61d00a202448bc86190c2218740579183026645fa057c61d23010246028807f8c3618748bd40518c36014403f91b881170fcc1e7407f80a246fc028807f011318448de407f8c0a014400e807f001e149c86f407f80a2186400d807f23d6017c8d28eb3007a00d48f39683219901fe0d9801b0c0a18743088051003a052c0a383f300fe1bcc82a407f87e60144302861d0c22007402f80790de640ea03cc3f3003a184430e8605001200f401a83cf20a25a0c804405180a2184400e861b0c3a181403c91f100fe0fcc1ff86f320b101fe028861b003a01e48ad801b23ea017c8d5860500fe4e148f6407f803a456c00d91f500be46ac32685592482144484d4079803a) (ReplayFast.packedGroup 6 0x60452740ab815602c617a82f32c4902ae1b585fd064e0d040bc40a78166000c19f80a71fca1aec19340a785f60be4b12408b869205e203ec00306e60dd404a406d80220efca9291b080bb181407b404780221802022c15d024900ee0088e9c802b007400d800e80230054008803b02fe04ea01dc015002207440088037a1de007e01881a4802b007c003803b002a119c45083d300b600dc21681490162005201bc4670bda179426485d0802b016c2fb8037002a002e0058031807a004e1d28012802b01142fb8031008e0054b66803b006e003c8ca801f0c9e433c3419096802b17dc01b800f0076004400a864f223a193c00f81b107f642a41258bd30aee49ca00ad6cd002243fc2fb8031006e5b34008906f2146007c1fd96cd1efa06c4050817526020054123835f0fae1f5440f887911024e540c295ad0792584c99a833305ba115c22c848b0a523e044394047ad9a0044876803b0155011601d801d01560074b66801121d900ee023803b037e011201ed34d037e0c9c165803c808b5abc00594550256063201dc03b006e011c0058045047200f201dc12d0075011e07d801121dd01161658108807b18740df81c3034d00ee07d8011034a43ba008c11d007600440364019852a4d7a008c019008e08bc01e801b01a6011c11180390032007c01e81b104164e5440f920b032e09041178007008a0174006801080bb006c00f80a1028500460238223045e007c0038039003200f40d8820b272a207c9058197048201140628209062e4c7c15f88130fb2006cad5803b034a004400a80f307e61ad40f3805d0c364e84074827d29c204445cf8677174a2dec32a87490dda2e8a02ecf7b003d00f601d800f008e08bc00f800704d2067a00cc01f0076069402385ff00ba45f40988039045e50ec18e9085048253fc85a80a1014e45ec243803d00fa45fc3f682570032460a023c11d008e00ec036c25900da022c00d810d00b9022e8998651228d01b612c800b001e006c02e40478076007c01c95ab01d621f41028059075a09a400780470d16184404585c31cc21cac32286430b3211340d582f307e6133c297806d0262204c3ec931b002a0f24087406d9cc2113400f8039040a090443e805b022a11fc03680f5021e4c02036c01f079258bc98d881322f5011e1028269001e0904075801f000e079c4c8806d0782039c07e959700b610a47bd8cdd008e204c85a80a12109011e00f931b0c820f24023908a81fb07bc00f813124e6204c0cb87d92636209c92488c9272a0ccc10d80fc81cf0f0400f80e70262204c3ec801507fe03f2073c01f000e565c02d80c508523dec5cc406d803e081407a8813107a039c099805b00da46e2099c00d0265043e1028269003e001c0878143014204cc3d980d28267470c32691ba81cf08141348241003e001c0739301021e04cc3d98137028706748614137803e0284ad4908c826742fcad491ba821f0814134801f2b2e01b485f80a1211103d6098806d22f1039e1ec801f1ef60ff407e806d88ce07f4787405980720814ad58cf2807700ec02c8013837e4d34009403b807604b403640ab8c9e4612036c05900da007402e403b803a00ec01c805d015601640df812a81cb1e1411c82b5026e0d4a055c0031fba255a02cc06300b101de17d82ff26d1018e79f82af0202035c08780e880bb45f4328917080b3007400f93d10356071417c82f303b60bfca578fc5023a555402e805f0ca2420c8ba80590b0a45ca02fc01d22f901768598651216d01461789722808b3ab4a37935e807b007c24383fd00fa4a0cad4401f81ea007c0a180450c9a00f401fc085239900f603b80e72b56017c00f80450c9a00fc8e18063090e04cc0a1803d01ea002407f80ab01ca014484a84531dae476c02e84dd029502ae022864d003e01dc02f91c30266050c07395ab00c6169427c850b0a2602ac9b891e123b60b3c0a540e780ee04ccaa380f50275018e022864d007a007c865405f8266161201fc01f007e017c0224051aac6512c788883b252233cc1598062808b011401f80f522f9011607a803d01ce04cc03b8045040e082c1048241003a003c71391ce808b03d400e8077008a0e941ce80e7007a003c0a18133003e02148e291cf064601442b691ba808b039c00e803d028604cc01f8077008a137c679839f289608140f2972e808b007401e800f01ea039c03b8133029a473c0a18085238a08b497b8345048217bc417866326361134741804481cf050c099801f00ee039c0a6814b045a0d142e1414b99e6052a0a6c207041208b467940e7803e03d400e814303c23d44a96872b00ee0e94045822f029a204488f80e6829b48d4b88414b811208220a3c6ab0e3e5324a60951b035e1c2c2108974828703d4823801f0c9a413a099c0f500ee00e4099813b80120012099c01d007e007c02f80f5010201da01fc0f5003e01dc0758fbf04c659fc7c18fe32a8a502401f40f5ad9a01da044d53506e2137c0f0952d0e4a022201ec07709b600d413492f729fe03d400f8133062e4d7c7568153052a0c9c01e808d0ada04147698fc51e420c7ca9a8399004d00f602080b3007904ce03b803504d24bdca7f80f5003e0c8c0af8133007a0104046413380ee53fc00f803504d24bdc191815f06d63f3a098d1850c9a45f207ac04f00ed00f600f8077007a)))) (q (q (ReplayFast.packedGroup 6 0x17410a82f305f2030407440218c0a015c032867900f601741dd8609077a009426a8069015e00842128665042a14fc179870a804b181402b80650cf20174b258095004a1a2c0f240698c0a015c032867907760ef426a854d0d161092032c07b0f4a1e9c04b806f000e01740018273051a0a2c05580bf004a0194034854d099e5a1204bc07b00ae00fc02e8003077e010485a80b3248a025c3e480b10f3202e4af690f312c102c602b924504ba000c059809700ba181433a80c301620384b1280af03c9030e30280570cea02cc001809700f60174304870f0e0e038c0738837042a589205cc3bf0f3219b4af690f3294e2cda03dc10f00f5029e1bb80a701e2041c6d640a786fa0ddc074407b814e015c003860501fe01ec05586790d2602e41be83771f9d02e607f805d077a02e401384231b5a03bc75c82d905e20306b859472817301741de81e102120c9c6d68141017902be011863f004102ae02e837b04e602fc5b440a780ba015c00386050cfa19d4148964d017209ca02bc03f00ba015c8774093877a0efc29085db023612ba02bc057077a0efc3028093018202fc0598331095e01242dc80a7020a4ad2053c003014d024e02b800326be015c1de8003077e181409a809300ce3f641a740a7900e03c204ac02505fe008a049c135077a0efc06285b90126030466c4093877a000c033809518d5015e003805d0126015c256849904ba02ac09a86710f5a0314057817d014e0b8437492f880af01740038093018609cc05f83bd077e4ac4007805d000e19cc01f8609000609ccaae828d01fa1e5c0328021004a10841c88e47019e1dc402b4093877a000c1df83790662024c2e3955d0c9612ba057c5eb015d031600196e8811f27043df8b1480af0efc2b890f30189001e0478105000e02ac04780c7004e0eecb8595f5056615142c58508800f00fc02e8057077e001ca2b917c818f023c08280f70155001e055808f05b6015c020800702162664b8595f5026a0bf436989cd16762cfc29d833d1fbd02ae01f805d21dd023e02e803f21de073c0478327017e08843cb408f80060c5c151820880af000c02b92112ac61cd202bc08f020a015c00783bb01560bcc17b82f1004e0084b85807b1a1a035c31284230b2e2dd428486b3018e034c0c08a9d11be2612069c97911be28b2063c97d11be2952055c105073a0ef407780e91e6e2b6c29e95f502c9023e3048605059e03acad84057811e041402b408f8006034c3f3845080af00fc02e80032c4a031caed8451059e3f14877403f807e015c08f94ff2ac6023c055810501ce031c99f8110823f09a408f40578022013401f83bb077e18148ca9133003620cc02b88490009047e0598003248a3dac04a4111ac4a22441dd8609077a18143cc8dc529ae1c1a07dc3bd0006025c07885bf0a49031e059805d2c4a2244063949d01de03ec03e82d8818f000c0b080c6821f02cc02e83bd000603fcb128891021214fc79b8525018f4ad404b403f801e031c00880ff002a3d541de83bf021e044401f91c523aa3e5c886972707e65c2c92495dd004d00fe008804d077a0efc90a823f112e00fc8cb81a322161134a66411180220ef41df91cb047e474a087c3bb077a0efc86190c1217e432c16090c8821b0eec1de964329bd03ee082868680f7017407f80fb021201ec56d949705e6008c05f81e480f701741de949d00f6008c06e80bf2c3504269b897471d7103ee07f83bb077a53a401385e30a7e1514afa872e818f01741dd8609077a1814063839b073a0e7c16a80fb057a4dc47e7851b06fa1c1c38f81e529d103ee06382d501f60174063839d073e04340f283bb0c120ef408781090db1043e02e80c7073a0e7c0f282d5077618241de860528ee53a2086c0c705aa1824302810d0e3e5304a6481470e1606bc34b8974821b031c16a80fb8776182430280ff01ba035ca3b95b4818f03ec086810f021a03ec0638327068e0442063c0c7002a18240018605059e0414075805105f203bc0d781650a162eac09e811f040a01ac390858d024d047e17c802707e6082c08f412b80224e0a08fc2a1002a003c0c38011077a207c924921d11a20f84b1341158c1218140878111064e0b3c0758051056618dc0d7816503160a1c2fc41118696170a087c0ff1da20c9c16780eb2d4d043600a810d021e01741dd83bd000603fcb8595f50da6078c32e82cf042a4ecc013410f81f601741dd83bd021e044416780ff03ca1cbc2f194de8223182430280f128e21c3a087c0fb0a42146c0b280ff00ba0eec1de94df01d20b3c0f2410d81f60eec30483bd0c0a08f419382cf020a03ac38581af01d2146c0b280f729bd0426b7f94e881f702fc07d8293111d03ee05f83a7018e0054001820500d201942cd810d0212077c07d8024821b0efc2f181070a3615ac089872e821302fc001806907760ef446993da81f70eec1de8003053e01a434c88d2818f00541dd83bd000603ec1d380bf05160a341488021004a01a4032810711a6166ca5d80c681f703ec02e83bf0c0a0c9c13981cf000903f61dd83bd000602fc145802511a601a207dc3bb0c120ef430282cf020a03ac383870b023e19b428d80f71d4e537a07bc2f92e1503d6008924e81d70eec1de830106061c9c39294de81cf0c04181962481a7000c5d3822b03aa081a062ca95144e) (q (ReplayFast.packedGroup 6 0x3dc00c87970bf203ac0018043004e008c3d6812308060cbc065800106da0272000c0431a3200642fc80230f2e01440168135004e048c40580eb01ee000c3d6832f019612a40378593080602a40d2804106420e941a280010e86149c28482d90d661b7c0478061013227247068b3080c326e47068af280870144001801901d617e43cb80f7026a00b4021858d08060ee42de87ad0e420e7c2d38023013a032a028c003003217e42f1854902fa010e00180f724f60cfc0894003803203ac2fc8135000616342b383b9017a046400c80eb0bf2000c2c685670772010c5f480fa808700642fc844d015206940018569002a45f42a98043112648b4075858d0ace0ee437480e109e60f348bc4003805a04d409180270a56000a013c01901d617e468c85490b261672001c02d026a048c00c87972612000c729828f053a13a430283310cf1000e93d831b062a00b409a812300321e5c0548003064e0af414e86ce800700642fc8593075a0acc37e85090006178c2bf401981ee00641cd802724f60c6c089402780ea02a407b80190416154c01385bd0b72159c3d6830706da014422680610136003c03582a100ce48fc419802080cf0ec4033406b81ee082c03a8553004e16f43d6830700a2113423c85671a3213cc03583b100e246ea035d23f106601c48ca40518032009c2de87ad06da16e42f2806a804f154c00c8135005a01442f6858b0b1a158468c85a7004e01ae0118135005a3ab4734406781164662013cd19054200b409a80a901ee00640288075041611fc033815909d21eb418380270762022c0369138804f00fc44e87c7004e20cc03540678bda39a441f84ae80a301d400c839b01460c6c3d6837d0a560144356948880a30e741cd80a9057a038a00cc23d004602a400c800f041604d401680e70542014408082b32bea14ac27995ef0a1217cc734844d264218ac010405181520694073805101ee0064aae8135057a0c9c5f58067052e055c231851d01b612bc05a40a381ee028a073c05102ae008c07b80a9034a0064aae8135005a3464b8585492bde04041dc832700ce0a5c06dc4c70169028e2b5811280a3008c07b80a9034a0064aae8135005a1eb4091830706820c842a985690ece15842b3801522fa01442a483b901ce45c2028c02d026a048c3d6834101ee0c842b08bed02020bc415995f50a56092200cc02d009a0d1c0a98051064e028c00c40b5801219e2026cd19009a14142a4970b01ee04d40168f1502a604041a08321024623bc0ad806704320ee2026c153009902a609a802d01524c1c05480b50b7a16e43d680db03225154471853281b702d42de87ad0b6e159c05480f7026a00b411b83212cea1d0a05ac0b5047617e205ac0a901fa02d408180070b1a110c2b580db28aa063a07ec13501f9040e24680a9826a02a407ec23b258d02a605484d32aae008cb4e40a9815203dc2fc8067046e044c01180cb0bda1794ace856a8153008c07e80a90f2e03acb4e818c81fb0404157970a81f7040cafa40f781ee08bcb8580230f2e17e4a2588dd04aa0bc47e240f781ee040407d83112ac60c9a07dc10101ee1ff4b00832681ef0c5c1b740ef8cf620e433c40eb8f2e134c2fc40e78f3610ac266867a81c73464a81970a80cf04d40168067052a17e2062c0c523010386016818b1a3257d407f95ce817f498424140a189f202fa025c0a1048a09347a3804a81bf13e403840c589f21a8c038404d8a6604d406f80c48023004402640d98022068206bc0110391034e008841a819f00449f340c780224c5a061c0110ffd0306008880e817f00445eb40b980224902059c01108d502c600884ea815f0044a1f40ad80222072055c01126e5029e0088514812f0044b7d409580220eba049c011245d022e008932680fb0044a18407b802258d2039c0111da901c60088eb480d700449214069802248ea032c01111b5017600888d080af004490a4049802210ea021c011087900fe008843e804f00440fc402580061442011c00309d100860088ea2800f14cc001c007015a001c01f8021004e000c1bc837506fa4dc430286da800700841de80a70046000c7e7839b0c0a2d7433e40238042009ca508eb88007001c00e805d0042009c85a8609077a000c1df8605004603c41b9837706d6009433b84cb095e16e402b8a7113fa01c44b040258c0a19f2011c021004a041c29f8022804b5284003801d00ba42d430483bd00060efc3028dad0a4a16dc0218057004a012202bc771025243ca021cb0d13fa01cc4b040278166057c03e80f1008603ea010c003004202cc1018007176605b40458190804300840038027007f2ecc9a8816c804f182430282d50f4e1c3c049867c8043001c02e82272b7e05b41bc8020804b001c113805d2b7e05ba010c2d51f9d001e02e86090c0a00fc003805700f6025c03780210cfa19d414882732c9a0de41b6870f008614840128771071e163c176402580060efc01281210ae10096001812921dd008607f807b00420b3c03d802101d60094302805700ca19e4304870b0d160432010c025004e008405f807b0f4a1e9c00183271076050476880d9252a0a1c035402580f61e9c01080bf004a1e9404b806f012a1c04034872e812b01ec3d38021017e009404b806f01d251cc034c1150f765c2a012c60500ae019433c809700de) (ReplayFast.packedGroup 6 0x6c03c402380460064009801b0026014c014802b004a418a015c0532d06009484a402980ee5a0c803402380b620fc823805302e63fca001c017005200ac009801b0862008c00c801d000600f4023805d007249241aa8328805700ac011801900260074007854f018241da015c0230032004c00e800f0d3a03e42a78067229100a600b80230032004c014801b0056016c1d8402b802606c402e80f5249209040c1820b2e4a020401e4029802e008c00c8013003a003ca458017002600748a3402387f6008c057802307f613b45dc402389ce0fec270812a802f008c02c802300ae02ec0118c850086006402a802b002e1a7423d919b0c420b5c01780b2802f015401580af09e6011402a802300ae0aec06e80f30052005a022c045207101560118045008600640158c8500a9015e011801d008a010c00c802b025e4674028805507f63214815405189f202ba011c02322650116011913300a20164097804508f5014600e9171038e51e40218019005607348cf851300e6466a021c66f0086014401591990182421a021c3bd00864b3487e4051808600748b8802b07820b8c23d40438046027c007948b0d7a0742015d1950056015c028804300320514097806901a642f2034c66f2331015e1dd830880a3008c02840438046014400e91711fc207140d5876f07e618940a28261233a01f48cf82d72ac23edc29187088057466c011802b008645cc00e9134808700ac021800d216a003402b40438046010c02cc01d22e1015e1dd852721d90146006809e804705fc0d2804b003619bc0068051232a468484388050045014600090fc8097004c8b890ef00164614354805900a20f6402b8085205a3d9403690b522fa00040328069210a1f9441287c708aa08440568ecb018655e40dd832b009501b687786bd00a1016602d805080af45f40bf855900da0baa028c0ed00a20064029805721de45e41dd852701a601ba02bc0530d461aa48c0917908fa4612029c4530bb2030200cc019034a015a00cc05300620062029c053232d015e02c80538026003403891b9211601fc01c85f7002600748a280130036014c02b8897238a01ec8e6405380a6004a03fc013003a5b3409d407b8ab2025a03cd5ab02961cac3bb4077803a408400d904e80eb1ce4796847f006a002413483690cf9014602890ee80e30004885406f836e42d2022c621008901ae008917880c7004489540598032465a016c02d04d200d404e962d01dd01260068012807b00f40094041a11e0094824403f802602ac821403d80ba16c401d402d9ed60232009c02d007e004c01e802c807f0694016d0ef00825b348be802d08fe121ca5290b4805b00b403c90ef00825b348be80512256018c0498453014e0fcc024917f0c6e4dec4498059035649243a0402d80825b348be806b216a121c877802d205a00fc2899183010e45e41fd809300a100fe02096cd22fa42d424390ef005a002c8c285590d8600fc8c18895010e48748bc83fb07b901ae877815304d2512c046402da1de01bc0359555005901be8bc96cd22fa01448c080a10ab201b6005918480d705fcb66813b001646040bf86a300825b348be91850ab2035c85a813b016211fca5240638ada45e2020c04122f5000e1de800280c31a8c8c0404583320ada021c06f001d010633490ee805f487446c883480531f5c01d4027805e0e8200ad0ef001700540158041002a002c8bc8027077e59442a3844d016e037c19d9180804f002c0209179000242148be8453018a01048be80290a0a0004842800b22f2114c01380150d160344b51918313d2216c04a87c92169009e020802700a20104005802722f200548bd830b2302018c06f8453027245f200ac04300c2006c00a849f010a01140058011228645248a3902122663444033c0d920ed01860218015093e0214013800b22f245fc031902d018e13cc27c8029230100560218027002a0184031c3bd0d4602dc36a918080c30054013804322fe002c8bc90b5008a003c01d87d700024214b5d883f20590116021802700160074381918322f245fc353805100ba48b400e811d010a45f423b902c8087009c021917b003a059a021c041004e002c8bc917f008645f4022805180024212022c3f908a602e403d8553016e1a8c3cc96bd2301010e005948722f1010600d8015291e007421b807f2265009e0d2934d004e010401ec03d0349010607281a4805732140d2400b80820034015827700160694344847d23021cb48bd9183010a1b34816917f132201f402e83f324923a3499890850416084443e91708083002c016c281001d00ae006800b034a00ac23e91808057002c0d2868922fa1a8c14080cf2169002e00e86890776002c8be847d230200b435180cf005500b6005801d22f6216406483f10772055c021885907e203241dc8041062a00b419383c7269d00b642c83f101920ee479f8077005901061f880c9017e04a403183f1019202fc092804300161c0c344808500821dec16c82c8808721641f880c9077202fc34480850082002c1ce839f06361e8c022877b03d61db406a83d70319010608b81b90082216405280e5027e05743d183bb0a8e54d40ec837301e1010618a831b027d00b60ab80e880170eec293800a804f4a2447740238022466200cc01122f5000e34e8f550c3e21da000c02d026a))) (q (ReplayFast.packedGroup 4 0x14004801d028a002c35880268013007401b4001800a00c4001800100d5001e00e852721dd0006002801d0002461400e801480030014000805f003a0242000c01d21de000426b8453003a4212002c003034a018a001c017000e000c88480390026003400d8363000a1b8c0324005800e00340018017221200e4009801b23860d8c00491bd0c26003c1df83bd237600642ac80d7007600f485f80052085003e0038017000600cc884400d802e004c006800e8013000c00b8013003a00340049142801f000c00b81a900250026001801700260034b0a8009221200e400790bf0bee000c00b80130036470c8dd86c3007a020a007c017002600340008003003658542a891bb001e00642aa802d048200fa007c003238601d400b40098006005c009800d2381001e0248016800b03fc7e28ed3057e1be40664003802e000c009801d000a003c810804f000e451c0299076800b004c00d8023009e00141f583b1000e014c0a840058026008c01a80650dc6009426d820b00420a8402794ff00120074029800500820c5c014804d1fe500a600984db29fe0d04134803500360222012c02309b653fc1a08269009e004c01a801b208e02248e740238046004c00d96cd208e0ec4032910d00721b8c8e7802523a201441f986372b56052a012c0390026) (q (ReplayFast.packedGroup 1 0x440014001803e012c0028001003e002402f801d00160eec00390b5028a018406780191f6e1ae423f86af0e764612004c00107da0024002400b8002) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41868 : (runProg 6 (evenMask 217) (s41868,get4 s41868 0) p41868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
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
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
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
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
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
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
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
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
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
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h67 h74 h75 h89 h105 h114 h118 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u41 (R u9 (R u1 Z415 1) 9) 41)
  have u11 := (R u41 (R u9 (R u1 Z421 1) 9) 41)
  have u13 := (R u41 (R u9 (R u1 Z424 1) 9) 41)
  have u25 := (R u41 (R u9 (R u1 Z426 1) 9) 41)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s41868 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z3436,Z6734,(R u65 Z29 65)⟩,⟨Z1076,Z4242,Z1076,Z1076⟩,⟨Z1840,Z4942,Z1840,Z1840⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z5631,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩,⟨⟨Z328,Z3642,Z6958,Z328⟩,⟨(R u32 Z1215 32),Z4430,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1978,Z5087,Z1978,Z1978⟩,⟨(R (R Z2861 u54 54) u55 55),Z5833,(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z3855,(R Z7426 u13 13),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1457 96),Z4610,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u74 Z2178 74),Z5347,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3044,(R (R Z6126 u25 25) u89 89),Z3044,Z3044⟩⟩,⟨⟨Z894,Z4068,(R (R Z7585 u25 25) u89 89),Z894⟩,⟨(R u32 Z1627 32),Z4760,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2360 48),Z5464,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3191,(R (R Z6451 u25 25) u89 89),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3491,(R (R Z6795 u25 25) u89 89),(R (R Z188 u66 66) u67 67)⟩,⟨Z1124,Z4288,Z1124,Z1124⟩,⟨Z1863,Z4968,Z1863,Z1863⟩,⟨(R u113 Z2616 113),Z5680,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z354,Z3674,(R Z7069 u13 13),Z354⟩,⟨Z1307,Z4464,Z1307,Z1307⟩,⟨(R u119 Z2017 119),Z5168,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u49 Z2898 49),Z5862,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z665 u73 73),Z3877,(R Z7477 u13 13),(R Z665 u73 73)⟩,⟨(R Z1514 u89 89),Z4662,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u75 Z2234 75),Z5376,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3081,(R Z6312 u13 13),Z3081,Z3081⟩⟩,⟨⟨Z971,Z4116,(R (R Z7642 u25 25) u89 89),Z971⟩,⟨(R u96 Z1646 96),Z4796,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2401,Z5493,Z2401,Z2401⟩,⟨(R u119 Z3252 119),(R (R Z6502 u25 25) u89 89),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨Z247,Z3525,Z6826,Z247⟩,⟨Z1148,Z4334,Z1148,Z1148⟩,⟨Z1899,Z4997,Z1899,Z1899⟩,⟨Z2674,Z5737,Z2674,Z2674⟩⟩,⟨⟨Z392,Z3756,(R (R Z7119 u25 25) u89 89),Z392⟩,⟨Z1369,Z4514,Z1369,Z1369⟩,⟨(R u48 Z2047 48),Z5251,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2970 u50 50),Z5974,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u74 Z714 74),Z3994,Z7511,(R u74 Z714 74)⟩,⟨(R u96 Z1547 96),Z4706,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2274 112),Z5398,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3113,Z6361,Z3113,Z3113⟩⟩,⟨⟨Z1015,Z4160,(R (R Z7695 u25 25) u89 89),Z1015⟩,⟨Z1712,Z4862,Z1712,Z1712⟩,⟨(R u112 Z2433 112),Z5547,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3320,Z6545,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z289,Z3591,Z6883,Z289⟩,⟨Z1186,Z4384,Z1186,Z1186⟩,⟨(R u118 Z1953 118),Z5040,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z5771,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R u75 Z544 75),Z3799,(R Z7402 u13 13),(R u75 Z544 75)⟩,⟨(R u32 Z1419 32),Z4560,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u41 (R u9 Z2087 9) 41),Z5319,(R u41 (R u9 Z2087 9) 41),(R u41 (R u9 Z2087 9) 41)⟩,⟨Z3005,Z6048,Z3005,Z3005⟩⟩,⟨⟨(R u75 Z768 75),Z4032,Z7543,(R u75 Z768 75)⟩,⟨(R u32 Z1578 32),Z4737,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2331,Z5421,Z2331,Z2331⟩,⟨Z3141,(R (R Z6405 u25 25) u89 89),Z3141,Z3141⟩⟩,⟨⟨Z1035,Z4198,(R (R Z7732 u25 25) u89 89),Z1035⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z4915,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),Z5600,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3375,Z6625,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3452,Z6738,Z158⟩,⟨(R Z1094 u117 117),Z4254,(R Z1094 u117 117),(R Z1094 u117 117)⟩,⟨Z1847,Z4946,Z1847,Z1847⟩,⟨(R u113 Z2518 113),Z5642,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z335,Z3649,(R (R Z6982 u25 25) u89 89),Z335⟩,⟨(R u32 Z1221 32),Z4438,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1992,Z5108,Z1992,Z1992⟩,⟨(R Z2866 u54 54),Z5839,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u75 Z601 75),Z3861,(R (R (R Z7434 u13 13) u25 25) u89 89),(R u75 Z601 75)⟩,⟨Z1475,Z4626,Z1475,Z1475⟩,⟨(R Z2183 u105 105),Z5357,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3048,Z6138,Z3048,Z3048⟩⟩,⟨⟨Z920,Z4078,Z7591,Z920⟩,⟨(R u32 Z1631 32),Z4773,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2364 48),Z5468,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u118 Z3202 118),Z6460,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3500,Z6804,(R Z193 u66 66)⟩,⟨(R u118 Z1128 118),Z4298,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1867,Z4972,Z1867,Z1867⟩,⟨Z2646,Z5692,Z2646,Z2646⟩⟩,⟨⟨Z360,Z3684,(R Z7081 u13 13),Z360⟩,⟨(R Z1329 u25 25),Z4476,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2021,Z5177,Z2021,Z2021⟩,⟨(R u49 (R u41 Z2910 41) 49),Z5867,(R u49 (R u41 Z2910 41) 49),(R u49 (R u41 Z2910 41) 49)⟩⟩,⟨⟨(R Z670 u73 73),Z3881,Z7489,(R Z670 u73 73)⟩,⟨Z1519,Z4674,Z1519,Z1519⟩,⟨(R u48 Z2243 48),Z5381,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3092,(R Z6318 u13 13),Z3092,Z3092⟩⟩,⟨⟨(R Z988 u67 67),Z4130,Z7652,(R Z988 u67 67)⟩,⟨(R u96 Z1650 96),Z4803,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),Z5505,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u119 Z3257 119),(R (R Z6512 u25 25) u89 89),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩⟩,⟨⟨⟨Z267,Z3531,(R (R Z6833 u25 25) u89 89),Z267⟩,⟨Z1159,Z4344,Z1159,Z1159⟩,⟨(R Z1922 u117 117),Z5012,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2678 u114 114),Z5744,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z403,Z3761,(R (R Z7126 u25 25) u89 89),Z403⟩,⟨(R Z1385 u11 11),Z4526,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2061 112),Z5277,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2976,Z5982,Z2976,Z2976⟩⟩,⟨⟨Z724,Z4006,(R (R Z7516 u25 25) u89 89),Z724⟩,⟨(R u96 Z1557 96),Z4716,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2281 112),Z5403,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3119,Z6368,Z3119,Z3119⟩⟩,⟨⟨Z1019,Z4168,(R (R Z7702 u25 25) u89 89),Z1019⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z4899,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2437 112),Z5565,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3331,Z6561,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3614,Z6899,(R Z296 u66 66)⟩,⟨(R u119 Z1190 119),Z4394,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1957,Z5055,Z1957,Z1957⟩,⟨(R u119 Z2820 119),Z5781,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3827,(R Z7409 u13 13),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1426 32),Z4570,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u41 Z2095 41),Z5330,(R u41 Z2095 41),(R u41 Z2095 41)⟩,⟨Z3018,(R (R Z6058 u25 25) u89 89),Z3018,Z3018⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4044,Z7555,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1582 32),Z4742,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2341,Z5430,Z2341,Z2341⟩,⟨(R Z3152 u117 117),Z6409,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z1039,Z4212,Z7757,Z1039⟩,⟨Z1812,Z4923,Z1812,Z1812⟩,⟨(R u112 Z2476 112),Z5609,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3385,Z6672,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3460,Z6745,(R (R Z162 u2 2) u3 3)⟩,⟨Z1101,Z4266,Z1101,Z1101⟩,⟨Z1852,Z4956,Z1852,Z1852⟩,⟨(R u119 (R u113 Z2602 113) 119),Z5652,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z342,Z3660,(R (R Z6989 u25 25) u89 89),Z342⟩,⟨(R u96 Z1236 96),Z4446,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2002 u55 55),Z5148,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2872 119),Z5847,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z647,Z3868,(R (R (R Z7441 u13 13) u25 25) u89 89),Z647⟩,⟨Z1500,Z4638,Z1500,Z1500⟩,⟨(R u41 Z2201 41),Z5368,(R u41 Z2201 41),(R u41 Z2201 41)⟩,⟨Z3052,Z6160,Z3052,Z3052⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4090,Z7631,(R (R Z934 u66 66) u114 114)⟩,⟨(R u32 Z1637 32),Z4779,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2378 112),Z5475,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3233 u55 55),Z6472,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3506,Z6809,(R u65 Z227 65)⟩,⟨Z1133,Z4310,Z1133,Z1133⟩,⟨Z1871,Z4981,Z1871,Z1871⟩,⟨(R (R Z2650 u50 50) u51 51),Z5704,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z379,Z3706,Z7089,Z379⟩,⟨Z1348,Z4490,Z1348,Z1348⟩,⟨Z2030,Z5191,Z2030,Z2030⟩,⟨(R (R Z2942 u89 89) u105 105),Z5871,(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z3885,Z7500,(R (R Z694 u10 10) u13 13)⟩,⟨(R u32 Z1523 32),Z4688,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2253 48),Z5385,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3100,Z6350,Z3100,Z3100⟩⟩,⟨⟨Z992,Z4144,Z7666,Z992⟩,⟨(R u96 Z1654 96),Z4816,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2409 48),Z5512,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6526 u25 25) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z275,Z3563,Z6840,Z275⟩,⟨(R Z1173 u55 55),Z4354,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1929,Z5016,Z1929,Z1929⟩,⟨(R u49 Z2700 49),Z5749,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u74 Z498 74),Z3765,Z7139,(R u74 Z498 74)⟩,⟨(R u75 Z1403 75),Z4538,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2070 112),Z5301,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2988,Z5996,Z2988,Z2988⟩⟩,⟨⟨(R Z749 u11 11),Z4014,Z7522,(R Z749 u11 11)⟩,⟨(R u96 Z1561 96),Z4726,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2292,Z5410,Z2292,Z2292⟩,⟨Z3126,Z6378,Z3126,Z3126⟩⟩,⟨⟨Z1024,Z4176,(R (R Z7709 u25 25) u89 89),Z1024⟩,⟨(R Z1759 u114 114),Z4904,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2460 48),Z5576,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3339,Z6578,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z308,Z3618,(R (R (R Z6935 u13 13) u25 25) u89 89),Z308⟩,⟨(R u119 Z1194 119),Z4404,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u118 Z1962 118),Z5065,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u119 Z2830 119),Z5786,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3831,(R Z7414 u13 13),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1440 96),Z4582,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u41 (R Z2104 u33 33) 41),Z5334,(R u41 (R Z2104 u33 33) 41),(R u41 (R Z2104 u33 33) 41)⟩,⟨Z3031,Z6080,Z3031,Z3031⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4052,(R (R Z7567 u25 25) u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1602 96),Z4746,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2346 u105 105),Z5436,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨(R Z3157 u117 117),Z6418,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z1044,Z4220,Z7784,Z1044⟩,⟨(R Z1817 u67 67),Z4928,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u112 Z2480 112),Z5616,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3393,Z6718,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3465,(R (R (R Z6782 u13 13) u25 25) u89 89),Z184⟩,⟨(R Z1117 u54 54),Z4278,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1857,Z4960,Z1857,Z1857⟩,⟨(R u119 (R u113 Z2612 113) 119),Z5665,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨(R Z349 u67 67),Z3666,Z7003,(R Z349 u67 67)⟩,⟨(R u96 Z1244 96),Z4456,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2013 119),Z5153,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u118 Z2879 118),Z5852,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z654,Z3873,(R Z7452 u13 13),Z654⟩,⟨Z1507,Z4650,Z1507,Z1507⟩,⟨(R u75 Z2224 75),Z5372,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3075,(R (R (R Z6305 u13 13) u25 25) u89 89),Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4104,(R (R Z7635 u25 25) u89 89),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1642 32),Z4789,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2388 112),Z5483,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u119 Z3248 119),(R (R Z6496 u25 25) u89 89),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3517,(R (R Z6818 u25 25) u89 89),(R u65 Z237 65)⟩,⟨(R u118 Z1139 118),Z4322,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R (R Z1893 u5 5) u33 33),Z4985,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2663,Z5712,Z2663,Z2663⟩⟩,⟨⟨Z385,Z3719,Z7101,Z385⟩,⟨(R u74 Z1352 74),Z4506,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2039 48),Z5208,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2959,Z5954,Z2959,Z2959⟩⟩,⟨⟨(R u74 Z704 74),Z3978,Z7504,(R u74 Z704 74)⟩,⟨(R u32 Z1533 32),Z4698,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2260 48),Z5393,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3105,(R (R Z6357 u25 25) u89 89),Z3105,Z3105⟩⟩,⟨⟨Z999,Z4152,(R (R Z7688 u25 25) u89 89),Z999⟩,⟨(R u96 Z1658 96),Z4848,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2429 112),Z5525,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6533,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z282,Z3572,Z6853,Z282⟩,⟨Z1180,Z4366,Z1180,Z1180⟩,⟨Z1942,Z5029,Z1942,Z1942⟩,⟨(R u118 Z2780 118),Z5761,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3773,Z7170,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R Z1408 u89 89),Z4550,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2076 112),Z5311,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2996 u114 114),Z6020,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z764,Z4022,Z7533,Z764⟩,⟨(R u32 Z1574 32),Z4733,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u41 Z2312 41),Z5415,(R u41 Z2312 41),(R u41 Z2312 41)⟩,⟨Z3134,Z6399,Z3134,Z3134⟩⟩,⟨⟨Z1029,Z4186,(R (R Z7721 u25 25) u89 89),Z1029⟩,⟨Z1765,Z4911,Z1765,Z1765⟩,⟨(R u48 Z2464 48),Z5588,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3357,Z6600,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3633,Z6949,(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1206 32),Z4416,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u118 Z1969 118),Z5080,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z5816,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3848,(R Z7421 u13 13),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1450 96),Z4596,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u41 Z2144 41),Z5343,(R u41 Z2144 41),(R u41 Z2144 41)⟩,⟨Z3035,(R Z6112 u13 13),Z3035,Z3035⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4060,(R (R Z7578 u25 25) u89 89),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1606 96),Z4751,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),Z5449,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3182 u54 54),Z6440,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4230,Z7815,(R (R Z1067 u5 5) u17 17)⟩,⟨Z1821,Z4937,Z1821,Z1821⟩,⟨(R u112 Z2484 112),Z5620,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3399,Z6723,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3437,Z6735,(R u65 Z30 65)⟩,⟨(R Z1090 u117 117),Z4246,(R Z1090 u117 117),(R Z1090 u117 117)⟩,⟨Z1843,Z4943,Z1843,Z1843⟩,⟨(R u113 Z2512 113),Z5633,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z329,Z3644,Z6959,Z329⟩,⟨(R u32 Z1216 32),Z4432,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1984,Z5088,Z1984,Z1984⟩,⟨(R (R Z2862 u54 54) u55 55),Z5834,(R (R Z2862 u54 54) u55 55),(R (R Z2862 u54 54) u55 55)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z3857,(R Z7428 u13 13),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1458 96),Z4614,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2180 74),Z5352,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3045,(R (R Z6127 u25 25) u89 89),Z3045,Z3045⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4070,(R (R Z7586 u25 25) u89 89),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1628 32),Z4768,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2361 48),Z5465,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u118 Z3192 118),(R (R Z6452 u25 25) u89 89),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3495,Z6796,(R (R Z189 u66 66) u67 67)⟩,⟨(R u118 Z1125 118),Z4290,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1864,Z4969,Z1864,Z1864⟩,⟨(R u113 Z2617 113),Z5685,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z356,Z3675,(R Z7070 u13 13),Z356⟩,⟨Z1322,Z4466,Z1322,Z1322⟩,⟨Z2018,Z5170,Z2018,Z2018⟩,⟨(R u49 (R u41 Z2901 41) 49),Z5864,(R u49 (R u41 Z2901 41) 49),(R u49 (R u41 Z2901 41) 49)⟩⟩,⟨⟨(R Z666 u73 73),Z3878,(R Z7478 u13 13),(R Z666 u73 73)⟩,⟨(R Z1515 u89 89),Z4666,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u75 Z2235 75),Z5377,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3082,(R Z6314 u13 13),Z3082,Z3082⟩⟩,⟨⟨Z984,Z4118,Z7649,Z984⟩,⟨(R u96 Z1647 96),Z4797,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2402 48),Z5494,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3253,(R (R Z6503 u25 25) u89 89),Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z261,Z3527,(R (R Z6829 u25 25) u89 89),Z261⟩,⟨Z1149,Z4336,Z1149,Z1149⟩,⟨Z1901,Z5001,Z1901,Z1901⟩,⟨(R Z2675 u114 114),Z5738,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z395,Z3758,(R (R Z7120 u25 25) u89 89),Z395⟩,⟨Z1378,Z4516,Z1378,Z1378⟩,⟨(R u48 Z2048 48),Z5269,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2971 u50 50),Z5977,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u74 Z715 74),Z3996,(R (R Z7512 u25 25) u89 89),(R u74 Z715 74)⟩,⟨(R u96 Z1548 96),Z4708,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2275 112),Z5400,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3114,Z6364,Z3114,Z3114⟩⟩,⟨⟨Z1016,Z4162,(R (R Z7696 u25 25) u89 89),Z1016⟩,⟨Z1723,Z4864,Z1723,Z1723⟩,⟨(R u112 Z2434 112),Z5551,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3322,Z6547,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z293,Z3594,(R (R Z6890 u25 25) u89 89),Z293⟩,⟨(R u119 Z1187 119),Z4386,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1954,Z5043,Z1954,Z1954⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z5772,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨(R u75 Z545 75),Z3800,(R Z7403 u13 13),(R u75 Z545 75)⟩,⟨(R u32 Z1420 32),Z4562,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u41 Z2089 41),Z5320,(R u41 Z2089 41),(R u41 Z2089 41)⟩,⟨Z3006,Z6050,Z3006,Z3006⟩⟩,⟨⟨Z770,Z4034,Z7544,Z770⟩,⟨(R u32 Z1579 32),Z4738,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2335,Z5422,Z2335,Z2335⟩,⟨Z3143,(R (R Z6406 u25 25) u89 89),Z3143,Z3143⟩⟩,⟨⟨Z1036,Z4202,Z7735,Z1036⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z4916,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),Z5601,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3378,Z6662,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3454,Z6739,Z159⟩,⟨Z1095,Z4258,Z1095,Z1095⟩,⟨Z1848,Z4951,Z1848,Z1848⟩,⟨(R u113 Z2519 113),Z5646,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z336,Z3651,(R (R Z6983 u25 25) u89 89),Z336⟩,⟨(R u96 Z1229 96),Z4440,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1995,Z5113,Z1995,Z1995⟩,⟨(R u119 (R u118 Z2867 118) 119),Z5840,(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨(R u74 Z605 74),Z3862,(R (R (R Z7435 u13 13) u25 25) u89 89),(R u74 Z605 74)⟩,⟨Z1481,Z4630,Z1481,Z1481⟩,⟨Z2189,Z5361,Z2189,Z2189⟩,⟨Z3049,Z6140,Z3049,Z3049⟩⟩,⟨⟨(R Z931 u114 114),Z4080,Z7621,(R Z931 u114 114)⟩,⟨(R u32 Z1632 32),Z4774,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2375 112),Z5472,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3207,Z6462,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3501,Z6806,(R u65 Z221 65)⟩,⟨Z1129,Z4302,Z1129,Z1129⟩,⟨Z1868,Z4978,Z1868,Z1868⟩,⟨Z2647,Z5693,Z2647,Z2647⟩⟩,⟨⟨Z375,Z3688,Z7082,Z375⟩,⟨(R (R Z1330 u10 10) u25 25),Z4478,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u119 Z2022 119),Z5179,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u113 Z2921 113),Z5868,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z671,Z3882,(R (R Z7490 u25 25) u89 89),Z671⟩,⟨(R u32 Z1520 32),Z4678,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2247 48),Z5382,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3093,(R Z6320 u13 13),Z3093,Z3093⟩⟩,⟨⟨Z989,Z4134,Z7657,Z989⟩,⟨(R u96 Z1651 96),Z4804,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2406 48),Z5507,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3260,(R (R Z6522 u25 25) u89 89),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3533,(R (R Z6836 u25 25) u89 89),(R (R Z268 u2 2) u5 5)⟩,⟨Z1160,Z4346,Z1160,Z1160⟩,⟨(R Z1923 u117 117),Z5013,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2680 u114 114),Z5745,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z404,Z3762,(R (R Z7127 u25 25) u89 89),Z404⟩,⟨(R u75 Z1394 75),Z4530,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2064 112),Z5288,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2982,(R (R Z5986 u25 25) u89 89),Z2982,Z2982⟩⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z4008,(R (R Z7519 u25 25) u89 89),(R (R Z746 u11 11) u13 13)⟩,⟨(R u96 Z1558 96),Z4718,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2285 112),Z5404,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3120,Z6370,Z3120,Z3120⟩⟩,⟨⟨Z1021,Z4170,(R (R Z7703 u25 25) u89 89),Z1021⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z4900,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2456 48),Z5570,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3333,Z6568,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3615,Z6900,(R Z298 u66 66)⟩,⟨Z1191,Z4398,Z1191,Z1191⟩,⟨(R u118 Z1958 118),Z5056,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u119 Z2821 119),Z5782,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3828,(R Z7410 u13 13),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1430 32),Z4574,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u41 (R u9 Z2096 9) 41),Z5331,(R u41 (R u9 Z2096 9) 41),(R u41 (R u9 Z2096 9) 41)⟩,⟨(R Z3020 u51 51),(R (R Z6059 u25 25) u89 89),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4046,Z7564,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1599 96),Z4743,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2342 u105 105),Z5433,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨(R Z3153 u117 117),Z6410,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z1040,Z4214,Z7768,Z1040⟩,⟨(R Z1813 u67 67),Z4924,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u112 Z2477 112),Z5610,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3388,Z6708,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3462,Z6746,(R (R Z163 u2 2) u3 3)⟩,⟨Z1103,Z4270,Z1103,Z1103⟩,⟨Z1853,Z4957,Z1853,Z1853⟩,⟨(R u113 Z2603 113),Z5656,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z346,Z3661,(R (R Z6990 u25 25) u89 89),Z346⟩,⟨(R u96 Z1238 96),Z4450,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2004,Z5149,Z2004,Z2004⟩,⟨(R u119 Z2873 119),Z5848,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z648,Z3869,(R (R (R Z7442 u13 13) u25 25) u89 89),Z648⟩,⟨Z1501,Z4642,Z1501,Z1501⟩,⟨(R u41 Z2203 41),Z5369,(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨Z3054,Z6164,Z3054,Z3054⟩⟩,⟨⟨Z936,Z4094,Z7632,Z936⟩,⟨(R u32 Z1638 32),Z4782,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2385 112),Z5476,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3234,Z6488,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3510,Z6812,(R u65 Z231 65)⟩,⟨(R u118 Z1134 118),Z4314,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1873,Z4982,Z1873,Z1873⟩,⟨(R (R Z2651 u50 50) u51 51),Z5706,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z380,Z3708,Z7095,Z380⟩,⟨(R u74 Z1349 74),Z4494,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2032 48),Z5192,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2946,Z5872,Z2946,Z2946⟩⟩,⟨⟨(R Z697 u10 10),Z3886,(R (R Z7501 u25 25) u89 89),(R Z697 u10 10)⟩,⟨(R u32 Z1530 32),Z4690,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2254 48),Z5389,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3101,Z6352,Z3101,Z3101⟩⟩,⟨⟨Z993,Z4146,Z7676,Z993⟩,⟨(R u96 Z1655 96),Z4818,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2410 48),Z5513,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6528 u25 25) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z276,Z3564,Z6842,Z276⟩,⟨Z1175,Z4358,Z1175,Z1175⟩,⟨Z1931,Z5017,Z1931,Z1931⟩,⟨(R u118 Z2774 118),Z5750,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u74 Z501 74),Z3767,Z7146,(R u74 Z501 74)⟩,⟨Z1404,Z4542,Z1404,Z1404⟩,⟨(R u112 Z2071 112),Z5302,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2991,Z5998,Z2991,Z2991⟩⟩,⟨⟨(R u75 Z761 75),Z4016,Z7523,(R u75 Z761 75)⟩,⟨Z1570,Z4728,Z1570,Z1570⟩,⟨Z2295,Z5411,Z2295,Z2295⟩,⟨Z3130,Z6380,Z3130,Z3130⟩⟩,⟨⟨Z1025,Z4178,(R (R Z7710 u25 25) u89 89),Z1025⟩,⟨(R (R Z1761 u66 66) u114 114),Z4906,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2461 48),Z5582,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3341,Z6580,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z309,Z3619,(R Z6936 u13 13),Z309⟩,⟨Z1195,Z4406,Z1195,Z1195⟩,⟨(R u118 Z1966 118),Z5071,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u119 Z2833 119),Z5787,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z565,Z3832,(R Z7415 u13 13),Z565⟩,⟨(R u96 Z1444 96),Z4584,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2136,Z5338,Z2136,Z2136⟩,⟨Z3032,Z6092,Z3032,Z3032⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4054,Z7568,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1603 96),Z4747,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2347 u105 105),Z5437,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3158,Z6425,Z3158,Z3158⟩⟩,⟨⟨Z1046,Z4222,Z7785,Z1046⟩,⟨Z1818,Z4929,Z1818,Z1818⟩,⟨(R u112 Z2481 112),Z5617,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3394,(R (R Z6720 u25 25) u89 89),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3467,(R Z6787 u13 13),Z185⟩,⟨(R Z1119 u54 54),Z4280,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1858,Z4965,Z1858,Z1858⟩,⟨(R u119 (R u113 Z2613 113) 119),Z5666,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨(R Z351 u67 67),Z3668,Z7006,(R Z351 u67 67)⟩,⟨(R u96 Z1245 96),Z4458,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2014,Z5155,Z2014,Z2014⟩,⟨(R u118 Z2882 118),Z5858,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z658,Z3874,(R Z7453 u13 13),Z658⟩,⟨Z1508,Z4654,Z1508,Z1508⟩,⟨(R u75 Z2225 75),Z5373,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3077,(R (R (R Z6306 u13 13) u25 25) u89 89),Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4106,(R (R Z7637 u25 25) u89 89),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1643 96),Z4791,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2389 112),Z5487,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3249,(R (R Z6498 u25 25) u89 89),Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3519,Z6819,(R u65 Z238 65)⟩,⟨(R u118 Z1140 118),Z4326,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R (R Z1894 u5 5) u33 33),Z4990,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2671,Z5715,Z2671,Z2671⟩⟩,⟨⟨Z386,Z3721,Z7105,Z386⟩,⟨(R u74 Z1353 74),Z4508,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2041 48),Z5213,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2962,Z5956,Z2962,Z2962⟩⟩,⟨⟨Z705,Z3982,Z7506,Z705⟩,⟨(R u32 Z1534 32),Z4700,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2261 48),Z5395,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3107,(R (R Z6358 u25 25) u89 89),Z3107,Z3107⟩⟩,⟨⟨Z1003,Z4154,(R (R Z7689 u25 25) u89 89),Z1003⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4859,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2430 112),Z5542,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6535,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z283,Z3575,Z6857,Z283⟩,⟨(R u119 Z1181 119),Z4370,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z1948 u54 54),Z5032,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z5764,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3774,Z7172,(R u74 (R Z508 u73 73) 74)⟩,⟨Z1413,Z4554,Z1413,Z1413⟩,⟨Z2079,Z5312,Z2079,Z2079⟩,⟨(R Z2997 u114 114),Z6024,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z765,Z4026,Z7536,Z765⟩,⟨(R u32 Z1575 32),Z4734,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2319 u13 13),Z5416,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3135,Z6400,Z3135,Z3135⟩⟩,⟨⟨Z1030,Z4188,(R (R Z7722 u25 25) u89 89),Z1030⟩,⟨Z1770,Z4912,Z1770,Z1770⟩,⟨(R u48 Z2465 48),Z5597,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3359,Z6606,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3635,Z6953,(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1209 32),Z4418,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u118 Z1970 118),Z5081,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z5819,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R Z590 u11 11),Z3850,(R Z7422 u13 13),(R Z590 u11 11)⟩,⟨(R u96 Z1451 96),Z4602,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2153,Z5344,Z2153,Z2153⟩,⟨Z3037,Z6114,Z3037,Z3037⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4062,(R (R Z7579 u25 25) u89 89),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1607 96),Z4752,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2351 48),Z5455,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3184 u54 54),Z6448,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4234,Z7841,(R (R Z1068 u5 5) u17 17)⟩,⟨Z1822,Z4938,Z1822,Z1822⟩,⟨(R u112 Z2485 112),Z5624,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3432,Z6725,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3439,Z6736,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R Z1091 u117 117),Z4248,(R Z1091 u117 117),(R Z1091 u117 117)⟩,⟨Z1845,Z4944,Z1845,Z1845⟩,⟨(R u113 Z2513 113),Z5637,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z330,Z3645,(R (R Z6960 u25 25) u89 89),Z330⟩,⟨(R u32 Z1218 32),Z4434,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1988,Z5092,Z1988,Z1988⟩,⟨(R (R Z2864 u54 54) u55 55),Z5836,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R u75 Z599 75),Z3859,(R Z7431 u13 13),(R u75 Z599 75)⟩,⟨Z1463,Z4616,Z1463,Z1463⟩,⟨(R u74 Z2181 74),Z5354,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3046,Z6130,Z3046,Z3046⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4072,(R (R Z7587 u25 25) u89 89),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1629 32),Z4769,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2362 48),Z5466,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u118 Z3193 118),Z6456,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3496,Z6797,(R (R Z190 u66 66) u67 67)⟩,⟨Z1126,Z4294,Z1126,Z1126⟩,⟨Z1865,Z4970,Z1865,Z1865⟩,⟨Z2628,Z5686,Z2628,Z2628⟩⟩,⟨⟨Z357,Z3680,(R (R (R Z7071 u13 13) u25 25) u89 89),Z357⟩,⟨Z1325,Z4468,Z1325,Z1325⟩,⟨(R u119 Z2019 119),Z5174,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u49 Z2904 49),Z5865,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R Z667 u73 73),Z3879,(R Z7487 u13 13),(R Z667 u73 73)⟩,⟨(R Z1517 u89 89),Z4668,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R Z2236 u105 105),Z5378,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3087,(R Z6316 u13 13),Z3087,Z3087⟩⟩,⟨⟨(R Z985 u67 67),Z4122,Z7650,(R Z985 u67 67)⟩,⟨(R u96 Z1648 96),Z4798,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),Z5498,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u119 Z3254 119),(R (R Z6504 u25 25) u89 89),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨Z262,Z3528,(R (R Z6830 u25 25) u89 89),Z262⟩,⟨Z1151,Z4338,Z1151,Z1151⟩,⟨(R Z1918 u117 117),Z5006,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R Z2676 u114 114),Z5742,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z400,Z3759,(R (R Z7122 u25 25) u89 89),Z400⟩,⟨(R Z1382 u25 25),Z4520,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u48 Z2050 48),Z5270,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2973,Z5978,Z2973,Z2973⟩⟩,⟨⟨(R u74 Z716 74),Z3998,(R (R Z7513 u25 25) u89 89),(R u74 Z716 74)⟩,⟨(R u96 Z1549 96),Z4710,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2279 112),Z5401,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3115,Z6365,Z3115,Z3115⟩⟩,⟨⟨Z1017,Z4164,(R (R Z7697 u25 25) u89 89),Z1017⟩,⟨(R (R Z1733 u33 33) u50 50),Z4867,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2435 112),Z5562,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3326,Z6548,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3595,Z6892,(R Z294 u66 66)⟩,⟨Z1188,Z4388,Z1188,Z1188⟩,⟨Z1955,Z5052,Z1955,Z1955⟩,⟨(R u119 Z2818 119),Z5773,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R u75 Z548 75),Z3823,(R Z7405 u13 13),(R u75 Z548 75)⟩,⟨(R u32 Z1424 32),Z4564,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u41 (R u9 Z2090 9) 41),Z5321,(R u41 (R u9 Z2090 9) 41),(R u41 (R u9 Z2090 9) 41)⟩,⟨Z3009,Z6054,Z3009,Z3009⟩⟩,⟨⟨Z774,Z4038,Z7545,Z774⟩,⟨(R u32 Z1580 32),Z4740,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2336,Z5423,Z2336,Z2336⟩,⟨Z3144,(R (R Z6407 u25 25) u89 89),Z3144,Z3144⟩⟩,⟨⟨Z1037,Z4206,Z7739,Z1037⟩,⟨Z1796,Z4921,Z1796,Z1796⟩,⟨(R u112 Z2474 112),Z5602,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3380,Z6664,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3455,Z6740,Z160⟩,⟨Z1096,Z4260,Z1096,Z1096⟩,⟨Z1850,Z4952,Z1850,Z1850⟩,⟨(R u113 Z2520 113),Z5649,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z340,Z3656,(R (R Z6984 u25 25) u89 89),Z340⟩,⟨(R u96 Z1232 96),Z4442,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1998 u55 55),Z5136,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 (R u118 Z2869 118) 119),Z5841,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨(R u74 Z606 74),Z3863,(R (R (R Z7436 u13 13) u25 25) u89 89),(R u74 Z606 74)⟩,⟨(R (R Z1489 u13 13) u25 25),Z4632,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨(R u41 Z2191 41),Z5362,(R u41 Z2191 41),(R u41 Z2191 41)⟩,⟨Z3050,Z6146,Z3050,Z3050⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4082,Z7622,(R (R Z932 u66 66) u114 114)⟩,⟨(R u32 Z1634 32),Z4776,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2376 112),Z5473,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3211,Z6464,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3503,(R (R Z6807 u25 25) u89 89),(R u65 Z225 65)⟩,⟨(R u118 Z1130 118),Z4304,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1869,Z4979,Z1869,Z1869⟩,⟨Z2648,Z5697,Z2648,Z2648⟩⟩,⟨⟨Z377,Z3703,Z7083,Z377⟩,⟨(R Z1333 u10 10),Z4482,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u119 Z2023 119),Z5188,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u113 Z2924 113),Z5869,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z3883,Z7491,(R (R Z692 u10 10) u13 13)⟩,⟨(R u32 Z1521 32),Z4682,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2248 48),Z5383,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3094,(R Z6328 u13 13),Z3094,Z3094⟩⟩,⟨⟨Z990,Z4138,Z7659,Z990⟩,⟨(R u96 Z1652 96),Z4805,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2407 48),Z5508,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3264,(R (R Z6524 u25 25) u89 89),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3536,(R (R Z6837 u25 25) u89 89),(R (R Z270 u2 2) u5 5)⟩,⟨Z1162,Z4350,Z1162,Z1162⟩,⟨Z1924,Z5014,Z1924,Z1924⟩,⟨(R u49 Z2698 49),Z5746,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z405,Z3763,Z7135,Z405⟩,⟨Z1395,Z4534,Z1395,Z1395⟩,⟨(R u112 Z2065 112),Z5290,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2984,Z5992,Z2984,Z2984⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4010,(R (R Z7520 u25 25) u89 89),(R (R Z747 u11 11) u13 13)⟩,⟨(R u96 Z1559 96),Z4720,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2286 112),Z5406,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3121,Z6372,Z3121,Z3121⟩⟩,⟨⟨Z1022,Z4172,(R (R Z7704 u25 25) u89 89),Z1022⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z4902,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),Z5571,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3335,Z6569,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3616,(R Z6933 u13 13),(R Z299 u66 66)⟩,⟨(R u119 Z1192 119),Z4400,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1959,Z5058,Z1959,Z1959⟩,⟨(R u119 Z2822 119),Z5784,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3829,(R Z7411 u13 13),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1431 32),Z4576,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u41 (R u9 Z2099 9) 41),Z5332,(R u41 (R u9 Z2099 9) 41),(R u41 (R u9 Z2099 9) 41)⟩,⟨(R Z3023 u51 51),Z6064,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4048,Z7565,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1600 96),Z4744,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2343 u105 105),Z5434,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨(R Z3155 u117 117),Z6412,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z1041,Z4216,Z7773,Z1041⟩,⟨(R Z1814 u67 67),Z4926,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u112 Z2478 112),Z5611,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3390,(R Z6716 u13 13),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3463,(R Z6780 u13 13),(R (R Z164 u2 2) u3 3)⟩,⟨Z1107,Z4274,Z1107,Z1107⟩,⟨Z1854,Z4958,Z1854,Z1854⟩,⟨(R u113 Z2604 113),Z5657,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3663,(R (R Z6991 u25 25) u89 89),(R Z347 u67 67)⟩,⟨(R u96 Z1241 96),Z4452,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2006 119),Z5150,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2876 119),Z5849,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z652,Z3870,(R (R (R Z7443 u13 13) u25 25) u89 89),Z652⟩,⟨Z1502,Z4644,Z1502,Z1502⟩,⟨Z2206,Z5370,Z2206,Z2206⟩,⟨Z3066,(R Z6293 u13 13),Z3066,Z3066⟩⟩,⟨⟨Z941,Z4098,(R (R Z7633 u25 25) u89 89),Z941⟩,⟨(R u32 Z1639 32),Z4784,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2386 112),Z5480,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3235 u55 55),Z6492,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3512,Z6816,(R u65 Z232 65)⟩,⟨(R u118 Z1137 118),Z4318,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1874,Z4983,Z1874,Z1874⟩,⟨(R (R Z2652 u50 50) u51 51),Z5707,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z382,Z3710,(R (R Z7096 u25 25) u89 89),Z382⟩,⟨(R u74 Z1350 74),Z4498,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2035 48),Z5201,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2956,Z5930,Z2956,Z2956⟩⟩,⟨⟨(R u74 Z702 74),Z3974,Z7502,(R u74 Z702 74)⟩,⟨(R u32 Z1531 32),Z4694,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2255 48),Z5390,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3103,Z6354,Z3103,Z3103⟩⟩,⟨⟨Z995,Z4148,Z7685,Z995⟩,⟨(R u96 Z1656 96),Z4828,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2411 48),Z5514,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6529 u25 25) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z277,Z3566,Z6847,Z277⟩,⟨Z1177,Z4360,Z1177,Z1177⟩,⟨Z1933,Z5019,Z1933,Z1933⟩,⟨(R u118 Z2775 118),Z5751,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u74 Z504 74),Z3769,Z7161,(R u74 Z504 74)⟩,⟨(R u75 Z1405 75),Z4546,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u112 Z2073 112),Z5308,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2993 u114 114),Z6005,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u75 Z762 75),Z4018,Z7525,(R u75 Z762 75)⟩,⟨Z1572,Z4730,Z1572,Z1572⟩,⟨(R u41 Z2306 41),Z5413,(R u41 Z2306 41),(R u41 Z2306 41)⟩,⟨Z3131,Z6392,Z3131,Z3131⟩⟩,⟨⟨Z1027,Z4182,(R (R Z7711 u25 25) u89 89),Z1027⟩,⟨(R (R Z1762 u66 66) u114 114),Z4907,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2462 48),Z5586,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3351,Z6592,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z310,Z3620,Z6947,Z310⟩,⟨Z1201,Z4410,Z1201,Z1201⟩,⟨(R u118 Z1967 118),Z5072,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z5788,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z3842,(R Z7417 u13 13),(R (R Z586 u10 10) u11 11)⟩,⟨(R u96 Z1445 96),Z4586,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u41 Z2138 41),Z5339,(R u41 Z2138 41),(R u41 Z2138 41)⟩,⟨Z3033,Z6096,Z3033,Z3033⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4056,Z7572,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1604 96),Z4748,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2348,Z5442,Z2348,Z2348⟩,⟨(R Z3179 u54 54),Z6426,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4226,Z7795,(R (R Z1063 u5 5) u17 17)⟩,⟨Z1819,Z4932,Z1819,Z1819⟩,⟨(R u112 Z2482 112),Z5618,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3395,Z6721,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3488,Z6793,Z186⟩,⟨(R Z1121 u54 54),Z4282,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1859,Z4966,Z1859,Z1859⟩,⟨(R u119 (R u113 Z2614 113) 119),Z5667,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R Z352 u67 67),Z3670,Z7010,(R Z352 u67 67)⟩,⟨(R u96 Z1247 96),Z4460,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2015 119),Z5158,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2893,Z5859,Z2893,Z2893⟩⟩,⟨⟨Z659,Z3875,(R Z7460 u13 13),Z659⟩,⟨Z1512,Z4656,Z1512,Z1512⟩,⟨Z2232,Z5374,Z2232,Z2232⟩,⟨Z3078,(R (R (R Z6307 u13 13) u25 25) u89 89),Z3078,Z3078⟩⟩,⟨⟨Z967,Z4110,(R (R Z7640 u25 25) u89 89),Z967⟩,⟨(R u96 Z1644 96),Z4793,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2390 112),Z5488,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3250,(R (R Z6500 u25 25) u89 89),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3521,Z6820,(R u65 Z239 65)⟩,⟨(R u118 Z1141 118),Z4330,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R (R Z1896 u5 5) u33 33),Z4995,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2672,Z5716,Z2672,Z2672⟩⟩,⟨⟨Z389,Z3733,(R (R Z7107 u25 25) u89 89),Z389⟩,⟨(R Z1355 u89 89),Z4510,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2044 48),Z5214,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2965,(R Z5972 u13 13),Z2965,Z2965⟩⟩,⟨⟨Z706,Z3986,Z7509,Z706⟩,⟨(R u32 Z1535 32),Z4702,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2269 112),Z5396,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3108,(R (R Z6359 u25 25) u89 89),Z3108,Z3108⟩⟩,⟨⟨Z1005,Z4156,(R (R Z7691 u25 25) u89 89),Z1005⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4860,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2431 112),Z5543,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6536,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z287,Z3579,Z6861,Z287⟩,⟨(R u119 Z1184 119),Z4378,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z1950 u54 54),Z5036,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z5768,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3793,(R (R (R Z7400 u13 13) u25 25) u89 89),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1414 32),Z4556,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u41 Z2084 41),Z5317,(R u41 Z2084 41),(R u41 Z2084 41)⟩,⟨(R Z2998 u114 114),Z6030,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z766,Z4028,Z7538,Z766⟩,⟨(R u32 Z1576 32),Z4735,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2329,Z5417,Z2329,Z2329⟩,⟨Z3137,Z6402,Z3137,Z3137⟩⟩,⟨⟨Z1031,Z4190,(R (R Z7730 u25 25) u89 89),Z1031⟩,⟨(R (R Z1787 u3 3) u33 33),Z4913,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2469 48),Z5598,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3372,Z6608,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3639,Z6956,(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1210 32),Z4422,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1972,Z5082,Z1972,Z1972⟩,⟨(R u119 (R Z2839 u117 117) 119),Z5826,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R Z591 u10 10),Z3852,(R (R (R Z7423 u13 13) u25 25) u89 89),(R Z591 u10 10)⟩,⟨(R u96 Z1452 96),Z4604,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2162 u10 10),Z5345,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3038,Z6122,Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4064,(R (R Z7580 u25 25) u89 89),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 Z1608 96),Z4754,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),Z5456,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u118 Z3189 118),(R (R Z6449 u25 25) u89 89),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z1070,Z4236,Z7842,Z1070⟩,⟨Z1828,Z4939,Z1828,Z1828⟩,⟨(R u112 Z2487 112),Z5625,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3433,Z6730,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3451,(R (R Z6737 u25 25) u89 89),Z141⟩,⟨(R Z1093 u117 117),Z4250,(R Z1093 u117 117),(R Z1093 u117 117)⟩,⟨Z1846,Z4945,Z1846,Z1846⟩,⟨(R u113 Z2514 113),Z5638,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z334,Z3647,(R (R Z6971 u25 25) u89 89),Z334⟩,⟨(R u32 Z1219 32),Z4436,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1990,Z5107,Z1990,Z1990⟩,⟨(R Z2865 u55 55),Z5837,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R u75 Z600 75),Z3860,(R Z7433 u13 13),(R u75 Z600 75)⟩,⟨Z1466,Z4618,Z1466,Z1466⟩,⟨(R u74 Z2182 74),Z5356,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3047,Z6132,Z3047,Z3047⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4074,Z7588,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1630 32),Z4771,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2363 48),Z5467,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u118 Z3201 118),Z6458,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3498,Z6800,(R (R Z191 u66 66) u67 67)⟩,⟨Z1127,Z4296,Z1127,Z1127⟩,⟨Z1866,Z4971,Z1866,Z1866⟩,⟨Z2645,Z5690,Z2645,Z2645⟩⟩,⟨⟨Z359,Z3682,(R Z7080 u13 13),Z359⟩,⟨(R (R Z1328 u10 10) u25 25),Z4474,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u119 Z2020 119),Z5176,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u49 (R u41 Z2907 41) 49),Z5866,(R u49 (R u41 Z2907 41) 49),(R u49 (R u41 Z2907 41) 49)⟩⟩,⟨⟨(R Z669 u73 73),Z3880,(R Z7488 u13 13),(R Z669 u73 73)⟩,⟨(R Z1518 u89 89),Z4670,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2242,Z5380,Z2242,Z2242⟩,⟨Z3088,(R Z6317 u13 13),Z3088,Z3088⟩⟩,⟨⟨(R Z986 u67 67),Z4126,Z7651,(R Z986 u67 67)⟩,⟨(R u96 Z1649 96),Z4799,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2404 48),Z5502,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u119 Z3255 119),(R (R Z6510 u25 25) u89 89),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z263,Z3530,(R (R Z6831 u25 25) u89 89),Z263⟩,⟨Z1154,Z4342,Z1154,Z1154⟩,⟨(R Z1920 u117 117),Z5011,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2677 u114 114),Z5743,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨Z401,Z3760,(R (R Z7125 u25 25) u89 89),Z401⟩,⟨(R (R Z1383 u11 11) u25 25),Z4522,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u112 Z2058 112),Z5273,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2975,Z5980,Z2975,Z2975⟩⟩,⟨⟨Z721,Z4002,(R (R Z7514 u25 25) u89 89),Z721⟩,⟨(R u96 Z1556 96),Z4714,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2280 112),Z5402,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3117,Z6366,Z3117,Z3117⟩⟩,⟨⟨Z1018,Z4166,(R (R Z7699 u25 25) u89 89),Z1018⟩,⟨(R (R Z1734 u2 2) u33 33),Z4885,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2436 112),Z5564,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3328,Z6560,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3613,Z6893,(R Z295 u66 66)⟩,⟨(R u119 Z1189 119),Z4390,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u118 Z1956 118),Z5053,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u119 Z2819 119),Z5778,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R u75 Z557 75),Z3826,(R Z7408 u13 13),(R u75 Z557 75)⟩,⟨(R u32 Z1425 32),Z4566,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u41 (R u9 Z2093 9) 41),Z5328,(R u41 (R u9 Z2093 9) 41),(R u41 (R u9 Z2093 9) 41)⟩,⟨Z3015,(R (R Z6057 u25 25) u89 89),Z3015,Z3015⟩⟩,⟨⟨Z777,Z4042,Z7554,Z777⟩,⟨(R u32 Z1581 32),Z4741,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2337,Z5424,Z2337,Z2337⟩,⟨Z3147,(R (R Z6408 u25 25) u89 89),Z3147,Z3147⟩⟩,⟨⟨Z1038,Z4210,Z7746,Z1038⟩,⟨Z1808,Z4922,Z1808,Z1808⟩,⟨(R u112 Z2475 112),Z5608,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3384,Z6668,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3456,Z6742,Z161⟩,⟨Z1100,Z4262,Z1100,Z1100⟩,⟨Z1851,Z4953,Z1851,Z1851⟩,⟨(R (R (R u113 Z2521 113) u114 114) u117 117),Z5651,(R (R (R u113 Z2521 113) u114 114) u117 117),(R (R (R u113 Z2521 113) u114 114) u117 117)⟩⟩,⟨⟨Z341,Z3658,(R (R Z6986 u25 25) u89 89),Z341⟩,⟨(R u96 Z1235 96),Z4444,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2001 u55 55),Z5137,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z5842,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z646,Z3866,(R (R (R Z7438 u13 13) u25 25) u89 89),Z646⟩,⟨(R Z1490 u13 13),Z4634,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u41 Z2200 41),Z5363,(R u41 Z2200 41),(R u41 Z2200 41)⟩,⟨Z3051,Z6148,Z3051,Z3051⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4086,Z7630,(R (R Z933 u66 66) u114 114)⟩,⟨(R u32 Z1636 32),Z4777,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2377 112),Z5474,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3232 u55 55),Z6470,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3505,Z6808,(R u65 Z226 65)⟩,⟨(R u118 Z1131 118),Z4306,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1870,Z4980,Z1870,Z1870⟩,⟨(R (R Z2649 u50 50) u51 51),Z5701,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z378,Z3704,(R (R Z7084 u25 25) u89 89),Z378⟩,⟨(R u74 Z1347 74),Z4486,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2025,Z5189,Z2025,Z2025⟩,⟨(R u113 Z2930 113),Z5870,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z3884,Z7499,(R (R Z693 u10 10) u13 13)⟩,⟨(R u32 Z1522 32),Z4686,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2249 48),Z5384,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3099,Z6349,Z3099,Z3099⟩⟩,⟨⟨Z991,Z4140,Z7664,Z991⟩,⟨(R u96 Z1653 96),Z4808,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2408 48),Z5511,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6525 u25 25) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3540,(R (R Z6838 u25 25) u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨Z1165,Z4352,Z1165,Z1165⟩,⟨Z1925,Z5015,Z1925,Z1925⟩,⟨(R u49 Z2699 49),Z5748,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u74 Z497 74),Z3764,Z7136,(R u74 Z497 74)⟩,⟨(R u75 Z1396 75),Z4536,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2067 112),Z5291,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2985,Z5994,Z2985,Z2985⟩⟩,⟨⟨(R Z748 u13 13),Z4012,(R (R Z7521 u25 25) u89 89),(R Z748 u13 13)⟩,⟨(R u96 Z1560 96),Z4722,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2287 112),Z5407,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3125,Z6377,Z3125,Z3125⟩⟩,⟨⟨Z1023,Z4174,(R (R Z7706 u25 25) u89 89),Z1023⟩,⟨Z1749,Z4903,Z1749,Z1749⟩,⟨(R u48 Z2458 48),Z5575,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3337,Z6570,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z300,Z3617,(R Z6934 u13 13),Z300⟩,⟨(R u119 Z1193 119),Z4402,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u118 Z1960 118),Z5059,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u119 Z2823 119),Z5785,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3830,(R (R (R Z7412 u13 13) u25 25) u89 89),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1432 32),Z4578,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u41 (R u9 Z2102 9) 41),Z5333,(R u41 (R u9 Z2102 9) 41),(R u41 (R u9 Z2102 9) 41)⟩,⟨(R Z3025 u51 51),Z6066,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4050,Z7566,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1601 96),Z4745,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2344 u105 105),Z5435,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨(R Z3156 u117 117),Z6414,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z1042,Z4218,Z7775,Z1042⟩,⟨(R Z1815 u67 67),Z4927,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u112 Z2479 112),Z5613,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3392,Z6717,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3464,(R Z6781 u13 13),(R (R Z165 u2 2) u3 3)⟩,⟨Z1112,Z4276,Z1112,Z1112⟩,⟨Z1856,Z4959,Z1856,Z1856⟩,⟨(R u113 Z2605 113),Z5658,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z348 u67 67),Z3665,Z7000,(R Z348 u67 67)⟩,⟨(R u96 Z1242 96),Z4454,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2009 119),Z5151,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u118 Z2878 118),Z5851,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z653,Z3871,(R Z7445 u13 13),Z653⟩,⟨Z1506,Z4646,Z1506,Z1506⟩,⟨(R Z2214 u11 11),Z5371,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3067,(R Z6298 u13 13),Z3067,Z3067⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4102,(R (R Z7634 u25 25) u89 89),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1640 32),Z4785,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2387 112),Z5481,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R Z3236 u55 55),(R (R Z6494 u25 25) u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3515,Z6817,(R u65 Z233 65)⟩,⟨Z1138,Z4320,Z1138,Z1138⟩,⟨Z1879,Z4984,Z1879,Z1879⟩,⟨Z2659,Z5711,Z2659,Z2659⟩⟩,⟨⟨Z383,Z3716,Z7099,Z383⟩,⟨Z1351,Z4502,Z1351,Z1351⟩,⟨(R u48 Z2038 48),Z5206,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2958,Z5942,Z2958,Z2958⟩⟩,⟨⟨(R u74 Z703 74),Z3976,Z7503,(R u74 Z703 74)⟩,⟨(R u32 Z1532 32),Z4696,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2259 48),Z5391,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3104,Z6356,Z3104,Z3104⟩⟩,⟨⟨Z997,Z4150,Z7686,Z997⟩,⟨(R u96 Z1657 96),Z4834,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2428 112),Z5520,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6532 u25 25) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z281,Z3568,Z6850,Z281⟩,⟨(R u119 Z1178 119),Z4362,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1937,Z5020,Z1937,Z1937⟩,⟨(R u118 Z2776 118),Z5752,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3771,Z7162,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u75 Z1406 75),Z4548,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2074 112),Z5309,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2994 u114 114),Z6008,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u75 Z763 75),Z4020,Z7531,(R u75 Z763 75)⟩,⟨(R u32 Z1573 32),Z4732,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u41 Z2307 41),Z5414,(R u41 Z2307 41),(R u41 Z2307 41)⟩,⟨Z3132,Z6397,Z3132,Z3132⟩⟩,⟨⟨Z1028,Z4184,(R (R Z7720 u25 25) u89 89),Z1028⟩,⟨(R (R Z1763 u66 66) u114 114),Z4910,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2463 48),Z5587,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3352,Z6596,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z320,Z3632,(R (R Z6948 u25 25) u89 89),Z320⟩,⟨(R u32 Z1203 32),Z4414,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1968,Z5078,Z1968,Z1968⟩,⟨(R u119 (R Z2835 u117 117) 119),Z5800,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z3843,(R Z7420 u13 13),(R (R Z587 u10 10) u11 11)⟩,⟨(R u96 Z1446 96),Z4588,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u41 Z2141 41),Z5342,(R u41 Z2141 41),(R u41 Z2141 41)⟩,⟨Z3034,(R Z6110 u13 13),Z3034,Z3034⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4058,Z7576,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1605 96),Z4749,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2349 48),Z5447,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3181,Z6428,Z3181,Z3181⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4228,Z7806,(R (R Z1065 u5 5) u17 17)⟩,⟨Z1820,Z4935,Z1820,Z1820⟩,⟨(R u112 Z2483 112),Z5619,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3397,Z6722,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3489,Z6794,Z187⟩,⟨Z1122,Z4286,Z1122,Z1122⟩,⟨Z1860,Z4967,Z1860,Z1860⟩,⟨(R u113 Z2615 113),Z5671,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z353,Z3672,(R Z7068 u13 13),Z353⟩,⟨Z1250,Z4462,Z1250,Z1250⟩,⟨Z2016,Z5163,Z2016,Z2016⟩,⟨(R u49 Z2895 49),Z5861,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z660,Z3876,(R Z7465 u13 13),Z660⟩,⟨(R Z1513 u89 89),Z4658,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u75 Z2233 75),Z5375,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3080,(R (R (R Z6308 u13 13) u25 25) u89 89),Z3080,Z3080⟩⟩,⟨⟨Z969,Z4114,(R (R Z7641 u25 25) u89 89),Z969⟩,⟨(R u96 Z1645 96),Z4794,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2399,Z5489,Z2399,Z2399⟩,⟨(R u119 Z3251 119),(R (R Z6501 u25 25) u89 89),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨Z244,Z3524,Z6823,Z244⟩,⟨Z1142,Z4332,Z1142,Z1142⟩,⟨(R (R Z1897 u5 5) u33 33),Z4996,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2673,Z5719,Z2673,Z2673⟩⟩,⟨⟨Z391,Z3735,(R (R Z7118 u25 25) u89 89),Z391⟩,⟨Z1360,Z4512,Z1360,Z1360⟩,⟨(R u48 Z2045 48),Z5225,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2967 u50 50),Z5973,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z707,Z3990,Z7510,Z707⟩,⟨(R u96 Z1546 96),Z4704,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2273 112),Z5397,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3109,(R (R Z6360 u25 25) u89 89),Z3109,Z3109⟩⟩,⟨⟨Z1014,Z4158,(R (R Z7694 u25 25) u89 89),Z1014⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4861,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2432 112),Z5544,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3318,Z6540,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z288,Z3589,Z6872,Z288⟩,⟨Z1185,Z4382,Z1185,Z1185⟩,⟨Z1951,Z5038,Z1951,Z1951⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z5770,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3794,(R Z7401 u13 13),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1418 32),Z4558,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u41 Z2086 41),Z5318,(R u41 Z2086 41),(R u41 Z2086 41)⟩,⟨Z2999,Z6046,Z2999,Z2999⟩⟩,⟨⟨(R u75 Z767 75),Z4030,Z7540,(R u75 Z767 75)⟩,⟨(R u32 Z1577 32),Z4736,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2330,Z5418,Z2330,Z2330⟩,⟨Z3138,Z6404,Z3138,Z3138⟩⟩,⟨⟨Z1034,Z4194,(R (R Z7731 u25 25) u89 89),Z1034⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z4914,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z5599,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3373,Z6620,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3641,Z6957,(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1212 32),Z4426,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1977,Z5086,Z1977,Z1977⟩,⟨Z2840,Z5827,Z2840,Z2840⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z3854,(R Z7425 u13 13),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1456 96),Z4606,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2177 74),Z5346,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3041,(R (R Z6125 u25 25) u89 89),Z3041,Z3041⟩⟩,⟨⟨Z883,Z4066,(R (R Z7582 u25 25) u89 89),Z883⟩,⟨Z1624,Z4758,Z1624,Z1624⟩,⟨(R u48 Z2359 48),Z5457,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3190,(R (R Z6450 u25 25) u89 89),Z3190,Z3190⟩⟩,⟨⟨Z1071,Z4238,Z1071,Z1071⟩,⟨Z1834,Z4940,Z1834,Z1834⟩,⟨(R u49 Z2499 49),Z5627,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3434,(R Z6733 u13 13),Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41868 ok41868)
