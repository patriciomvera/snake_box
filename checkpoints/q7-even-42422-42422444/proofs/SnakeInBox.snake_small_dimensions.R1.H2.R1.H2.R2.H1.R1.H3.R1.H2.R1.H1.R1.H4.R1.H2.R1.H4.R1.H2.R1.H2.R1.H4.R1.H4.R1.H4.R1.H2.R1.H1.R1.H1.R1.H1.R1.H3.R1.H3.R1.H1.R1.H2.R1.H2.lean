import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s24662 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 1135024766928781398) (lf 1204363) (lf 1204363)) (node (lf 1482805) (lf 9298239979323086733370) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 127552879132686) (lf 1744981) (lf 1744981)) (lf 66528440393785)) (node (node (lf 14161207443) (lf 9372080980121890029592) (lf 14161207443) (lf 14161207443)) (node (lf 8389107765) (lf 141303619846260) (lf 8389107765) (lf 8389107765)) (node (lf 67626072629275) (lf 16778821754) (lf 67626072629275) (lf 67626072629275)) (lf 14093889002893308837950)) (node (node (lf 8043618172539944263818) (lf 6862945487022662680606) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 112163609419970) (lf 13288874054) (lf 112163609419970) (lf 112163609419970)) (lf 729121) (lf 3457325)) (node (node (lf 101716168335497) (lf 9371864818334892130348) (lf 101716168335497) (lf 101716168335497)) (node (lf 130306960629901) (lf 1157552661676752978) (lf 130306960629901) (lf 130306960629901)) (lf 139654084542638) (lf 3285391))) (node (node (node (lf 13624254603) (lf 8043483056850111528976) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407757334) (lf 9371927886321861476428) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 137449020801046) (lf 65426780905495) (lf 65426780905495)) (lf 69827377979483)) (node (node (lf 47832447000599) (lf 9371657643955939688476) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341883) (lf 127552744914977) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029609626) (lf 135254024044626) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105585)) (node (node (lf 1302559) (lf 7527109338470707314718) (lf 1302559) (lf 1302559)) (node (lf 12101532535098593321030) (lf 17249026170) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 2105553) (lf 3375425)) (node (node (lf 1417261) (lf 9371765743541136310324) (lf 1417261) (lf 1417261)) (node (lf 14027448463) (lf 1157562559026380908) (lf 14027448463) (lf 14027448463)) (lf 16443662547) (lf 3408249))) (node (node (node (lf 918820095555379338) (lf 6420169582758764707864) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3825639449) (lf 9298239994716249522262) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061472918) (lf 127553684439066) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140204578857147)) (node (node (lf 963870386017198226) (lf 8043600157037493141532) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 516145) (lf 17248206870) (lf 516145) (lf 516145)) (node (lf 14832803997) (lf 909835981346619442) (lf 14832803997) (lf 14832803997)) (lf 3457297)) (node (node (lf 105014031999119) (lf 8855419026968287068190) (lf 105014031999119) (lf 105014031999119)) (node (lf 8560262142083443769480) (lf 141302814277682) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 136355549880520) (lf 3195211)) (node (node (lf 1450159) (lf 9150485880549023481910) (lf 1450159) (lf 1450159)) (node (lf 5436448785) (lf 13557104714) (lf 5436448785) (lf 5436448785)) (lf 139104933028053) (lf 3359103))) (node (node (node (lf 783713206245908618) (lf 8043492068447412797464) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 67624059232283) (lf 141300800765985) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384921) (lf 1605682) (lf 14564384921) (lf 14564384921)) (lf 114852675792889672658419804)) (node (node (lf 1270064576834273307) (lf 9371864809538799108124) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1548465) (lf 1157516374034399258) (lf 1548465) (lf 1548465)) (lf 17114587355) (lf 3473693)) (node (node (lf 1319057) (lf 7896107275837910876200) (lf 1319057) (lf 1319057)) (node (lf 981897982089117834) (lf 1044943972181000225) (lf 981897982089117834) (lf 981897982089117834)) (lf 139104396091597) (lf 3375457)) (node (node (lf 7583703081) (lf 9298276005921082507318) (lf 7583703081) (lf 7583703081)) (node (lf 1522266157846528083) (lf 14094008402) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 140204444672243) (lf 878288799225069596)))) (node (node (node (node (lf 92919001391241) (lf 1144052856904466556) (lf 92919001391241) (lf 92919001391241)) (node (lf 12617973941) (lf 9372080998813587701818) (lf 12617973941) (lf 12617973941)) (node (lf 134704470319301) (lf 137448483930126) (lf 134704470319301) (lf 134704470319301)) (lf 113643749955257345633878072)) (node (node (lf 3557007385) (lf 6641539521041959993372) (lf 3557007385) (lf 3557007385)) (node (lf 12685107381) (lf 141296774774798) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139083) (lf 134153707094086) (lf 138003542139083) (lf 138003542139083)) (lf 140204578693311)) (node (node (lf 4093878299) (lf 9371720695450234617886) (lf 4093878299) (lf 4093878299)) (node (lf 47834058006599) (lf 14094180434) (lf 47834058006599) (lf 47834058006599)) (lf 1827037) (lf 3162419)) (node (node (lf 828759099802173576) (lf 9371909854331165917228) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8707854109071898132620) (lf 1157560358258262098) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13577380161132188991568) (lf 3482023))) (node (node (node (lf 1269899) (lf 9371657637358869921808) (lf 1269899) (lf 1269899)) (node (lf 105015642742935) (lf 9372062994310682837068) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 945838390623223830) (lf 119311441649815) (lf 119311441649815)) (lf 68727731871803)) (node (node (lf 87421443301523) (lf 8043555121041219354652) (lf 87421443301523) (lf 87421443301523)) (node (lf 8523341855) (lf 141303619879028) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 134156257230956) (lf 6241869853) (lf 6241869853)) (lf 3318163)) (node (node (lf 34636696870927) (lf 8043618172535514284062) (lf 34636696870927) (lf 34636696870927)) (node (lf 128106595147973) (lf 1157536166049300518) (lf 128106595147973) (lf 128106595147973)) (lf 1990851) (lf 3506497)) (node (node (lf 15906250925) (lf 9150539922645040398388) (lf 15906250925) (lf 15906250925)) (node (lf 14966972619) (lf 1157562559697469558) (lf 14966972619) (lf 14966972619)) (lf 1126035163149394130) (lf 3506553))) (node (node (node (lf 1171471) (lf 7600761203478323494936) (lf 1171471) (lf 1171471)) (node (lf 8120639513) (lf 9150666044325327929434) (lf 8120639513) (lf 8120639513)) (node (lf 5973401673) (lf 137449289236506) (lf 5973401673) (lf 5973401673)) (lf 1144052860663513274)) (node (node (lf 101715094462601) (lf 7527109337371195686940) (lf 101715094462601) (lf 101715094462601)) (node (lf 499745) (lf 1157533965952270358) (lf 499745) (lf 499745)) (node (lf 6376087639) (lf 945866985576218698) (lf 6376087639) (lf 6376087639)) (lf 3277079)) (node (node (lf 8191075032088930599054) (lf 9298239963929923944478) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12175328519692063703115) (lf 141304022384690) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 1117024664621220008) (lf 3342667)) (node (node (lf 1433767) (lf 9371864823832450269238) (lf 1433767) (lf 1433767)) (node (lf 14027448525) (lf 16509894774) (lf 14027448525) (lf 14027448525)) (lf 1135043461982863572) (lf 3473791))) (node (node (node (lf 927837191354310794) (lf 9371657641756916432920) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11585104750433446281242) (lf 141303753916449) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16711885001) (lf 15570108466) (lf 16711885001) (lf 16711885001)) (lf 114852675792886373586534460)) (node (node (lf 120407194837147) (lf 8043744272225569259548) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515681) (lf 1157536165243994138) (lf 1515681) (lf 1515681)) (lf 14967038111) (lf 3490079)) (node (node (lf 161631833489447) (lf 9150548923247225389096) (lf 161631833489447) (lf 161631833489447)) (node (lf 1495245659191222346) (lf 1098987171535028294) (lf 1495245659191222346) (lf 1495245659191222346)) (lf 138554573168844) (lf 3490145)) (node (node (lf 11879702673) (lf 8043699252721969889338) (lf 11879702673) (lf 11879702673)) (node (lf 120410953392339) (lf 16509927542) (lf 120410953392339) (lf 120410953392339)) (lf 136905775308983) (lf 954870333855924252)))) (node (node (node (node (lf 92369178460297) (lf 6346364587667236257808) (lf 92369178460297) (lf 92369178460297)) (node (lf 16376103093) (lf 9298239987019668127816) (lf 16376103093) (lf 16376103093)) (node (lf 1098999269854716114) (lf 10066739222) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 136905775456441)) (node (node (lf 5704687641) (lf 7526983236581629083676) (lf 5704687641) (lf 5704687641)) (node (lf 12685058221) (lf 1319052) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 127556905664586) (lf 122610245066907) (lf 122610245066907)) (lf 2105473)) (node (node (lf 103914386186381) (lf 6862999530218191224862) (lf 103914386186381) (lf 103914386186381)) (node (lf 179226167279687) (lf 15838576673) (lf 179226167279687) (lf 179226167279687)) (lf 1826977) (lf 3309875)) (node (node (lf 1044936280432255112) (lf 9372080991117006307372) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 44535523106831) (lf 1157560359734657128) (lf 44535523106831) (lf 44535523106831)) (lf 16175177961) (lf 3277173))) (node (node (node (lf 95118293049483) (lf 8043618164838932889616) (lf 95118293049483) (lf 95118293049483)) (node (lf 855785096552431766) (lf 9150566961834990714964) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 135804116164807) (lf 7748524306153106620438) (lf 135804116164807) (lf 135804116164807)) (lf 67627146502203)) (node (node (lf 118208171548823) (lf 6862972507520915324956) (lf 118208171548823) (lf 118208171548823)) (node (lf 17114325179) (lf 1157516373229092878) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 137455329034356) (lf 6241755165) (lf 6241755165)) (lf 3482023)) (node (node (lf 52228882882575) (lf 9371783745845017919518) (lf 52228882882575) (lf 52228882882575)) (node (lf 128106595147913) (lf 1157554857747251238) (lf 128106595147913) (lf 128106595147913)) (lf 66528037642281) (lf 3227975)) (node (node (lf 130304007577741) (lf 9372026952319524274228) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893165199) (lf 10067443734) (lf 13893165199) (lf 13893165199)) (lf 66528305913909) (lf 3244411))) (node (node (node (lf 43433863667727) (lf 9371648634557661675544) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622839) (lf 9372063002007264231514) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 13154697254) (lf 8120901717) (lf 8120901717)) (lf 2072701)) (node (node (lf 972865490711134344) (lf 8043618171436002656284) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1056817) (lf 1157554856673509398) (lf 1056817) (lf 1056817)) (node (lf 6376054863) (lf 9076743949046417866822) (lf 6376054863) (lf 6376054863)) (lf 3424537)) (node (node (lf 1318945) (lf 7379517376979811090472) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 141301338636370) (lf 120410416455883) (lf 120410416455883)) (lf 1941613) (lf 3227987)) (node (node (lf 105015105872015) (lf 8855401025763917086774) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 115461875368018) (lf 14027432137) (lf 14027432137)) (lf 2023543) (lf 878288798419763216))) (node (node (node (lf 1225023082331373585) (lf 9371765728147973521432) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 138001528610971) (lf 141297580048410) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626206978075) (lf 16778215474) (lf 67626206978075) (lf 67626206978075)) (lf 9445872513899808129212)) (node (node (lf 120407060603019) (lf 9150566931048665137180) (lf 120407060603019) (lf 120407060603019)) (node (lf 2105505) (lf 1157559254988521498) (lf 2105505) (lf 2105505)) (lf 778333) (lf 3260711)) (node (node (lf 12215189671) (lf 9372026945722454507560) (lf 12215189671) (lf 12215189671)) (node (lf 130305886871749) (lf 1157540566511796298) (lf 130305886871749) (lf 130305886871749)) (lf 1135039063399170220) (lf 3195235)) (node (node (lf 16174686381) (lf 8043744288718243676218) (lf 16174686381) (lf 16174686381)) (node (lf 133604958691475) (lf 84671925010446) (lf 133604958691475) (lf 133604958691475)) (lf 140204310192311) (lf 878304192522305566)))) (node (node (node (node (lf 900812294652559497) (lf 9297843639466133225488) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 65424633258023) (lf 9372081006510169096264) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254295) (lf 115458787917846) (lf 65426915254295) (lf 65426915254295)) (lf 9445854497302006923448)) (node (node (lf 696373) (lf 8043492070646436053020) (lf 696373) (lf 696373)) (node (lf 16980091037) (lf 17248583820) (lf 16980091037) (lf 16980091037)) (node (lf 138003407790235) (lf 137452510462026) (lf 138003407790235) (lf 138003407790235)) (lf 1056881)) (node (node (lf 990879889489084556) (lf 8043600158137004769310) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 113263121064130) (lf 17248977012) (lf 113263121064130) (lf 113263121064130)) (lf 1810593) (lf 3359035)) (node (node (lf 12483674284) (lf 9372026949020989390894) (lf 12483674284) (lf 12483674284)) (node (lf 114912858300615) (lf 1157559260491448428) (lf 114912858300615) (lf 114912858300615)) (lf 132507057856689) (lf 3277175))) (node (node (node (lf 112710479126669) (lf 9372026932528314974224) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653869361651826838) (lf 9298276022413756923988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 13154598938) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204713140467)) (node (node (lf 118209782145171) (lf 8043591149838238384156) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226783) (lf 1098966829294845966) (lf 12819226783) (lf 12819226783)) (node (lf 16980353243) (lf 108864805060658) (lf 16980353243) (lf 16980353243)) (lf 3244303)) (node (node (lf 86441664369572614550765582) (lf 8043708244528061857822) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 119310502109321) (lf 17248583730) (lf 119310502109321) (lf 119310502109321)) (lf 136905372803273) (lf 3424585)) (node (node (lf 1360121175547961358) (lf 8043618185729653817398) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 7583965263) (lf 11141185574) (lf 7583965263) (lf 7583965263)) (lf 1675407238955171892) (lf 3441021))) (node (node (node (lf 96217938927759) (lf 6641539518842936737816) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416524441) (lf 9372081028500401651824) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 129753513033766) (lf 8120901657) (lf 8120901657)) (lf 68727732019293)) (node (node (lf 32437673631771) (lf 9371783744745506291740) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564849) (lf 1125988427595989014) (lf 1564849) (lf 1564849)) (lf 6375989279) (lf 3277083)) (node (node (lf 270353) (lf 9371765736944066543656) (lf 270353) (lf 270353)) (node (lf 981897982156300482) (lf 141303754555510) (lf 981897982156300482) (lf 981897982156300482)) (lf 62129722466349) (lf 3424599)) (node (node (lf 3288719377) (lf 9298140897932261146678) (lf 3288719377) (lf 3288719377)) (node (lf 14027399313) (lf 1146930) (lf 14027399313) (lf 14027399313)) (lf 69826975031351) (lf 918841536568459288))) (node (node (node (lf 7674638256168252850316) (lf 9371927857734559154200) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124077) (lf 141301338144850) (lf 4094124077) (lf 4094124077)) (node (lf 67626341195803) (lf 15570862184) (lf 67626341195803) (lf 67626341195803)) (lf 14093889002893577470046)) (node (node (lf 120409073901723) (lf 9372026939125384740892) (lf 120409073901723) (lf 120409073901723)) (node (lf 1663171) (lf 2105394) (lf 1663171) (lf 1663171)) (lf 761945) (lf 3424553)) (node (node (lf 1333096279248805926) (lf 9371765739143089799212) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 130306155323589) (lf 1157559258209747018) (lf 130306155323589) (lf 130306155323589)) (lf 17114456239) (lf 3342691)) (node (node (lf 32439284441139) (lf 9150566947541339553850) (lf 32439284441139) (lf 32439284441139)) (node (lf 8043744303020015894674) (lf 13154500622) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1144050661371592886) (lf 981891933633462330))))) (node (node (node (node (node (lf 1597579) (lf 1117024662070427760) (lf 1597579) (lf 1597579)) (node (lf 64325255864371) (lf 9372026955618059157562) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852433491) (lf 129751902421006) (lf 7852433491) (lf 7852433491)) (lf 66528305946681)) (node (node (lf 14161240211) (lf 6198817663272125448220) (lf 14161240211) (lf 14161240211)) (node (lf 4094009373) (lf 141303754063990) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357895706) (lf 111063962566726) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17114816759)) (node (node (lf 8043618171440365453450) (lf 8043537107742221467678) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 116561655931074) (lf 13556596769) (lf 116561655931074) (lf 116561655931074)) (lf 1056849) (lf 3522861)) (node (node (lf 128105521160359) (lf 9371873825534146887724) (lf 128105521160359) (lf 128105521160359)) (node (lf 8707854109071898132676) (lf 1157554860700041298) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17047339182) (lf 3408241))) (node (node (node (lf 10403045515) (lf 9371648630159615164432) (lf 10403045515) (lf 10403045515)) (node (lf 101717107859607) (lf 9150666036628746534988) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 747680004871340054) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 69827377979451)) (node (node (lf 47832447049751) (lf 6862945485923151052828) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309023) (lf 129751768203297) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 137453047332946) (lf 6241869909) (lf 6241869909)) (lf 3219847)) (node (node (lf 17044242358287) (lf 7600896314765679738910) (lf 17044242358287) (lf 17044242358287)) (node (lf 1477237858288402505) (lf 141298384650278) (lf 1477237858288402505) (lf 1477237858288402505)) (lf 1712289) (lf 3408193)) (node (node (lf 1351139265865973805) (lf 7822257255745224917044) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 122609439695047) (lf 1108019659557224564) (lf 122609439695047) (lf 122609439695047)) (lf 16846348531) (lf 3424633))) (node (node (node (lf 918828891648401546) (lf 6862891440528599253016) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8120639541) (lf 9372026971011221946454) (lf 8120639541) (lf 8120639541)) (node (lf 9076798001593970114710) (lf 129752707727386) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204578660539)) (node (node (lf 963870386419859607) (lf 9150404801462079504412) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 516129) (lf 1157516373765963798) (lf 516129) (lf 516129)) (node (lf 16980353229) (lf 1044943972181000242) (lf 16980353229) (lf 16980353229)) (lf 3490065)) (node (node (lf 122606218043535) (lf 9150566932148176764958) (lf 122606218043535) (lf 122606218043535)) (node (lf 8560262142083443753096) (lf 141303082745906) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 136355549880488) (lf 3244363)) (node (node (lf 11879702695) (lf 9371846809433940754486) (lf 11879702695) (lf 11879702695)) (node (lf 7583965257) (lf 14093975634) (lf 7583965257) (lf 7583965257)) (lf 139104933028021) (lf 3383707))) (node (node (node (lf 927828394321764490) (lf 8855148807692109463576) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 67624193450011) (lf 141301337702433) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368585) (lf 13288128562) (lf 14564368585) (lf 14564368585)) (lf 114852675792889672658419772)) (node (node (lf 1270064576834289691) (lf 8043708243428550230044) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1548449) (lf 141297579343898) (lf 1548449) (lf 1548449)) (lf 14967070879) (lf 3490077)) (node (node (lf 1368103) (lf 9371846801737359360040) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 1157552660871446598) (lf 1679437) (lf 1679437)) (lf 139104396091565) (lf 3408225)) (node (node (lf 7583703057) (lf 9372062982216054931510) (lf 7583703057) (lf 7583703057)) (node (lf 185823237144659) (lf 15570403432) (lf 185823237144659) (lf 185823237144659)) (lf 136905775538359) (lf 878304192388087836)))) (node (node (node (node (lf 110511187435657) (lf 5756068777307456864272) (lf 110511187435657) (lf 110511187435657)) (node (lf 134153036562613) (lf 9371864833728054919240) (lf 134153036562613) (lf 134153036562613)) (node (lf 134704738771141) (lf 1098986070748332046) (lf 134704738771141) (lf 134704738771141)) (lf 136905775554793)) (node (node (lf 5704491033) (lf 6715326497336932417564) (lf 5704491033) (lf 5704491033)) (node (lf 12685107373) (lf 141297311645718) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139035) (lf 135253218738246) (lf 138003542139035) (lf 138003542139035)) (lf 17114783967)) (node (node (lf 6241361947) (lf 6862972508620426952734) (lf 6241361947) (lf 6241361947)) (node (lf 1468220762757857351) (lf 14093918290) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1827033) (lf 3195187)) (node (node (lf 1044936280432255142) (lf 8855419034664868462636) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8707854107422429315212) (lf 1157562557281550418) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13577380161132188794928) (lf 3506545))) (node (node (node (lf 13624369291) (lf 8855193839290336739344) (lf 13624369291) (lf 13624369291)) (node (lf 135802505322663) (lf 9372081008709192351820) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415255) (lf 1125982378402398230) (lf 135804250415255) (lf 135804250415255)) (lf 69827243630683)) (node (node (lf 100615582834835) (lf 9297933718055750565916) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819325111) (lf 141304022532218) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 135255768875116) (lf 8389369941) (lf 8389369941)) (lf 3350935)) (node (node (lf 52228882915343) (lf 8855274911780210950174) (lf 52228882915343) (lf 52228882915343)) (node (lf 110514274869385) (lf 945847192018108454) (lf 110514274869385) (lf 110514274869385)) (lf 1982658) (lf 3522881)) (node (node (lf 12684992653) (lf 9150548929844295155764) (lf 12684992653) (lf 12684992653)) (node (lf 122609439694991) (lf 1147016) (lf 122609439694991) (lf 122609439694991)) (lf 2007157) (lf 3539321))) (node (node (node (lf 25840603766799) (lf 7895909108658213191704) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639157) (lf 9298239996915272777818) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 891797393312727066) (lf 8120901719) (lf 8120901719)) (lf 1144052860663316666)) (node (node (lf 119307280507017) (lf 7600896313666168111132) (lf 119307280507017) (lf 119307280507017)) (node (lf 466993) (lf 1157536164975558678) (lf 466993) (lf 466993)) (node (lf 6376087631) (lf 1126010970671366218) (lf 6376087631) (lf 6376087631)) (lf 3293463)) (node (node (lf 8191210140627843104918) (lf 9372026940224896368670) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1486246156383649867) (lf 111063828348961) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 8255283307) (lf 3391821)) (node (node (lf 12819226767) (lf 7896161326730020814902) (lf 12819226767) (lf 12819226767)) (node (lf 14027448521) (lf 16778330234) (lf 14027448521) (lf 14027448521)) (lf 1135043461982863540) (lf 3506559))) (node (node (node (lf 1225023081257508878) (lf 9371720692151699734552) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 16845873339) (lf 141304022384673) (lf 16845873339) (lf 16845873339)) (node (lf 14564270233) (lf 15838576690) (lf 14564270233) (lf 14564270233)) (lf 139105067245805)) (node (node (lf 102814874558611) (lf 8855401011470265925660) (lf 102814874558611) (lf 102814874558611)) (node (lf 2105529) (lf 1157540563290570778) (lf 2105529) (lf 2105529)) (lf 17114587343) (lf 3522847)) (node (node (lf 161631833538599) (lf 9298140890235679752232) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912724082885) (lf 1157559257941311558) (lf 114912724082885) (lf 114912724082885)) (lf 138554573168812) (lf 3514795)) (node (node (lf 16174686383) (lf 9371864826031473524794) (lf 16174686383) (lf 16174686383)) (node (lf 118211795902611) (lf 16778363002) (lf 118211795902611) (lf 118211795902611)) (lf 140204310421719) (lf 963877533110681628)))) (node (node (node (node (lf 109961364504713) (lf 6641512492847125954576) (lf 109961364504713) (lf 109961364504713)) (node (lf 134153036562613) (lf 9372026963314640552008) (lf 134153036562613) (lf 134153036562613)) (node (lf 1098999269854716100) (lf 13154566166) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 136905641238745)) (node (node (lf 434205) (lf 7600770212876601507868) (lf 434205) (lf 434205)) (node (lf 12685058205) (lf 2105484) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356811) (lf 129755928952906) (lf 138003676356811) (lf 138003676356811)) (lf 1056895)) (node (node (lf 121506572230797) (lf 7822230222052832739358) (lf 121506572230797) (lf 121506572230797)) (node (lf 179226167328839) (lf 17248911468) (lf 179226167328839) (lf 179226167328839)) (lf 1810649) (lf 3326259)) (node (node (lf 12550791341) (lf 8043618181331607306286) (lf 12550791341) (lf 12550791341)) (node (lf 43435743043599) (lf 1126027460996972648) (lf 43435743043599) (lf 43435743043599)) (lf 16175177905) (lf 3309941))) (node (node (node (lf 112710479093899) (lf 9371864802941729341456) (lf 112710479093899) (lf 112710479093899)) (node (lf 1107989974287311014) (lf 9298140914424935563348) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 118211661586583) (lf 9076743922658138800150) (lf 118211661586583) (lf 118211661586583)) (lf 13946306041455445884986)) (node (node (lf 118209782161559) (lf 8043564128240474112028) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292335) (lf 1062927584633036814) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 137455463252086) (lf 8389369885) (lf 8389369885)) (lf 3514795)) (node (node (lf 52231030431767) (lf 8043681222930297585694) (lf 52231030431767) (lf 52231030431767)) (node (lf 128107132035269) (lf 1157559255793827878) (lf 128107132035269) (lf 128107132035269)) (lf 62129453998121) (lf 3260743)) (node (node (lf 130304812884109) (lf 9298276004821570879540) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966972559) (lf 1107967980832997398) (lf 14966972559) (lf 14966972559)) (lf 68727329169461) (lf 3375485))) (node (node (node (lf 1215997190170869775) (lf 6198817661073102192664) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12416622761) (lf 9372081016405773746266) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 108862791794726) (lf 5973385241) (lf 5973385241)) (lf 68727732084845)) (node (node (lf 972878685320454294) (lf 8855274910680699322396) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 96718788214909369626001440) (lf 1098966829831716886) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8523604055) (lf 3473689)) (node (node (lf 270367) (lf 7896026211044618059816) (lf 270367) (lf 270367)) (node (lf 113813212455051) (lf 141303083466860) (lf 113813212455051) (lf 113813212455051)) (lf 68727060930667) (lf 3277139)) (node (node (lf 12819226791) (lf 9150548930943806783542) (lf 12819226791) (lf 12819226791)) (node (lf 16174948557) (lf 9530605582) (lf 16174948557) (lf 16174948557)) (lf 69827109511255) (lf 954870333050617872))) (node (node (node (lf 79724190736521) (lf 8043618169236979400728) (lf 79724190736521) (lf 79724190736521)) (node (lf 16845856923) (lf 1319048) (lf 16845856923) (lf 16845856923)) (node (lf 52232909905995) (lf 13289160774) (lf 52232909905995) (lf 52232909905995)) (lf 9445872510601273245884)) (node (node (lf 102815008776339) (lf 9298140883638609985564) (lf 102815008776339) (lf 102815008776339)) (node (lf 9445588753034933305504) (lf 1157560354500165658) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 778329) (lf 3309863)) (node (node (lf 12215238823) (lf 9298275998224501112872) (lf 12215238823) (lf 12215238823)) (node (lf 112713566560397) (lf 1044946175029739594) (lf 112713566560397) (lf 112713566560397)) (lf 17114734799) (lf 3228003)) (node (node (lf 11879653521) (lf 8855401027962940342330) (lf 11879653521) (lf 11879653521)) (node (lf 133605361377491) (lf 693632411296284686) (lf 133605361377491) (lf 133605361377491)) (lf 1144050661371822294) (lf 981891931754414110)))) (node (node (node (node (lf 9597722763) (lf 9371630615761105649680) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258007) (lf 8855401037858544992332) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003847) (lf 129752439291926) (lf 65426781003847) (lf 65426781003847)) (lf 9445854496202495295672)) (node (node (lf 1237015) (lf 8855148809891132719132) (lf 1237015) (lf 1237015)) (node (lf 4228341815) (lf 108861046964257) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675210) (lf 127557442535506) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105599)) (node (node (lf 990895282853224602) (lf 9150404802561591132190) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 117661167575234) (lf 16510099574) (lf 117661167575234) (lf 117661167575234)) (lf 1777873) (lf 3391803)) (node (node (lf 11678351498) (lf 7822239241346715402292) (lf 11678351498) (lf 11678351498)) (node (lf 14027448523) (lf 1108015261510713452) (lf 14027448523) (lf 14027448523)) (lf 9445818463007429755056) (lf 3309943))) (node (node (node (lf 112711552868493) (lf 9372080975723843518480) (lf 112711552868493) (lf 112711552868493)) (node (lf 1107989974220062870) (lf 9372081013107238862932) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8191327264458147414166) (lf 108861986488346) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204713140411)) (node (node (lf 118209782210711) (lf 9150395794262824747036) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325151) (lf 1157559254183215118) (lf 17114325151) (lf 17114325151)) (node (lf 14832853149) (lf 111063828348978) (lf 14832853149) (lf 14832853149)) (lf 3375377)) (node (node (lf 87421577519247) (lf 8043735266125826129950) (lf 87421577519247) (lf 87421577519247)) (node (lf 128106595131529) (lf 141300532297778) (lf 128106595131529) (lf 128106595131529)) (lf 136905372803241) (lf 3457353)) (node (node (lf 11142112670088899641358) (lf 9150422830154240180278) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436465169) (lf 1114162) (lf 5436465169) (lf 5436465169)) (lf 139104664576213) (lf 3473789))) (node (node (node (lf 113810124972175) (lf 6862900447727854010392) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622825) (lf 9372081032898448162936) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 134151559610406) (lf 14564384981) (lf 14564384981)) (lf 68727732019261)) (node (node (lf 50029859676187) (lf 8043681221830785957916) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564833) (lf 1157562553255018518) (lf 1564833) (lf 1564833)) (lf 8523603999) (lf 3293467)) (node (node (lf 1319071) (lf 8043618178033072422952) (lf 1319071) (lf 1319071)) (node (lf 8043708269824413548682) (lf 141304022990970) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 68726792233005) (lf 3539287)) (node (node (lf 7583703087) (lf 9150666024534118629430) (lf 7583703087) (lf 7583703087)) (node (lf 16174948497) (lf 1605772) (lf 16174948497) (lf 16174948497)) (lf 1684415537923153974) (lf 927848735823216664))) (node (node (node (lf 7674638256168252850312) (lf 9298239960631389061144) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124061) (lf 141302814539880) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694859) (lf 15839297644) (lf 67626072694859) (lf 67626072694859)) (lf 14093889002893577470014)) (node (node (lf 6862900449933387776138) (lf 9298275991627431346204) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1728707) (lf 1605665) (lf 1728707) (lf 1728707)) (lf 761937) (lf 3522857)) (node (node (lf 1333122668064800809) (lf 8043618180232095678508) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 130306155323533) (lf 1157560357721391178) (lf 130306155323533) (lf 130306155323533)) (lf 17047617742) (lf 3211625)) (node (node (lf 168228903354419) (lf 9298140900131284402234) (lf 168228903354419) (lf 168228903354419)) (node (lf 8929188018558074372242) (lf 108861181181966) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1144050111280234678) (lf 1144026468625399884))))) (node (node (node (node (node (lf 1597587) (lf 1135039060579942512) (lf 1597587) (lf 1597587)) (node (lf 64325524299827) (lf 9298276008120105762874) (lf 64325524299827) (lf 64325524299827)) (node (lf 119311307530437) (lf 134149948997646) (lf 119311307530437) (lf 119311307530437)) (lf 113643749955258445950812216)) (node (node (lf 115459056910483) (lf 6346391615862070296604) (lf 115459056910483) (lf 115459056910483)) (node (lf 8389107757) (lf 137449759113338) (lf 8389107757) (lf 8389107757)) (node (lf 121510733439179) (lf 115462009143366) (lf 121510733439179) (lf 121510733439179)) (lf 17114816735)) (node (node (lf 8043618172539877081226) (lf 6862963501421172195358) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 116561924366530) (lf 13557047370) (lf 116561924366530) (lf 116561924366530)) (lf 663585) (lf 3457327)) (node (node (lf 128104447402121) (lf 9371900847131911159852) (lf 128104447402121) (lf 128104447402121)) (node (lf 8117504253868195217548) (lf 1098993768604794962) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1974385) (lf 3441009))) (node (node (node (lf 1171595) (lf 6862900443329807499280) (lf 1171595) (lf 1171595)) (node (lf 135802102669479) (lf 9372026965513663807564) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 7748380190965030502422) (lf 119311441748167) (lf 119311441748167)) (lf 68727732002907)) (node (node (lf 1252047979033067543) (lf 8043537106642709839900) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228243487) (lf 141303083008108) (lf 4228243487) (lf 4228243487)) (node (lf 6241869901) (lf 129757942218856) (lf 6241869901) (lf 6241869901)) (lf 3252619)) (node (node (lf 34636696870935) (lf 7822257243650597011486) (lf 34636696870935) (lf 34636696870935)) (node (lf 114912455614661) (lf 1157533967026012198) (lf 114912455614661) (lf 114912455614661)) (lf 9445732885817342951584) (lf 3440961)) (node (node (lf 1351139265865973805) (lf 8043618184630142189620) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 13893198023) (lf 1157560360539963508) (lf 13893198023) (lf 13893198023)) (lf 16577880275) (lf 3449251))) (node (node (node (lf 918828892453707914) (lf 7379400274593406222360) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3825541145) (lf 9298276023513268551766) (lf 3825541145) (lf 3825541145)) (node (lf 1777753) (lf 134150754304026) (lf 1777753) (lf 1777753)) (lf 138005018534075)) (node (node (lf 963870386419851410) (lf 9371765730346996776988) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1056831) (lf 141297310908438) (lf 1056831) (lf 1056831)) (node (lf 14832738461) (lf 1126008766681628722) (lf 14832738461) (lf 14832738461)) (lf 3522833)) (node (node (lf 122608365592719) (lf 9298140884738121613342) (lf 122608365592719) (lf 122608365592719)) (node (lf 1663051) (lf 141303619682354) (lf 1663051) (lf 1663051)) (lf 131957033337000) (lf 3260747)) (node (node (lf 12819226791) (lf 7896125297933001785398) (lf 12819226791) (lf 12819226791)) (node (lf 5436416017) (lf 15838806124) (lf 5436416017) (lf 5436416017)) (lf 136905641074869) (lf 3408255))) (node (node (node (lf 927837190414786698) (lf 9150296712871999160344) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 67623924949019) (lf 141302814277665) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885013) (lf 13556596786) (lf 16711885013) (lf 16711885013)) (lf 114852675792889672658288700)) (node (node (lf 87421711769747) (lf 8043735265026314502172) (lf 87421711769747) (lf 87421711769747)) (node (lf 2105533) (lf 141300398768154) (lf 2105533) (lf 2105533)) (lf 14967038159) (lf 3359007)) (node (node (lf 1324087980348211239) (lf 9371864816135868874792) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 59928820162635) (lf 1062958370958917665) (lf 59928820162635) (lf 59928820162635)) (lf 132507057627309) (lf 3440993)) (node (node (lf 11879702701) (lf 9372080996614564446262) (lf 11879702701) (lf 11879702701)) (node (lf 185823505580115) (lf 15838838892) (lf 185823505580115) (lf 185823505580115)) (lf 140204444672215) (lf 900827138327379996)))) (node (node (node (node (lf 110512261177481) (lf 5829855753602429288464) (lf 110512261177481) (lf 110512261177481)) (node (lf 134153036562613) (lf 8855401035659521736776) (lf 134153036562613) (lf 134153036562613)) (node (lf 134705007206597) (lf 84672461881366) (lf 134705007206597) (lf 134705007206597)) (lf 136905775554777)) (node (node (lf 434201) (lf 6862900449926877265948) (lf 434201) (lf 434201)) (node (lf 12685107357) (lf 88521021947930) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066955) (lf 137452242026566) (lf 122610245066955) (lf 122610245066955)) (lf 17114783935)) (node (node (lf 6241624093) (lf 8043564129339985739806) (lf 6241624093) (lf 6241624093)) (node (lf 1468220762757857351) (lf 17248698450) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1827025) (lf 3227955)) (node (node (lf 1044931881915957384) (lf 9372026947921477763116) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8707854109071898083468) (lf 1157554862176436328) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13577380161131920359472) (lf 3539313))) (node (node (node (lf 1663115) (lf 9371720687753653223440) (lf 1663115) (lf 1663115)) (node (lf 135802505322647) (lf 9372026966613175435342) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631495) (lf 891820488425783318) (lf 122609976631495) (lf 122609976631495)) (lf 69827243630651)) (node (node (lf 118207768879251) (lf 9371720694350722990108) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819325103) (lf 1157509776159227918) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 137454792163436) (lf 6241820701) (lf 6241820701)) (lf 3416479)) (node (node (lf 52231030431771) (lf 9150422816960100646942) (lf 52231030431771) (lf 52231030431771)) (node (lf 128107668906183) (lf 1157540564095877158) (lf 128107668906183) (lf 128107668906183)) (lf 1908841) (lf 3547567)) (node (node (lf 15906349229) (lf 8855419039062914973748) (lf 15906349229) (lf 15906349229)) (node (lf 13893197967) (lf 13154484360) (lf 13893197967) (lf 13893197967)) (lf 68727597867093) (lf 3187075))) (node (node (node (lf 43432789811215) (lf 8043483061248158040088) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639145) (lf 9372026973210245202010) (lf 12416639145) (lf 12416639145)) (node (lf 5973401625) (lf 1125984577425653786) (lf 5973401625) (lf 5973401625)) (lf 1135045111048782010)) (node (node (lf 119309428007049) (lf 7822257242551085383708) (lf 119309428007049) (lf 119309428007049)) (node (lf 466977) (lf 1157540563022135318) (lf 466977) (lf 466977)) (node (lf 8523604059) (lf 1126015368717877330) (lf 8523604059) (lf 8523604059)) (lf 3326231)) (node (node (lf 8191210140627843104910) (lf 9372062969021915398174) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1486246157188956235) (lf 141300801765450) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 7315742795) (lf 3490127)) (node (node (lf 1564847) (lf 9150539923744552026166) (lf 1564847) (lf 1564847)) (node (lf 16174948559) (lf 91268592320550) (lf 16174948559) (lf 16174948559)) (lf 1135041812513849524) (lf 3539327))) (node (node (node (lf 10035389090458612408334) (lf 7822230218754297856024) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 138001394393243) (lf 137449759055994) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711884953) (lf 16375513138) (lf 16711884953) (lf 16711884953)) (lf 139105067245789)) (node (node (lf 120407060603027) (lf 9371909845535072895004) (lf 120407060603027) (lf 120407060603027)) (node (lf 1450145) (lf 1157552657918656538) (lf 1450145) (lf 1450145)) (lf 14966972575) (lf 3211559)) (node (node (lf 100617059377319) (lf 9371927866530652176424) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912724082829) (lf 1157560357452955718) (lf 114912724082829) (lf 114912724082829)) (lf 131957301805228) (lf 3539297)) (node (node (lf 11879686313) (lf 8043708259921224646714) (lf 11879686313) (lf 11879686313)) (node (lf 133605361361107) (lf 111063828889674) (lf 133605361361107) (lf 133605361361107)) (lf 140204310421687) (lf 981891931620196380)))) (node (node (node (node (lf 109962438246537) (lf 8855121781696298680336) (lf 109962438246537) (lf 109962438246537)) (node (lf 1499191) (lf 9298276015816687157320) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 108861718052886) (lf 1761367) (lf 1761367)) (lf 9445854497302812360920)) (node (node (lf 696349) (lf 7822131141761518780444) (lf 696349) (lf 696349)) (node (lf 12684992669) (lf 17248124978) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855819) (lf 134153975529546) (lf 138003407855819) (lf 138003407855819)) (lf 1056893)) (node (node (lf 121508719730843) (lf 8043591150937750011934) (lf 121508719730843) (lf 121508719730843)) (node (lf 118211393167559) (lf 16375513121) (lf 118211393167559) (lf 118211393167559)) (lf 1810641) (lf 3359031)) (node (node (lf 11745468555) (lf 9297996778346138517550) (lf 11745468555) (lf 11745468555)) (node (lf 52232104501263) (lf 1157562558757945448) (lf 52232104501263) (lf 52232104501263)) (lf 16175145169) (lf 3211639))) (node (node (node (lf 112711552835723) (lf 9371900831738748370960) (lf 112711552835723) (lf 112711552835723)) (node (lf 1107989974287310998) (lf 9371927890719907987540) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804116164759) (lf 91269800181786) (lf 135804116164759) (lf 135804116164759)) (lf 13946297033705294348346)) (node (node (lf 100615985488019) (lf 6862999529118679597084) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292319) (lf 1062938032275816462) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 107763280003110) (lf 14832853205) (lf 14832853205)) (lf 3547567)) (node (node (lf 86441664369572614550798358) (lf 9371846796239801221150) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 114912455598217) (lf 1157560355305472038) (lf 114912455598217) (lf 114912455598217)) (lf 66527500509225) (lf 3293511)) (node (node (lf 1062952877965025420) (lf 9372062981116543303732) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8191291231262545068174) (lf 10335879194) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1675407239156768820) (lf 3391869))) (node (node (node (lf 1216014783430770703) (lf 6346391613663047041048) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622745) (lf 9298276037806919712880) (lf 12416622745) (lf 12416622745)) (node (lf 8120901705) (lf 111061815083046) (lf 8120901705) (lf 8120901705)) (lf 68727732084829)) (node (node (lf 972878685320454280) (lf 9150422815860589019164) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564861) (lf 1157559254720086038) (lf 1564861) (lf 1564861)) (lf 6376054815) (lf 3522841)) (node (node (lf 270365) (lf 8855256902879259574312) (lf 270365) (lf 270365)) (node (lf 120410282221707) (lf 134153573245044) (lf 120410282221707) (lf 120410282221707)) (lf 68727060930637) (lf 3293523)) (node (node (lf 11745419407) (lf 9298122883533751631926) (lf 11745419407) (lf 11745419407)) (node (lf 14027432081) (lf 10067476502) (lf 14027432081) (lf 14027432081)) (lf 69827109511223) (lf 878287699444989976))) (node (node (node (lf 97316510998665) (lf 9371864807339775852568) (lf 97316510998665) (lf 97316510998665)) (node (lf 1126004373065261210) (lf 13154656392) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626341195859) (lf 13557596234) (lf 67626341195859) (lf 67626341195859)) (lf 2089087)) (node (node (lf 120407194820755) (lf 9371927859933582409756) (lf 120407194820755) (lf 120407194820755)) (node (lf 1614019) (lf 1157562553523453978) (lf 1614019) (lf 1614019)) (lf 778321) (lf 3326247)) (node (node (lf 1384489) (lf 9372062974519473537064) (lf 1384489) (lf 1384489)) (node (lf 121509793849485) (lf 1062960569982205985) (lf 121509793849485) (lf 121509793849485)) (lf 17114734767) (lf 3260771)) (node (node (lf 16174686377) (lf 9150548933142830039098) (lf 16174686377) (lf 16174686377)) (node (lf 133605092909203) (lf 91268994875406) (lf 133605092909203) (lf 133605092909203)) (lf 1144050661371822262) (lf 963877534855512118)))) (node (node (node (node (lf 10403029131) (lf 5829873768000938803216) (lf 10403029131) (lf 10403029131)) (node (lf 65424633159703) (lf 9371909871923351961676) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 134150485868566) (lf 47834326425623) (lf 47834326425623)) (lf 2056315)) (node (node (lf 30238650343447) (lf 9150296715071022415900) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341807) (lf 115459526590546) (lf 4228341807) (lf 4228341807)) (node (lf 8191345281055680184474) (lf 129756465823826) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105597)) (node (node (lf 8117414157133615939724) (lf 9371765731446508404766) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 117661570228418) (lf 17248993398) (lf 117661570228418) (lf 117661570228418)) (lf 2105561) (lf 3473723)) (node (node (lf 12483657866) (lf 7896026217641687826484) (lf 12483657866) (lf 12483657866)) (node (lf 114912858300559) (lf 1157560360003092588) (lf 114912858300559) (lf 114912858300559)) (lf 16577896691) (lf 3342711))) (node (node (node (lf 112711552966797) (lf 5829873772398985314328) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825655833) (lf 8855419057754612645974) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571222) (lf 111061009776666) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139105067229371)) (node (node (lf 819742003801809042) (lf 9371756723147742019612) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 516157) (lf 1107974028549603342) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 127556503011378) (lf 14832804045) (lf 14832804045)) (lf 3408145)) (node (node (lf 105014032031887) (lf 9371900839435329765406) (lf 105014032031887) (lf 105014032031887)) (node (lf 8560262142083443769540) (lf 141300800766002) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132506789159081) (lf 3490121)) (node (node (lf 11879702695) (lf 9297996782744185028662) (lf 11879702695) (lf 11879702695)) (node (lf 5436448841) (lf 1605768) (lf 5436448841) (lf 5436448841)) (lf 139104664576181) (lf 3506557))) (node (node (node (lf 113811198713999) (lf 7526983234382605828120) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622809) (lf 88520216551438) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 135251071254566) (lf 14564384969) (lf 14564384969)) (lf 68727329366109)) (node (node (lf 50031738724379) (lf 9371846795140289593372) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105535) (lf 10805788698) (lf 2105535) (lf 2105535)) (lf 14967070935) (lf 3326235)) (node (node (lf 1319069) (lf 9297996775047603634216) (lf 1319069) (lf 1319069)) (node (lf 927853687049044106) (lf 945864784204152902) (lf 927853687049044106) (lf 927853687049044106)) (lf 13429788193594314408012) (lf 3391835)) (node (node (lf 3288702993) (lf 9298239977124063477814) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 13288702022) (lf 1728595) (lf 1728595)) (lf 1684412239320891446) (lf 981891931351760920))) (node (node (node (lf 7674638256168252833928) (lf 9372026936926361485336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107771) (lf 141303082975340) (lf 8389107771) (lf 8389107771)) (node (lf 50033349713947) (lf 16376168564) (lf 50033349713947) (lf 50033349713947)) (lf 115457138711704186634616894)) (node (node (lf 8043492070650799079562) (lf 9372062967922403770396) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111747322053) (lf 1605793) (lf 117111747322053) (lf 117111747322053)) (lf 761889) (lf 3391789)) (node (node (lf 97318121824393) (lf 9371846803936382615596) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306960629957) (lf 1126010968322555978) (lf 130306960629957) (lf 130306960629957)) (lf 17047617710) (lf 3178861)) (node (node (lf 168229171789875) (lf 9371927876426256826426) (lf 168229171789875) (lf 168229171789875)) (node (lf 8929206032956583854226) (lf 111060204470286) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 66528440393833) (lf 1080980471888609364))))) (node (node (node (node (node (lf 13020315786) (lf 1144046259834699888) (lf 13020315786) (lf 13020315786)) (node (lf 7852171315) (lf 9372062984415078187066) (lf 7852171315) (lf 7852171315)) (node (lf 121510330785989) (lf 135249460641806) (lf 121510330785989) (lf 121510330785989)) (lf 113643749955258445145505848)) (node (node (lf 237593) (lf 6420178592157042720796) (lf 237593) (lf 237593)) (node (lf 8389107741) (lf 141304022499450) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139091) (lf 129755660517446) (lf 138003542139091) (lf 138003542139091)) (lf 17114816703)) (node (node (lf 1286173) (lf 8043555122140730982430) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 14093533217) (lf 1630279) (lf 1630279)) (lf 106390194915959185433296928) (lf 3506479)) (node (node (lf 128105521160329) (lf 9150548925446248644652) (lf 128105521160329) (lf 128105521160329)) (node (lf 8707800064226900869260) (lf 1157559258746617938) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129722499121) (lf 3457393))) (node (node (node (lf 13624270987) (lf 8043492064049366286352) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669463) (lf 9298276018015710412876) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 909809593067388950) (lf 119311441748119) (lf 119311441748119)) (lf 68727732002875)) (node (node (lf 1252047979033116695) (lf 6862963500321660567580) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8523341871) (lf 134151224262772) (lf 8523341871) (lf 8523341871)) (node (lf 8389369947) (lf 137454523727976) (lf 8389369947) (lf 8389369947)) (lf 3285391)) (node (node (lf 52228882915351) (lf 7896044219945569435678) (lf 52228882915351) (lf 52228882915351)) (node (lf 119310502125765) (lf 909818394999078950) (lf 119310502125765) (lf 119310502125765)) (lf 2900074) (lf 3473729)) (node (node (lf 11879686285) (lf 9371864822732938641460) (lf 11879686285) (lf 11879686285)) (node (lf 113813078204559) (lf 1157562559563251828) (lf 113813078204559) (lf 113813078204559)) (lf 16846315731) (lf 3473785))) (node (node (node (lf 918828892453732493) (lf 7526974227183351070744) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639529) (lf 9372081014206750490710) (lf 8120639529) (lf 8120639529)) (node (lf 5973401685) (lf 135250265948186) (lf 5973401685) (lf 5973401685)) (lf 1144052860663513306)) (node (node (lf 10330573028833030774806) (lf 7379535384781250838556) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 499761) (lf 141300398735382) (lf 499761) (lf 499761)) (node (lf 16980353181) (lf 1108000964973576242) (lf 16980353181) (lf 16980353181)) (lf 3211543)) (node (node (lf 7010483411371519295630) (lf 9371927861033094037534) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 50033081294923) (lf 141303753916466) (lf 50033081294923) (lf 50033081294923)) (lf 136355079848104) (lf 3293515)) (node (node (lf 11745419407) (lf 9150503894947532996662) (lf 11745419407) (lf 11745419407)) (node (lf 7583965201) (lf 16375677044) (lf 7583965201) (lf 7583965201)) (lf 139104664330421) (lf 3441023))) (node (node (node (lf 927837191354318991) (lf 9297870665461944008728) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11585104751533025091610) (lf 134151224172660) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564368537) (lf 14093533234) (lf 14564368537) (lf 14564368537)) (lf 114852675792889672121417788)) (node (node (lf 102815008792731) (lf 9371900838335818137628) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515697) (lf 1157533966220705818) (lf 1515697) (lf 1515697)) (lf 17114587351) (lf 3408159)) (node (node (lf 161631296618535) (lf 8855401018067335692328) (lf 161631296618535) (lf 161631296618535)) (node (lf 59929625469003) (lf 1062958374515998790) (lf 59929625469003) (lf 59929625469003)) (lf 139104127393965) (lf 3473761)) (node (node (lf 11879702697) (lf 8043681238323460374586) (lf 11879702697) (lf 11879702697)) (node (lf 185823505596499) (lf 16375709812) (lf 185823505596499) (lf 185823505596499)) (lf 140204444672183) (lf 927848736091652124)))) (node (node (node (node (lf 110512261243017) (lf 6198790635077291409424) (lf 110512261243017) (lf 110512261243017)) (node (lf 16376070325) (lf 9150548940839411433544) (lf 16376070325) (lf 16376070325)) (node (lf 990910679573217476) (lf 91269531746326) (lf 990910679573217476) (lf 990910679573217476)) (lf 136905775554745)) (node (node (lf 696345) (lf 7379409283991684235292) (lf 696345) (lf 696345)) (node (lf 16980091067) (lf 141297580081178) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356819) (lf 115462277578826) (lf 138003676356819) (lf 138003676356819)) (lf 9445881521099733975230)) (node (node (lf 10478164998020239958042) (lf 6715425577628246376478) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 179225630408775) (lf 17248878696) (lf 179225630408775) (lf 179225630408775)) (lf 2105567) (lf 3277107)) (node (node (lf 1044936279962468488) (lf 9372062976718496792620) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1695823) (lf 1157559260223012968) (lf 1695823) (lf 1695823)) (lf 111225898279994892218925104) (lf 3178869))) (node (node (node (lf 112709673787531) (lf 9371765723749927010320) (lf 112709673787531) (lf 112709673787531)) (node (lf 135801968320663) (lf 9372081009808703979598) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631447) (lf 1107993270539960342) (lf 122609976631447) (lf 122609976631447)) (lf 69827243499579)) (node (node (lf 100615985504407) (lf 6715398554930970476572) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325087) (lf 9529729038) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 135256305746036) (lf 8389369933) (lf 8389369933)) (lf 3449251)) (node (node (lf 34636696838159) (lf 9297996769550045495326) (lf 34636696838159) (lf 34636696838159)) (node (lf 119310502125705) (lf 1157552658723962918) (lf 119310502125705) (lf 119310502125705)) (lf 66528037642313) (lf 3211591)) (node (node (lf 15906218125) (lf 9150566944242804670516) (lf 15906218125) (lf 15906218125)) (node (lf 14966972615) (lf 9530572814) (lf 14966972615) (lf 14966972615)) (lf 68727597867061) (lf 3219847))) (node (node (node (lf 43433863553039) (lf 9150287705672744402968) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639129) (lf 9298276025712291807322) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 11140481062) (lf 5973385289) (lf 5973385289)) (lf 1144052310303523002)) (node (node (lf 828750302635278472) (lf 7896044218846057807900) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 401441) (lf 1062938032812687382) (lf 401441) (lf 401441)) (node (lf 6376087583) (lf 1108019661906034804) (lf 6376087583) (lf 6376087583)) (lf 3408153)) (node (node (lf 8191210140627843072142) (lf 9372080983420424912926) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1486246157188972619) (lf 115461875572818) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 8255266891) (lf 3195219)) (node (node (lf 1433743) (lf 9371900852629469298742) (lf 1433743) (lf 1433743)) (node (lf 14027448465) (lf 127552476479538) (lf 14027448465) (lf 14027448465)) (lf 1135043461982617780) (lf 878285499884830736))) (node (node (node (lf 10035389090458612408334) (lf 9150404799263056248856) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 16845889723) (lf 17248125064) (lf 16845889723) (lf 16845889723)) (node (lf 1794139) (lf 16509747250) (lf 1794139) (lf 1794139)) (lf 9445872513900345000124)) (node (node (lf 102814874558603) (lf 8855419025868775440412) (lf 102814874558603) (lf 102814874558603)) (node (lf 2105521) (lf 1098966830100152346) (lf 2105521) (lf 2105521)) (lf 17114587295) (lf 3227943)) (node (node (lf 11678318759) (lf 9298239969427482083368) (lf 11678318759) (lf 11678318759)) (node (lf 121509793849541) (lf 1157562556476244038) (lf 121509793849541) (lf 121509793849541)) (lf 138554371571884) (lf 3162467)) (node (node (lf 11879686289) (lf 8043735281518988918842) (lf 11879686289) (lf 11879686289)) (node (lf 120410819158163) (lf 82472901722126) (lf 120410819158163) (lf 120410819158163)) (lf 135805995245751) (lf 1135014318951071772)))) (node (node (node (node (lf 109962438312073) (lf 9150269686876188377104) (lf 109962438312073) (lf 109962438312073)) (node (lf 30239992635415) (lf 9372062992111659581512) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587159) (lf 111060741341206) (lf 48934106587159) (lf 48934106587159)) (lf 9445854497302812229816)) (node (node (lf 5704687645) (lf 7895918118056491204636) (lf 5704687645) (lf 5704687645)) (node (lf 16980091053) (lf 13154656396) (lf 16980091053) (lf 16980091053)) (node (lf 120410684874907) (lf 135253487173706) (lf 120410684874907) (lf 120410684874907)) (lf 1056889)) (node (node (lf 846764701413228684) (lf 6863008537417445982238) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 963883583378350274) (lf 16375881844) (lf 963883583378350274) (lf 963883583378350274)) (lf 2105565) (lf 3522871)) (node (node (lf 12550791307) (lf 9371783754641110941742) (lf 12550791307) (lf 12550791307)) (node (lf 12322848423588720623630) (lf 1099008062255956076) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 16175145137) (lf 3252619))) (node (node (node (lf 95118293082253) (lf 9371909838938003128336) (lf 95118293082253) (lf 95118293082253)) (node (lf 1107986675685179542) (lf 9372026969911710318676) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804116066455) (lf 10335174682) (lf 135804116066455) (lf 135804116066455)) (lf 13946306040904549089338)) (node (node (lf 118208171532435) (lf 7822230220953321111580) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325175) (lf 1157554856136638478) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 891803990382493734) (lf 14832853197) (lf 14832853197)) (lf 3383707)) (node (node (lf 86441664369572614550798350) (lf 8043699237328807100446) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 128107668906181) (lf 1157562554328760358) (lf 128107668906181) (lf 128107668906181)) (lf 1621361843598065704) (lf 3342663)) (node (node (lf 1433647) (lf 9372080995515052818484) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 84671522553882) (lf 5436465225) (lf 5436465225)) (lf 1675405039931916340) (lf 3416479))) (node (node (node (lf 96216999387275) (lf 6420178589958019465240) (lf 96216999387275) (lf 96216999387275)) (node (lf 16711622837) (lf 9372063014101892137072) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 115459861659686) (lf 5973286937) (lf 5973286937)) (lf 68727732084797)) (node (node (lf 1269787) (lf 9297996768450533867548) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 1157560354231730198) (lf 1564857) (lf 1564857)) (lf 8523604047) (lf 3244315)) (node (node (lf 270361) (lf 9150404808059149271080) (lf 270361) (lf 270361)) (node (lf 120410416439435) (lf 141303620337780) (lf 120410416439435) (lf 120410416439435)) (lf 68727060930605) (lf 3342675)) (node (node (lf 12819226767) (lf 9371909859828724056118) (lf 12819226767) (lf 12819226767)) (node (lf 16174948553) (lf 11141218342) (lf 16174948553) (lf 16174948553)) (lf 66528440148023) (lf 878288798956634136))) (node (node (node (lf 7674566190327676371080) (lf 9371909843336049639448) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094124085) (lf 115459526557778) (lf 4094124085) (lf 4094124085)) (node (lf 52232909840411) (lf 14094467154) (lf 52232909840411) (lf 52232909840411)) (lf 69827243728959)) (node (node (lf 102815008776331) (lf 9298239962830412316700) (lf 102815008776331) (lf 102815008776331)) (node (lf 1630403) (lf 1318962) (lf 1630403) (lf 1630403)) (lf 778273) (lf 3408169)) (node (node (lf 57727649128487) (lf 9372080988917983051816) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886871693) (lf 1157554860163170378) (lf 130305886871693) (lf 130305886871693)) (lf 16174932143) (lf 3309923)) (node (node (lf 16174686353) (lf 8855419042361449857082) (lf 16174686353) (lf 16174686353)) (node (lf 8929206034056162730178) (lf 9529868302) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1117028513516011702) (lf 1144021519950659638)))) (node (node (node (node (lf 1155211) (lf 6862891436130552741904) (lf 1155211) (lf 1155211)) (node (lf 93696104730989123407855638) (lf 8855419052257054507084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003799) (lf 135249997512726) (lf 65426781003799) (lf 65426781003799)) (lf 69827377979499)) (node (node (lf 47830836387863) (lf 9297870667660967264284) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341791) (lf 141301338177618) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675162) (lf 134154512400466) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105593)) (node (node (lf 990895282853224588) (lf 7379535385880762466334) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1646665) (lf 16778215457) (lf 1646665) (lf 1646665)) (lf 1777825) (lf 3350935)) (node (node (lf 12483674250) (lf 9150404814656219037748) (lf 12483674250) (lf 12483674250)) (node (lf 14027448519) (lf 1126029660020228204) (lf 14027448519) (lf 14027448519)) (lf 16846332147) (lf 3375481))) (node (node (node (lf 774704907479523466) (lf 6198808653873847435288) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8120639543) (lf 9150666042126304673878) (lf 8120639543) (lf 8120639543)) (node (lf 9076770979996205891734) (lf 115459056353306) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 139105067032763)) (node (node (lf 963857191877664914) (lf 6863008536317934354460) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 516153) (lf 1125988427059118094) (lf 516153) (lf 516153)) (node (lf 16980353237) (lf 137452107808818) (lf 16980353237) (lf 16980353237)) (lf 3440913)) (node (node (lf 122606218076303) (lf 8043744273325080887326) (lf 122606218076303) (lf 122606218076303)) (node (lf 7969930299079227113608) (lf 141301337702450) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 136904835670185) (lf 3539273)) (node (node (lf 11879702671) (lf 8855337975369133785142) (lf 11879702671) (lf 11879702671)) (node (lf 7583965261) (lf 13288669254) (lf 7583965261) (lf 7583965261)) (lf 134706483601589) (lf 3539325))) (node (node (node (lf 113811198828687) (lf 7600770210677578252312) (lf 113811198828687) (lf 113811198828687)) (node (lf 1531963) (lf 17248583713) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 137450094542886) (lf 16711885015) (lf 16711885015)) (lf 68727329366077)) (node (node (lf 50031738740763) (lf 8043699236229295472668) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548473) (lf 747686059164614682) (lf 1548473) (lf 1548473)) (lf 14967070927) (lf 3391773)) (node (node (lf 1319065) (lf 9371783751342576058408) (lf 1319065) (lf 1319065)) (node (lf 981896882577490058) (lf 1157540566243360838) (lf 981896882577490058) (lf 981896882577490058)) (lf 13429788193594314407980) (lf 3318163)) (node (node (lf 3288670225) (lf 9372026953419035902006) (lf 3288670225) (lf 3288670225)) (node (lf 50033618231379) (lf 13557137482) (lf 50033618231379) (lf 50033618231379)) (lf 1684415537855774774) (lf 1135014318682636312))) (node (node (node (lf 10403111059) (lf 9372062965723380514840) (lf 10403111059) (lf 10403111059)) (node (lf 4094074909) (lf 134151224230004) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694811) (lf 16510386294) (lf 67626072694811) (lf 67626072694811)) (lf 14093889002893577273406)) (node (node (lf 8043618172539944263826) (lf 9372080982320913285148) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 954875284611965122) (lf 2105540) (lf 954875284611965122) (lf 954875284611965122)) (lf 1056857) (lf 3440941)) (node (node (lf 128104984289447) (lf 9150503889449974857772) (lf 128104984289447) (lf 128104984289447)) (node (lf 130305886822541) (lf 1157562556744679498) (lf 130305886822541) (lf 130305886822541)) (lf 16107815086) (lf 3244397)) (node (node (lf 168229171806259) (lf 9150666026733141884986) (lf 168229171806259) (lf 168229171806259)) (node (lf 8929206034056095482002) (lf 115458251046926) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 66528440393817) (lf 1135023667417153620))))))
set_option maxRecDepth 524288 in
private def p24662 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dc26e0c1e3078e163a695c2810cd11e0e4d086a10d3a15a42b5869b0a2e0bc41728d2b0f06231401e811e8f0737042a8869b0d3e278c35089df0d3a2794348851d05e20bac25982870cd2373c3da82cb048e0924356895910e21e0c06a858f001e0f0c4e14d2b8d361a7c4f1869d13ca147428b85ab0b5a34aa6e7c287096618243348dcd8f42372e3db87b49b8f03544384aa98a420bc4177803b00f92686350869d0ad61a6c34f89e313ca1fdc1758dc91aca26842d786a10d3a15ac0d78aa89b831a6c3fb8dc11b8e37262d0852a9b8f1a7435082eb0ad6359434d869f13c61a744f289a11b8716bc58c4dc18d361a844ef869f13c614bc4e1869d1b8215a46e1837f05fa1a7434d89e50d3e278c4e785ad1551370e17582e50426370a6e2c6b50da9370e34d869f13c61a744f289a10b5e2d5a6e0cdc30a3a145c207869f0d3a0bac1728dc09b871a8434e85690d36277c34f89e30a5e270c17582e505fa370610485ce9b7f35443d04dbd8a2e0bc4172811e9b7700a40034db98106001a6dbc2e505ba0d5c13a4db59a3205aa351c6f50d460c426d9c217152936c62198da69b5f1a8434e85689b5b1a6c275852481ef0abc07b814c9b5714ec30d48ab9b5609f413c88aa9b57229c14288d69b531a5c22584c90a0d369e17b831c9b4b0f2c0038d8705ea0cfa6d1c2dd0a1e05326d0c0ef01d6001a6cfc15d02353676283867d1aee1d826cdc15d01da046a6ccc5a50a55365e34d86a10af936560ae828d05560bca54cc59f0a550406231841081ff040400080fe86a30bd41e584df1b223624292835108c60c1254bca9715320bca6c9c5a30469166e350859a9b2312d425b83049b1f1c8c1694d89879636242924d8d85ea0c0a6bccd7905a5362e2ce85f49b130c9c1da4d8785ee001a6c2c01d007d360e2d185f29b031ad43b64d1382da08c2363cd130d8d35fe35787a29afb141c36f87b70ec51da635987690a0d1f0628387610d6e1f043404d7b8a160ed26bcc7211aef1f0c3e04d7586a212726b9c7af0d8d35c6651847d193135be3a886d78f2e1b5a6b6c3dd010935ae29f861a9527219c2d7886495232a4c54882f29ad30aac0cf4d678b4614aa6b2c2910415033e0af80ce828f056c0a34d6387260c3a6b0c6870af9357e1f38b3996721b1a6aec2f50a55356e3a187508ddf1bbc3cb86b89ab30be41b04d578d0617ea6aac7c30e31354e1a38368862f0bdc18b46818d261a026a8c7b70dbd353e34c858d1a9b0b4c3c387890e4d1e4e3cb87b08eab0bd419483168d530f943aa85b90d521e4a3bec7ad0ef9352e68c81668ee31dc42934d498de21b263c086c89a8f11fc69a46318a420bc4177803b00f1189634e869b0c4a189c316863114a5343e2d28d0e8c4b1a7434d8d4713fa18945044d478c56187c4fd46a58d4a0c3a6a2c75f0e69350e1c78cee9a7b04840714d2f8d421a7c69e46ab8d561bd2683c6f506261a8e355873686af058c350869f0d3a1a6c28b850f06ae168c32386491a1e15ec2f985f508de097c24e838f082a08541d28d0703fe345c3858b5f0d461cbc1894d07967e34cc59d4d05886603121abc6a10d360d5c2bd4b81872634ba54acd0702d50d5e54a86a10d3a1a6c1ab864b04be15f40db8b1d0e1b08646828d008d4f1a8434f85410a860c7c0ba830f02ce1a9639a875f0de50d5e1c78a9502c60b74175823308de350c17c849506ae0e941a886a50d4e2e2438686a30e5e0c3c387c31f06022d62386c74f07ca10041828b588d4f1a8434e869b04321a9c351870b03fe07ec12f86490b3e15f40db816b0de61aa439a83130836081c5c346a78d421a7c376872f02d20c4c187817508360c7c6a0854917011a965af8b6d15ce0864352869d0d36097c324859f033e2dac0db870f02d61a9c37846a59a021c3438886a50d521b5c3aa80e1012a0f926a1c5170a1e34ec24e4d418d421a7c299853513b534fe17d852a9a7b14cc29a8a3e952b2a5459f8d3b85f634de2d3852a952b2d1c34e869b1a7234dc3238529152934de1ee85170a1e11bc69b849c9a731a8434d857a9a6f0e3c1d28b3b1a6b106c699c31307ce34c63978b398f5e1d3a54ac6a10d3a1a6c325857b0afa0e3c0c981970ad62d0c59c8a951a5a2cf4697c54d19dd1d0e3cb8742952b0d7c1b98a949a5b2cf423e8ae29a5710444e74d2985f20dcc1824d27882a0f9a692c2190836345a691c5af0b5a34860fe8d1507c9347e3af87548eeb1dd42934d1d8a4e0f943bac7750ea71e043a94d1b88220c0a685c3290a811c3e34f869d0e1e1d4c0fd8d0b07c9346629386ed0f5e1dc268bc3e703fe34563aa875f0e21344e3d7870a9a23086467bc52719ee07fa687c69f0d360bac16e85f30bea10d41184d0d87de001a685c5b11a1316cc4f04d078dda1a8c38581fe9a0b05ac66b870a9a07085c56b4d01843207fa67fc7750a4d33f667b852699f715346784cdb99b61d0a67cc2070a4e07f467bc77519eb1e043874cf386c633c2677ccef069d1d1e3af874699e30d34677ccdf0e851d061898ce10e8133b634f869b086217ca675c01b00e60192674c21d02d1339e00d800699cb149c1898ce38ee233863d7872e99bf1a943b9c7730a4d337635186ed02d5336e3cb877299b3004c039838899af1ebc3764cd58d421a6c0e4857c99a70f0c0f085330b19) (q (ReplayFast.packedGroup 6 0x884332829b0c3a09d450142398d421a6c403869f14ae08e400f800700fe1b7c4a580b5016e114452185f90bae2bcc59a8b4706ae36dc5d4826514051b7e34d86a104722ab443e809b0d3e295c124845902ae1b7c35686cf018d1b7e34e869b0d4229641728239100e007c003807f0a2e0bc408d88f9050e12cc556887d0e3216ac04081570d22143c36f87b5021e199406d861d093e293238cc69b0d42147428b82f105d60b94040807f041a104408d88bd146d08e634d86a1155a21f440382eb05ca2b0400f80070e320834350869f0d3a1a6c28e850f05d60b7411c82310b9211440508a4307d6260421e47198d421a7c34e869b1362345434e869b0d42296434f8a570b5e1c6268ac5cb04731a8434d851d0a1e0bac16e859d0b4208e421e8d149bab02845214dcf946e02444d84d7d8d421a7c2a04d2b8da21e9435f4d15948602842284aad945a345438bc09b0d421a6c34e8a590d3e295c34880a9155a02b4055808100fe252c47c8a4308a217e422585d7047e0a8c5798b89168e036c06c8d23140618146db87ab04421ad438b4d158d421a6c4038d03803e001a5c6c7c30e292ab628b82f105ca28b403f811a945b0bc4175851d01a50d566be810e86a71a8434d85210a2e0bc417782e5070a0d54013802b06a6293403c811d1b4628b441c88f91296013406d8aac83b7076c2c74a29804e001a4b2c5af1a551c665a28b3305d60b7456a82310e31258e350869b12c614bc4b249638d421a6c4b18a12944b28743b04a218a0e1b443d287648d631ac43604a1d8f861b92505c70b0f2b1ebc3ca49eb84ca33da4efc69f0d3a1a6c2ce85f30bea172c20a8215040227261f18d1503f5269e5688b4305d60b7411a8b9d043611424c0c69f0d3617d24bcc01d1b4520ce17782e5036a272402041f98d421a7434d81f9106629624b2c53512e1258e298896291c321fc2eb887690eb1a7c34e869b14b6175c52348338ab226420fcc6a10d3607e23fdcb471a062cd20fcc5550ab626320c4c1f90d421a7c2a18daf0d361a84512869d145620cc2ab898113921fec00381f910ea36bc34d86a1144a1a7451588330aae26044e482e505de1fec34f8a290a3a143c17582090b962d4c2ce859f0b420c04194833b0872062450e88e108a2175c58e48e185d60b9416e823502da01fc13a819e90eb1a6c34e8a2b0d3e28a417582e50416370c4d348339b5e2c4a3fbc33b06011c6610b84508d5f1a6c6d786a1144a1a7451582e505de06d44c08557162509a635a86c483f31a7c34d8a290d4228940fc89650a622c3a0fcc69f0d3628a43508a2511c20bbc175819103f21fdc50541f99b5e0b9417781b513921a6c3fd800713be1a7c514869d14561a8451286910a2e0bc417582dd001a003c419804110ea05640f183c700e2116412486bb0d7e1adc35787190da21e8c06386050136174408d80d71b4203b4104823513d628844d3845104fa07e4314826891c336bc34d869f14521a7451586a1144a0bbc17589810aae2e342978531141625940c8800d12f223846de8dc7803e010a185c30b19b7338c2934b538d3e1a7428e85170b96173c2d0840e95531a8434f85428edf1dbc2934a7d8a4e336c1a549e3810610424efc69f0d3628a434e8a2b05d60b942d585af0426269a4ebc6b10f0d273e2d5821293930bbc17289c3803e06d24bcc1070342155c0238aa492b31a8434f8543001e150248ec6090e770c8c3d387890e7522f6048808b1179231639c87a50f0920be35a86fa88a320bc34f86a108a21502438c2eb05ca0822417c69b0d42277c34f89e308a2270c3fbc52f161d1e0e08f803302361bf603f800688a31a6c34f89e30d42277c17782eb08a214b4298895903221a6c35089df0d3e278c228853112b21a744f286911bae003c0068871105e055c1e386fd1392155403886c30d661e2c2c546fd8d361a844ef869f13c611442988959001a20bc00788711bb2375c37e869d0d3627943c186a113be0bbc1728aa50aae06d44bc46fd8d361a844ef83c70d3e278c22c81570d3a279403886bd0d7e1b0435686af0d621b7c37e86d10e4e1d9c06387f7118a00f44bc8557050a06923fbc09b0d3a1a6c4f286910a1e0bc416e84b3050e141c08782d30266035c0a5891c88a31e0c34d869f13c61a844ef869d13ca1fdc290851d0a2e29f42ab855512f227244e784511baa0e0c1c68021007600f441788c502b2078c259828716a61af435686df021e373c207844b13ae0fac00349cf8d361a7c4f1851d05e20bac1248dd91b8d00d601a800688a31a6c34f89e3139e114434e89e50b5a1a844ef8a7d0aaa27242ab89790f061a4417782e50c121e8c35786bf1bba2aa441781e31bb5377634d869f13c6273c228869d13ca16b434886090f461abc35f86a113be29f42aa89c90aae25e43c182ef05ca375c6edc1b516a700ec41789a182b2268253ec78314fa2e3419d8b529bb3091c1248959001e21c26ebc1e103c62564006882e9bab1e0c34d86a113be1a744f282fd1392155453e833b1719373e06b87830d361a7c4f186a113be1a744f286910a42147428b82f105ca104c08d85ab118a18246e787a30aae1554357897913921afc1c6803b105e374e0f189a1878e01c23c1c69b0d3e278c350869d0a3a145c2b489a10f06114422a89cf13860bf42074dd18902) (ReplayFast.packedGroup 6 0x147406a88810a420cfc6e786ac8d671a7c34d85f28d5b1474287843b0d3e1a6c1a1844b8b3a17ca1a1c69d0d360bac16e844a850b1a7c02386a10a81011e34e869b0d3e296c0588285008e28642978a7a808f1a7434d869f14b60bc4175851d050a0354440845904920b9428b8047023e046c00e85ab101202c4348852106860d046e780070dbe03b403f894f14a61ab42e8859d0c0a17242f987a105fa0c543db8a2b145e1d2c1df84a51aa50a16172851705e2011c08f811b003a035c2d5869d0d361a7c52d880901621a4428e850f05d6001c6d080830dbe03b403f8a09129e294c06986ad053e054c26788810ba2167412484590c0a17243cf840f0f861b9414281351432027c19586b2808f1a7434d804710e226da371c247049225dc00788808d6710ec52340478d3a1a6c47f85ab0d3e296c05886910402090c5a985cf011222041428a1905fa36bc0234285878614bc22a891c808f2d4c17882eb0a3a035434e869f0b9e0bf40058833008e0a12225c23508962792356c69d0d361a7c52d851d0a1e0bac16e843d046a291c22885d701462b5a0fcc8d90dce0bdc37e81f8850b1a8434e8839031107e617b81f908a20bac16e8999046908fe17b832b060107e640382151b1608fc6e786ad031207e414286ad8a42145c4b8838c850b1a8434e8571134d08fe10a8d8b05e20bac28e80d305ca145c08f88070b5602c434f869b0a1e10f411f844b0d66155c14288fd0d5a23b2359c69f0d36263c4c486ad8bae252a142c2151b161474287843d0b56201c172851705e2047c17580d3047e112c46c80d70509112e34e869b10ea252c523428582ae1a4425982870cd21ef435986e3021d08fe058869f0d3a1a6c348886b10a221fc440887711c20a14259823f0aae112c356866893bf16744ef84010b9127f63de89b18ed61b8a4ccc59d0a55201e46c86e7100d25e6195801691c31a7c34d88e09297028456b480785ca0bdc34f869d0a3a143c17588070a5616842ce82090b9e2d4c17e831b000e01fc21e48d985ca0b7446c82751263167c4c648d98a2e0b94178811d0dce1a6c4bc894b033e24c454788bd917a23d446c80df114124c617b850f05e20b740a58da300be0c7405b8006917b22f449880db13f9263617b852a92f31a7434d859f0c91252e28b850f0dce127c2d082f70d3e1a7468685c88dd71a7434d864a8d6b1ad437546e7929600b4290851712e20e24373818892e31a8434e856a92bf35342c7494b832a365a4a3c32b002923e6058869f0d36281c298895e917b037406c894684432cbc5c88219168102c6350869b0a2e0bc417282210162047c47c487d8656004a41cc5710dcd201e17782e51b5e06d23dac04d156d02c6058809b0d421a6c28e82f105d60b94069887c8e2f0a1c25986650d5b373430240b18d3a1a6c3508a59050e12cc34f8a570d220bac17280b10d5a1ed438b855112ca19a44e789b08e2f20e411086a10d36201c2908517071200b4003869b0d42088454582eb05ca1c5c43ec87d041202244d8483984421c8e17782e5031236bc0da86e783f22a9235bc02d000d172e012800686a72ba403f8aca81631a6c35080b110e226c2058c6e70d361a840aa82210d3e295c29082f105de022443e835309e6112c5218a2d016202cc4a58451054604e402480790b9620e2357c51d05e20bac05680d28b971a6c350869f14ae0d4c22a8a130896290c044887d04861c8c34e8a59050e05541108691151602c4059894b08a20a8c16981df12e2003c53743538d361a8434f8a57011221f4121869d14b216bc3d086bd02aa201c348851d05e20bac3028609012e03540698a370b96001c35b883906a622f4038435384421a8434d83c1078a1abc50982fd06a522f6350869b03ba07644c6819513311ade004800b12c5172e34d869f0d42295c05680ab1486175c22842218d361a84556887d10e226c445e85cb0d361a84110894b155a21f40ab88070a2e0bc4172811b01ae00746d08979000e280c3d980ed053e1adc52686e5099e04d24bcc69d0d361a8452c869f14ae21c44d885af0502201c348801d1b42001c50180ed149a129c31486648b971a7434d86a10d3e21c44d8822112962ab443e880705d60b7404d809f013a290c22882350bde022447c8dd5003a001c04185cb12f1375628b82f105ca046a579caed0bfa2bca6c5c69f0d36362a6e7c69f0d3a10246dfc5a10b91345603f8b47803a001a392c0b9000d1b4616980c70e4a08e63d286d084431c54350869b100e0bac16e8221047208d44c0c0b5000d08e638a869b0d42201c003869b0d420b7428782f1044208e4117814b01ae174434f8a57155a21f4124845902ae1a7452c86910dbe020c47c897909660a1c2d5810f1b7e1812110c69b0d422ab443e869f044217d42ce85a512f31a6c350851d0a2e0bac172820d0822373a110c4510e2a1a6c35088070442001a45ec08911f11c6639282d284431a6c34f86a114ae147428782f105ba08842eb8a43016e10f4041814a8e2b0bc400d897884431a6c3508aad10fa1474287822100fe020c56b843d1ba9088628782f105ba08840a546df8a2e0bc417280e50235088604d823902c61a6c34f86a114ae2ab443e824908b21a7452c86910a2e0bc417282dd0e32046c2d588f90c0a12cc143879f0f421adc35687150f6a))) (q (ReplayFast.packedGroup 6 0x2cc45ce821916851b8e34e8451137218844de46d58c5e18a401846c5809a013c48646b399c60c3a356c5bb0a551a8e0f780788b1b139c21c440f87b607dc03d43f1853219c21dfc3d1096e14921dcc6990b190da61ec807886871a7412b85c30c2d047e0ae811e86830a1c33340478166093c02341e18a1214341c4411b88ba13941e585248173141c5128138808f11840694031868200c400d80490d3a1a6c40480b105e2145c172804700e6001c41d81e102b2078c1e3806f11fe1aec08d8da10dbe03b43e180d71412253c52986e5053e133c09b4047808e0bac172869b0d3a147405c8517082628ec34f8a5b081e011c54043418d3a1a6c6de81e111fd0c0e2d1864883c302e4023869d0d36147428b82eb05ca104c51d8097077102e601880250d3a1a6c40480b9000d04063518168817302e434e869b05e2147428b82eb05ca078419d80d511020c0c51d808b11fe040408f4303808e147428b841107e20fac04086b3068507866be80b9808e1a7434d869f14b602c4290851d05d60b9405c81e114760c0c2978531143225dc1a0800f110202441dc43038d361a740f08a3b0d3e296c02386ad171d078658786d5017200c402480470d3a1a6c34f8a5b101202c4290851d0a2e14bc2988a1912ee0d0417e800d03c228ac003883b077e056403786c50e5a1db420883eb07de291c52984a51b5102e634e869b06d2011c404851d0a2e1b54181800713c602c434e869b0d3e296c50c852f0062202417582e505ba1b8c6db8275165e071c18d852b02e602e46c946e395da1b545a080310d3a1a6c5048265172a0d5c59786c3838e067a1b4c0310d3a1a6c404832b0b96011c34e869b05e2147428b82eb05ca0da403f808301a6083420886c286d3011c34e869b05e2147428b82eb05ca035408d83688dab009401846c18d421a7c685403180621b0436a83310652011c34e869b05e2147428b82eb05ca084c06a84130d871b0c4db46d58d8200c4023869d0d361a7c52d80b10a3a145c17782eb05ca084c58789b70a6225dc0c8832b001e104c361c881012228ea360c69d0d361a7c52d80b1143214bc6be8b0e8d5b0bac172840f8b620ee2086c5a519d900c6023869d0d360bc428e851705d60b94086803101aa047c1b4c36911010f7e1b98021008100c634e869b00620bc4086851d05d603542078880848f11641e381e302b214bc03883230d8a1cb439f40318d3a1a6c404824707be253c018800687bf1a7434d880905e2143c16e814f1a2a0532123c10d008e1a7434d880905e2147428b850f05ca046c68a808301da104421d8a5314f228ec1ef8a4680631a6c34e852105de0bc4086807b107602c4350850f004200c401983b5132215c45158a2f0ab21ed2080c0470d3a1a6c40482f10a3a145c17582e501aa046c440801d000e020c080820d147602444db410d8d3a1a6c34f8a5b101202c4178851d0a2e143c17282dd048e14bc2988a1912ee0784007800d110220ec0ab824908b20f1c03886c30d8a1b043b5872d0f121ca43b686d3018e026c0a7894f013e291c21d810d081e046c258c083168d103e023869d0d360bac17283688773084c4db410d8d3a1a6c28782dd05e2026c0a7894f0d22145c1728a89023e04bc09888ff05a604342834369842623fc04489b6848f1a7434d869f14b612c437184b103c2091c19d83690d361a7420787870f121e9c34f8a5b0d220ee44bb800f110211643568608881f02c4348858c877305d45544369808e1a7434d80b105e2148428e851705de0f1c1df883b145601e40058039110223fc045840e848f12c40f080b10d3a1a6c34882f10a42147428782ef067a091c2c683c707720efc41d8a2f145601e41b983b4848f12c40f0869d0d361a7c52d87870f1a1e2439686fb06d222040078977048e05ea1b4c6d30f4e29945b1869d0d361a7c52d86910a3a143c12484590c0e031c2e8842101360da20f0c0b10d3a1a6c0f081e312ee003441d44b18d3a1a6c34f8a5b01621a4450c83c308aa12c444083230e7a1dac3c5858d19a6078c4bb8009107512c6258809b0d3a1a6c34f8a5b1432115405883c302ae092406386d50e5a1cfc19146ad808e1a7434d869f14b6147428b82eb05ca084c20989b70b6228ea258c69b0d3a28b4440850f05ba0bc40a7894f14322b0434e869b0d3e296c22a80b10a5e0f0c348851d0a1e092404f8a470882174439d8606881f104c51d433f8f160a163b586c280db078c1e3806c808f011c19f82850a5a1a7434d80b10d22103c440800b107605640f183c700e21b0c3b5878b0b19103e023852d0b561a7434d869f14b602c434881570492116430487a30f4a1afc2078dd31075103e34f833f008e0a14350800d0a850da62208a46867f0bc4290851d05d6035414286ad06d20cfc0fc869b0d3a220440482f10a3a145c1728d15023623fc0458a3b081e020421980070e2a02fa1b4c69d0d361a7c52d82f105d6147406a888108b209242d580470a5a1a4430481570d5a0a143d187a50eca1e843db874b1b9e1b9c17e8a2b0e4602c41df869d0d36202434882f10a2e143c1728d15023623fc258850706d20d1424e8a5308e611dc57546e78d3a1a6c40482f105d6147406a88810d5a145c1728a3b060a022c3c188fe8d5b0a1402386ad065221c45a946ad850a1a7434d82f105d6) (q (ReplayFast.packedGroup 6 0x6d235cc0290df91ace01286c28d4f11ec699436185f20d8407c80688d4b1074672462d835e0672181c1c702e50bc61ab820184e61a7434d8302815b0094034405599aa015468780ac82cf338438540ad815a335402a869b0d4215ec2be86a50d3e1a6c28e850f05d60b74118843b0bf1015605685210d361a842bd850f0afa073c1da802d05f20e3c66a869f02ce2ac459282f10402020c24b85410a560c7c18787310f2e1ae402a85a70c5a2cda02ac1b70326041409080548c5b1a8434f85410d4e0c7c359420199aa059c592869b0d4215f40e780ad0a4215ec28783b505f20e3c34e8b2d100e0c4c39787af0e161d3c1f383e308de100410082730c950806591869f0d3a2cdc36a81fd0402173c2d4852a85e31a6c350857d039e33540b380ad0a4215ec28783b5005a0e3c5978b230c5a020c17846a78d421a742b588fe8c5b2cd4592869d0d3614742878439165a201c189872f0f5e1c2c3a783e707c611bc31681fd04be1b543258b368c5b100434f869d0402173c59985fd0b6629120b3c5210d361a842bd850f0afa073c1da80ad0d4e06dc0b38b6d16de2cec10c816b0dea1bb438f87af0ef21c2c31647258dc6097c54a462d8c5a34020b3c5210d361a842bd850f0afa073c1da802d05f202b46dc81668d4f1a7434d827312ae192a0b3c0ad19aa1a6c350857b071e15f40db81670d4b01fc28781cf0a420ed4318c02d05e30be400341678ff620cc39e40ad8a421a6c350857b0a1e15f40e783b5005a0be40db838f19aa1a7c34e851705ca0b7405681671a1e26643188b2315c22cb459986a50b4609d459b849f05e11a9634f869b05d60b742fa85f30e4a08c2318c69f0d3a145c28783571b6e127c3538b6f16762b9c5b58b5f05e3099423f89f91a4627ea0b3c0ad05e21a6c350857d039e368c290857b0a1e0ed401682f9036e0e3c66a869f0a3a0bac16e823302ce2ac45928ae10a820c7c18787310f2e1ae402a81231586001c04084390186256406a4167815a1a6c350857d036e15ec1c786a706ae1f0a056c5210d361a842bd850f0afa073c1da802d19aa1a7c34e873b1a1e02b45918b2d02ce168c2fa85f30c8e192410a84150c4b11bc12f8d1682cf343c5918b2d15c22cbc17c869f0d3a148428e85170a1e0b9416e8275166e127c132847f06be253c4fc89fb0a5e348c4f38b33067a0bf42ce85c8815b335439d8d0f0d3e1a6c28b850f06ae36dc24f80ad16de1894440896f11b102b634d86a10afa073c66a873b1a1e14842bd850f076a06dc1c7869f1076167405684150bf20854352831f15fe0be428b851d1a3502b634d86a10af60e3c2be81b70e76148428781cf076a00b417c851719aa343c1ab849f06be36dc0ce86310d3e147439e8313042a1cbc39a85f90f5e1d7c21d874f0de6059c0ba802d06ae21c417c8007015a0042438ca7914e221c4543483b8d3e1a6c2fa85f3042a105439e473b8a421a6c350857b0a1e15f40e783b5071e335434f869d0a3a0bac16e82330e762c9459a8b2f12ea20ec2d3859f08722cb44038b331a6a17f42378a3f13a6291432581930ad6261c2ab86e490772b84591869f0d3a1a6c17282dd04ea2cdc1328d47165a168459985fd140e26ec50285d90c4227d41f989f88e771a6c350857d036e0d5c39d87c396da2dbc59d883b15cd1cee58e897719aa1a6c350857d036e0d5c3e185210af6143c0e783b5005a0b74175823305e2368c28e851705de0b944c88415129a04744d3818b0e7525366db83570d3e1a744a684510ba626ec48d89e11186188c06c8af4929b36dc34f869b043217642eb8ae311fa281c06c894c934f0be428b850f06e634a41af83ed093d1cee19e873a8f872e543e18b4093231a6c350857d036e15ec1c7873d04322be24bbc5210d361a842bd850f0afa073c1da897585f214aa3c1c42106251cee39d878290e311fc1f347c390e21f0a4b1c5fd0bb91cee4b1873a92df105410a85f892db125c1b049698e1634024b3c3130bba1ccc3ccc7810f3123fe47f8b3092c717643da496185e2143c16e814d00fe053a4abc49906ad1e1e350869f0f0d201e59a8b2508362cb239dc69f12ae1a7c4038d2f0e75255e4038a0f0a6225824aac9551ba22baa4aac47f08f62ba24a9c69f0d3602c4528853112d9254628b850f0942020c24d46e38dc61b5434e84510dc6188c4ec494f8d421a740588a4b0c4627da4a5c46f07cd24760c9856a8c5b18b429348ff8a96149a352c6a502d523b623e8d3491c3153c240834e8c6f18dc3d8ccdf0f61236659d8b6f13d62b9a440cb5f16de2b9c23f880890e30994576483b8432099454a4833906621c45b64833906620ea43fc1b71b6921de0db8a9490eb1a8434f8a3f0baa2742438cb5f083e2b22419c41b08422b32403c6a110651fee4038ac30ff6086c59146e78d421a7c34e86e690772e2420e8ad690733514189483392ce34bc50647838d3e1a6c05889630f0614cc50b462d8c4e18b401848098eea0f9a3dac6a10d3e1ed46a089bf0a622702403c7fb0432087456247c3965e088454a8b408f6b1a8434f895512ae14bc4a847a39a3205a23c3c9d112a614c44e947838d3e1a6c4b189748e97085c67b473f827601a239ecd0702d51cee29789688e472e945c48dcf16b11c5610c8db48df71de429346e794aa25bc29a8a108dcb) (ReplayFast.packedGroup 6 0x15ac2b481af070908063a983e481db1b8c5b580ed04021bac296878711f22c823c3c2ef05d62582100c055021a145c287849b040212720fcc5170a1e0fa424d40ed9b2e1a7434d81f912d607e44b883dd12ba145c5b5850f0dd612740148daf06fe01546cb852105de33540e7807905d60b74119852d05de062c172820b07ba0bdc28e850f000e251c03f80ed01aa10f43fd8787163a114434f85d3118621bc044899e83f307e4590497183f22c8469d8b0c92d7167c4b881930c9125765b585210a2e143c6d786eb070a1274139862c92a717f45bc48f992ba23e20fccd9700aa07e44b881951b0d23e647c86d512a51b8e6cb86a10d3a24720fccd970d421a7448e8b6b0c3a254402a852d1b2e0bbc175862d1b7a1b8c0fc895d12c333540c5495d8d421a7c34e89610daa18845008a050a6225724b0c69d129e2584298896b0c46256a4b0c69f0d3a293c31189f883f307e45798a068dc7015417582dd12c2071c02f82331b4e1b8c05b87fa95e71a6c07f88bd15e62bc2503c69f0d36294436a8a0696472c8c2c54b6d93760c4a5b5c0550d421a6c1d2857a96c708d40b846eb9b2e1a8434e891d0dd52d7e0d7801f03352d4e6e587608f331e642ef4b4788f60f9a404c47b10112d062ed87998f3233fa3b6ccfd03f517be2f7876c967700a4139819e964b10dc2fc476d85d60b7411a45378ee21db429b4b2393ae1f2257cc62119dd2bb6010837706b92bae128861880ef01e403b81f3002d2b9e260828d02392b8e15c814c9593003c12c80d4958301a4031807d83d201f255bc41b0625059e0b381fa9563372c6c74a9f843607fa258c2fb09612a7654f8a9d05e52ab60e98d6082cb08640b24aa9843207ea552c7730a4e1d0c6a2823a951f1e64378496f883625ba508c41f14212a2e20d8310951335e433f4a8181e6001a53dc47d0ee6149c3a18d1f12ad29e620a8da694e307dc0324a6f87aa1a8a504c31f082a0c6a1cfc39f141129963278647051e19ca52dc185002d1ebe128861684770e4c3d7423784760b5c11b47af8f5e0c3a52cc4091b19295e203830494a7169c6ae4a4d84b6185a523c3630609123e0c38616890f121c247852494870ca41804a3b88120c1251bc5a707fd20e61c98838945f0d3c515cd5b07c9289607e815d0226149250cc40307c523fe23e88fe942f0cec6c64a1388020f92508c21d014d283e1958d8c941b09243954a09864a0c62501c21d02d527d637482d292df336c4b78d8d08021eda4f2cd8d0602116c25e852493c70c7c4ecc4011b19274e2ee853502d126de18f89b71b1927461f289c186c626fe20083048b6f17f42db47b78f6e149a3a0c3930e820d2a4dec301060a0c7c2008311137734c41f149b788020f8a4d3c24d046909c623e8cf084db09b41384991871e29f24c3c20703f509c613882f28c7318e429549778d0a15ea3d0c7a11b9619924b7c31f062125b620d841f182925661e6895892cb19d42c1495983ea166a2c2c6750b09255e3cb834f082a0e3c6d3494d88fa0c6418d838f082a23fe1a78d5b0f2d07560ea816e91b3100c10389c88cdb167c336864c9103007443ac2f5000d21c617a8a98907717f4419c7710f2a1772403c7690f951ede68f83e28f5f0d2c18f836306011b1e04c808f03f61b1c05247ad85ee34523d2c1ff0e261d223cbc47d07cd1e461c983128f1f162c4eb87648f13177c1f3867508de193a1b0c02b06c11c5e34a87168f0300ac4b6477f90ea02c21a0c69506811dae34b896483b71a640ed475f8d3e36aa3a6c24d1a251cb634f8d6a8c131a5c30446078d2e181a087c155021d19f6349867c8cff1a4c33f46798d2619e233dc6930cf501ae0ac806a8c0b1a5c30246638d2a198a038c15900e1162634c85888b1f1a642c740c782ae031a332c6950cc919a634a86688cc31a5433046678d2a199a2c5c6990b151c0e39687028e3f1dac3a646e98ed61ba2389c71f0e251b7638f86dc8d9b1c7c36646db8ebe1b6a365c75f0d951c163c487048e031e2438047598f4a1d6239cc7a50e711d763db875c8e371edc38d477b8f021e4236cc7810db11dde3cb877e8edb1ebc3bd47678f5a1e3a293c7770a4d141e3b685068ecb1d9c28347638eca141a3b0c7630a0d1ca63b0850685a71ca416947278e4e0b4a3fbc2f519cd04d60a98134826f054c09b406f82b201ba09cc15302710fc634e83f08d470584351436982c20da2036c15900d91f0e34c8dc08ef30bd46c840f782b603da39fc2531ac901f60b0807c80ef058403b407b82c201ea180c2f5060101e60b080788233057408c411782ba045a08ec15d02390d7617c835c829f056c0a7414b82b6052a182c2f506090fee17d83fa87f30bec1fc43f785f60fda17fc2f505fd0c6e17b831a86330bdc18c43fd85f60ff21ffc2fb07fd0d6617c835881ab057c06a40d182be0342069c15f01a50d6e17c835a86bf0be41af46738d3a19ca30dc69f0c35186634f86188c2f1a7c30b46158d3e18520a4c15b029105360ad814c8d1f1a6c34746718d3a19c2337c69d0cdd18b600f862c881f0584207473b85ea1fda023c15f008d1cd60168d588df31e9437c472b85a6141c6c0872a8e630c7c18747218e420b4a397c2d30e5a1caa37ac01b00e6010a2c2c5850af90c7617b83b106391bb6011873e8d4f106c35346c386e6)))) (q (q (ReplayFast.packedGroup 6 0x1c9628b861d0a1e126c3da8b7b04321c923dac69f0d362c923d8cb3d16522b2c10b878781da2ddc2a586a10d3621fc2be477d93f6036447946358ca61ec431a477588660ffa373c6e714451c3e17782eb05ca0b7454b46e78d3e1a74513855712fd1b8e6bf87628d5f0cac4bc86af06351b7e6cd8006824304840db80688d7302c42aa80308d6b00ac24b835e8143249c48b80a110b519de01080068cb700b40cf445580420dcc1ae43ed8cbe1caa185c6df0fed04d62e9830a8167015418f8319016604d418f838f01da2e845bf854d14fa0d8c1808b5a826b26342d183e9026a0bdc18f82eb05ba335411983ed0ff61ae41ab8ae1165a2ca42a6894c87db14b417782eb03161ed21f4c5a7131904d666a813486ab086c419416588de192a09ac2f7026a0c7c076869f0d3a1a6c17582dd16620d5c29582f104e600a42cf85a716762d0c5ce86e50466192c0ce8b99170606dc6a089e10f6a11bc0b2873f0de6267c68f85b307c908061b181f9847e2d6a09accd507d20bdc29780b103f211bc059820106aa04d4543869d0d3614ac325859f0b46097c13983ed06ae2cd21aac0ed17420d542954201863e335429682ef05d6062c00a83e9063e080418c802501da0bbc172805d00e606d40cd420183f2335429682ef05d6062c37184a707d20bdc29780b1099a02cc18f80ed0a42145c22a831b040208fc4bc89470d5e0e24017800688ab1b8c29780b108aa14d435086910a420bbc03d882b02b20f143b087691b961f2c33f8679057a17f4332455d855219fa23ac5d10cf9112e2d1843c87d307e4237869d0d360fa422585a30c8d112e1f480b3063e03b45d08b7f16b604d417a8d8d08020c041b18d9916de2e2c67f8a7d0ea60c241f143e98a5e02c4059831f01da0fa45d08b5b175204d46c685fd0ba6100467f8ba70ea6373c1f18b8a87d307e4237852f016202cc350869d0d36192c12f83e90a52167c1aa813507da2dec387857b06c626421f6c5fd0baa33dc5a243e98d3a07e4237869b0c8d07e605980ed03f22e841aa83e1931a01521aac0ed0b3e168c5cc85fd173907e629780b3063e04d40fc876f0efa0d542ae41f9816604d418f81f906ab0d8c180820181662d6c02a82f70a56167c2d1886e826b15345bf805519aa0bdc594852b05e2167c09a41f999e202cc5bf852f063e03b4290851703f20e0c6c6840106aa2de46e78cff04022dc21aac4010d3e1a6c2d585fd0b5e2dec2d185f3082a0d545b8877507c10d5635082eb05ca0fa410689ac83f30c7c1808b4c826b254c5bd40b3863e03b4350869f0d3a148428b850f0c3a11d405886e70a9602cc3108653026a0d542258383143e126c0fc8cf11b7e2de20fcc6a10a42145c07683830a1e287c24d80b10d3e1a6c1f681f90be6286c2e98cf116f5112e6c686770cb633fc3a984011b9e112c20a83e119e22dc2225c0b10d421a7c34d8a3d0ba6112c1f287228cef187428b850f0936373c32dccf116f10d5607686a10d3e148428b850f1492288c4a884a1071222041c141358dce02cc32984750162188430e831f0d421a7c1b1813514920c0428b850f09361a7c35088030a5616845ab413581661b9c2ad84750162188430e86a10a2e143c09a80d70942253c4c581931b2d04d618f847506c602cc37383010a9602c409a84d701622be45a641358dce0c7c1b180b306022b9452f8455077a19643488761026a354430e84750dce02c405986210cb2196c1aa86530a2e143c24d80b10d421a7c34e869b16ae16842e4810f03f217cc47585d316b10d56350810f11dd04d637380b30cb2115434883bd0e5228743b483630ca611d405886210c3a0c7c350851d0a2e143c1aa86b50936253c18080e716b2250433b85d3026a28f404d843c8d6b0bec04186b501de001a35ac3630dce02cc329847501621884311861d063e1a8434f869d129e0c045ac85d313e60fcc0fc85c916ad0d563d487cb0162174430282bf0d0102ce373854b08ea02c430e831f0d421a7c34e86910a2e143c52a84550f0e126c52586d5099a25543b78a0101ae1df42ae855f06c60ef42528301016617441aa88f701ce1ad44a4435582aa0a0c1aa46b58d22054c15487c081671a8434e85170c3a143c24d8a4b094a255406b80b1099a1a7c52a86910a3a2d6433b85d50ba62774520843d013602cc05d887b1292055c09a86b50a0d1e1e34e869f0d4211d452a8805063e1b9c2a587870a5616843b7877d0aba0d8c180886f96b217f45ab47878d3a1a844028d988dcf11d418f80ed16ee153c3c386e702ea21ba3c3c0ed16ee153c23a80b10c4618843c3853510dd1e1e02a80ed16ee153c30e86a10d3e145c28782eb05ba29244ff86fb0936254425080f90e2604345ce8b43153e2b4466a84330466031223ac4750a661e1c46185550a9e264469c48c38a9e21be0768d9719aa06dc6a58b308e7b1d9c3b74475969a03b45bb854b14c214bc1e1861d063e1a7c34d86910a42145c28787870aae196432d86530aaa1cf45bc898f0312373c67f8d8d07122dc424d8753080200f452888fd08fe11d408783e31aa211243b047878a5a1e1c371473d81da2ddc2a586210ca62de46e78b7119fe1d4c5098d8c8dd7086439e46e3863e1a7c34e86e70a6614bc4b940ed8dc603b4360805481db03b458746e396d61a8434e85210a2e) (q (ReplayFast.packedGroup 6 0x148428b82eb05ba001c075810d096208d469b8ba915ea174c2ea8a8704020d4c1fa85c91b9e0fac1c189c487eb02cc5a482f10daa153417582e5174e08341038cf919f6037c487435396920bac17285a107ea2e9c1068207133903ae02a82f708a2359c228830b00aa0bdc00380eb0162026c17886d50a9a02cc4a88b8b06a603fc5a4825f0f6a33e45d344739aee19fa1a9c0b305e22bd423e84731a4e33541a9447380aa0bc436a854d01661d443a181330699114604d82eb05ba08d402a809b0a1e147421e8da7071e00d417886d50a9a02cc34e845117162ea420f85d513aa1dfc2aa8a7c88a3015404d850f0a3a10f466a82f7006a1a7417582e50a561fec2cf820d163a174c4ea8dc3133903c602a82f701da148428e8517071203c4295859f0b4e0f8620883050e1d0d2e46f893701b227a2185c01f01e2091e02a82f70d3a1a6c28b850f005214ac2d3849d0c96065c6cb40f181662aaa077c885120e037448240eb8a2e0b9412380eb01de03c46cf40ef8d3a1a6c28b82e50c9603bc6cf40eb848e015417b869d0d360c2c32580070a2e0b940758d9e8617015417b851705ca1b7a123c51d05d6026c06980b31b7a015407685210a2e04bc1c1803910fa2a1a0fcc0b300aa04ce1008a86825f02cc02a81f9150d02c604d850f05ba052c0a7802300aa0bdc097813300aa02cc04d850f05ba053c28e82eb01a62a1c19580ed0a42145c66c80b0831301cc00940b18166015405881338136143c16e814b029e008c0598131020e2d6a098cd8700a904be00381078d3a1a6c07a80f30c9502c611f8a86806b026c28782dd006228b4097814f029600d41438106806b03b429085170daa06241c48049070602c401885570166015417b82f10d3a1a6c3488131007a214401a871702ae116407a80f301060f1c123806d11ea192c2288269171611cc28341318d360c2c456410781da148428b86d503120e2406b8049006202c40598055020e12cc08786e113621ac43de806d0cca16ac2d681310076016c53c86e482631a6c28e8517106a12c42084035806a22b2097c0ed0a42145c36a8189071202c4018855701661a6c348834b0d8204cc434885110d6054c14384b3021e00ec37089b11aa2206c35887bd03c60f1c0368665025e04c416986030ec104ce360834b01da148428b86d503120e241c180b10062155c059869b0d22055c124845902660f8409781310e2a1c5c14384b3021e26c46a882d30b0e1d8238bc8ad0076208a38ac13108b2055c290851701da1b540c48383006202c434d869103c60f1c12384510de31d942f7c6b100e1114625984ab11ba0bf447343e19212228401d8287096620a40878247136224d43de82fd0cca16b449e41338d820d2c07685210a2e1b540c48389016200c42ab869b02662424450803b050e12cc414810f00da1ac4370413388b209240ab85210a2e03b436a8189071202c4018809b05e21534348809d013e1144372803b07c2078c1e3806d0d7e1ac46bf81330f321812099c65f0cba1c9c099876487c31a6c41b85ef07c11b96290851701da1b540c48389016200c42ab80b300aa0bdc34d851d115a262414384b3021e1b844d886b10f7a01b4332882d0b5616b40178985000e0fac20846c18a42145c07686d503120e0c1c480b10062155c04d80550d3e1a7434d8033007a00e4484886b105a027404f824708a226244be85ef062a0bf42e4898300c6261402685ad15750d2e28b82e501ae367c290851701da1b540c48383016601541a58dcf0dca1b042fe83e9174d1b0602a85210a2e03b436a818907061b0405982f71a6e2e52372c055021a02cc1f48ba88697035c01880b30d36145c287849d117a097c1a586e50b5a1bc417885210a2e03b436a81890706153402a869b129a11f417e8a3486970bc436a86b90136153402a851d0a1e174421e8da7071e0d2c3a28cf5153e2cfc20f88fe8dcb145c06b850f093a00c405982f10d361b9423e86f197120f842d18b8a8dcb23d443c824908b21c5a36ac0ed1625062635c8188816702cc02a86c115fd08864eb87a681670bc42a7805501da1b5408680b319aa365c59881b70ee21b9466e40b380aa1b5408683dd01661c8c05986d505e2153c02a82f719aa365c0db852b0b422ccc38a8b448167194c36a822105e2153c0598055021a0bc4350869b05d60b7466a857b071e08cc3788a7d06c62d6411f8a828de300c434f869d0bfa278450a85d9062a2912110c0550daa0434178854f19aa365c59781b70ee2088466e46d58daa1e1a1a4c7730e8633fc3a986f106911b56178854f0daa1ec23dac69f0d3a277a3d8c7c105e11b5602a82f108f61b544aa87ad19aa365c5668b3f165a06dc6d9478785e2153c3c387b101da148428b83890f691f06350869b1a8615ea3dac70f137e34723d8c2ef05d60b9416e8a9c8f0f0bc417782eb05ca0b7423d8a9c8e4b0d3c378c38f1a4e369a178ccd505e117e62d1898c86a71a7c34d82eb05ba08c42fc42f196521a7c34e869b05d60b7402a82f7167a0d4c5bf852b06ae0bc42cf85a704e62cec5bd823316f22dc432581b7043211bc0b584510de61bc468f8cf507ce0f940fd85d31a110d4e59e805516520d4c0868b7b04321e1a1a9c7b10d421a6c2be8055167a026c59481b70e4a085454a805504ca2ba41a980291b0d) (ReplayFast.packedGroup 6 0x27c4223880691fb14b429f83b913ce1e2c22b876891f7148c176853b0b3523e603786b10e4d04e604e823d13ea04e247bc15b02ba18bc31180b28c43056c0ae8621012f025c49748f5803e0102387c37308aa0d7c387820b060123ae20d8a188cdb12dc33648e7880631f246ec15502b2054c40e800b111d230e26e843a915b12ec08e48a195321a3a440c4e9029521fe00b807a807b00f434e487b84ae171430d4879881610340b2486f86e20d7a435c31b0796369a41bc291041120d62d1864e90670d7c1e48d58905b167c335864c90570cac18d478185f21e020e5c1cb037e04c21adc37306b520a60d7862d05ea0dfc6d080448897073c0cf42dd8792169c16e85a7146e112c1fe4823880a363240dc35109be0d7a402c3290a891cc63988300900714fc19e47fb8d0615ea3e0c1c90afd1ed60b0815f002104de26d82a9026d1ec6143866480bb0f3c02e425384a6092c0b847ad86620c623ccc011002e0f6435141f3800607cc0f380648f0f078c1e383b88887092422c80c71a5601ba21fc4430a1610fa3bfc2fb05ee117421c473d85ee0be41e583b48e5b0bd417b850d0a160cf2391c4ef029d1c5e23f83e48e2b118c22d831a8e1f009c1d3835c8dcf0eb41ae4229845205ca372c41d07c51b861ec807a8dbf0aec277814c8dab0944098405d83d2017403c46c38c96193c2cf86728d8313ac15b868e8d730c646d3820f89ba083a357c6530b711a8623d8a2e8d3f2d4c332469d898a047a1c5c02d06b90e1e1c58515070d1a6e1b886c28d2311ac5644521804a071c29086b28cf3125451b4603833e0a2c0cd45e3837a07d40b745b5830a05ba107c45d041d16ce0e48b3a87d30fa457545ad835a161e135819c8a3b05bc28e819e8a4b0dbc19381648a4305bc28ec19b0556093428b4223833e145c0cd40bb856a02ec274814e81ef0724290851d055e03dc0a7819b02e605bc11185168a3b07242908451033e0ad428e452189da13bc2c1451d8052053228bc1ed051604c2287c315076912c60b0815b038e0182243c41d1a6511460e481728897116c2728164886b1a0c2f944198afa160c4ac816e882f12541af43f5855e138c07c814a87d71ebc1f4c5e30a550f8622f8618877f020421a85a507f50d9e12d872c86cb02bc0694243848616bc302435789ce0adc2f8868e86a7067c0cd828b03de06d21a8c37106b90d26338830b953219ca179c4371b4d0bc62de852a85df07245af42eb86fe0c02172c5910afd0b7625b84bd07f909c60c1822502e100c601889e484db00c451242478062121a108c03104d9083e01883be823700c408d420b80620d42100c0311b2907e60188d8882cb00c4292413180620bca097c21105be083a086c0cb031103c60d4819a81db1cf42da40eb88de1cd2059c77d1289025e06d88d680ab26544cb8621132500d61c7830e80632dac07685210a2e0bc402a82f701661b542a6803500622b6c04b83630712007c3d6800715ea02041388b8a812f04bc018c031048e04c2018c05505ee03b4290851d0a2e00c41c480eb012e020c078830515321042078c035158d03ae01880ed0a42145c1c4805505ee1474040852b0b3e0f82018c05505ee1a7434d85170a1e00c4075808100fe12741ab852b0c96167c12f808100fe0bc436a854d01e22cfc5a28d2d020f100c68e40f18a2e020403f850f093a0bc466a851d0a2e104434e8b2d16662b8423e84031a4628ca075c03500aa0bdc28e851705d60b9416e8ac5012e12c4566852b0b46167c66a823515aa104410687fb0806081c4cd4097806a0d5c66a8ac2806300c401a82f10daa153402a82f70d421a7c34e869b05d60b7469b852b0b46025c566823519aa1fec56189db06ae155413981650691025e02a82f70a56167c69b82f10daa153434e869b0a3a145c28782eb05ca01fc24e8d9f08220834325825f012e03ac59f8cf9170d03ae17582e5041a0bc434f847d1a5a2bc420182071351025e34f8a3111e2025c4d7403180aa0bdc34f869d0a3a145c17582e51a6e14ac2cf803100fe367c208820d11f628e404b89b28063015417b852b0b4600c401a869f0d3a0bac16e810715ae08d452285d913c100d601a80eb0d3e1a7402a809b021a03c41008a4481d7043407886d501d600d404d80550d421a7c2aa8201147d04ce26d82a91b3904360fc80ea81e303ac059805502661b5407586b9021a176420c841f0ba2134c178836706ca00d404d80b30d3e1a4417782eb05ca0b741058a9d16a2298c3b487cb01e208d42ae891a821b1054059805506a6105c185810d04162ea2185cb8b06162e221a9c0b3082a0d4c36a80eb0d72134c178836706ca1a443b487cb0cf10d4e5358a6906171a7c34d8d8284170fa402a420185ee041e28e850f1a6e112c29540f18a1e0b740a7814b020e1fda075c03501d603c4290851701da0e0c01a809b00aa0bdc34f869d0a3a143c17582e505ba007c00382011a6e14ac2d1859f046a10f4105831b19aa0bf43fd89cd13c2267c2d98b1884030154059820102ea1abc54342018daa0bc42a680b31b2e33540db8d4b166d03c60598b21006a026c02a82f70d3e0bac16e852b0b4608d44e38cd50ff503ae36a80ed0d421a7c290851705de0b941c481b50dcd02c610a841511b100d6078830b016200d404d80b300aa0bdc076869f0d3a))) (q (ReplayFast.packedGroup 6 0x15428f81510e5e0b4c3df828508e224cc29e891509aa250c1b385ab0b86174c2abc6651289135603580d902b614f448a844702c2209c0a8824304f60b4c1428471126611e44a0872f0f7e0b8c28c84d50ce6171c045893a8a7b01ac044844689ab01ac13d80d900aa056c0ae85d3128a0d0433285af0aae16ac48a873f01dd11e629182ed0a7a166a238c3c500e1090e0ad86990d2e250447d894280d71464171815d00d623cc33886730b3e11c2051c51105b62664450406b82b6057444c829f02c22084223865104fa01ac478824908b2028c32582430a5a11e40ec81e3116615d4477447988b2092434a815d05d20544171872f0f5618242d585af041a22e2121c24908b2028c34a815d02c220840a8852305da166c47781e3078e1cbc16982851a9e1efc32880550486198c2fe8b9b0b461932121c15d05da148c2cd88ef0a5e236c0b08821078e116434a815b113205442aa834b0486141c095806c8487147c0ae85230a3212ac47282fd07060e3419e8021074a3562051c69502ba0584410815b1132015428881510a460bb416d8b9f01461a3c45e84db048614b42cd88ef03c62a22121c15b02ba226426d869502c220840a8824311de078c1e3872f0e561eac32e86088487056c0ae889909b61a540b0882102a219fc3e387cb0f9a35fc397860903b2197445987690aee0eec47140a38d2a05740b0882100aa056c0a885d1014614b4303879f0f5635dc39781d903c622cc47785750cf622f2051c5d100aa2e7c34a815d02c220840a8852305da166c5c988ef03c614c42ab872f114a22a43d58605048616ac39f88b880d709f434a865102b6057444c829f02c2208422380550a3e0ba40a8852305da01ac32588bd0146166c30c861b11de17442d581e30cf61f143e68dcb0e5e199412084ab1172087e2e288e481470154542816102be028c29f8010814705840af801281430064542406b8ca2147c28882e905b601ac34786170b3e1932035c15b02ba2264223805502be179c2f288c1018602743418ad880ab14440ae82db0c3a0154347806b0bc2179c2f280a10146087c06c84718fda14aa10fc15b0fe614aa051c15b02be030c28c82e30c3a19c40b0815102ba148c1768929106227ec468887313e226e434a84b3050e028c22684d5047a0a8c567865315a6182c2cd89f703c60f1c39540a18c3a144416d868f0ba21464171867102b605440af847108fe11e409a8263012e1a5410f80db058a0284493844d08471d8c3ac8422843f056c0ae888d117e233c04e823d089a108c3ad8dc5018d04d60ad815d043d01ae02a851905c61874338815b02ba01ac09a821f81be0374314889e826b187428882db0d1e17440b0815d0d62087c09a82c501b6207c1e383bb11a615cc465413584c61164124851905c6187433880970d2a11e4238816102a2057429182ed026a1da429687a90b36181432b872b0c3e036c40f81e311a5187e0b0815b104a078c495421f8a320b8c30e8671012e098c28882db0d1e174430f821e8d63056c0ae892d01b6235204bc15b02ba025a30fc16102ba0b1406d82a5103e22c41e3857511a50b160b0815b104a0f1c1dd892b0ae6248a131c15b02ba057c42180db10b5087e16082bf058a11e4238815b02a2057429182ed08b204d43b4852d0f521e2c2cd86050ca6162c49580db11a501ae30e851105b6015434785d10a320b8c338816102b6054429182ed02be01ac2cd868104c624a441889fb10e627e44fb8695050e092422c81e3078e087c134872f025201b2131c16102b605441308263088e03644a18945104e187c4a0468182c205440ae815f11a223cc4788821109a23bc13082630c3f1a54124845903c60f1c397821f8f561e3430286530b1501ae30e851105b6015434785d10a320b8c338815b02ba14b4035826504c2098c30f821f0cb323c406c8942843f111c2e8816102a2057434b824908b2181c3cf87a70f562e344eb872f0cb204d434080d909b21354093882111c623a410f81d90af217c4457468182c2056c413878703b225042ba890c8cb305840ad865901b2209c3c383bb128215cc49c465982c205744108787077623bc2b988e28c3f1464171861d0ce2056c0ae85d30fda23cc32a865913322e5a2e9c0d909662512223c15b02ba057c43080d9109904d634b824908b21b8c303406b82c2056c0a8815d02be24a441889fb11a221cc4fc86950966092422c86070f4e1ea44eb878713ee15cc4f684d907761da202ac51905c61874338816102b605440ae852305da057c45e869311ee1884494883113f6234443984db096604d40f181df03b227dc4ad80550b3614ec29e857713f2279c4f68459078a01343b286b100d504d60ae88d10a320b8c30e867113f612cc143815b1252136c154815f10e60584418869302a2148c176844705a61cbc3e687ab0d02174447e89f70b3614b409a89f90a72279c1e284570e5504d60ae88d10a320b8c30e867113f612cc30f815b1252136c0af887302c220c434981510ba611644f887690c120f141dd865313ce04d44f6831516cd23f60a8872f0f1a057c43981611062147c17483c70f0e1cac29684590c3227e2223c15b1252136c154815f10e6058441886930a3e0ba40a88245047a0924120895b137227e44d288fb13ee0f1c47e861910f617442f489ef0d02) (q (ReplayFast.packedGroup 6 0x11640ad815d0142223425481510486141c0b088250ae60afe30f82a584d201c2121c06b02161ac40ad80a10fe2144416d84c908ee132c49389230ae624ac12182bf054a1a3c2f5852a854b1a0c15242bf82b60c541d2891f0a5e2dca152c51f0a220b8c28c84390882169c040864d02660ff2121c52d0142056c035826302161ac422c824902ba223425487f100aa04b404b8287048616ac2d781291221042e051815b01421fc4035815d054a0afc08584c9099a249c26a88bc8147056c05087f102ba0b8c28c86930d2a22f4051892e857f056c050815d111a01ac131851f08a6115c492891f057e21ec14042bf8546187c0ad892b054a0584412852d00e20a143c583b88547148c17682a2854b056c0b088250a460bb41e383c51256247c151c5390b35042e035815b02ba028444684a902a21da43de806b02b60574050888d0952098c02a810b0b5604a4140c089122104a617482e30425042e0ad815d111a0b8c28c87b1125e19cc05cc5c101162492050c16102ba01ac06d881f0142234c1e381e302b602e445e86930216133c13180550a3e0ba40a882e30a3219fc3e487cb13ae0ee4296827b0ce2025c253876908b21ac4094861a84f70b8c28c86c2825316ac3e28dcb0f9605440ae84a70cca1da41408453116a171446640a182b6057405c88bd0d26042c0b0806b01b61f8c267826300aa148c176815f0b3614b4096867f012e192c3e387cb0f9a129c5cf8d7f02521ac447d8539014104a60b0815d103e054412484590c121da432f83bb0e5e232c0ec8577116102e6085816102ba01ac06d881f0fc6133c02a851f05d2056c0a880b911a615d42b9812d1162232c033827b012e076402583bb156a2afc34a868315322af430b8ab90d6217fc30083ec8173057403580db0fc6098c02a851f0a220ba40ad82db02be02e409486b109ae135445f80c3013a2b6434182be825305840ae80db103e22c402583c703c61a64267826302a2116413d81248173042c035816102ba036c40f83c70d321f8c267826302a215e4465804d04f604a435884d709aa22fc467809d089a02e2094c459025109ee0ae87e305c6146425384a311ae2334099c6ad0ce504a60b0815d103e0f1c0f1869902a20496283826900dd042e0b0815d00d6036c40f87e304c6056c16082a90252049415282a3117a22c445f857509ae234c35883c7088501ae0ad815d00d624a408589f702660aa415288bd0aea264a099c15d00d623440ad89290ff2042c4fb812d0efa0a1c259815f10e604cc4fc8459049209ec0b0883100aa054418588bd09b619fc3e587cd0ed21cbc1dd81d913da15dc4c9430b82c220c40ad892902a215d42b9899313da076426c83bb0e5509fe26d855c84871e84304412d85c614641a4410b82be01ac439813313f209ec3fc815d11a20584418815b125205441718519025a0d243be406d80da0f1c0f1810b0e5501b60f1806c825b078c1248287048601b6096812b05a60a140364243850e12cc1e381e308b209243958507025209a4036413384f601ac3fc815f10e6057446881611062056c49480550a3e0ba40a882e30a3209fc1218245047a09044ad89b9134a23ec26b89f7117a0f1c26d830b0ce6185c1b3877d0ba2279c259845702650c2e0af887302ba23440ad892902a216ac2e285c313de1df425684530d3d09ee03587f902b624a402a815d05c6146434a8a6d06161df2121c06b08f209fc121815f10e6057446881611062056c49480550a3e0ba40a882d31b1e0a1414d8dcb13ce022c4f7827b0c3614e44d089f688f31fe40ad892902ba0aa415188bd09ae26e213fc15d00d623440ad892905c6146413f8287134a154c3be4471811627ba14dc28508e109ee2d585c10efa12cc332424382c220c40ef81e312b623ec4fb406b80aa05840ad815102ba111c03580d904f61fcc413824309e613fc27c8453089a115c22c893b127e24cc4a1829b09aa22f42ab85d30e5e077c0f1890308f225022e9c51f02b609141208903122a17141b345578a3e0ba40ad87cd0f7e19f42e886170b5617042ab44d58a3e144417482db0bca0afe45086168537056c3f9815d05360a8448c84d71179090e0ad806b01b2058441387f304f6111c02a82e902a2057417182431206077c12282bf117a13544a08699078e174c14d891909ae250c298807101121afc48a8d7f139e18222e9c24503be1556169853d850a01c226ac16102b6209c0a885730aea24e4033890d07761b1414e8a5d11f10afe223824502c2056c06c882703be09ec0a8869305421cbc16987cd050a01c427a867e8487056c03580d902c2209c3f9844700aa05440ae82e30a32090c26a82bf047a092412089191286245447d8941078e135c45e853d0ba217a449f84d30cfa1f2c3b485d30aa7170c339453d82b603640b0882704f6147c17483430c321ebc2e989450a5a16ac33287bb13ae1e1a26bc51f0a220b6c2f388a10f5d135603580d902b61fcc02a815d09aa0a7414d82a1121a246445e816d0aea250426b89450af214f417482db046514f63418b9f0aa6155439a8cf116f9135e17185190147028c33944d580d60364121816102b6209c02a815102ba0b8c28c84d503b2078c486894108f215dc2ba8933127222f436183c509ae19c433f85d3100d135603580d9048605840ad882704f6) (ReplayFast.packedGroup 6 0x2344059827d0d2a056c44c829f02be213402785510a3e0ba40a886bd050a372c1698663049216ac30b82f0869301b40ae815b11320584410804d11c6012c45980ff027222f405180670376234402785510aee09fc59183b8827305740ad806d11320584410834911c604e40258579116504e6036815d0166028c0ad84f111a209f434a81bb11320a7c0af884d02c220843f6815102710d260ae806d0166028c0ad84f111a209f434a81bb11320a7c0af884d02c220843f68151009a04e609c88c109ae087e178824911f1019e059815b02ba01b444c8161104223443f680ff0a220b6c30e86230caa04a445e88e30d1e01344cc8ab9039e019a051c15d00da2344059827d0d2a06ec0ad8899053e057c426816110421fb407f8151043e188c45e812911c6013426c81390146230426b82f08253187428882db02b6057407f80b300da234431188bd0d1e17443f681290d020afe2f0852a843f057403688d104fa1a540dd815b11320a7c0af884d0fda03fc02785510a3e0ba40a886670f661ef43df8d770e5e08f4124824111820bc445c84d7117a136c33e87690ba2114c10f86168377057403688d102b6226414f815f109a058441087ed01fe013c2a8851f02a2140c27d83c1078e0eec1a583b911c615942b080b3115604a433387bf0e5e091411e8249114a2304178853b07d104a607f815b02ba188c2b988bc80db03fc0368087088d042628f82e30a320d0c2e188350cdd01b607f804f05d205840ad815102ba0b6c0af87f9125221cc418810907d60d24178869708b204a44168315117a0aa426d806d13ee11dc4f68577132626640ec804b0e4e04e438282bf0376058c119447782a203fc0ad892902c220c40af887306920bc434b845907d604240ae804f02521fe44168315117a0aa403689f709b613fc2a883bb009a23e40ee897b0ac602cc25987690f7a19a2238c63911790d261f584ff02120584418815f01fe013c2a8851f05d2054423c834914ce186c296847713ee1d7c29c801914fd0d2607f847907d613fc08481611062057c439815b12521fe4027855102a205744168315117a1a4c1a489f703c601b439784f908a61efc4f786690b8227ea1a4c7f906910fae0af88730492090417889a507d6171423843eb82be21cc12482f1047a0afc3fc851f07d513fe2d5812889e71f0c26ac53d0f1504a60af8873025202244d24109821203fa256c66907822d4a23bc1e3078e257a239c15d02c2208446880ff009e07740f188a90ac60ee21f6c15f02ba21342dd85bd07d911362b086208173056c07f844b0122036c05c8262812303fc2258263009e20b42d5855102b605743f18315117a11342e085c3119a024445a444d82b6057444682a9099e025c31084a7089a1982225c04f105a16ac07f855102b6057406e80df0fc20c5445e862f099a0a84225889f04fa198c226c4730f65112e0ad815f02ba20f42e085c3112a0244444444182b6057407f804f105a1fb418a88bd088e23dc2e085c307db239404888b88773056c0ae88ef01b225021a4c9990a3e0ba430c8591009d0c5628882db13321a3a178c0ff05e227e2059c0ff02b60574059430b8a3e0ba4171851901160224106841113450bc60ad815d0cb10afe07f815b02ba26e448b80db117d0a96010835e85471a0c41a427b804a112a07fc15b02ba03fc027862d1519090e2c8857c82670eb46ac412d83c6162a085c1e3078e1e3a051c45914190286010837706bd013e0ae815b01fe013c56e406b88f633c202ac41b0dd5013e28f82e902c2056c0a8815d05c614640af805500d6013c06f80dd107a2074050889b0d32078c1e380a3021622f413d82a10ce219fc44f87c50f9235dc253827d1b96275c3948665077211642d5852d0c362272085c06b009e037c06e80a302ba056c050889b02ba056c3f082e30a32042c25384a3113e04cc44a410b821605740b0815b103a0f1c0f1869902a21bc2085c15d02b61f840af883d089a116444b84d51139028e0ae806b009e037406f815b0fc20b8c28c80a304fa09dc44f888905e219ca051c04f00d6037c06e815b02ba133445e84cb112615e4443829d02be20f43f084c9112e135444e824902c22074050889b078e078c34c81510aa90286035804f01ba037c0ad815d0142133426588bd0ae6224a050c06b009e037c06e80a30142056c0ae87e10a460bb42cd812d113e09f425386950a5a01540a887690ec61ef439c866502160c8c447410b8b56056c0ae87e1025a227c17482e3054622742d782131111028e0ad815f02ba20f422b8459111e0a8c44e40a1809e056c03580df01ba05743f0812d113e09f434a8161103a057c41e805502a213d41dd83c51126223c2b98577054622f4443889d054207641248a88809f01ac02a816102b605440ae82e30a32098c05087f1111a2094051810b0d62092402784f5078e0eec49589230ae615dc1a488bd1216025c15381d9050e2a22027c06b04c6042c35884590146056c0ae80a1111a12a40b0882500aa054402788bd099a1da428387cb0cfe0b04152404f814601ac131810b0d6211640ad815d0142223425481510486141c1348161104a0c2c49182bf0aea242c0ec804f00dd0afe0ad80a1014601ac131810b0d6211640ae888d09520544121850702c20afc412430b814601ac131810b0d62))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc06e815b02be057406f883d0492058440e8697009e054403884a5112215842b3889b01de078c13c8a8880e3013c07f804b009a037406f806d05421334317806702b6057c0ae883d0492116434b82e902a20b6c39485071aee371433e85d10baa222c063809b046901b60ae816102b620741e083c71122158444d404d809603fc02680db02b601b43f8826301122444045852b0b7e2492026c15b02ba03fc027806d105a1f8c18a88bd009622342678161103e16ac03382630492116434b855102a201c404888d3009a0b1c0ee88a70aca158c46484ad012d01360ae815104c6058440f815b111a133c04888d3055201341e0809d089a2322048c1e3078e0132038c15d01fe01b40258263094e128c04b88cd0b8e023445a406d809e03fc025809100da036c0ae84a51192128c4668161103e01c446983c703c6019c131824908b2154404f8123018e17bc369409f82c2057440f83c703c6147c28c806f050a1e2c3e1852f08260bf4463409182c2057402580ff00da036c40f807111a60f1c0f184cf00ce098c12484590d2e0544026407182ba012c07f806d01b6133c033826308b21a5c0278151013e0244283876904d21ef40518071114d028e04f815d0aa20ba41718563012e1dac059407182c2057440f81dd00e1024602580ff00da036c0ae8161103e019c13182490d2e013c0ad83c1077623244658565114e15cc0ee88bd0552024404e409f82ba129c25280970ac22322026c04d024902760b0815d103e15440a884fb078223242b285611156025c39787bf0ccd01b60ad8161104a03fc027815d00da187c0ee81d901de242c2b28921078215d404e406d8096056c0ae888d09520584412806701fe098c1248697009e15440a8806d117a024404e83c1078e0eec490892b124615942b0857701de025c48582830cce0a9c558409d81fe012c0ad815d117a0244266888d0952019c13184590d2e013c2a8815105c614643b487bd0682025c337864f0b4e0c2a048c2e30a321874337862080db012c0ad815d111a12a403380ff04c6116434b806d02b605844128151058a1bc2036c15b0096013c2a884f50996248c2b9892b02b6058441284d50259019e02580ff009e154428f82e902c2056c03380db01ba2094496806d01220d9c30d875f123e14b4495861f0f860a6c3c54091809603fc03380db02b6037449687f10952013c2a8815d0b5620b418a80b9117a025c2668621050e19a43d98d7701220b0433f40918b56019c07f804b01ba036c0ad892d0172025c14384a9009e154433487bd00da056c3f88161104a147c174829b123e14fc04e406d809603fc03380db02b60374496815f10b62404036808b124a1714140406d81fe012c03380dd02b6036c0b0882503be24b402785510a3e0ba430d806d00e2056c0b0882505d2147c30d806d0a5a057c42d81df0d7e0a1439c878b0b1e24ac29c80a3123d01b61e383c5125614e448f4067809603fc027806d0122019c04f826302c2057440f88a303be0914174851f0c3614b42a8859111a61f0c3c6882f02f502ce10988b48147115c191409f85d2147c02580910c3614b407f804f02b6057406f8883013e164444d409f82b6057407f804b01be058440e81df009e154404f406781fe012c03682e90a3e024430d852d009e154403380b302c2057440f80a311a502ce174851f0096024430d852d01fe013c2a8816102b6057406f881d1136028e0f1809f878e13ca036c15b02ba1ac406f889c80cf012c28f82e902ba019c46a80910ebd019e02580ff0a3e0ba40ad815d01be2274225875e809703fc28f82e902c2057403687ed11a2208402581df03c622941dc806705e21d7c29d809d93321862033c06d009605740b0882103be22940ec88b30596056c44c815f109a0b6c22c8067018e026c04e874d1181019e036804b08e602cc0ae816110420774454804f01fe23440f183b90aca237c25783c1058e0b440ad88990aa2054436782391b961d8c33384d90252238a026c12302562884063404b82ba01b446887ed05d20b8c033804b04ee22e410983ed0a55012e0ad815d01fe01b4033809f11320584410804b116601344718579117a1a4c093812b0246234414f815f109a147c174815102120bc405187210e3235dc11c867d018e174422986170b822392093c15d00da056c44c809f01fe048c03388d1053e057c42687ed02a20b8c28c861d04c219bc18a88bd0d261104178810988b20924368409f80ce06ec0ae806d11a203fc0ad8899053e057c426816110421fb40a882e30a32027c30e82610cde0c5445e86930882087a04fc0670376057403688d102b6226414f81611042013c28f82e902a201bc142809f02120bc430b80a3068620b445c8a6d04ee0b4a084c15d02c201b441081bb02b622640af884d05d20b6c221809b013a08d4460409f82ba05840368821037601bc35d8d77050a23440ad8899053e057c42680ff0ba204241788443013a027c09388c111d219f42f888bc8213019c0ae806d11a2056c44c829f0fda0544051813905a609dc45c82bf021104e60ae806d0fda03fc0ad869308e229b2051c15f02ba01b442687ed047a090446088b909ae0422033c1bb02ba01b446880ff02b6226414f81611042028c2788067027222f41a4806f0d760d2c6bb84748697028c033815d00da) (q (ReplayFast.packedGroup 6 0x1454c45078cd61732281c3a31b4d13fe31e856e89f7323c2a78ca281c7048c07144f988fa28ac14d41bb85b6146417182750375069e10381a685230a4410444f58d56078a279c7c90e0a06e2278cc4700fe307a26dc2750095136662e859d18b504ae0e4812a89af308403f8c4889ab09940ff44cf83fe0fce0db825f0cb50f86240834c86f7081c357431d87e614aa056c0ad06f509062e685c904ae0f82026c241009a0c7417984ed15c513361328d10825b0eb40e7812d00c9132e1038c8887631c243b385b6863b0bcc120805f00990906117843709960902056c3b1039e0c7405b80ac899705c434880c288eb2d7c23a862c88f30a3408b4471840e1db21bdc47908e10b061bd82c0895f126405043bb877607fa256c3af1b4d12a624c835e894f01cc020447984f6073c1d880f3015911de0cd847584be21da239cd1f0f350d562fe841f06a908f63798711047911c600083b104f60c740e78069055e2202109c217042511ae1fa80ac8687035c1a1445984a2186a22bc2af0295114e229808301023032229cc3f00fe3062226cc770102304a225c26f033d11060e78440888f304c03f8c388887305c03f8c3c888300040cf80ad04be34f221acbff17860b445f04035806a33aa215c25f04f510a610381fc874b048c1d2441389da052a1f8c117051a0fb614a819c87d711fc132854b0c690d8613d81cf075a0d821f4c217078f1bcc38883c683e307c42cd43c7800208f21e2c21508a10f060e4804c8777038c36d87108773118c233818885bb000416e8d5880a7014c377816a874b10840534381893235621b6c54b13d509a646c821918fd05a620d821904d205a21b3c54b0a4d09a613486f286cb05cc126816e86b73524508435385a6029c028816a869701cc008434980e600fa1a1c09b01090d061128172867f1cdc3ab8262865b0cb461b40b3885602ca196c07f18210c8e0b78173049a064217fc33905fd0c2e039830a862b153447f430b83120246048801485e3033c00842dd800201cc15c84e300c50ae600082b885a7107418942b980e633ac03182b9029509b61b9838f04da0a92168c1cf19d50b2e20e8310819f033c069846b00290b1e28485130875010e01f8043098a367a160c38102c90a4e219831a85230a4c14882c105c20a4c148807b007d0b16505896282ff0b64173817f16c507160e28172858301141ea803e857f0aac09841c386da070a15ec173134e05ba154c28d1b3d0a9e31f828f0cdd0a7e3418646853b093c06941dd803e07720d9c1c90c0506c60d981b102610a6e23e834c850b2ce40524283839205ba140c3a51ab21ae41ae427d865a10a418d4279896a12f41af427780420e6c1b6835c84db11bc69942699a8a347c131c31304c30e3c4a58d5884b3125420b82dd1ab1092600f80b903ba1b54059424586620c6a120c437063508f60f181fe8473302410fc47b0a9e3472109ccf703c705ac12f81b7033d077e10a86750bf503ae1c780ea83bb06ac2c341d984ca11fc68b41c386ea05920ddc49f0095069e132847f1a41063e0d381c10335063600e826c827300843874135864a1492096c02d06a504ae28e817280db0f24036406783c6019a094c3711035049e0118828824b12cc3d8410b831e0b9c0c64109866e208a07fc0810ee903de010835a81df093c1b240df8a420c0a06ec0250961031e0ad80f68173168c6ab40b38b4610d2051c1c90b0500f614a803c813f0aec391409d898e0fc204bc41b1375024612c80d281130f3c03c4071805a0d7a037c5910a8501b61e5830080cf0f1c037833f0259013e0e18172809b08bc0b9404b82b60574027855101fe012c02680dd01be01c445e808900ce13c427a84cb112601b444f827d0cce1eec4eb815d02c2056c40e8573025a226a036c15b02ba03fc03888bd0096013406f80dd0fc218e4171851900d902260ad815d01ba037c3f082e30a32187409a806d862a19ba033c15b02ba03fc03888bd00ce012c02680dd02be037c41e845902c2207434b804f0aa2054404482bd053a221c048806d113e199c3de8769078e15d444d406d809e019c34b80ff0096013406e80df02b6057c0ae883d08b2022415e8071117a024403687030582058440e855102a2069404b80ee8123056c0ae87e105c6146425384a3113e225431c86ad0cdd02260ad815d01fe019c025804d01ba057c06f883d08b2058440e8697009e1544044878d012203bc13c81dd00da13ec25384a5113e22442b0858b113501b63df855102b605440ae85070cce01b444f409182ba05840ad881d02a2024428383c1078e22442b2889a8123056c0ae809c8113019c07f804b009a03740ad815f02ba037c41e824902c2207434b804f02a202440778089013b129c252889f0ace2242044c0ff02ba056c025804d01be0544033869701ba058440e815f107a092404880ef08b2013c2a88089113e025e2b1810b1135024613c81dd0e5d022603380ff0096013406e815b02be057406f883d049211640b0881d0d2e013c2a8815104fa199c39787bd03c607743b4889b01de0f042b2889080e3019c07f804b009a03740ad815f02ba037c41e824908b2058440e8697009e15440a8862f099a0a84038889f094e09f433387bd0f7e1da439783c1078e0774448889b0aca03ba038c04d0542012c266862f00ce) (ReplayFast.packedGroup 6 0x2401987d5013a05540ab87d50b9500ce03a805d006e00240a880bb08f200ca05dc03700ea017415a800902ae01cc01c814d013a138c27682f905ea1f643ee87db068e2d2a03ac05d006e00240a880e7022e00ce15a819f03d201641b48017049a00ca02ec0370012055c0ac87cf00ba01d407285ca80eb00240ab8159006e1f3c15a805d000e02d40a584ed039e019202ec009006e0ad402e815702b21f3c4c0814701ce067202ec037056a00240a88011049a1812029c009006e0ad4029862d033e06740d681e502a204c4126825100ba004402c86a30a2a047a02ec1e502ae05540ac880b00b20da402e4053806e014c0d7807501ce0fc203ac037056a014c0d6819300120b3c16184f702ae05543ea884100ea02740248007016a052c13a84ef0c3a2144279867e80eb05540ab803700121f54540405d82aa055c427883f108a14d405d81f70112212c2a48849062e182a029c037056a00240ab81550336014c02e805900ea1f54540809d856a26040a3407580b20ad40738201028e0534128824d016a143443f806f0e5a001a02ec551001213f416782cd0592055c0aa815102b2202c40880e7051a080415f8251049a204c40b880f03461bfc38086f90f7605ec3b585311032205426385611b8e0472029c15702aa05640f481bf1016039c0a68509055100de004815702b2054c40680ef013a017401b855102ae00240aa8153107a0a340a88201057e0944126885910ca214c02988550326215c0ab815310ca21642a8850509fa0b3c166807502f61bdc37c8dcb0f0a1dac0ed88670ac6218a03ac15702a621940aa883d0fae14c443185631b42180457385cf1629014e0ab815502a620f414687d709fa0b3c16481a30e021eec3b58867098e368408e40378aa2055c004815502a620f40ac880d059e0b34164821500e601d401b8b5f040221540db824d034a214c37f86f9155e014c0bc409d82ae00240aa8153107a03bc146814f098e02741398d9e829f055c004815502a620f4077828d10ce053c0cb869d10b9065e00480ef02a6055c0aa883d051a056440681970b9a21520cbc00902a6055c433814f0ab62a8a0a7c15702aa054c41e8159101a00e401b885d10aa156c58840ef8012054c0ab80ef029e0564004815302ae20340a88155107a034c0cf85510c5a0674019825104960934429815302ae21644328155107a140427e82cd032e219c300876b0f7235fc30485310aea218a0cbc295098e047a0a7c1590012054c0ab880d02a2055441e80d310b6141428082cf059a21a40a785510c5a0674019829504a2092c126886510b2214c0cb81c7098e158c33788630b5614c42c782210c11071e0a9815710ce188c58f419782ae05540a9883d052a154442d84fd05920b0c30e819710ce192c3b588ad0f66035c2ab419782ae05540a9883d052a154428282cf05920b0c2638563023a218c06b85310b1e1754133414f82ae054c00480ef82aa20f40ac880d033a0a542e640d3856635a2057c16f046101760f7804783d2066a019c19f033a07a414a81308013093c00482b501de02bc285814f0462071c11a400b81e609ea004c047049e05540a9803308ce034c05586310c0e002400583ed0fc2225c46e88830b96001c00f832100ba065c0fb889b0a66186c1e78a9b0a12145418483b5112507de1ed81f68c37091455043cf82a605540a88a9b0612224c1e78dad0af9182e1848b608643007c0aa8153112e07bc044831711260c2454d405d82aa054c44b8501110a06640f4805d00f2224c1ea83db0612224444d85330ab20c821f6c4c107da007c03a8037040206721f6c119023e0a341f6460782aa05640a987d1103a001c2608029003e046208bc0370339033e170811680672bec12782f51b1a0c1418f800b001e237406784c50156001c01980290231181614a813103da07bc008460182ae054c5498858857f092c15f45ff8f2a335c670841b0432274c54541a78806069a114c1d3045102b601280ad000d16de0e685b68be317c423e847f199517c66668481199117be2f1857c8bd717a46248c3f08f630f22f4cd71090211fc64745e192da107464545d593ae1c722e9c41f1abe029a1f6c02907da03ea2e6c1ef006e06d2209c0610826019202dc4ed00b605220fbc1f700f10ff62d083fc8b8f0acc0f581308ad311a430a44bf875e25da14bc5910ada15a414b84bf0cdd17162d0840907f5083e1078d8c8b8720cc6d68d5884130a24104420f860a083c1fe45c186e60c02267c6f30e22133c0b54183804a060a254c2f91a6d071e01281c6831f007c0c74381805612a206fc02b0701037606e80de8b7f01cc00a45bd8a9631222ddc2f70d6d16de0e081308b5f085c1f9434186ae10620e8c66b0c8d071e0e380dd068207421f9c6fb19ee1aac1f9816a82e306140b841d183aa071c0e882228b170be46b3458985f228a22c3c3a71b4d159e335856e8abb16442a045178cd615aa0c1c0dd038e1acc0ea819b04de060c28b45579aaa099a1e1cc3b00fe30520e8c22b03a205ca190c3c3064223142c44555863e0b2a2a9c41b07c503ae07583e68a8716744ba453f88fa1d5c3a4895688ef11dc0ce453d8b22151229dc3b1130d14e60d7862d01420ddc31f856e8a5f18b45af825f036e1c320f1c1e31a0114962a78a7a8a4306bc1bb856c8a3b))) (q (ReplayFast.packedGroup 6 0x15dc5764105892e0dcc1b5836f0056101409080fd09da1e0207ec10501fa0a3434e424b8bfa14da124c1c706e203ba0adc02d02b5091e0e4834108a103de07b8373071e1cc2111c1e90dc1052e15d814a844307d4126811e84231a0c2be410f89660a1c087407983d201e2107c2fb05f2138424d420d800a13b427280be841715142a081e704b6047a0a5c4ef029507e600d86f5052a01020f2c46d04ba185a006c2b10019078614482ad023d076e014812a839716442bd41c786a221bc09880888277101409040a5843a1084052405f804a050409d805f033e180c13a41378f961ba409b41c3843230420dfc37f060900ce019814c8377239c63b41b989120d7a0d8c28b020504964fe8124834b04ec05f41a38aba1cf417240bd88361c2c3888ce11a3e02f20c0c17d0302047a0cbc3c906660c020c6c5a10812012a0bdc47b19dd012e02583fa82f30f2c1eb87fa82e30a2408f404b8096083a0b6c04b0b6d059602585c682c3012c2e1415f80960afa0aec04b058104ae025812a82b7012c12c41598096070a0abc04b04910556025828082a7012c0d84151809621e209cc04b0271053e02581ca8293012c1114135809604d2018c04b0061051e02582468267012c108411b8096046a098c04b041504a602581f88243012c0b2411f809604c208cc32506d60c02055ca110242280a029c17114b602ac0294117804e04ca080c0270251011e03c86a3008d03d605f824f01a902d6195829280972bf417a804b05d20b6c0808119046a02d400e8d67023d02d60808afd02ba05841ef80f5022e29cc0af82ed0a460dfc05a859b023200440b6887d0a2212c41da857e823f2bf40ae816102020f7c28882e30a320b6c25084da8233114408bca7315fa0ba40b082ed02be004405a818a82030ba417182ed05b62a4207ac16102ba23d2077c0270dcd036e1b18a3a819f07240cd40bd936e2a2a05dc38f0f0102d60b0815f0676004a058c1cf1675012e0258af6810f08644c3404b810e020417d8007016200a402582fb05c60b6c69b82748163021c17d808102be056c18e80be81130dc418040879612021c044800500fe359c08040898162056c0af808900fe02d408b80ba816b02d46b38086817702fc05e8415042a046205ac0cf05ea2d52044c0cf010e04040738b54810f033c04383070a3e14440ad851902be10e40618215082202d41c780bb01de2e8c5aa841b1b1a0c7c186873319ea1d4c0ff808901b503be1c780bb130e1c4468f80ee817705840af8b85130e1c2c670830f063e004c53b40b5810e0c1c07a811f00fe040405d80b5009614ac32080a281df23ac58d40b5810e0c1c0af815b0a3e144421c80c3023e01fc000821501ea033c28c846f093a0d74077825f033e06740b687b5016a29d2077c16102ba07fc077871107be347c06d8b4e81df0ba417182ed05b607fc3888d1f153a036e1f383e50836100c5d140cf810e0c1c06d807f023e036c2ce807f01de045c4ba80ce81df036c03f814701de29da0a3c15b02be01fc05e80bf082a085408e811881cf0bd46b340e585ea266206dc0db0202021c183851d023e04042c5815b02be040428e80bd045e29d42888519093a012c12f815f02b602fc20a80bd042a021c07780e701ca345a07ac51f0a220ba40ad82db02be10e411980c2810f03d403f8087000a2a6408040f581ea2c0208fc51f0a22056c0af8439017d04760018d6681eb021c07a8d868233056c0ae80fb0c4a03f207ac931022d036e438810081b30ca46c64087810e036c03f80f50a3e14440ad852302be036405e80bf042a10540fd87111a3e0f9c237818d154d036603f80b182b6057c05e80b1017d021e17182e9041a146428f841101ea05740af80d915de081c20188b7010e21b206cc0f501b2036e1038b1681b30b8c174820d0a32147c208816102be03642018b5516d221f453f40d982b6057445b891301b6036469040f581ea2d7208bc029020103d65a7815f02c203d2080c511037503d643e8a7681df056c0af80bd017e08541178415086e2cac5ae80e782c2057c008801302ea0c7c08040e5964e2cac23e8ade819f14440ad815d0a3203f407d8273093502ee28f851102b6057c17b800505f602f405f822f087102d617182ed0d3502762d1829e811311bc12f804a80ef347c3a3872480eb139421e405d89820aa202dc02700d1014e233829c806f0c1419e4033856a03040a4400d8c761a3a005c7610eba120a004c15702b2054c004800b005a00a400f8025006600dc406800d019e0222006c15302ae056440681f710c6217c00680770a2a0f5408e885d052a0a6442a85710ab22acc5ba839306322d92006c15302ae056440681f710c600341b4879905c22154456811d10c21314263885d0ae20d1c2ac8b74806f00cc0058025003e00a415a814d0a120462019c00b004a007c014800902ae05540ac8153107a202c15a86df029a07dc28684ed00f207a42c0400b801605540ab800900661f54003400b80a6035c019803700120b2416184f702ae055407980b501ea210c426800b013e214431782670e361f1433f405382aa055c0ac80090066202c3ea8053006e0ad428282cf058613dc03a805d016a016c0a3814b1092012402c84e31082213439a81e10372211c38383470e3e0e5a03ac0730139017601b815502ae) (q (ReplayFast.packedGroup 6 0x312115c08306d20f4417e832704560fe209dc4bd02750da625b84bd07f10d5e1fa8734868f10242d083f681fb0dcc015808301f90afe22d82be868310b421282cd06820c941804341885a109416682c1060909062d08241098628ea19ec3251b190cd619a812086530ca452c42cd86de0b32199c38b066601c214fc027053d0b1616289868017128c00543198812002216dc37d14ad051e2d38121028e10bc1ff424b8806081c354415582aa16ea0b8c48d02e1068e10e8ce9151e177a037c1a302da18440c3806e8347090c345868d0e7a068c08f825b0a7907e603981f88203009c1b8832110de0c143bc8101082103be1258a09107501a601380ef022e0eb425b86ed00d2050c24f42cf8432133a163c41b0f210b0e275868e8577153c37d42b186ae1b046d342af87261a9a053c123083a029a154c03b14dd0a9e22e843a830306040b7429185f219da144c5e30b3509fe2fe8b4084f3000469485c108aa09e423182598756048212bcd2906e60fbc038415580020552110c327084a0c6a104c37301dd07de1d4812083d711840c4417382e60d9419182d9046907a6091825883c3086468884f50df507462a68a7a837b00040398309034b0abc030419186c613e20b8c485024105961c383890b3612f450b415f89ca143a018c82b06560e7c018831882bb100c029406b8a9e01aa0abc09b0bc105262a786a0826f063c0ab410581060412087c0050a55042e0de85ee81f712dc0a440f189720a9a063c0dd018d030e2fb84e70be901f60de80f0809f000403480630186013c03e40f98002073c03440e98bf617d416382cf09d2117c09040c380020aa456040af800204aa04fc191021609340b9408b826e09fa03dc3cd0b05005e03183b3002d01662658c62809f0f54180403f986608646144039866a0de4180401787420482004c66b0b3e17241618257106e167c33585c90aa216ac30e85670ad60f4c54c82f900060bdc17a800505f600e400b804f00b215cc27782bb013e1934336838502421274222846d08d2035c0d280e9018600fc2c9807b001202bc08787ff01161f7a057c7e90fde1fac3f287e70d2a12ac33084d1076e2d4a04fc0170ace2a6417c82fb00b20aec335856b0b3e1724161825706810166335859f0c92074425b84e301f21272027c0170cd6167c027864907ea0742027c0171532000c335856b0b3e172416182570ae6052c04f804f026607ac538404f802e052c06b859f0cd617242b3856b07a62a6417b82fb007216ac30e864d01d2013c400810f0fd5013e16180170b3e19ac2e4809f0ace15ac1e98a9905f20bd4336838502961934074804f1b0a01640b984ef024201cc30682f707320e5a027c2570cd6167c05782b501f6192200bc59f0cd617242b3856b07a62a6417b82fb007200141618257009e005c0578649056e03ee2f38234815f0a241558165044202ba027c66b0b3e031405f846d009e19242c9815e809f179c2c88aea8073117c01c81d10bca163201cc4b709ba048200bc2c30b3e19ac2e482570ace15ac54c8039009e005a01cc2fb0cd6167c0ae80390c9203ec1b48593026503ee001806900c607a40f0403987a60be417a84b7070a0bec00280030ae613843218063093a00e407d415d80060744416857305120ac4034806303d2047a027c2fb05ee10fc22f88c30bca074200bc66b0ad605c42c8866b0ad6167c2e482c304ae005c0fb804f02e615d432440178b3e19ac2e485670ad60f4c54c82f705ea057400b820883ef19ac16d856a82bb11a419e4017802a005c0fb846d02b9082654c82f500060be42b3866b0ad60f4c2cf85c90586095c10484b705220e12104c66b0b3e17241618257041220b20b8c66b0b3e1724161825702e2142c34285fb0c3105c6335856b0b3e172416182570b320d1c0e8882d0d1205c21ccc5e112da2eca1cbc4150b3e14741fd85670cd615ac1e985c90586095c27081210c2611b423482db002e36345e84369896e137c6ba434789c2082432443418512164c08f433389be12241cc81208457124409042258456089408f432186e202242318304863b081c5f3430d84de047a184c01b00e6104a176c3290a82119406c42e9822e191413d41978652065a173c2fb1b310636000818c85cb0bec6dd42e3983a081c60840c38186030403f814c828b000c1d9814503ae01a216dc1f5031504963498a88821f049408742cf8a1a146c21d42cd86d60482164c56910461852161c59f0a0d07462cf81d084a710241fe41018202009c0a8839d06a1013e027817304a60782160c42d057f101c09042ad84ca12041a787450db233d4070809303f90aa61e583d900c50a7e1ce835c832f0c6c18c8197006101d618d807506310a7604084270196030214cc2cb063e2764372417b8a9e05ea14ac54f072605ea0b3c41b12ce0c4c5b685b102cd0a1e10d812312c6029c366879c8503137425041d383a6106415b8172845f08bc05c407b881e01ec1ea856c84cf146c6bd41859a8a1d1c11d402f830a00ba12cc21b0ba508fe21883ff03cf0fec6d3886b09be12d438a812082bf0a240af414989be0f24090407983ce0b9c16c8148806313940184057848a285c11f87ad08b612f427281970241014e10383b1155100be0b782f50676285c39d8053002a0f540038057005e01e2128cb5f0a42) (ReplayFast.packedGroup 6 0x285c038873a8373105409b400b87220e54227800a83230bd437e416d99b60b1a0b4c37f07323572069c35b19d102f605e8aa88097169c01c82db00961014069407b8d0601ec10841678d561c4c065415985f6359a098c54d04cd04b62a68aa482370e4c24340df82da112c08f40cd86622532037c5a300de14aa065c21903c501c62008190802b12a400a40218b4e125400084171ab203341b783f70236363200ac015004214e406581e700e231da065c015004207dc63b402197c20056010801507020dd424c84af01be07741398b3b0af21b0a00ac021002a032c1048c38819700840fb80ca821b04c42e04101883a085c19f84cf0d9a1aac6a283528197005461c40278432059a00ac0d7002a008401383dd05f202146734027802a09dc0108159021a04040138bbd01960d2c0ba816904b1040606b81011779043600a8209004104060868c7280432f6c1ee80150202009c0964015802a075415f837308aa0a941c7846f1a6a0dcc1528493004206e42c5820b17910afe2c5801504ee094e0238be883ab005413b8259008f00b413182ce802b0ae40fb8163005a2f7408c804703aa2eac1938057002907560ea825285730554639429f82aa2fea14ec15517b909de13b8bd904123182120c3ad048109e629382639a3e351420d826284b30be412c427797b207dc63042599ace31fa129c2cd06650566010825306ba3564249815884a700841d5825902b206e20a6c2d70299090617c82dd19cd062e437835108de0e3c69a41618eae1cdc14e8552819b169c1b584bd06e21254066800102c1033624a82530cf20afc2738a6480f308741d24015802600540668079031504361d3850b05220cbc086423b87ca35bc070423586e60a7c13c420b866a1702038c02106e601c20fbc37308aa0a94098830083970be40e54071853e01c40dc830109260cdc09041e784ee063c1d681cf0b3615fa0eac3a309261cd2086c10d0571072e174852a82e7101c0fb4147804a073c0cd40db81021fda069c081028d03162048a0e801b03140068c3905ea30f461f8999041503160f3800c813f02bc11f400d818a00340e58c3d02e6072c61c800d067a027a062c33d0476003461c81cb187a0b5406980c51892311c61d8bf1181a153c10d8421079a036c3a040c5839630e461e800d04760cf416a80d304820312085c1c904520c8c2f1810b05861f02062cc49188e30ec6208bf1188a153c29385fd1a8a04bc5da879108e2081c06240d383aa0c0c012824d06aa034c11a435585ea020400342d5867a30e40e580ff044202d406380f482ff07240bf845106ca08d416a82ab033e270c0cc433d98720cf40e5423b801a30e40e58c3d06aa3134625854f0ee21dcc670874301ba08ea0b9c0dd02e50f366238c3b181a3104622842110750d561aa81cb1872003404fc09f08a10d560e58c39005e2eda0b9cc49188e30ec5f882af187d031620a80c481ff07240188172801b30e417a8d671872072c61e8c47079a003461d8c3710e231141e880dd08a22fc410a83ce801b31046238c3710e2311400680ff181a0d541e8cd3b187d03fe43880ff07a230fa006c54d1886072401883230352164c0858199097e00342b543d18a4e347c5da8c451056105450c43cf8726059a1e6cc3d1872311c61b8d3b187e072c0c18bf110e231140cb8c3b07260f140b3438786fe1bd219ec02f176908ee11d8bf28483020412043299072149a138c32901f503fe2d380fe838b09ac0c0407d8b4614ac00185ad00fa09c408f82250389099e1338d1c85db11ec10f8267880233cc182407788f601da105c3871889079e2d28d5d1871072e0e58c3d03ce30e407383dd189217ac2a780e505d9072e61c81e7039630fa0e6c401077d072e2d28d5c80df000c2d685a3131a1a0c2c881cb0486073c0e681c104ce082c0378da483cf30d40f38c4680d701ac4e0821e83cf0cf461c8c3d1892079c2a783cd073a30ea1e6c03117690bb60838c448503201468582ed1499079e19e8c49187a153c61c8c370432079c61f82f51b91090620485c504a6090414043c999ea0ce21dbc37f07310ec629e848f0ab90cf661c8c470762294c61f82f518822a64622815d186d03ee19e80fa8763311c69d8c3f186e08641d88c3b083630dc17a8a9911b231121d8c05717690e7e2a7839d883620220f3c471188903fe21980ff0102079a1cdc5910c8218f448e8242873306bc27f862c82df100c103853a813f072401882b102de042c04f42999a8a347c14c438d86fe26f214ec9e3151503160408215053a031430a89ab0bb226d418186de868f06b40cc40fb868e28ec11080fb1b4d0cf6218842d084a1024120833d024108fe2d2823e870f0e1c2a78c4901ce30e21c3ccff0ea628641a283dd082a0e1c08380b90bd50e1e67f8cf5042a261c61b43398a9a33fa19ac339066905862d3838d07121024202816114c902460488012817f04fc0314033806602fa055c41f000233846b98cd706260e3c05543598be611642fd40f58866020407a40d181aa0344127838683ef0d641cd81f6872f09940fe4259873a09621c5c6330b0a157a1c3c0811a090e1601081c686fb1424285841086f30e2c03884df073605421b4c38b026201c217fc40505fd0c961ae835f073605c217ec341060a10142038301064a140c09040f581ea)))) (q (q (ReplayFast.packedGroup 6 0x56c12b802082330854113822d08ee06a408f4115805a09e2085c1b50cb60b6413a410586fe0bac0d78b5f0446371a081c0950e2d025e20d8371012d00ae015819081ef100c1bd40f186e228ea06acc6501aa313a04bc089060a0c7c20080970621035606a801518e2152c63580f118c10286050862c81e300b412440d598c6319406a8c61189e005463882f901ee000407880e313320cb40818c6c81ef03dc2c48bf681ef149c6a2804917b2115408680f681e30004293826318dd02861bb80a1035e03c42b7410388fe041a071c5271a3e107413086a481ab319c630802d17b22eec1b982ff0649033624b87810d6a0e3c08280d506250316523834c801f001c1a2800f178501de0188c6100af00c463a800f8062003c06280570a4e01dc64040c58a9e3202007c00f018a001c17b8c7718f209144988d67082a09a463e40c58a5a001c17b80751ace0bdc63f815d153231f2007cc51001e076c006400f806231d4018800e80eb023c64d404d803612dc25d84a6801f02b403a800f00ae031402b8c8117f231442a78265009a304c0668c7f05e614fc1c78713029202640fe40cd84ca153c68087130a7d013610b8202801f001c03a85f101ae320463b8c6117f2153c132894d019a14fc36e80e31826013400740fb803e04aa077c0af1a0503162928cbe801f04fc057815f001d01d62fc8074816b09bc0e481c480eb01d400380c504fa091419887ad082a0e3c49883b10169031603a805718c20bdc63f8c79018a2a6463e809f02ba3142062c1d118f5027e0e48229030209ac1a34075800e027c12284150f5a0e3c198807508be157405acc77062a31ea04fc93118c2015c609847d013e31fc63c8bf9083e0a1a04fcc0b03d2333a02bc00718ed00ce08a8102800f02b40778033000e03ec5d74007800e2ff4019c155000e02d407780070066015c5e04033800e324404f80ef18ca086469d8c99018a32542fe8033182e042c006802902ce1e742ee841510562f02085c219024609946808d1107761c2c31587950bb503160628bc081f70bf41a0811906560c5c6c683a3027502d605a8c96813f03bc04f834101f60bf204fc0ef000e3154019809e81f70c6c6d383a3026903be003815518e9035620a83f8817b081c62d40079a760bdc6cc8006816b16944c6400785ee02f4040800701aa02d400f8bda81ab02f41a2803305ee02f40408007003e2eb205ec0d5006202f206cc74702ad02f605e8bf881ab2ebc05ec0bd18220d1406a8c21183e153c0bf84cd001903566078c13013f065c04f40bd81aa09c406c80ef017a31c46378c6918da153c10e883b082a20ac5dd40bd84e2036410b80fb163e32cc6588ca7017a029407fc47517d503ee10b8345040605fc00640ef81aa09c406c80ef01fe313a077c0d504e2036404f80fb18be31742a7810a81ab03bc6308217068a320463f8203001a00a406a4203824603d6132820281df314407a8451050608540ba817718fe320463c8c7d0a9e03ba101c481077505fe17b814d810636ea06ac167057500ce21984ad006503462c88280814b15342a78cac806736c41498081086602d411080a5006603440a680d4824b059c5fb40d985020364092859502fd04961408595024903ee62880fb18b503b62eb80ec82cb0f4c0b241e786d20c020d1c54f0559012e040804a82ff101416040fd892e03f20bbc2fb1b91057e1e5815e82af153c1f0410b843611c204fc09f01fd003e256831b03b60a0c085800f006504fe22882b1014504a613287a511c104963aa8a43075e04ec06c40f5815e0724228823f0562090c0bf40a5886602d4110822b01ea13b452b8128811f023c05240bd84321db467b883b04fe1e8c10282030542134c0bb8124814b31dc17a8c850022039c2e58bff014a02a60968c9c814b319c650821908ea2f82008c0150022323c00a827318c9005e23987968023004400b80a50a3a00146b381a300622f240ae8bc6814b005c047cc77011b00c45e140178022005c0028d67011a029405480bd088e023c63940bd8022005c0028d67011a0294054813f078617fc05e874f0132154a09fc011002e11f4098813f011f17fc20d808e827f08645ee80ab88ea321a054c0051ace13c46458c7f17d211f40548c07170232ac1db852a8153099c2a6820b1955029600a8bb1177e2f2403f85ff08360034047c74f0f2d023610b815701171b1c4e483e3011a0a1200bcc85002e306463b8be1002200146b38ca10432022c1e38475030a153464e408b802200146b38ca104322f845e1800117fe01cc1e38435039e35141c78061061e02a40f340178022026c042821718ee2f845e18c85000a058c6b38ca1087e08dc21082c50d8e327c4e5840d0816005c5ff87911a8a0fa200bc00100e60c2c00b813f066900460088c6100622eea008cc6718c60044196847d000a359c637841b1a6a1e5c1c783930ea21b5c2208bf68023319c6318343083a026c002861d02c6359c6378237087e004416383930e662db4364808f0149004610e8bd91776107404d8bf7011602ac03981750e9e0bc4008855304aa02644ce4273800a00546b3851d192e057464a41a3800a359c28e8c7f02ba31f2069c08305c902b617b80ac8117107c0d1808b01a5096623e8266841706bc1c341e7863e06220f1c07305e10756139800c80e3) (q (ReplayFast.packedGroup 6 0x39c01540958056025405380e7154a153400f8169013e32aa053c01f002a0bd46b38c97013f059c0b0400b842e002c11e409585ea00ac04a83931ace2f9c0138be8812b0254015400b883a35143658d1f05a60b2c05383e300160f9a04ac01517bd00ae015803718ee00ac00b8c51005602ec04f80a1012a02d463e8c8118f60fac2238290817700ac5ed40b5805a0402015c09f03ee025405d809f005a005c05a80cd18b2317c62d83eb0a9630d4071802b181d033604a80bb013e00b40808095013e02ec05a8be717d603342a58c1b0056069c62140cd97d633fc3bd80f717c902ee04f81f7006e2f8205ac181013f00dc04f80a318ed027e05d8c99002e315404f80b5012a033410b841d03b2003401482990479033606688750052069c00640cd834e110a05dc139017602f600f837f0c5a06bc18280450ade1304146866e8177027c1c9817b17d5027e00b8037012a02ec2e88c5716162c1c64784fb0726027c53e83290a4e1bec6778029094a13246a286ab1ac60ef42248213084502ee2d48d5c816b32c414a8c94812b00dc00b80948147320414a8c74813f323c27d85eb072633ba04ac30718ce035414a8c7080fb0a54659407998e20abc637403782ee00da02cc0e7191500de69d8036807b318c10c8059007a07ec1e48c86806f00dc003807905ce322a03cc007002e00dc6298079191a01f410c800719122f740508c870a9611c203ec00718c501e61738037000e3234641854f1912005c6298c8b18c60864238405184ca04a407a8051152900f6631821908ea2f7201bc0a30176008417d81771b3201f400b8037017600f462e8c5918be316c05e83670ca6152c2388d4519f203b4132809f062500f603e80370176028c01e8cab1966152c37d8be90e2603f405a403d8176028c01e81e702120dac166817107521cd201ec0bb00fa00b410c8477059e1b2c6a2803701460f741f980d900f200f40678453019900f601b807d043204bc05d80a303ce0b2401e80f10bfa081c0298095117503c6658836d195100de05d80a3070a03c407f8037175502d605a8c46806f001c01b407d817601f405140ff86e2074205dc0a305f6005c09180bb01fe366462a8a53192e324c0528c9904321bec1b6800d0052059a07fc0bb0146294c09c40bb8146294c00b82e7024602ec62a8c97043211d45ef40bb85ce048c00b814d0176153c659821901fd02d665980b5195d048e09180a2829b2a940514139814a2a92091ca5318ca2a94085c54f18e103ee050829c818f2f6c2978c7e814734ec05140bb98be153c62a40a385f636640518c810a96153c63d80bb18e901e6052802d018e01e41c78781019d03be638854b18d50366652854b194d033e2de8c42816b081c1cb40a3814634fc2d08c6118fe320463e8219016a31ec329836d0ee21dcc61c8cd70eee1e4c014816b036e066c0cf81a104be0e2a05acc7f014602d463040c78f06059c39b40bb84a22f6a05ac21908ea2f6a051c01718a1027e05d8c3480733224017c47b020d005e00b802f18ca00e4638854f02be2fdc5528c60807334ec01c402f802e318401c8d3b005d01f60fb8bd88073005c633815f002e2fdc0c881db18ca00341c9847d1a6a31bc1e0811b1821005e00b8bf905ea02bc6818bd2805f07dc0634017805e005c0af819108a2076c07d8215001a2fb46408393025100be69d801718ee057c00b802f032231d401c85b3001900e61c9847d1a6a31fc0e4807d078216d463d81c7176100be2d9802f002e057c0068c7718ea0e4c23e811b1a6634d46098415045e31fa017c01702b600bc1778bac805f25d40e4802d033e1904322857d10660a2200bc15f005e064400b82f5029a03bc0068beb03be1c443a381c517bd00be00b81a9005e06440af80fb03b61144141800d0bd608540be803907822f7c1c98129194634d4659403983b617ac01c8451042a072404f8225035a066412f828f077607fc2b781230e220d8c60b80d91841027e0e48451042a076c2f580fb057a0adc051838f17be04a4651811b184100e622881c901f6091c0e9841900721a3c28684eb0b361f0201cc5ed014a04e45f540178352005c0ad815f1a760bd46b3803910e20c1c0e480b508a2027c15e8199056e2ab40518565076a0df418240179a7606a40178871032203ec2d981c901ce11440068419042a19d406780170a9a0c743b6401782be327400b81e8819f057464740a5814a32642a58c92818f060401680c7039206cc08580ce83d3039c65541df83b61144006821509a905ce69a8c7e811305b463f4037807202241908371006e05c40b9414d85ea05320e8c2970609071e20e8393062907161c988e0835303ec5d5415f8352057c09541a981f62eac0aa807681fb0dcc35a40c78d6a031c07e4191815e18c20c0c02d038d05fe4388c7282df0c645fc410d800211541b9810d06bd057e00f8bdc82bb325c6488c95078a05ba0adc1c9016a196a099c077177500ce24581330065055e14d847d13a104ee20e85270f6e351409d40178836005c2ef414988361e2209fc077177903160fe8d210e2210043a380c4827710042aa8d8c81171074045400f801e319a020c4b7008104e667f8cf504ca07fc0ef8636820706ec10f404f874e00c409c804e81c31b6c68f810301c1003e0078c8e826b320c03b8bc08043) (ReplayFast.packedGroup 6 0x12c10c81670bfa08dc3ce899f0bba1084171408987363572015c00b028e06bc5ed4009810e0224004800b068a051c0e7827b035e2cec12f800d08fa34940378c7f005631e2037c0e717d10026043808907ba002c1a28011028e073c13d81af1676097c006807d08fa2fa40e78b3b028e0f742d18683042201bc2c18563071e0ecc04e8d33093a105428984b500120d62044c00b0a9a0d140a381cf004a09ec3018b3b04be09bc006847d1a4a32ac34182110066160c2cb838f036a06e469940878a9e0d1400580a5039e2d7c5f5407d8bfe25a203dc015011e323a02dc3ad00b501a60e7827b03960eb408b806908d501e628d83cb012101660f681e2804300846284057851a006a01ac7710f46338466b817502d616fc0db831f006901560eb81a480a711fc070401d803a01cc1d980be80a3351405d404f88f6348200dc01b0691010e00d807303ae018409e8042808f00ec00c403d842e022a01cc589009e02dc2c34037968e32ea019c21100f607c200cc54703ca0062007c2df0065001e003800e805f08d4086402d804e315a014c34500ed009e06e80168017002c0138bff005200b4017816f180500be0058bf90016009c5ff8029005a005c5fa801517fa15340c680e5180e07845fb402d801600a4016802f0016009c5ff802917ee00b400b8bf502b2031a016c01700162fd4014801517fa009c5ff8c05180615345fb84710432056460340298016009c5ff8177001600a45fe8c09005a02845e9402d805a002c0138bff180a005c5fa8c030a96194c37d8cff0ef62fdc2d78bef040e059c2dc81cd180d00a60058c0900522fe405e8bd28053153c0058c05002e2fd40138bff1806194c19c877b17ee081c23885b9042e08642008bef077e301a013c00b17f2009c438800b17f2002c0138029005f05a45e94029802e002c5fa802f17f6009c00a8bfd1806153419c86fb0ea600dc603841b0f2e2fc40148124806f039c013402f80162fe40058c05004e005c5fa8403005e300c0738c0701a230040298bf6805f002c0138c05002e2fd400a8bfd067200bc67a8c07010e2fda017c5f9004f005c0058bf5005e009c01b8bfd17ee011c60380e517f100de0058bf900163024013854f005e03941ce8c06804f002c5fc800b004e2fea017c00b17f2002c01b8bfd005a005c0178307180a100c6048039180621bc06a846f040e092c08386271a4100e60058c051812152c3b7876701ee2fda01bc00b180a100c11c402f8016302414f8bfd005e3012013c031175d002e0138037001631dc0468c84804f005c013800b18a631440188bb8804f002c013803902fe323401e8c8318e62f74694837306f100f623d8c6318e62f740728c8b043204c40554039804e24c40aa805102aa01dc5de815500ee00e4052854f020a2faa01cc15500ee0bb45e54027804e002c00a8039190631cc01e8058807300e40138015027d00e601380150072014600581348073009c00a805100721534013801500aa00c45e2405580ee041201cc02700720054028c077175500e6013801f006217e437d8bbb02ce2f22013c0270072320401b81028073014401c80311795014601c805100622f1a028c027005f153c0174039804e002c646854f0071009e0138c6502aa009c00b80d4804f009c63a800b0571009e00580271906015c5e040278016055464680270a96060464340278016322467f877b01ee03ec643400b806e005c013800b00a2167c6ae8c7680a3315c6338c7719460bd402a8c8f09f6061437987111332328410c80cb00a200a461f40558a86328410c84cf1a8a015418f830f071e11545f040558b822f82005c0550016009c00b887118a101560058027002e317c02a8c5118be0abc2d584d91ab9015600b800b004e015462e8c5518a2005c04b8c590a9625ba02ac0e518a1002e0138037001601e403e805510e20e4c044854d18de106c5b68401001231aa02ac39310e205cc1a2847d001a2cec0db805518fd01f601b8027001601e403e80e518c101f61a280a9023603941c98d33082a02e405a8003133101e603e809500f101f604a807d07260d1416382191a6a351411e80290bd5025607283450145002e04a8027002a319400a859f0016325c20d82191532000c11e816708ee351468f879d156e05242ef838f03262592005c01516062c140728bed0d0600542cf861d031e007c0ee800b01be305c30782270be9025600b8095019a0c1c06a80cf1932325c20d821903b2003401481670eae1e741f385df0c5618bc67b40cf808e31fa066c027012a150c63a40bb842a08f2053cd1f1a8a03ac1894095804e039404a8c6518de00b408a818b01dd025601380e5012a326464b841b043207640068029013d02560fb8252804f00dc04a802718ed00ae2d1810f00dd009e0138017012a3142013c09518c2029c1c9802b012a31f40138c7e8057029c1c9802b002a0254054811b1a66105405c811d016b08541c9823d0e8e0d3c2a68c1318f616b408c40a988de11f40ea82a2814f00ac00a8c75012b00ac01b8017012a315c00a8c8f015200dc0b48be0812b005c04a802b014e005c62a80e718ba106c0b6854d18b20e345eb40a781ce317420d8bd704da115204ac02b002a025463280a7025a05a463540a78056005404a8c65014e2fa420d82c70e661d4c50c8c6c814f))) (q (ReplayFast.packedGroup 6 0xe3c1688bd68013319c002802d000f007c0104005800e00142264007803602040038005001608245f04007800e001400d8081001a321400d807f01020014647800b18ce0004004827b028e0a2c13a8be100aa01cc5e1400d800a006c040802c800f055400380058026001400d800d0072002a006c00500ee2f0400d807f001a00cc009c005027e0554002c013004e006462a802f0076007400d807f000a00040058c51006a073c13d87110a56180c12f842918b6136443888ed04ea0e3c0a080f88033006c0408018805f004c011c027189d004e01d801b00fe0204000800b00d200bc6328c6117762f64011807318d20044009402f8016007413d825f00360204034803b000a00bc63a847d009634946408c7f034e266463e402f803a000404f800b04f6097c00d808100d200ec002803f192e359c017403f801609ec12f801b010201a401d804b005d00ee00d8081003201fc0064035804e1d1c68f803518a100be2f4802f0126026411d402f83fa00fc38880531931007600d807f187631cc00e802f17b900760198c828037304c01d8d6d000200740958c25184605dc62d801b003f10ac005401d80760214000801d003e33d466b82e7183e032c608403b81ae114c06b803b008a110a01dc0d700860004005814704f6073c058828b04be03cc07c806100da0ecc0f781b500760c142008151065a135c171804e8087002c0008bd5024e010a022cc13001608245ea4043837e0dfc31681af00ba0112020c15518a900ae0148bb880130024015403f8012031201ac00902ad00ce004825880470024038402180121d2a00ec00919fd006e0048cf8802f06f443a400f801204ea001cce70042003c005800304f6063c00b80470192007400d80b30045000e0e78073000633ac02f80608027051c13d81ab0025008e1a5818905ea14a417b868302f2200c2fa401b80e6009c002834b0312008c3bf80c1003600cc11940238006050c106806280370014064824d0181003e007801b00160bec29482f7003a01442fb80c308760a9c0f5401d84b609741a5401b85f6009c17b843f046e007400d801d05f6009c11b8c1905f60bdc21f8c150836070c3fa401d983e0bec013823705ee10fc01182fb1941003e00482fb004e0bdc020843f046e002c007801d007e33446638217006900fe17b8023991610743fa821718dd007617a8c2e801f0bec020800f004e08dc17b843f05ea006c00e8c2d05f2106c3fa8219184e0e7c615401d8012002c17d804105ee30c401f803480370bec17b821d0fea108420f8c84801f002c007801b00ae0c2200dc00f001601cc17d852900060be40eb81450d0e018422b864f009a1272007c00b00e6000c007813d03ae0182007c00b00e6003c02b8022801f002c03980790016006c0a9801d000a0bd400182f905c207e40078382803b002c00d8059023d006e039804905f60bd417c86f50036131408881e30086047c0f981f5003a0e8409083830772154428b81bb0fa6019c3fe404185f6009c29482f700060194037800b00e6018409e823101d21a0c013823100e60014001804100b6063c08f4041800601d4089804080eb0bec29482f90936083c26e85fa80df019400582fb0a520bdc001807306120184019814b01d1019600580578006053c0d580570339016e08881b1003500860138020808f011c028c24f049a0d2a023c2ab0402047c145801a8067000c15982b500c1008617a8c50803f00243b840158012149a009c05504e9002600580130012042c00a801e80130054004801f8026073c0528b5f17bd002601380130a9e002462f4015804a004c1b0827b039e0eb4301805b04ea05041ab4013804e004c00a802100260066034800a802f09ac18640138026005c00c800b028e007c0d78bdf00122f6200fc00b039e2cec13d826f04be02b40a3802700de00cc06a8c83192e324403e807b05f62f7c184808119cd005e0138017003e05a45eb401f804e314200bc02700c9004e00b80131772004c00ccbc100122eea009c05100ea357450b873b067621c42d184bd008e09ec04381c10032067400f838902ca0f542a081e5002500660e08195055200640c380df03ba0e240b2851b0c2e1502043c27b033e066400f82a90712004c2ca81e50a81011e03a8d5d0b4621c419d873b00a209ac1378641010e15f42cb8165023e007c0c380470335021e0e7800a80eb01d400bc183002d01d6628805118ea01be2a6800918d5019662c854d18a90146005814704f606bc0448bda8047008c032404b8012012c015c02b05ce00ac00581cf167609ec137825f00a2344463f4051801609ec12f81cf1a22002c5f48bc901b60c22015c3450016073c59d800d0056014413d825f00ea35743208583071e01ba03ac00b04f6097c63b847d1a4a31fa037cd1119de11f46504051801609ec1378025039e180c0a385a30d06084401985830b2e0e3c0da80df026e184420a85f500a20c4a015c00b028e06bc13d825f1a2201bc015404b8012002c0568c73001609ec12f80ad01ce34446454009810e0024005854d009601d4056816917b901d600580ad18e5012e00580ad190d00262a680090096327463d80d3001609ec01281cf178a21d45f280810379012e00480870016058c0a3802504f606bc01580e701122f8c03a8319025e2eac5f48be70592) (q (ReplayFast.packedGroup 3 0x66308009000a003c000819718c500060008cbd001a00440188cc2802300040048011197900365e78001800204ac0098017001a0024002800f196d004e057800d008202bc0094017801a00040958cb4802b00140078008802700340148bcc8023003c002400d800a0024006841d07ba00440098cbf002a347c053803680270014004800f001b00241ee8011001a004c6628cb900d63302009c133001b05546314009801a002404180050136000400581cf04f62eec630801717b10036006800b04f6097c0108004801b009c011800901062ee40068d3b18bd00360058c35000a026c0068c5504822f5a006c00b0346) (ReplayFast.packedGroup 2 0xa2ef400580250002000c5ed400585ea00140054001800221d2001c001000500162e580018002009c0028041000a009c000802a800b0004004800c8003001400380008013009c004801518a100360138c5280130004004803d0009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24662 : (runProg 6 (evenMask 217) (s24662,get4 s24662 0) p24662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h57 h67 h74 h82 h85 h89 h114 h115 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u10 (R u2 (R u1 Z37 1) 2) 10)
  have u6 := (R u10 (R u2 (R u1 Z40 1) 2) 10)
  have u18 := (R u10 (R u2 (R u1 Z43 1) 2) 10)
  have u34 := (R u10 (R u2 (R u1 Z44 1) 2) 10)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s24662 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4688,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1307,Z5748,Z1307,Z1307⟩,⟨Z2136,(R (R Z7089 u18 18) u82 82),Z2136,Z2136⟩,Z3056⟩,⟨⟨(R u65 Z447 65),Z5056,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1532 32),(R Z6020 u4 4),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2315,(R (R (R Z7530 u18 18) u34 34) u82 82),Z2315,Z2315⟩,(R Z3236 u55 55)⟩,⟨⟨Z668,Z5197,Z668,Z668⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z6366 u18 18) u82 82),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,(R u48 Z2467 48),Z3531⟩,⟨⟨Z1023,Z5480,Z1023,Z1023⟩,⟨Z1970,Z6632,Z1970,Z1970⟩,(R u119 (R Z2838 u115 115) 119),Z3823⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4763,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1385,Z5810,Z1385,Z1385⟩,⟨Z2209,(R (R Z7319 u18 18) u82 82),Z2209,Z2209⟩,Z3108⟩,⟨⟨Z522,Z5072,Z522,Z522⟩,⟨(R u32 Z1576 32),(R Z6077 u6 6),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2345,(R (R Z7550 u18 18) u82 82),Z2345,Z2345⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z724,Z5259,Z724,Z724⟩,⟨(R Z1843 u4 4),(R (R Z6400 u18 18) u82 82),(R Z1843 u4 4),(R Z1843 u4 4)⟩,(R u112 Z2484 112),Z3614⟩,⟨⟨Z1095,Z5597,Z1095,Z1095⟩,⟨(R u119 Z2013 119),Z6688,(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R u113 Z2927 113),Z3859⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4907,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1425 32),Z5858,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2240,(R (R Z7405 u18 18) u82 82),Z2240,Z2240⟩,Z3144⟩,⟨⟨(R Z562 u67 67),Z5133,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1629 32),(R (R Z6240 u18 18) u82 82),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2387 112),(R Z7697 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3395⟩,⟨⟨Z767,Z5303,Z767,Z767⟩,⟨Z1869,(R Z6512 u89 89),Z1869,Z1869⟩,(R (R Z2675 u114 114) u115 115),Z3663⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),Z5669,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u48 Z2045 48),(R (R (R Z6798 u4 4) u18 18) u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2984,Z3880⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4932,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1476,Z5922,Z1476,Z1476⟩,⟨(R u112 Z2275 112),(R (R (R (R Z7512 u18 18) u34 34) u82 82) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3179⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5164,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1649 96),Z6300,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2430 112),Z3455⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5376,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1923 u117 117),Z6577,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z2774,Z3758⟩,⟨⟨(R u32 Z1219 32),Z5705,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R (R Z6952 u6 6) u18 18) u82 82),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3026,Z4124⟩⟩⟩,⟨⟨⟨⟨Z184,Z4732,Z184,Z184⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5752,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2170,(R (R Z7094 u18 18) u82 82),Z2170,Z2170⟩,Z3078⟩,⟨⟨(R u10 Z471 10),Z5060,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u96 Z1546 96),(R Z6032 u6 6),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2329,(R (R Z7536 u18 18) u82 82),Z2329,Z2329⟩,Z3253⟩,⟨⟨(R u10 Z677 10),Z5221,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1770,(R (R Z6374 u18 18) u82 82),Z1770,Z1770⟩,(R u112 Z2472 112),Z3553⟩,⟨⟨(R Z1036 u82 82),Z5498,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1974,Z6648,Z1974,Z1974⟩,(R Z2861 u55 55),Z3830⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z4783,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1403,Z5815,Z1403,Z1403⟩,⟨Z2224,(R Z7346 u89 89),Z2224,Z2224⟩,Z3115⟩,⟨⟨Z539,Z5097,Z539,Z539⟩,⟨(R u32 Z1582 32),(R Z6092 u6 6),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),(R (R Z7558 u18 18) u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3326⟩,⟨⟨Z738,Z5263,Z738,Z738⟩,⟨Z1847,Z6420,Z1847,Z1847⟩,(R u113 Z2518 113),Z3618⟩,⟨⟨(R u85 Z1125 85),Z5635,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u119 Z2017 119),Z6712,(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R Z2942 u89 89),Z3863⟩⟩,⟨⟨⟨Z300,Z4913,Z300,Z300⟩,⟨(R u32 Z1432 32),Z5863,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2247 48),(R (R Z7410 u18 18) u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3153 u117 117)⟩,⟨⟨Z599,Z5139,Z599,Z599⟩,⟨(R u32 Z1634 32),Z6260,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2402 48),(R Z7741 u34 34),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3427⟩,⟨⟨Z772,Z5308,Z772,Z772⟩,⟨(R Z1892 u33 33),(R Z6532 u89 89),(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R Z2680 u114 114),Z3670⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),Z5679,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u112 Z2058 112),(R (R (R Z6804 u4 4) u18 18) u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z2993 u114 114),Z3884⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4936,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1491 u21 21),Z5946,(R Z1491 u21 21),(R Z1491 u21 21)⟩,⟨(R u112 Z2285 112),(R (R (R Z7516 u18 18) u82 82) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3184⟩,⟨⟨Z648,Z5178,Z648,Z648⟩,⟨(R u96 Z1653 96),Z6320,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2434 112),Z3465⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5405,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1946 u6 6) u34 34),Z6590,(R (R Z1946 u6 6) u34 34),(R (R Z1946 u6 6) u34 34)⟩,(R (R Z2781 u114 114) u117 117),Z3762⟩,⟨⟨(R u96 Z1235 96),Z5720,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2110,(R (R (R Z6957 u6 6) u18 18) u82 82),Z2110,Z2110⟩,Z3035,Z4164⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4736,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5784,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R Z2185 u74 74),(R (R (R Z7309 u18 18) u82 82) u89 89),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3087⟩,⟨⟨(R u10 Z475 10),Z5064,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u96 Z1556 96),(R (R (R Z6046 u6 6) u18 18) u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2334,(R (R Z7540 u18 18) u82 82),Z2334,Z2334⟩,Z3264⟩,⟨⟨Z705,Z5236,Z705,Z705⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6381 u18 18) u82 82),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u112 Z2476 112),Z3560⟩,⟨⟨(R Z1041 u82 82),Z5508,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1984,Z6668,Z1984,Z1984⟩,(R u119 Z2867 119),Z3847⟩⟩,⟨⟨⟨Z281,Z4854,Z281,Z281⟩,⟨(R Z1407 u89 89),Z5844,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2229,Z7363,Z2229,Z2229⟩,Z3125⟩,⟨⟨Z545,Z5104,Z545,Z545⟩,⟨(R u96 Z1602 96),Z6120,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2363 48),(R (R Z7565 u18 18) u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3335⟩,⟨⟨Z742,Z5267,Z742,Z742⟩,⟨Z1854,Z6432,Z1854,Z1854⟩,Z2646,Z3645⟩,⟨⟨Z1137,Z5649,Z1137,Z1137⟩,⟨(R u119 Z2022 119),(R (R (R Z6765 u4 4) u18 18) u82 82),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z2962,Z3869⟩⟩,⟨⟨⟨Z320,Z4920,Z320,Z320⟩,⟨(R u96 Z1446 96),Z5867,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2254 48),(R (R (R Z7491 u18 18) u34 34) u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3158⟩,⟨⟨(R Z613 u74 74),Z5143,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1640 32),Z6276,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2406 48),Z7780,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3434⟩,⟨⟨Z777,Z5353,Z777,Z777⟩,⟨Z1899,(R Z6544 u34 34),Z1899,Z1899⟩,Z2734,Z3701⟩,⟨⟨Z1191,Z5694,Z1191,Z1191⟩,⟨(R u112 Z2067 112),(R (R Z6841 u4 4) u34 34),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2999,Z3984⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u6 6),Z5001,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨Z1508,(R Z5972 u4 4),Z1508,Z1508⟩,⟨Z2305,(R (R (R Z7521 u18 18) u82 82) u89 89),Z2305,Z2305⟩,Z3208⟩,⟨⟨Z653,Z5184,Z653,Z653⟩,⟨(R u96 Z1657 96),Z6340,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u48 Z2456 48),Z3503⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5414,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1956,Z6604,Z1956,Z1956⟩,(R Z2786 u114 114),Z3767⟩,⟨⟨(R u96 Z1242 96),Z5738,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2119,(R (R Z7068 u18 18) u82 82),Z2119,Z2119⟩,Z3044,Z4212⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),Z4749,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1375,Z5788,Z1375,Z1375⟩,⟨Z2199,(R (R Z7313 u18 18) u82 82),Z2199,Z2199⟩,Z3103⟩,⟨⟨(R u10 (R u2 Z479 2) 10),Z5068,(R u10 (R u2 Z479 2) 10),(R u10 (R u2 Z479 2) 10)⟩,⟨(R u96 Z1561 96),(R (R Z6064 u6 6) u34 34),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2341,(R (R Z7545 u18 18) u82 82),Z2341,Z2341⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z719 u74 74),Z5253,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z6392 u18 18) u82 82),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u112 Z2480 112),Z3589⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5583,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z2004,Z6680,Z2004,Z2004⟩,Z2879,Z3855⟩⟩,⟨⟨⟨Z288,Z4900,Z288,Z288⟩,⟨Z1411,Z5850,Z1411,Z1411⟩,⟨Z2236,(R (R (R Z7401 u18 18) u34 34) u82 82),Z2236,Z2236⟩,Z3132⟩,⟨⟨Z554,Z5122,Z554,Z554⟩,⟨(R u96 Z1606 96),Z6158,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2377 112),(R (R Z7688 u34 34) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3385⟩,⟨⟨Z749,Z5287,Z749,Z749⟩,⟨Z1859,(R (R Z6496 u34 34) u89 89),Z1859,Z1859⟩,Z2671,Z3654⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5658,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u48 Z2038 48),(R (R (R Z6793 u4 4) u18 18) u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z2971 u50 50) u57 57),Z3876⟩⟩,⟨⟨⟨Z334,Z4924,Z334,Z334⟩,⟨(R u96 Z1456 96),Z5871,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),(R (R Z7496 u18 18) u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3166⟩,⟨⟨Z621,Z5147,Z621,Z621⟩,⟨(R u96 Z1645 96),Z6290,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2410 48),Z3446⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5362,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1918 u117 117),(R Z6564 u34 34),(R Z1918 u117 117),(R Z1918 u117 117)⟩,Z2750,Z3719⟩,⟨⟨(R u32 Z1209 32),Z5700,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2074 112),(R (R (R (R Z6948 u6 6) u18 18) u82 82) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3018,Z4088⟩⟩,⟨⟨⟨Z403,Z5050,Z403,Z403⟩,⟨(R u32 Z1521 32),(R Z6004 u4 4),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2311,(R (R (R Z7525 u18 18) u34 34) u82 82),Z2311,Z2311⟩,(R Z3232 u55 55)⟩,⟨⟨Z660,Z5189,Z660,Z660⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6360 u18 18) u82 82) u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u48 Z2461 48),Z3510⟩,⟨⟨(R (R Z1010 u4 4) u18 18),Z5453,(R (R Z1010 u4 4) u18 18),(R (R Z1010 u4 4) u18 18)⟩,⟨Z1962,Z6620,Z1962,Z1962⟩,(R u119 Z2833 119),Z3774⟩,⟨⟨Z1255,Z5744,Z1255,Z1255⟩,⟨Z2131,(R (R (R Z7085 u18 18) u34 34) u82 82),Z2131,Z2131⟩,(R Z3050 u115 115),Z4536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4712,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1311,Z5749,Z1311,Z1311⟩,⟨(R u10 Z2146 10),(R (R Z7090 u18 18) u82 82),(R u10 Z2146 10),(R u10 Z2146 10)⟩,Z3068⟩,⟨⟨(R u65 Z450 65),Z5057,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1533 32),(R Z6024 u4 4),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2319,(R (R Z7531 u18 18) u82 82),Z2319,Z2319⟩,(R u119 Z3248 119)⟩,⟨⟨Z669,Z5203,Z669,Z669⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z6369 u18 18) u82 82),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,(R u48 Z2468 48),Z3534⟩,⟨⟨Z1024,Z5487,Z1024,Z1024⟩,⟨Z1971,Z6636,Z1971,Z1971⟩,(R u119 (R (R Z2839 u115 115) u117 117) 119),Z3827⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4767,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1394,Z5811,Z1394,Z1394⟩,⟨Z2212,(R Z7321 u89 89),Z2212,Z2212⟩,Z3109⟩,⟨⟨Z531,Z5077,Z531,Z531⟩,⟨(R u32 Z1578 32),(R Z6081 u6 6),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2349 48),(R (R Z7551 u18 18) u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3320⟩,⟨⟨Z735,Z5260,Z735,Z735⟩,⟨(R (R Z1844 u4 4) u34 34),(R Z6408 u89 89),(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,(R u112 Z2485 112),Z3615⟩,⟨⟨(R (R Z1117 u18 18) u21 21),Z5601,(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨Z2014,Z6702,Z2014,Z2014⟩,(R u113 Z2930 113),Z3860⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4910,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1426 32),Z5859,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2241,(R (R Z7406 u18 18) u82 82),Z2241,Z2241⟩,Z3147⟩,⟨⟨(R Z563 u67 67),Z5135,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1630 32),Z6244,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2388 112),(R Z7699 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3397⟩,⟨⟨Z768,Z5304,Z768,Z768⟩,⟨Z1870,(R Z6516 u89 89),Z1870,Z1870⟩,(R (R Z2676 u114 114) u115 115),Z3665⟩,⟨⟨(R u119 Z1181 119),Z5671,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2047 48),(R (R (R Z6799 u4 4) u18 18) u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2985,Z3881⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4933,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1482,Z5926,Z1482,Z1482⟩,⟨(R u112 Z2279 112),(R (R (R Z7513 u18 18) u82 82) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3180⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5167,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1650 96),(R Z6308 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2431 112),Z3456⟩,⟨⟨Z936,Z5381,Z936,Z936⟩,⟨Z1924,Z6580,Z1924,Z1924⟩,Z2775,Z3759⟩,⟨⟨(R u32 Z1221 32),Z5706,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z6953 u6 6) u18 18) u82 82),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3029,Z4148⟩⟩⟩,⟨⟨⟨⟨Z185,Z4733,Z185,Z185⟩,⟨(R (R Z1355 u82 82) u89 89),Z5760,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2176,(R Z7134 u34 34),Z2176,Z2176⟩,Z3080⟩,⟨⟨(R u10 Z472 10),Z5061,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u96 Z1547 96),(R Z6040 u6 6),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2331,(R (R Z7537 u18 18) u82 82),Z2331,Z2331⟩,(R u119 Z3254 119)⟩,⟨⟨(R u10 Z678 10),Z5224,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6375 u18 18) u82 82),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u112 Z2473 112),Z3555⟩,⟨⟨(R Z1037 u82 82),Z5499,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1975,Z6652,Z1975,Z1975⟩,(R Z2864 u55 55),Z3831⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4795,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1404,Z5816,Z1404,Z1404⟩,⟨Z2225,(R Z7352 u89 89),Z2225,Z2225⟩,Z3119⟩,⟨⟨Z541,Z5100,Z541,Z541⟩,⟨(R u96 Z1599 96),(R Z6100 u6 6),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),(R (R Z7559 u18 18) u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3328⟩,⟨⟨Z739,Z5264,Z739,Z739⟩,⟨Z1848,Z6422,Z1848,Z1848⟩,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z3619⟩,⟨⟨(R u85 Z1129 85),Z5640,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2018,(R (R (R (R Z6717 u4 4) u6 6) u18 18) u82 82),Z2018,Z2018⟩,Z2946,Z3864⟩⟩,⟨⟨⟨Z308,Z4915,Z308,Z308⟩,⟨(R u96 Z1440 96),Z5864,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),(R Z7435 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3155 u117 117)⟩,⟨⟨Z600,Z5140,Z600,Z600⟩,⟨(R u32 Z1636 32),Z6264,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2403 48),(R Z7747 u34 34),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3428⟩,⟨⟨Z773,Z5309,Z773,Z773⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6537 u34 34),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R u49 Z2686 49),Z3672⟩,⟨⟨(R u85 Z1188 85),Z5687,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2061 112),(R (R (R Z6805 u4 4) u18 18) u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z2994 u114 114),Z3885⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u6 6),Z4965,(R (R Z375 u4 4) u6 6),(R (R Z375 u4 4) u6 6)⟩,⟨(R u85 Z1501 85),Z5950,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2286 112),(R (R (R Z7517 u18 18) u82 82) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3189⟩,⟨⟨Z650,Z5179,Z650,Z650⟩,⟨(R u96 Z1654 96),Z6324,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2435 112),Z3467⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5410,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1951,Z6592,Z1951,Z1951⟩,(R (R Z2782 u114 114) u117 117),Z3763⟩,⟨⟨(R u96 Z1236 96),Z5724,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2113,(R (R (R Z6958 u6 6) u18 18) u82 82),Z2113,Z2113⟩,Z3037,Z4168⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4738,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1359 u74 74) u82 82),Z5785,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R Z2188 u74 74),(R (R (R Z7310 u18 18) u34 34) u82 82),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3092⟩,⟨⟨(R u10 (R u2 Z476 2) 10),Z5065,(R u10 (R u2 Z476 2) 10),(R u10 (R u2 Z476 2) 10)⟩,⟨(R u96 Z1557 96),(R (R (R Z6048 u6 6) u18 18) u82 82),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2335,(R (R Z7541 u18 18) u82 82),Z2335,Z2335⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z706,Z5240,Z706,Z706⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6384 u18 18) u82 82),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u112 Z2477 112),Z3561⟩,⟨⟨(R u85 Z1070 85),Z5537,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1990,Z6670,Z1990,Z1990⟩,(R u119 Z2870 119),Z3848⟩⟩,⟨⟨⟨Z282,Z4875,Z282,Z282⟩,⟨(R Z1408 u89 89),Z5845,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2230,Z7381,Z2230,Z2230⟩,(R Z3127 u57 57)⟩,⟨⟨Z548,Z5110,Z548,Z548⟩,⟨(R u96 Z1603 96),Z6149,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2364 48),(R (R Z7566 u18 18) u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3337⟩,⟨⟨Z743,Z5272,Z743,Z743⟩,⟨Z1856,Z6440,Z1856,Z1856⟩,Z2647,Z3647⟩,⟨⟨Z1141,Z5650,Z1141,Z1141⟩,⟨(R u119 Z2023 119),(R Z6777 u4 4),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z2965,Z3873⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4921,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1450 96),Z5868,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),(R (R Z7492 u18 18) u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3163⟩,⟨⟨(R Z614 u74 74),Z5144,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1642 32),Z6282,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u48 Z2407 48),Z3436⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5357,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1901,(R Z6552 u34 34),Z1901,Z1901⟩,Z2736,Z3703⟩,⟨⟨(R u119 Z1192 119),Z5695,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2070 112),(R (R (R Z6887 u6 6) u18 18) u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3005,Z4024⟩⟩,⟨⟨⟨Z380,Z5007,Z380,Z380⟩,⟨(R u85 Z1512 85),(R (R (R Z5974 u4 4) u18 18) u82 82),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2306,(R (R (R Z7522 u18 18) u34 34) u82 82),Z2306,Z2306⟩,Z3210⟩,⟨⟨Z656,Z5185,Z656,Z656⟩,⟨(R u96 Z1658 96),Z6344,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u48 Z2457 48),Z3505⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5415,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1957,Z6606,Z1957,Z1957⟩,(R u119 Z2821 119),Z3769⟩,⟨⟨(R u96 Z1244 96),Z5739,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2121,(R Z7071 u89 89),Z2121,Z2121⟩,(R Z3046 u115 115),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z4750,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1376,Z5803,Z1376,Z1376⟩,⟨Z2203,(R (R Z7315 u18 18) u82 82),Z2203,Z2203⟩,Z3104⟩,⟨⟨Z512,Z5069,Z512,Z512⟩,⟨(R u32 Z1573 32),(R Z6065 u6 6),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2342,(R (R Z7546 u18 18) u82 82),Z2342,Z2342⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z720 u74 74),Z5255,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z6394 u18 18) u82 82),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u112 Z2481 112),Z3591⟩,⟨⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z5591,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨(R u119 Z2006 119),Z6682,(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z2892,Z3856⟩⟩,⟨⟨⟨Z289,Z4903,Z289,Z289⟩,⟨(R Z1412 u89 89),Z5852,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2237,(R (R Z7402 u18 18) u82 82),Z2237,Z2237⟩,Z3135⟩,⟨⟨Z557,Z5124,Z557,Z557⟩,⟨(R u96 Z1608 96),Z6160,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2378 112),(R (R Z7689 u34 34) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3392⟩,⟨⟨Z761,Z5293,Z761,Z761⟩,⟨Z1860,(R Z6500 u89 89),Z1860,Z1860⟩,Z2672,Z3656⟩,⟨⟨(R Z1173 u55 55),Z5660,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2039 48),(R (R (R (R Z6795 u4 4) u18 18) u82 82) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2978,Z3877⟩⟩,⟨⟨⟨Z335,Z4926,Z335,Z335⟩,⟨(R u96 Z1457 96),Z5872,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),(R (R Z7498 u18 18) u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3167⟩,⟨⟨Z622,Z5152,Z622,Z622⟩,⟨(R u96 Z1646 96),Z6292,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u48 Z2411 48),Z3447⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5368,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1919,(R Z6568 u34 34),Z1919,Z1919⟩,Z2754,Z3724⟩,⟨⟨(R u32 Z1210 32),Z5702,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2076 112),(R (R (R (R Z6949 u6 6) u18 18) u34 34) u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z3021 u51 51) u57 57),Z4092⟩⟩,⟨⟨⟨Z404,Z5052,Z404,Z404⟩,⟨(R u32 Z1522 32),(R Z6008 u4 4),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2312,(R (R (R Z7526 u18 18) u34 34) u82 82),Z2312,Z2312⟩,(R Z3233 u55 55)⟩,⟨⟨Z665,Z5190,Z665,Z665⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6361 u18 18) u34 34) u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u48 Z2462 48),Z3515⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z5459,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨Z1966,Z6624,Z1966,Z1966⟩,(R u119 (R (R Z2834 u115 115) u117 117) 119),Z3794⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5745,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2133,(R (R Z7086 u18 18) u82 82),Z2133,Z2133⟩,(R Z3051 u115 115),Z4620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1314,Z5750,Z1314,Z1314⟩,⟨Z2164,(R (R Z7092 u18 18) u82 82),Z2164,Z2164⟩,Z3075⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5058,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1534 32),(R Z6026 u4 4),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2326,(R (R Z7532 u18 18) u82 82),Z2326,Z2326⟩,(R u119 Z3251 119)⟩,⟨⟨Z670,Z5211,Z670,Z670⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z6371 u18 18) u82 82),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R u48 Z2469 48),Z3540⟩,⟨⟨Z1025,Z5493,Z1025,Z1025⟩,⟨Z1972,Z6642,Z1972,Z1972⟩,Z2840,Z3828⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z4773,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1395,Z5813,Z1395,Z1395⟩,⟨Z2217,Z7325,Z2217,Z2217⟩,Z3113⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5083,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),(R Z6084 u6 6),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2350 48),(R (R Z7552 u18 18) u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3322⟩,⟨⟨Z736,Z5261,Z736,Z736⟩,⟨Z1845,Z6416,Z1845,Z1845⟩,(R u112 Z2487 112),Z3616⟩,⟨⟨(R (R Z1119 u6 6) u21 21),Z5603,(R (R Z1119 u6 6) u21 21),(R (R Z1119 u6 6) u21 21)⟩,⟨(R u119 Z2015 119),Z6704,(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R u113 Z2933 113),Z3861⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4911,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1430 32),Z5860,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2242,(R (R Z7408 u18 18) u82 82),Z2242,Z2242⟩,Z3150⟩,⟨⟨(R Z564 u67 67),Z5137,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1631 32),(R Z6252 u89 89),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2389 112),(R Z7704 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3399⟩,⟨⟨Z770,Z5305,Z770,Z770⟩,⟨Z1871,(R Z6524 u89 89),Z1871,Z1871⟩,(R (R Z2677 u114 114) u115 115),Z3666⟩,⟨⟨(R u85 Z1185 85),Z5674,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2048 48),(R (R (R Z6801 u4 4) u18 18) u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2988,Z3882⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4934,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1485,Z5930,Z1485,Z1485⟩,⟨(R u112 Z2280 112),(R (R (R Z7514 u18 18) u82 82) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3181⟩,⟨⟨Z645,Z5173,Z645,Z645⟩,⟨(R u96 Z1651 96),(R Z6312 u34 34),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2432 112),Z3460⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5389,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1927,Z6581,Z1927,Z1927⟩,Z2776,Z3760⟩,⟨⟨(R u96 Z1229 96),Z5707,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z6954 u6 6) u18 18) u82 82),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3031,Z4152⟩⟩⟩,⟨⟨⟨⟨Z186,Z4734,Z186,Z186⟩,⟨(R (R Z1356 u74 74) u89 89),Z5775,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2179,(R (R Z7293 u18 18) u82 82),Z2179,Z2179⟩,Z3081⟩,⟨⟨(R u10 (R u2 Z473 2) 10),Z5062,(R u10 (R u2 Z473 2) 10),(R u10 (R u2 Z473 2) 10)⟩,⟨(R u96 Z1548 96),(R Z6042 u6 6),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2332,(R (R Z7538 u18 18) u82 82),Z2332,Z2332⟩,(R u119 Z3255 119)⟩,⟨⟨(R u10 Z690 10),Z5230,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z6376 u18 18) u82 82),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u112 Z2474 112),Z3557⟩,⟨⟨(R Z1038 u82 82),Z5505,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1976,Z6656,Z1976,Z1976⟩,(R Z2865 u55 55),Z3832⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z4812,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨Z1405,Z5834,Z1405,Z1405⟩,⟨Z2226,(R Z7353 u34 34),Z2226,Z2226⟩,Z3120⟩,⟨⟨Z542,Z5101,Z542,Z542⟩,⟨(R u96 Z1600 96),Z6112,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2361 48),(R (R Z7560 u18 18) u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3331⟩,⟨⟨Z740,Z5265,Z740,Z740⟩,⟨Z1852,Z6424,Z1852,Z1852⟩,Z2628,Z3620⟩,⟨⟨(R u85 Z1130 85),Z5643,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u119 Z2019 119),(R (R (R Z6721 u4 4) u6 6) u34 34),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z2958,Z3866⟩⟩,⟨⟨⟨Z309,Z4916,Z309,Z309⟩,⟨(R u96 Z1444 96),Z5865,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2249 48),(R Z7443 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3156 u117 117)⟩,⟨⟨Z611,Z5141,Z611,Z611⟩,⟨(R u32 Z1637 32),Z6268,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2404 48),(R Z7753 u34 34),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3430⟩,⟨⟨Z774,Z5311,Z774,Z774⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6540 u34 34),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u49 Z2687 49),Z3686⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),Z5690,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u112 Z2064 112),(R (R Z6807 u4 4) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z2997 u114 114),Z3886⟩⟩,⟨⟨⟨(R Z377 u6 6),Z4984,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1502,Z5951,Z1502,Z1502⟩,⟨(R u112 Z2287 112),(R (R (R Z7519 u18 18) u82 82) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3190⟩,⟨⟨Z651,Z5182,Z651,Z651⟩,⟨(R u96 Z1655 96),Z6328,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2436 112),Z3500⟩,⟨⟨Z967,Z5411,Z967,Z967⟩,⟨Z1954,Z6596,Z1954,Z1954⟩,(R (R Z2783 u114 114) u117 117),Z3764⟩,⟨⟨(R u96 Z1238 96),Z5727,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2115,(R (R Z6993 u6 6) u34 34),Z2115,Z2115⟩,Z3038,Z4172⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4747,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1360,Z5786,Z1360,Z1360⟩,⟨Z2189,(R (R Z7311 u18 18) u82 82),Z2189,Z2189⟩,Z3099⟩,⟨⟨(R u10 (R u2 Z477 2) 10),Z5066,(R u10 (R u2 Z477 2) 10),(R u10 (R u2 Z477 2) 10)⟩,⟨(R u96 Z1559 96),(R (R Z6060 u6 6) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2338,(R (R Z7543 u18 18) u82 82),Z2338,Z2338⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z707,Z5242,Z707,Z707⟩,⟨Z1796,(R (R Z6389 u18 18) u82 82),Z1796,Z1796⟩,(R u112 Z2478 112),Z3572⟩,⟨⟨(R u85 Z1071 85),Z5540,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1995,Z6672,Z1995,Z1995⟩,(R u119 Z2872 119),Z3852⟩⟩,⟨⟨⟨Z283,Z4888,Z283,Z283⟩,⟨(R Z1409 u89 89),Z5846,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2231,(R (R Z7398 u18 18) u82 82),Z2231,Z2231⟩,(R Z3130 u57 57)⟩,⟨⟨Z550,Z5116,Z550,Z550⟩,⟨(R u96 Z1604 96),Z6150,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2375 112),(R (R Z7578 u34 34) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3339⟩,⟨⟨Z747,Z5276,Z747,Z747⟩,⟨Z1857,Z6444,Z1857,Z1857⟩,Z2648,Z3649⟩,⟨⟨(R Z1147 u82 82),Z5651,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z2025,(R (R (R Z6779 u4 4) u18 18) u82 82),Z2025,Z2025⟩,(R (R Z2968 u50 50) u57 57),Z3874⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4922,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1451 96),Z5869,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2259 48),(R (R Z7493 u18 18) u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3164⟩,⟨⟨(R Z617 u74 74),Z5145,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1643 96),Z6284,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2408 48),Z3439⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5359,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1906,(R Z6558 u34 34),Z1906,Z1906⟩,Z2748,Z3704⟩,⟨⟨(R u119 Z1193 119),Z5696,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2071 112),(R (R (R Z6918 u6 6) u18 18) u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3006,Z4052⟩⟩,⟨⟨⟨Z391,Z5028,Z391,Z391⟩,⟨(R Z1515 u89 89),(R (R Z5990 u4 4) u34 34),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2307,(R (R (R Z7523 u18 18) u34 34) u82 82),Z2307,Z2307⟩,Z3211⟩,⟨⟨Z657,Z5186,Z657,Z657⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6348,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u48 Z2458 48),Z3506⟩,⟨⟨Z989,Z5416,Z989,Z989⟩,⟨Z1959,Z6609,Z1959,Z1959⟩,(R u119 Z2822 119),Z3771⟩,⟨⟨(R u96 Z1245 96),Z5740,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2125,(R (R Z7082 u18 18) u82 82),Z2125,Z2125⟩,(R Z3047 u115 115),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),Z4751,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1380,Z5806,Z1380,Z1380⟩,⟨Z2204,(R (R Z7317 u18 18) u82 82),Z2204,Z2204⟩,Z3105⟩,⟨⟨Z518,Z5070,Z518,Z518⟩,⟨(R u32 Z1574 32),(R Z6074 u6 6),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2343,(R (R Z7547 u18 18) u82 82),Z2343,Z2343⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z721,Z5257,Z721,Z721⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6396 u18 18) u82 82),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R u112 Z2482 112),Z3594⟩,⟨⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z5592,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨Z2007,Z6684,Z2007,Z2007⟩,(R u113 Z2921 113),Z3857⟩⟩,⟨⟨⟨Z293,Z4904,Z293,Z293⟩,⟨(R u32 Z1419 32),Z5853,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2238,(R (R Z7403 u18 18) u82 82),Z2238,Z2238⟩,Z3138⟩,⟨⟨(R Z559 u67 67),Z5126,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1627 32),Z6162,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2385 112),(R (R Z7691 u34 34) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3393⟩,⟨⟨Z764,Z5297,Z764,Z764⟩,⟨Z1865,(R Z6504 u89 89),Z1865,Z1865⟩,Z2673,Z3658⟩,⟨⟨(R u85 Z1175 85),Z5661,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2041 48),(R (R (R (R Z6796 u4 4) u18 18) u34 34) u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2979,Z3878⟩⟩,⟨⟨⟨Z336,Z4928,Z336,Z336⟩,⟨(R u96 Z1458 96),Z5883,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),(R (R Z7499 u18 18) u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3175⟩,⟨⟨Z628,Z5156,Z628,Z628⟩,⟨(R u96 Z1647 96),(R (R Z6294 u18 18) u82 82),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2428 112),Z3449⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5371,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1920 u117 117),Z6574,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R Z2755 u50 50),Z3735⟩,⟨⟨(R u32 Z1215 32),Z5703,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2083,(R (R (R Z6950 u6 6) u18 18) u82 82),Z2083,Z2083⟩,(R (R Z3023 u51 51) u57 57),Z4104⟩⟩,⟨⟨⟨Z405,Z5053,Z405,Z405⟩,⟨(R u32 Z1523 32),(R Z6012 u4 4),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2313,(R (R (R Z7528 u18 18) u34 34) u82 82),Z2313,Z2313⟩,Z3234⟩,⟨⟨Z666,Z5191,Z666,Z666⟩,⟨Z1749,(R (R (R Z6362 u18 18) u34 34) u82 82),Z1749,Z1749⟩,(R u48 Z2464 48),Z3528⟩,⟨⟨Z1021,Z5472,Z1021,Z1021⟩,⟨Z1967,Z6626,Z1967,Z1967⟩,(R u119 (R (R Z2835 u115 115) u117 117) 119),Z3810⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5746,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2134,(R (R Z7087 u18 18) u82 82),Z2134,Z2134⟩,Z3054,Z4660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z4720,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R u10 Z1317 10),Z5751,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨Z2167,(R (R Z7093 u18 18) u82 82),Z2167,Z2167⟩,Z3077⟩,⟨⟨(R u10 (R u2 Z470 2) 10),Z5059,(R u10 (R u2 Z470 2) 10),(R u10 (R u2 Z470 2) 10)⟩,⟨(R u32 Z1535 32),(R Z6028 u4 4),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2327,(R (R Z7534 u18 18) u82 82),Z2327,Z2327⟩,(R u119 Z3252 119)⟩,⟨⟨Z671,Z5217,Z671,Z671⟩,⟨Z1765,(R (R Z6373 u18 18) u82 82),Z1765,Z1765⟩,(R u48 Z2471 48),Z3542⟩,⟨⟨Z1035,Z5496,Z1035,Z1035⟩,⟨Z1973,Z6644,Z1973,Z1973⟩,Z2856,Z3829⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4779,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1396,Z5814,Z1396,Z1396⟩,⟨Z2219,(R Z7345 u89 89),Z2219,Z2219⟩,Z3114⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5091,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1581 32),(R Z6090 u6 6),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2351 48),(R (R Z7556 u18 18) u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3324⟩,⟨⟨Z737,Z5262,Z737,Z737⟩,⟨Z1846,Z6418,Z1846,Z1846⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3617⟩,⟨⟨(R u85 Z1124 85),Z5624,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2016,Z6708,Z2016,Z2016⟩,(R u113 Z2936 113),Z3862⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4912,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1431 32),Z5862,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2243 48),(R (R Z7409 u18 18) u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3152 u117 117)⟩,⟨⟨(R Z590 u4 4),Z5138,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1633 32),(R Z6256 u34 34),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2390 112),(R Z7716 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3424⟩,⟨⟨Z771,Z5306,Z771,Z771⟩,⟨Z1873,(R Z6528 u89 89),Z1873,Z1873⟩,(R (R Z2678 u114 114) u115 115),Z3668⟩,⟨⟨(R u85 Z1186 85),Z5677,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2050 48),(R (R (R Z6803 u4 4) u18 18) u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2991,Z3883⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4935,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R Z1490 u21 21),Z5943,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2281 112),(R (R (R Z7515 u18 18) u82 82) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3182⟩,⟨⟨Z647,Z5177,Z647,Z647⟩,⟨(R u96 Z1652 96),Z6316,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2433 112),Z3462⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5404,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1932,Z6582,Z1932,Z1932⟩,Z2780,Z3761⟩,⟨⟨(R u96 Z1232 96),Z5712,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z6956 u6 6) u18 18) u82 82),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3032,Z4160⟩⟩⟩,⟨⟨⟨⟨Z187,Z4735,Z187,Z187⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5776,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R Z2184 u74 74),(R (R Z7307 u18 18) u82 82),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3082⟩,⟨⟨(R u10 (R u2 Z474 2) 10),Z5063,(R u10 (R u2 Z474 2) 10),(R u10 (R u2 Z474 2) 10)⟩,⟨(R u96 Z1549 96),(R Z6044 u6 6),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2333,(R (R Z7539 u18 18) u82 82),Z2333,Z2333⟩,Z3260⟩,⟨⟨(R Z695 u6 6),Z5235,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6380 u18 18) u82 82),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u112 Z2475 112),Z3559⟩,⟨⟨(R Z1039 u82 82),Z5507,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1977,Z6664,Z1977,Z1977⟩,Z2866,Z3842⟩⟩,⟨⟨⟨Z277,Z4848,Z277,Z277⟩,⟨Z1406,Z5837,Z1406,Z1406⟩,⟨Z2228,(R Z7360 u34 34),Z2228,Z2228⟩,Z3121⟩,⟨⟨Z544,Z5103,Z544,Z544⟩,⟨(R u96 Z1601 96),(R (R Z6113 u18 18) u82 82),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2362 48),(R (R Z7564 u18 18) u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3333⟩,⟨⟨Z741,Z5266,Z741,Z741⟩,⟨Z1853,Z6428,Z1853,Z1853⟩,Z2645,Z3644⟩,⟨⟨(R u85 Z1131 85),Z5644,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u119 Z2020 119),(R (R (R Z6734 u4 4) u18 18) u82 82),(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z2959,Z3868⟩⟩,⟨⟨⟨Z310,Z4918,Z310,Z310⟩,⟨(R u96 Z1445 96),Z5866,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2253 48),(R (R (R Z7490 u18 18) u82 82) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3157 u117 117)⟩,⟨⟨(R Z612 u74 74),Z5142,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1639 32),Z6274,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2405 48),(R Z7766 u34 34),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3433⟩,⟨⟨Z775,Z5312,Z775,Z775⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6542 u34 34),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u49 Z2698 49),Z3699⟩,⟨⟨(R u119 (R u85 Z1190 85) 119),Z5692,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u112 Z2065 112),(R (R Z6833 u4 4) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z2998 u114 114),Z3976⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4999,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u85 Z1507 85),(R (R Z5956 u4 4) u6 6),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2295,(R (R (R Z7520 u18 18) u82 82) u89 89),Z2295,Z2295⟩,Z3207⟩,⟨⟨Z652,Z5183,Z652,Z652⟩,⟨(R u96 Z1656 96),Z6338,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2437 112),Z3501⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5413,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1955,Z6600,Z1955,Z1955⟩,(R (R Z2785 u114 114) u117 117),Z3765⟩,⟨⟨(R u96 Z1241 96),Z5733,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2116,(R (R Z7054 u18 18) u82 82),Z2116,Z2116⟩,Z3041,Z4184⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4748,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1374,Z5787,Z1374,Z1374⟩,⟨Z2193,(R (R Z7312 u18 18) u82 82),Z2193,Z2193⟩,Z3101⟩,⟨⟨(R u10 Z478 10),Z5067,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u96 Z1560 96),(R (R Z6062 u6 6) u34 34),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2339,(R (R Z7544 u18 18) u82 82),Z2339,Z2339⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z718 u74 74),Z5247,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1812 u115 115),(R (R Z6390 u18 18) u82 82),(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R u112 Z2479 112),Z3579⟩,⟨⟨(R u85 Z1082 85),Z5541,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨(R Z2001 u55 55),Z6678,(R Z2001 u55 55),(R Z2001 u55 55)⟩,(R u119 Z2873 119),Z3854⟩⟩,⟨⟨⟨Z287,Z4893,Z287,Z287⟩,⟨(R Z1410 u89 89),Z5849,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2235,(R (R (R Z7400 u18 18) u82 82) u89 89),Z2235,Z2235⟩,(R Z3131 u57 57)⟩,⟨⟨Z551,Z5120,Z551,Z551⟩,⟨(R u96 Z1605 96),Z6152,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2376 112),(R Z7579 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3341⟩,⟨⟨Z748,Z5280,Z748,Z748⟩,⟨Z1858,Z6448,Z1858,Z1858⟩,(R (R Z2652 u50 50) u51 51),Z3651⟩,⟨⟨Z1148,Z5652,Z1148,Z1148⟩,⟨(R u48 Z2035 48),(R (R Z6782 u4 4) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z2970 u50 50) u57 57),Z3875⟩⟩,⟨⟨⟨Z329,Z4923,Z329,Z329⟩,⟨(R u96 Z1452 96),Z5870,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2260 48),(R (R Z7494 u18 18) u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3165⟩,⟨⟨Z618,Z5146,Z618,Z618⟩,⟨(R u96 Z1644 96),Z6288,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u48 Z2409 48),Z3445⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5360,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1912,(R Z6560 u34 34),Z1912,Z1912⟩,Z2749,Z3706⟩,⟨⟨(R u119 Z1194 119),Z5697,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2073 112),(R (R (R Z6946 u6 6) u18 18) u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3009,Z4056⟩⟩,⟨⟨⟨Z401,Z5046,Z401,Z401⟩,⟨(R u32 Z1520 32),(R Z6002 u4 4),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2310,(R (R (R Z7524 u18 18) u34 34) u82 82),Z2310,Z2310⟩,Z3224⟩,⟨⟨Z658,Z5188,Z658,Z658⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6358 u18 18) u82 82) u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u48 Z2460 48),Z3509⟩,⟨⟨Z996,Z5417,Z996,Z996⟩,⟨Z1960,Z6612,Z1960,Z1960⟩,(R u119 Z2823 119),Z3773⟩,⟨⟨(R u96 Z1247 96),Z5743,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2130,(R (R (R Z7084 u18 18) u82 82) u89 89),Z2130,Z2130⟩,(R Z3049 u115 115),Z4512⟩⟩⟩,⟨⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z4757,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨Z1383,Z5807,Z1383,Z1383⟩,⟨Z2205,(R (R Z7318 u18 18) u82 82),Z2205,Z2205⟩,Z3107⟩,⟨⟨Z519,Z5071,Z519,Z519⟩,⟨(R u32 Z1575 32),(R Z6076 u6 6),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2344,(R (R Z7549 u18 18) u82 82),Z2344,Z2344⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z723 u74 74),Z5258,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1818,(R (R Z6397 u18 18) u82 82),Z1818,Z1818⟩,(R u112 Z2483 112),Z3613⟩,⟨⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z5595,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨(R u119 Z2009 119),Z6686,(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R u113 Z2924 113),Z3858⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4905,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1420 32),Z5857,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2239,(R (R Z7404 u18 18) u82 82),Z2239,Z2239⟩,Z3141⟩,⟨⟨(R Z560 u67 67),Z5127,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1628 32),Z6166,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2386 112),(R (R Z7696 u34 34) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3394⟩,⟨⟨Z765,Z5298,Z765,Z765⟩,⟨Z1866,(R Z6508 u89 89),Z1866,Z1866⟩,Z2674,Z3660⟩,⟨⟨(R u85 Z1177 85),Z5668,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2044 48),(R (R (R Z6797 u4 4) u18 18) u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2982,Z3879⟩⟩,⟨⟨⟨Z346,Z4929,Z346,Z346⟩,⟨Z1466,(R Z5914 u34 34),Z1466,Z1466⟩,⟨(R u112 Z2274 112),(R (R Z7500 u18 18) u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3176⟩,⟨⟨Z634,Z5160,Z634,Z634⟩,⟨(R u96 Z1648 96),Z6298,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2429 112),Z3452⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5372,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1922 u117 117),Z6576,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R Z2756 u50 50),Z3756⟩,⟨⟨(R u32 Z1218 32),Z5704,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2084,(R (R (R Z6951 u6 6) u18 18) u82 82),Z2084,Z2084⟩,(R (R Z3025 u51 51) u57 57),Z4116⟩⟩,⟨⟨⟨(R u65 Z443 65),Z5055,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1531 32),(R Z6018 u4 4),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2314,(R (R (R Z7529 u18 18) u34 34) u82 82),Z2314,Z2314⟩,(R Z3235 u55 55)⟩,⟨⟨Z667,Z5192,Z667,Z667⟩,⟨(R Z1759 u114 114),(R (R (R Z6364 u18 18) u34 34) u82 82),(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u48 Z2466 48),Z3530⟩,⟨⟨Z1022,Z5478,Z1022,Z1022⟩,⟨Z1969,Z6628,Z1969,Z1969⟩,(R u119 (R (R Z2836 u115 115) u117 117) 119),Z3813⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5747,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2135,(R (R Z7088 u18 18) u82 82),Z2135,Z2135⟩,Z3055,Z4668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24662 ok24662)
