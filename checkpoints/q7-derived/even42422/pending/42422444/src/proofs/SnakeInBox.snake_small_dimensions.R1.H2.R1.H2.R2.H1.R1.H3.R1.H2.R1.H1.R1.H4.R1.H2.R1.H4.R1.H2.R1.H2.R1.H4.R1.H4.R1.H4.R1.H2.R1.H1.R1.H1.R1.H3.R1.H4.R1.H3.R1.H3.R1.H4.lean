import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s21879 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9298140893534214635566) (lf 1138821) (lf 1138821)) (node (lf 12416639155) (lf 76972793561100) (lf 12416639155) (lf 12416639155)) (node (lf 16980353237) (lf 7748542329347709157414) (lf 16980353237) (lf 16980353237)) (lf 3162451)) (node (node (lf 927837191354318991) (lf 9298276025712291807322) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4228243487) (lf 747675606019506190) (lf 4228243487) (lf 4228243487)) (node (lf 16980517037) (lf 9224480033421971603530) (lf 16980517037) (lf 16980517037)) (lf 6862891436130552741904)) (node (node (lf 15944730714125) (lf 747682203089248282) (lf 15944730714125) (lf 15944730714125)) (node (lf 42336231399437) (lf 1071938082556903444) (lf 42336231399437) (lf 42336231399437)) (lf 68727731871803) (lf 7600842270470639566876)) (node (node (lf 163834346455084) (lf 141303216980036) (lf 163834346455084) (lf 163834346455084)) (node (lf 118761551708308) (lf 909811794909413402) (lf 118761551708308) (lf 118761551708308)) (lf 3424537) (lf 9372080983420424912926))) (node (node (node (lf 109962438312068) (lf 9371900852629469298742) (lf 109962438312068) (lf 109962438312068)) (node (lf 12416639157) (lf 8781451896792614846476) (lf 12416639157) (lf 12416639157)) (node (lf 14967038159) (lf 97863514751026) (lf 14967038159) (lf 14967038159)) (lf 3195235)) (node (node (lf 46732801187861) (lf 909815644810723340) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564861) (lf 747675611254013966) (lf 1564861) (lf 1564861)) (lf 132507191861423) (lf 6862999522521609830416)) (node (node (lf 8117414157133615939724) (lf 1107974029354909722) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16040730831) (lf 1125981278890917908) (lf 16040730831) (lf 16040730831)) (lf 16980599005) (lf 7822338307344378200092)) (node (node (lf 4228243471) (lf 1157555960211685458) (lf 4228243471) (lf 4228243471)) (node (lf 8120901719) (lf 91266444738596) (lf 8120901719) (lf 8120901719)) (lf 3227941) (lf 9371864816135868874792))) (node (node (node (lf 1207006484530167821) (lf 9371927876426256826426) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 67623924949019) (lf 945832894541742092) (lf 67623924949019) (lf 67623924949019)) (node (lf 1827033) (lf 9224443991430813040690) (lf 1827033) (lf 1827033)) (lf 3506545)) (node (node (lf 14429708441) (lf 141296774184974) (lf 14429708441) (lf 14429708441)) (node (lf 46734412161093) (lf 1125977980356034574) (lf 46734412161093) (lf 46734412161093)) (lf 1675407239156768852) (lf 8043483061248158040088)) (node (node (lf 270361) (lf 141304022384676) (lf 270361) (lf 270361)) (node (lf 5436416017) (lf 801725399423025178) (lf 5436416017) (lf 5436416017)) (lf 1056895) (lf 8043555122140730982430)) (node (node (lf 11879702697) (lf 5682236762817187397644) (lf 11879702697) (lf 11879702697)) (node (lf 67626072694811) (lf 130849266237476) (lf 67626072694811) (lf 67626072694811)) (lf 3195187) (lf 9371729710346070769708))) (node (node (node (lf 1171471) (lf 9371900864724097204300) (lf 1171471) (lf 1171471)) (node (lf 4094074909) (lf 7748299121773691174926) (lf 4094074909) (lf 4094074909)) (node (lf 66528037642281) (lf 137447141703748) (lf 66528037642281) (lf 66528037642281)) (lf 3309947)) (node (node (lf 32437673631771) (lf 1157516373631746068) (lf 32437673631771) (lf 32437673631771)) (node (lf 1777865) (lf 1071934784425279502) (lf 1777865) (lf 1777865)) (lf 139654621749430) (lf 7526983236581629083676)) (node (node (lf 100617059377319) (lf 909824992068845618) (lf 100617059377319) (lf 100617059377319)) (node (lf 14363033811) (lf 9076545766473557393434) (lf 14363033811) (lf 14363033811)) (lf 3383707) (lf 9150422816960100646942)) (node (node (lf 1482805) (lf 7748299120674179547148) (lf 1482805) (lf 1482805)) (node (lf 8191345281055680184474) (lf 7785480228) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3178821) (lf 9297996778346138517550)))) (node (node (node (node (lf 10000375941) (lf 9298276001523035996206) (lf 10000375941) (lf 10000375941)) (node (lf 135801968418983) (lf 6567788564747913576460) (lf 135801968418983) (lf 135801968418983)) (node (lf 6376087639) (lf 9076707902657212792870) (lf 6376087639) (lf 6376087639)) (lf 3293523)) (node (node (lf 44531361898509) (lf 9372081032898448162936) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819325103) (lf 945833992576598030) (lf 12819325103) (lf 12819325103)) (node (lf 1679533) (lf 1071972167820623954) (lf 1679533) (lf 1679533)) (lf 6346391609265000529936)) (node (node (lf 51129237069837) (lf 801729254693158938) (lf 51129237069837) (lf 51129237069837)) (node (lf 14027432139) (lf 6567788569145960087572) (lf 14027432139) (lf 14027432139)) (lf 140204578660539) (lf 7822230220953321111580)) (node (node (lf 3288703013) (lf 141304022384708) (lf 3288703013) (lf 3288703013)) (node (lf 14564384979) (lf 945840591928442906) (lf 14564384979) (lf 14564384979)) (lf 3277083) (lf 7895990182247599030312))) (node (node (node (lf 13624254603) (lf 9372062982216054931510) (lf 13624254603) (lf 13624254603)) (node (lf 16711622837) (lf 909804095509397516) (lf 16711622837) (lf 16711622837)) (node (lf 14966972575) (lf 909824988243640370) (lf 14966972575) (lf 14966972575)) (lf 3342691)) (node (node (lf 99516071190661) (lf 1157555955514064908) (lf 99516071190661) (lf 99516071190661)) (node (lf 2105535) (lf 7453286324582622838798) (lf 2105535) (lf 2105535)) (lf 131957436039342) (lf 9297996761853464100880)) (node (node (lf 52228882915343) (lf 97867339808804) (lf 52228882915343) (lf 52228882915343)) (node (lf 13893197967) (lf 909808496374530068) (lf 13893197967) (lf 13893197967)) (lf 69827243729007) (lf 7822347314543632957468)) (node (node (lf 131404458746023) (lf 141303216980072) (lf 131404458746023) (lf 131404458746023)) (node (lf 5973286937) (lf 1125991174495322148) (lf 5973286937) (lf 5973286937)) (lf 3162407) (lf 9298113868637915480104))) (node (node (node (lf 112711552835723) (lf 9372062984415078187066) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015911276699) (lf 9224317869750525509644) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810649) (lf 111058459639876) (lf 1810649) (lf 1810649)) (lf 3309941)) (node (node (lf 14362591384) (lf 945833995731091470) (lf 14362591384) (lf 14362591384)) (node (lf 178126521466949) (lf 909805197839646734) (lf 178126521466949) (lf 178126521466949)) (lf 2023543) (lf 6862972505321892069400)) (node (node (lf 1319065) (lf 909818394999078950) (lf 1319065) (lf 1319065)) (node (lf 16174948559) (lf 84669374955546) (lf 16174948559) (lf 16174948559)) (lf 2105599) (lf 9297942726354516951070)) (node (node (lf 11879653521) (lf 7453124193896525578252) (lf 11879653521) (lf 11879653521)) (node (lf 138003542139091) (lf 945866977925742628) (lf 138003542139091) (lf 138003542139091)) (lf 3326259) (lf 9150503889449974857772))) (node (node (node (lf 43433863553039) (lf 9298140911126400680014) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107741) (lf 9224038647673139658766) (lf 8389107741) (lf 8389107741)) (node (lf 1621361844068098088) (lf 945866980207509578) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3416479)) (node (node (lf 1270046982769180699) (lf 909808497246945300) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1486246157188956235) (lf 693635708891643924) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 2039929) (lf 8855148809891132719132)) (node (node (lf 12215238823) (lf 1157540564901183538) (lf 12215238823) (lf 12215238823)) (node (lf 64327403610195) (lf 801725403047018522) (lf 64327403610195) (lf 64327403610195)) (lf 3326221) (lf 7600977379558972555294)) (node (node (lf 64324987297813) (lf 693631310845132812) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241869901) (lf 801731997700866086) (lf 6241869901) (lf 6241869901)) (lf 3293509) (lf 8043708253324154880046)))) (node (node (node (node (lf 11342651525) (lf 8043618184630142189620) (lf 11342651525) (lf 11342651525)) (node (lf 9076653869361651925158) (lf 747674510937079820) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523604055) (lf 945847188998209574) (lf 8523604055) (lf 8523604055)) (lf 3375457)) (node (node (lf 9731956877) (lf 17247928353) (lf 9731956877) (lf 9731956877)) (node (lf 12819292319) (lf 1107963581577854990) (lf 12819292319) (lf 12819292319)) (lf 69826572574827) (lf 6420241635954756255760)) (node (node (lf 86322065875085) (lf 1157536165243994138) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758980237) (lf 8781397857995132813332) (lf 13758980237) (lf 13758980237)) (lf 138555311210682) (lf 7527109337371195686940)) (node (node (lf 11879686285) (lf 1071967769371164705) (lf 11879686285) (lf 11879686285)) (node (lf 14967038163) (lf 84670180818970) (lf 14967038163) (lf 14967038163)) (lf 3391773) (lf 9297942731852075089960))) (node (node (node (lf 909811796654784651) (lf 9371864826031473524794) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 1531963) (lf 76973599129612) (lf 1531963) (lf 1531963)) (node (lf 778321) (lf 945853785262669874) (lf 778321) (lf 778321)) (lf 3342697)) (node (node (lf 117110136348821) (lf 725160913396727822) (lf 117110136348821) (lf 117110136348821)) (node (lf 2105533) (lf 801718806782558222) (lf 2105533) (lf 2105533)) (lf 13577380161132323012656) (lf 9150503874056812068880)) (node (node (lf 10551960982613844549658) (lf 115459526115364) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 16040714383) (lf 8781596016378737475604) (lf 16040714383) (lf 16040714383)) (lf 115457138711704186097745982) (lf 9298140883638609985564)) (node (node (lf 1071953480082833550) (lf 141304022384744) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14564368585) (lf 97863514603556) (lf 14564368585) (lf 14564368585)) (lf 3162411) (lf 9372026945722454507560))) (node (node (node (lf 112710479126669) (lf 9150539933640156676168) (lf 112710479126669) (lf 112710479126669)) (node (lf 1126004373065261234) (lf 1071933684913651724) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1777873) (lf 1071972167417741380) (lf 1777873) (lf 1777873)) (lf 3277175)) (node (node (lf 1253401) (lf 1157555955648282638) (lf 1253401) (lf 1253401)) (node (lf 1753288) (lf 8781596013080202592270) (lf 1753288) (lf 1753288)) (lf 1684415537923153974) (lf 9371783742546483036184)) (node (node (lf 160532187643941) (lf 141298385092646) (lf 160532187643941) (lf 160532187643941)) (node (lf 14027399313) (lf 1125984577425539098) (lf 14027399313) (lf 14027399313)) (lf 3187075) (lf 6863008537417445982238)) (node (node (lf 168228903354419) (lf 639588120685297676) (lf 168228903354419) (lf 168228903354419)) (node (lf 122610245066955) (lf 1107996566926999588) (lf 122610245066955) (lf 122610245066955)) (lf 3350935) (lf 9372080991117006307372))) (node (node (node (lf 87420906365067) (lf 9372062995410194464846) (lf 87420906365067) (lf 87420906365067)) (node (lf 12685058221) (lf 693632412504244238) (lf 12685058221) (lf 12685058221)) (node (lf 909419) (lf 111058459885642) (lf 909419) (lf 909419)) (lf 3539325)) (node (node (lf 102814874558603) (lf 141297177133076) (lf 102814874558603) (lf 102814874558603)) (node (lf 120410282221707) (lf 693635713455046676) (lf 120410282221707) (lf 120410282221707)) (lf 113643749955258445950812216) (lf 6420241642551826022428)) (node (node (lf 11879653543) (lf 141299190497330) (lf 11879653543) (lf 11879653543)) (node (lf 64327135158293) (lf 84669375217690) (lf 64327135158293) (lf 64327135158293)) (lf 3457297) (lf 8855364983772758523934)) (node (node (lf 846777897163571348) (lf 693631315408535564) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6241820701) (lf 801732000922091558) (lf 6241820701) (lf 6241820701)) (lf 3162443) (lf 9371873826633658515502)))) (node (node (node (node (lf 13490266257) (lf 9372080995515052818484) (lf 13490266257) (lf 13490266257)) (node (lf 8120639541) (lf 801717704049704972) (lf 8120639541) (lf 8120639541)) (node (lf 14967070935) (lf 1071947978564812838) (lf 14967070935) (lf 14967070935)) (lf 3490145)) (node (node (lf 1220629) (lf 747686058225090572) (lf 1220629) (lf 1220629)) (node (lf 17114325151) (lf 7453232281387094294542) (lf 17114325151) (lf 17114325151)) (lf 69826438094895) (lf 7822194185559232315408)) (node (node (lf 103914386137229) (lf 1071945232335880218) (lf 103914386137229) (lf 103914386137229)) (node (lf 1695823) (lf 801722104512135188) (lf 1695823) (lf 1695823)) (lf 14020102025499227619388) (lf 8855274910680699322396)) (node (node (lf 3288719375) (lf 141300801110090) (lf 3288719375) (lf 3288719375)) (node (lf 16577716439) (lf 801731996492808228) (lf 16577716439) (lf 16577716439)) (lf 3440927) (lf 8043618178033072422952))) (node (node (node (lf 42334217707533) (lf 8043735281518988918842) (lf 42334217707533) (lf 42334217707533)) (node (lf 8254906427) (lf 909804097522712588) (lf 8254906427) (lf 8254906427)) (node (lf 1056857) (lf 9224317890641246437426) (lf 1056857) (lf 1056857)) (lf 3309935)) (node (node (lf 954862087519273109) (lf 141296773922830) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1450145) (lf 78072305451022) (lf 1450145) (lf 1450145)) (lf 68727597867093) (lf 9372026932528314974224)) (node (node (lf 8191210140627843104910) (lf 10805477412) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5436448841) (lf 1071938082960162836) (lf 5436448841) (lf 5436448841)) (lf 9445881521099733975230) (lf 6862945487022662680606)) (node (node (lf 3288702993) (lf 141303753916532) (lf 3288702993) (lf 3288702993)) (node (lf 52232909905947) (lf 1125997771565187108) (lf 52232909905947) (lf 52232909905947)) (lf 3309867) (lf 7527055302971760164908))) (node (node (node (lf 7526974222789667537028) (lf 9372026963314640552008) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4094124085) (lf 6124985643284297842702) (lf 4094124085) (lf 4094124085)) (node (lf 1712289) (lf 135247849914436) (lf 1712289) (lf 1712289)) (lf 3187075)) (node (node (lf 1253525) (lf 1125988427059118094) (lf 1253525) (lf 1253525)) (node (lf 57730333745221) (lf 1071934784022577166) (lf 57730333745221) (lf 57730333745221)) (lf 140204444672183) (lf 9372080980121890029592)) (node (node (lf 3154452519) (lf 1157560355305472038) (lf 3154452519) (lf 3154452519)) (node (lf 185823237144659) (lf 7748380193164053757978) (lf 185823237144659) (lf 185823237144659)) (lf 3449251) (lf 7822257243650597011486)) (node (node (lf 102266796671155) (lf 6124985642184786214924) (lf 102266796671155) (lf 102266796671155)) (node (lf 120410684874907) (lf 115456506216484) (lf 120410684874907) (lf 120410684874907)) (lf 3473729) (lf 7600896323561772761134))) (node (node (node (lf 113811198828687) (lf 9372081013107238862932) (lf 113811198828687) (lf 113811198828687)) (node (lf 9298010295745849426076) (lf 8781343811501069385742) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 2072817) (lf 9076870052035007725642) (lf 2072817) (lf 2072817)) (lf 3506559)) (node (node (lf 981886983952629915) (lf 1107974028952256532) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 113263389532298) (lf 81368424153108) (lf 113263389532298) (lf 113263389532298)) (lf 2056315) (lf 8043555121041219354652)) (node (node (lf 7181033517) (lf 111061479538756) (lf 7181033517) (lf 7181033517)) (node (lf 121510330785941) (lf 1125984577425801242) (lf 121510330785941) (lf 121510330785941)) (lf 3277077) (lf 9150566932148176764958)) (node (node (lf 1499191) (lf 801717702841630732) (lf 1499191) (lf 1499191)) (node (lf 14832853197) (lf 1071947978161815590) (lf 14832853197) (lf 14832853197)) (lf 3293515) (lf 9371900848231422787630))))) (node (node (node (node (node (lf 1130628) (lf 9371927869829187059758) (lf 1130628) (lf 1130628)) (node (lf 12416639143) (lf 1071933684510392332) (lf 12416639143) (lf 12416639143)) (node (lf 14832803997) (lf 909818391173873702) (lf 14832803997) (lf 14832803997)) (lf 3195219)) (node (node (lf 927837191354310794) (lf 9372063002007264231514) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8523341871) (lf 801718802353258510) (lf 8523341871) (lf 8523341871)) (node (lf 16174915757) (lf 115456506396754) (lf 16174915757) (lf 16174915757)) (lf 7600761199080276983824)) (node (node (lf 33537051025429) (lf 747686059164614682) (lf 33537051025429) (lf 33537051025429)) (node (lf 51132458639373) (lf 81371645378580) (lf 51132458639373) (lf 51132458639373)) (lf 69827243499579) (lf 7822203199355556839452)) (node (node (lf 163834346553388) (lf 10805477444) (lf 163834346553388) (lf 163834346553388)) (node (lf 120960574963860) (lf 9076707896060143026202) (lf 120960574963860) (lf 120960574963860)) (lf 3473689) (lf 8043555127638289121320))) (node (node (node (lf 109962438312080) (lf 9298140897932261146678) (lf 109962438312080) (lf 109962438312080)) (node (lf 12416639145) (lf 801717707270930444) (lf 12416639145) (lf 12416639145)) (node (lf 17114587351) (lf 1071954575231582258) (lf 17114587351) (lf 17114587351)) (lf 3228003)) (node (node (lf 1243039678521868309) (lf 945844441829752844) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1564857) (lf 9076545759876487626766) (lf 1564857) (lf 1564857)) (lf 140203773255855) (lf 7822230214356251344912)) (node (node (lf 8117414157133615890572) (lf 1125988427864424474) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14027448463) (lf 7748542319452104507412) (lf 14027448463) (lf 14027448463)) (lf 16980598973) (lf 8043699236229295472668)) (node (node (lf 7449468943) (lf 115459526393938) (lf 7449468943) (lf 7449468943)) (node (lf 5973401625) (lf 1071947978161569828) (lf 5973401625) (lf 5973401625)) (lf 3260709) (lf 8043735271623384268840))) (node (node (node (lf 86321394720907) (lf 9298239979323086733370) (lf 86321394720907) (lf 86321394720907)) (node (lf 8254873627) (lf 8781596011980690964492) (lf 8254873627) (lf 8254873627)) (node (lf 1827025) (lf 945866977925742660) (lf 1827025) (lf 1827025)) (lf 3539313)) (node (node (lf 14429905049) (lf 909815644944941070) (lf 14429905049) (lf 14429905049)) (node (lf 1459212463857270853) (lf 7748542316153569624078) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1675407239156768820) (lf 6862900447727854010392)) (node (node (lf 270353) (lf 801731996492808225) (lf 270353) (lf 270353)) (node (lf 7583965201) (lf 84666959036442) (lf 7583965201) (lf 7583965201)) (lf 1056893) (lf 6862972508620426952734)) (node (node (lf 11879702673) (lf 639588115316588556) (lf 11879702673) (lf 11879702673)) (node (lf 67626072629275) (lf 7785185316) (lf 67626072629275) (lf 67626072629275)) (lf 3227955) (lf 7527109346167288709164))) (node (node (node (lf 2080514063) (lf 9372026965513663807564) (lf 2080514063) (lf 2080514063)) (node (lf 8389107765) (lf 8781316789903305113614) (lf 8389107765) (lf 8389107765)) (node (lf 62129453998121) (lf 1126035154961088580) (lf 62129453998121) (lf 62129453998121)) (lf 3342715)) (node (node (lf 50029859676187) (lf 1157522970701611028) (lf 50029859676187) (lf 50029859676187)) (node (lf 1663051) (lf 9224443971639603740686) (lf 1663051) (lf 1663051)) (lf 136356019486902) (lf 7600770212876601507868)) (node (node (lf 100067236446375) (lf 909824989921361970) (lf 100067236446375) (lf 100067236446375)) (node (lf 14631469267) (lf 801725400631099418) (lf 14631469267) (lf 14631469267)) (lf 3178765) (lf 9297996769550045495326)) (node (node (lf 29140480991253) (lf 666609718449569804) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675162) (lf 130849669234724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195205) (lf 9371783754641110941742)))) (node (node (node (node (lf 319503) (lf 9372062977818008420398) (lf 319503) (lf 319503)) (node (lf 16577388723) (lf 747674508521160716) (lf 16577388723) (lf 16577388723)) (node (lf 6376087631) (lf 9224281855247157641254) (lf 6376087631) (lf 6376087631)) (lf 3342675)) (node (node (lf 82209907429036952849072140) (lf 88520082333708) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819325087) (lf 78072305188878) (lf 12819325087) (lf 12819325087)) (node (lf 16980222125) (lf 9224444009022999085138) (lf 16980222125) (lf 16980222125)) (lf 6862900443329807499280)) (node (node (lf 85837127663781805736280084) (lf 1157522971104264218) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 114912724082829) (lf 747678906567671828) (lf 114912724082829) (lf 114912724082829)) (lf 139654890217690) (lf 6863008536317934354460)) (node (node (lf 4094009381) (lf 945866983227408458) (lf 4094009381) (lf 4094009381)) (node (lf 14564384979) (lf 9076743924857162055706) (lf 14564384979) (lf 14564384979)) (lf 3293467) (lf 8043564134837543878696))) (node (node (node (lf 10403045515) (lf 9372080996614564446262) (lf 10403045515) (lf 10403045515)) (node (lf 12416524441) (lf 945832893065232396) (lf 12416524441) (lf 12416524441)) (node (lf 17114587295) (lf 909824989048946738) (lf 17114587295) (lf 17114587295)) (lf 3178857)) (node (node (lf 117110136316053) (lf 141296640360460) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548473) (lf 7748434229762512535566) (lf 1548473) (lf 1548473)) (lf 1144046262788145326) (lf 9371783738148436525072)) (node (node (lf 52231030431771) (lf 10805084196) (lf 52231030431771) (lf 52231030431771)) (node (lf 131405532717199) (lf 9076707892761608142868) (lf 131405532717199) (lf 131405532717199)) (lf 69827243663455) (lf 8043708243428550230044)) (node (node (lf 131403384938639) (lf 10805477480) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120901657) (lf 97861098684452) (lf 8120901657) (lf 8120901657)) (lf 3211559) (lf 9298140890235679752232))) (node (node (node (lf 86321394720901) (lf 9372080998813587701818) (lf 86321394720901) (lf 86321394720901)) (node (lf 138001528610995) (lf 1071933684510949388) (lf 138001528610995) (lf 138001528610995)) (node (lf 1810641) (lf 1107996566926999620) (lf 1810641) (lf 1810641)) (lf 3342709)) (node (node (lf 14362787992) (lf 88520216346638) (lf 14362787992) (lf 14362787992)) (node (lf 14430101705) (lf 9076707889463073259534) (lf 14430101705) (lf 14430101705)) (lf 69827109511255) (lf 9371729699350954491928)) (node (node (lf 1319057) (lf 1157536166049300518) (lf 1319057) (lf 1319057)) (node (lf 14027448465) (lf 1071941381091786778) (lf 14027448465) (lf 14027448465)) (lf 2105597) (lf 9371729702649489375262)) (node (node (lf 16174686353) (lf 7748272099076415275020) (lf 16174686353) (lf 16174686353)) (node (lf 138003542139083) (lf 111057654333476) (lf 138003542139083) (lf 138003542139083)) (lf 3359031) (lf 8855364991469339918380))) (node (node (node (lf 5301854223) (lf 9371927887421373104206) (lf 5301854223) (lf 5301854223)) (node (lf 12685107381) (lf 693632410356760590) (lf 12685107381) (lf 12685107381)) (node (lf 1621361843598065704) (lf 9076743951245441122378) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3441021)) (node (node (lf 1270064576834273307) (lf 1157536164841340948) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1486246157188972619) (lf 6567734525950431543316) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 66528440393833) (lf 9150296715071022415900)) (node (node (lf 1384489) (lf 97867340251186) (lf 1384489) (lf 1384489)) (node (lf 64327672045651) (lf 801725403852324890) (lf 64327672045651) (lf 64327672045651)) (lf 3375377) (lf 8043699237328807100446)) (node (node (lf 101716973740181) (lf 6125012663782550487052) (lf 101716973740181) (lf 101716973740181)) (node (lf 8389369947) (lf 7453286337776762372134) (lf 8389369947) (lf 8389369947)) (lf 3342661) (lf 8855364992568851546158)))) (node (node (node (node (lf 13490135173) (lf 9371864822732938641460) (lf 13490135173) (lf 13490135173)) (node (lf 3825655833) (lf 8781397853597086302220) (lf 3825655833) (lf 3825655833)) (node (lf 6376054815) (lf 9076743931454231822374) (lf 6376054815) (lf 6376054815)) (lf 3408225)) (node (node (lf 97316511015053) (lf 725157614727577612) (lf 97316511015053) (lf 97316511015053)) (node (lf 17114325175) (lf 1125977980355772430) (lf 17114325175) (lf 17114325175)) (lf 69826572574799) (lf 6862963493724590800912)) (node (node (lf 103914386186389) (lf 945844442769276954) (lf 103914386186389) (lf 103914386186389)) (node (lf 14027432077) (lf 747678909788897300) (lf 14027432077) (lf 14027432077)) (lf 139654822838458) (lf 7600896313666168111132)) (node (node (lf 12684992653) (lf 1071967770646528074) (lf 12684992653) (lf 12684992653)) (node (lf 16577650899) (lf 1107970178648178714) (lf 16577650899) (lf 16577650899)) (lf 3490077) (lf 9371729708147047514152))) (node (node (node (lf 1155085) (lf 8043708259921224646714) (lf 1155085) (lf 1155085)) (node (lf 8254890043) (lf 1107962482066489356) (lf 8254890043) (lf 8254890043)) (node (lf 761945) (lf 8781596032871411892274) (lf 761945) (lf 761945)) (lf 3211631)) (node (node (lf 117110136283269) (lf 725164211931660302) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515697) (lf 9224173755661961019406) (lf 1515697) (lf 1515697)) (lf 13577380161131920359472) (lf 9371864802941729341456)) (node (node (lf 86441664369572614550798350) (lf 141301337702436) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8781650092566125297806) (lf 945837293393559572) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 115457138711701987074490430) (lf 9371927859933582409756)) (node (node (lf 1071961176731410574) (lf 141303217029230) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16711885001) (lf 1071954575231434788) (lf 16711885001) (lf 16711885001)) (lf 3195179) (lf 9298275998224501112872))) (node (node (node (lf 112711552868493) (lf 9150566955237920948296) (lf 112711552868493) (lf 112711552868493)) (node (lf 1126004373065261210) (lf 9224443970540092112908) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 2105561) (lf 115456506216516) (lf 2105561) (lf 2105561)) (lf 3309943)) (node (node (lf 10330573028833030774804) (lf 88520216444942) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1753294) (lf 945833994858676238) (lf 1753294) (lf 1753294)) (lf 1684412239320891446) (lf 9371864807339775852568)) (node (node (lf 160532187676709) (lf 1157555957258895398) (lf 160532187676709) (lf 160532187676709)) (node (lf 16174948497) (lf 6567788572444494970906) (lf 16174948497) (lf 16174948497)) (lf 3252619) (lf 8043600158137004769310)) (node (node (lf 168229171789875) (lf 9076437672385918910476) (lf 168229171789875) (lf 168229171789875)) (node (lf 138003676356819) (lf 1126010965704917028) (lf 138003676356819) (lf 138003676356819)) (lf 3375425) (lf 7822230230848925761582))) (node (node (node (lf 96216999387275) (lf 9372081009808703979598) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685058205) (lf 7453178238191565750286) (lf 12685058205) (lf 12685058205)) (node (lf 8255266891) (lf 1107996566927245386) (lf 8255266891) (lf 8255266891)) (lf 3359103)) (node (node (lf 120407060603019) (lf 1157555956050935828) (lf 120407060603019) (lf 120407060603019)) (node (lf 120410416439435) (lf 693635714260353044) (lf 120410416439435) (lf 120410416439435)) (lf 140754200477912) (lf 6862963500321660567580)) (node (node (lf 12416524455) (lf 1107983375673507890) (lf 12416524455) (lf 12416524455)) (node (lf 64327672045637) (lf 1071941381092048922) (lf 64327672045637) (lf 64327672045637)) (lf 3490065) (lf 9371873817837565493278)) (node (node (lf 101167217918100) (lf 693631316213841932) (lf 101167217918100) (lf 101167217918100)) (node (lf 8389369933) (lf 909818389160558630) (lf 8389369933) (lf 8389369933)) (lf 3195211) (lf 8855392014166615818286)))) (node (node (node (node (lf 13490266265) (lf 8043618185729653817398) (lf 13490266265) (lf 13490266265)) (node (lf 3825541145) (lf 7453286323483111211020) (lf 3825541145) (lf 3825541145)) (node (lf 14967070927) (lf 1125991174495961126) (lf 14967070927) (lf 14967070927)) (lf 3514795)) (node (node (lf 29139004497941) (lf 801729253753634828) (lf 29139004497941) (lf 29139004497941)) (node (lf 499769) (lf 7748380186566983991310) (lf 499769) (lf 499769)) (lf 13503584176538449985582) (lf 6862972500923845558288)) (node (node (lf 6936696433977169445004) (lf 1157555956453589018) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 61028197556239) (lf 8781451901190661357588) (lf 61028197556239) (lf 61028197556239)) (lf 114852675792889672658288700) (lf 9150422815860589019164)) (node (node (lf 4228243495) (lf 1157560357721391178) (lf 4228243495) (lf 4228243495)) (node (lf 1827031) (lf 91264028819492) (lf 1827031) (lf 1827031)) (lf 3490079) (lf 9297996775047603634216))) (node (node (node (lf 42334217805837) (lf 8855419042361449857082) (lf 42334217805837) (lf 42334217805837)) (node (lf 67624193450011) (lf 909804098328018956) (lf 67624193450011) (lf 67624193450011)) (node (lf 1056849) (lf 97864320352306) (lf 1056849) (lf 1056849)) (lf 3441009)) (node (node (lf 954862087250813060) (lf 747686058359308302) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 2105521) (lf 1071934784022282254) (lf 2105521) (lf 2105521)) (lf 68727597867061) (lf 9372080975723843518480)) (node (node (lf 1318945) (lf 17247928356) (lf 1318945) (lf 1318945)) (node (lf 7583965261) (lf 9224443974938138624020) (lf 7583965261) (lf 7583965261)) (lf 9445881521099197104318) (lf 8043537107742221467678)) (node (node (lf 3288670225) (lf 141304022384756) (lf 3288670225) (lf 3288670225)) (node (lf 52232909840411) (lf 111055641018404) (lf 52232909840411) (lf 52232909840411)) (lf 3326251) (lf 7600842279266732589100))) (node (node (node (lf 7527046280383705464964) (lf 9298276015816687157320) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4094124077) (lf 6567707501054132387854) (lf 4094124077) (lf 4094124077)) (node (lf 9445732885817342951584) (lf 137447141605444) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3219847)) (node (node (lf 1515673) (lf 88520618442772) (lf 1515673) (lf 1515673)) (node (lf 1477229061658452036) (lf 78073111052302) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 136905775308983) (lf 6346391615862070296604)) (node (node (lf 3691323431) (lf 1157562554328760358) (lf 3691323431) (lf 3691323431)) (node (lf 185823505580115) (lf 747682207518474266) (lf 185823505580115) (lf 185823505580115)) (lf 3482023) (lf 7896044219945569435678)) (node (node (lf 12215287987) (lf 6567707499954620760076) (lf 12215287987) (lf 12215287987)) (node (lf 138003407855771) (lf 1108000964973576228) (lf 138003407855771) (lf 138003407855771)) (lf 3506497) (lf 8043618181331607306286))) (node (node (node (lf 783713206245908618) (lf 9372026971011221946454) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4228341791) (lf 693632415725469710) (lf 4228341791) (lf 4228341791)) (node (lf 1974477) (lf 9224444004624952574026) (lf 1974477) (lf 1974477)) (lf 3539327)) (node (node (lf 981886983818403978) (lf 1157560354097512468) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 119860459298954) (lf 909808493555646484) (lf 119860459298954) (lf 119860459298954)) (lf 69827377979483) (lf 9297933718055750565916)) (node (node (lf 7181131821) (lf 141300800766020) (lf 7181131821) (lf 7181131821)) (node (lf 120960776315090) (lf 7748542322750639390746) (lf 120960776315090) (lf 120960776315090)) (lf 3293461) (lf 9298140884738121613342)) (node (node (lf 65424633258023) (lf 76970377641996) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980353243) (lf 91267250290726) (lf 16980353243) (lf 16980353243)) (lf 3342667) (lf 8855401021365870575662))))) (node (node (node (node (node (lf 1155205) (lf 9150666020136072118318) (lf 1155205) (lf 1155205)) (node (lf 12819292339) (lf 76973598867468) (lf 12819292339) (lf 12819292339)) (node (lf 14832738461) (lf 8781559997477323096102) (lf 14832738461) (lf 14832738461)) (lf 3227987)) (node (node (lf 1187857) (lf 9372063014101892137072) (lf 1187857) (lf 1187857)) (node (lf 8523341855) (lf 78069889269774) (lf 8523341855) (lf 8523341855)) (node (lf 2072781) (lf 1108000964973756498) (lf 2072781) (lf 2072781)) (lf 7822122127965194256400)) (node (node (lf 51129237069845) (lf 747682209196195866) (lf 51129237069845) (lf 51129237069845)) (node (lf 12249052440094493458444) (lf 1107966880112738324) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 13946297033705294348346) (lf 8043564128240474112028)) (node (node (lf 163834346553390) (lf 17247928388) (lf 163834346553390) (lf 163834346553390)) (node (lf 120960776315028) (lf 945840591123136538) (lf 120960776315028) (lf 120960776315028)) (lf 3490073) (lf 7379481348182792060968))) (node (node (node (lf 9597722763) (lf 9371927874227233570870) (lf 9597722763) (lf 9597722763)) (node (lf 16711622839) (lf 9076599801972504543244) (lf 16711622839) (lf 16711622839)) (node (lf 14967038111) (lf 1125997771565334578) (lf 14967038111) (lf 14967038111)) (lf 3260771)) (node (node (lf 1243039680132481045) (lf 1157540562351046668) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1564849) (lf 9224119712466432475150) (lf 1564849) (lf 1564849)) (lf 139654084813006) (lf 9371765723749927010320)) (node (node (lf 1302559) (lf 1157562553523453978) (lf 1302559) (lf 1302559)) (node (lf 14966972619) (lf 909808495569223700) (lf 14966972619) (lf 14966972619)) (lf 1153060609606779068) (lf 9150503880653881835548)) (node (node (lf 131403519221927) (lf 141301337981010) (lf 131403519221927) (lf 131403519221927)) (node (lf 5973385241) (lf 91267250044964) (lf 5973385241) (lf 5973385241)) (lf 3309861) (lf 8855392010868080934952))) (node (node (node (lf 95118293049483) (lf 9372026955618059157562) (lf 95118293049483) (lf 95118293049483)) (node (lf 94905178124558541550665754) (lf 945832895347048460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2105567) (lf 111057654333508) (lf 2105567) (lf 2105567)) (lf 3178869)) (node (node (lf 14429905055) (lf 945833992576573454) (lf 14429905055) (lf 14429905055)) (node (lf 178125984563269) (lf 909805197034340366) (lf 178125984563269) (lf 178125984563269)) (lf 1675405039931916340) (lf 8043492068447412797464)) (node (node (lf 1319071) (lf 801732001794506790) (lf 1319071) (lf 1319071)) (node (lf 14027448525) (lf 909811792090529818) (lf 14027448525) (lf 14027448525)) (lf 1056889) (lf 7600842271570151194654)) (node (node (lf 16174686383) (lf 6567680478356856487948) (lf 16174686383) (lf 16174686383)) (node (lf 104576584825608357357895706) (lf 135247849619492) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3277107) (lf 8043618180232095678508))) (node (node (node (lf 25840603766799) (lf 9372062994310682837068) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094009373) (lf 666610817961197582) (lf 4094009373) (lf 4094009373)) (node (lf 66527500509225) (lf 945866979402203210) (lf 66527500509225) (lf 66527500509225)) (lf 3375485)) (node (node (lf 50031738724379) (lf 88520618704916) (lf 50031738724379) (lf 50031738724379)) (node (lf 50033081294923) (lf 1107963581578510350) (lf 50033081294923) (lf 50033081294923)) (lf 1144050661371592886) (lf 7895918118056491204636)) (node (node (lf 11678318759) (lf 1157536166854606898) (lf 11678318759) (lf 11678318759)) (node (lf 14631485651) (lf 7453286331179692605466) (lf 14631485651) (lf 14631485651)) (lf 3244301) (lf 9371783745845017919518)) (node (node (lf 64324987412517) (lf 9076464693983683182604) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029609626) (lf 1108016358136594468) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227973) (lf 8855337970971087274030)))) (node (node (node (node (lf 10268844165) (lf 9372080992216517935150) (lf 10268844165) (lf 10268844165)) (node (lf 12819292327) (lf 7453232280287582666764) (lf 12819292327) (lf 12819292327)) (node (lf 8523604059) (lf 945847188192903206) (lf 8523604059) (lf 8523604059)) (lf 3391835)) (node (node (lf 10035389090458612408334) (lf 88521021857818) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 17114325179) (lf 1071934784022020110) (lf 17114325179) (lf 17114325179)) (lf 138554572898476) (lf 7526983229984559317008)) (node (node (lf 85837127663781805736280076) (lf 88521021358106) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14832738507) (lf 7453232284685629177876) (lf 14832738507) (lf 14832738507)) (lf 139654890217658) (lf 8043600157037493141532)) (node (node (lf 3020201997) (lf 1157540566511796298) (lf 3020201997) (lf 3020201997)) (node (lf 16577667287) (lf 9224317877447106904090) (lf 16577667287) (lf 16577667287)) (lf 3326235) (lf 8855220874082240544808))) (node (node (node (lf 13624270987) (lf 8043681238323460374586) (lf 13624270987) (lf 13624270987)) (node (lf 16711622825) (lf 76972793823244) (lf 16711622825) (lf 16711622825)) (node (lf 778333) (lf 9076707909254282559538) (lf 778333) (lf 778333)) (lf 3211625)) (node (node (lf 99516339626117) (lf 1157560353560641548) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548465) (lf 801718805977251854) (lf 1548465) (lf 1548465)) (lf 139654017433774) (lf 7600977371862391160848)) (node (node (lf 10551816850933027127310) (lf 17247535140) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 16040845519) (lf 9224281845351552991252) (lf 16040845519) (lf 16040845519)) (lf 69827243663423) (lf 8855419025868775440412)) (node (node (lf 855780697969049742) (lf 17247928424) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14564384981) (lf 909824986230177828) (lf 14564384981) (lf 14564384981)) (lf 3227943) (lf 9371927866530652176424))) (node (node (node (lf 95117487743109) (lf 9371864833728054919240) (lf 95117487743109) (lf 95117487743109)) (node (lf 138001260109979) (lf 76973599424524) (lf 138001260109979) (lf 138001260109979)) (node (lf 2105565) (lf 1126010965704917060) (lf 2105565) (lf 2105565)) (lf 3211639)) (node (node (lf 117659959279768) (lf 141296774479886) (lf 117659959279768) (lf 117659959279768)) (node (lf 14362984648) (lf 9224281842053018107918) (lf 14362984648) (lf 14362984648)) (lf 66528440148023) (lf 9371765728147973521432)) (node (node (lf 29140078370853) (lf 945847192018108454) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027432137) (lf 84670180261914) (lf 14027432137) (lf 14027432137)) (lf 2105593) (lf 6862999530218191224862)) (node (node (lf 1466419) (lf 639588119879991308) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 1071967769371164708) (lf 121510733373595) (lf 121510733373595)) (lf 3424567) (lf 9371873825534146887724))) (node (node (node (lf 5301985295) (lf 9150666037728258162766) (lf 5301985295) (lf 5301985295)) (node (lf 12685107357) (lf 6125012664882062114830) (lf 12685107357) (lf 12685107357)) (node (lf 8255299691) (lf 9224317903835385970762) (lf 8255299691) (lf 8255299691)) (lf 3473789)) (node (node (lf 1270064576834289691) (lf 945844442366623764) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 120410416455883) (lf 693635711039127572) (lf 120410416455883) (lf 120410416455883)) (lf 66528440393817) (lf 9297870667660967264284)) (node (node (lf 57727112241189) (lf 1157555958064201778) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327135158341) (lf 9076599809669085937690) (lf 64327135158341) (lf 64327135158341)) (lf 3408145) (lf 9371864810638310735902)) (node (node (lf 103915996995733) (lf 6567734521552385032204) (lf 103915996995733) (lf 103915996995733)) (node (lf 6241869853) (lf 7748434242956652068902) (lf 6241869853) (lf 6241869853)) (lf 3424585) (lf 9150512897748741242926)))) (node (node (node (node (lf 13490266245) (lf 9150539922645040398388) (lf 13490266245) (lf 13490266245)) (node (lf 8120639543) (lf 747674511742386188) (lf 8120639543) (lf 8120639543)) (node (lf 6375989279) (lf 9224317884044176670758) (lf 6375989279) (lf 6375989279)) (lf 3440993)) (node (node (lf 11879456909) (lf 725160913262510092) (lf 11879456909) (lf 11879456909)) (node (lf 12819226783) (lf 6567788565847425204238) (lf 12819226783) (lf 12819226783)) (lf 69826572574767) (lf 7527046280379342618640)) (node (node (lf 121506572230805) (lf 1157540563290570778) (lf 121506572230805) (lf 121506572230805)) (node (lf 14832738445) (lf 7453286327881157722132) (lf 14832738445) (lf 14832738445)) (lf 2072701) (lf 7822257242551085383708)) (node (node (lf 103365905588364) (lf 1157555959674814538) (lf 103365905588364) (lf 103365905588364)) (node (lf 1761491) (lf 9224443978236673507354) (lf 1761491) (lf 1761491)) (lf 3359007) (lf 6862999535715749363752))) (node (node (node (lf 24740957921293) (lf 9298086856935755857978) (lf 24740957921293) (lf 24740957921293)) (node (lf 67624059232283) (lf 1125976880844406796) (lf 67624059232283) (lf 67624059232283)) (node (lf 761937) (lf 945853786067976242) (lf 761937) (lf 761937)) (lf 3244399)) (node (node (lf 810733705035423876) (lf 1157509776159227918) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1515681) (lf 909805195021025294) (lf 1515681) (lf 1515681)) (lf 16175194289) (lf 9298140877041540218896)) (node (node (lf 10551960982613844549646) (lf 17247830052) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 7583965263) (lf 9076743921558627172372) (lf 7583965263) (lf 7583965263)) (lf 140204578889967) (lf 9372026939125384740892)) (node (node (lf 1071961176664227982) (lf 1157560360137310318) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711884953) (lf 97864319909924) (lf 16711884953) (lf 16711884953)) (lf 3244331) (lf 9372062974519473537064))) (node (node (node (lf 112710479093893) (lf 9298140907827865796680) (lf 112710479093893) (lf 112710479093893)) (node (lf 1126003273486450842) (lf 1107962482066882572) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1777825) (lf 1126015363751493700) (lf 1777825) (lf 1777825)) (lf 3408249)) (node (node (lf 1261056277933719577) (lf 141296774578190) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1646665) (lf 9076743918260092289038) (lf 1646665) (lf 1646665)) (lf 1684415537855774774) (lf 9298140881439586730008)) (node (node (lf 1368103) (lf 141298385190950) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 747682205102555162) (lf 1728595) (lf 1728595)) (lf 3350935) (lf 7527109338470707314718)) (node (node (lf 168229171806259) (lf 9224011624975863758860) (lf 168229171806259) (lf 168229171806259)) (node (lf 138003676356811) (lf 115455700910116) (lf 138003676356811) (lf 138003676356811)) (lf 3408193) (lf 9150395804158429397038))) (node (node (node (lf 113809185431691) (lf 9150666041026793046100) (lf 113809185431691) (lf 113809185431691)) (node (lf 16980091061) (lf 7748326143371455447054) (lf 16980091061) (lf 16980091061)) (node (lf 1007723) (lf 1126010965705162826) (lf 1007723) (lf 1007723)) (lf 3383707)) (node (node (lf 837756402579759242) (lf 88520619098132) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 119860593524939) (lf 747678904554389524) (lf 119860593524939) (lf 119860593524939)) (lf 1153058410315055288) (lf 7527046286976412385308)) (node (node (lf 101166882300070) (lf 1157560356110778418) (lf 101166882300070) (lf 101166882300070)) (node (lf 64327135043605) (lf 84670180524058) (lf 64327135043605) (lf 64327135043605)) (lf 3522833) (lf 8043744273325080887326)) (node (node (lf 103366241173652) (lf 9224065668171392303116) (lf 103366241173652) (lf 103366241173652)) (node (lf 8389369885) (lf 945847186716393510) (lf 8389369885) (lf 8389369885)) (lf 3244363) (lf 9150539919346505515054)))) (node (node (node (node (lf 92369178460292) (lf 9371783759039157452854) (lf 92369178460292) (lf 92369178460292)) (node (lf 8120639529) (lf 7748434228663000907788) (lf 8120639529) (lf 8120639529)) (node (lf 17114587355) (lf 909824986230325298) (lf 17114587355) (lf 17114587355)) (lf 3539297)) (node (node (lf 46731190542357) (lf 88520081833996) (lf 46731190542357) (lf 46731190542357)) (node (lf 499761) (lf 747675610448707598) (lf 499761) (lf 499761)) (lf 140203907735759) (lf 7527055287578597376016)) (node (node (lf 8117288054694580748428) (lf 88521021751322) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 61029271330831) (lf 909808493555908628) (lf 61029271330831) (lf 61029271330831)) (lf 14020102025499227422780) (lf 9297996768450533867548)) (node (node (lf 3154436111) (lf 1157562556744679498) (lf 3154436111) (lf 3154436111)) (node (lf 2023639) (lf 909818389160312868) (lf 2023639) (lf 2023639)) (lf 3178789) (lf 9371783751342576058408))) (node (node (node (lf 1206988891270283277) (lf 9150566947541339553850) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 3959840795) (lf 9076707888363561631756) (lf 3959840795) (lf 3959840795)) (node (lf 106390194915959185433296928) (lf 1125997771565629490) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457393)) (node (node (lf 954862087519248516) (lf 1157516373229092878) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 2105505) (lf 78073110757390) (lf 2105505) (lf 2105505)) (lf 66528305913909) (lf 5829873772398985314328)) (node (node (lf 270367) (lf 141303753916452) (lf 270367) (lf 270367)) (node (lf 5436448785) (lf 1125981278891311124) (lf 5436448785) (lf 5436448785)) (lf 9445881518900173848766) (lf 6862963501421172195358)) (node (node (lf 7583703081) (lf 1157562559697469558) (lf 7583703081) (lf 7583703081)) (node (lf 67626072694859) (lf 115454224400420) (lf 67626072694859) (lf 67626072694859)) (lf 3457325) (lf 7822203208151649861676))) (node (node (node (lf 7527046286980976582794) (lf 9372062992111659581512) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4094124061) (lf 666610814739972110) (lf 4094124061) (lf 4094124061)) (node (lf 2900074) (lf 130849669234756) (lf 2900074) (lf 2900074)) (lf 3244411)) (node (node (lf 1777817) (lf 141297176576020) (lf 1777817) (lf 1777817)) (node (lf 1477237858288402505) (lf 1107963581578412046) (lf 1477237858288402505) (lf 1477237858288402505)) (lf 140204310192311) (lf 6862900449926877265948)) (node (node (lf 3691372583) (lf 97867339956274) (lf 3691372583) (lf 3691372583)) (node (lf 185823505596499) (lf 8781397861293667696666) (lf 185823505596499) (lf 185823505596499)) (lf 3514795) (lf 8043618172535514284062)) (node (node (lf 12483723443) (lf 666609715228344332) (lf 12483723443) (lf 12483723443)) (node (lf 138003407790235) (lf 1126015363751493668) (lf 138003407790235) (lf 138003407790235)) (lf 3522881) (lf 8855274920576303972398))) (node (node (node (lf 927828394321764490) (lf 9298239996915272777818) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8523341883) (lf 9076491716680959082510) (lf 8523341883) (lf 8523341883)) (node (lf 1974445) (lf 1107996566927343690) (lf 1974445) (lf 1974445)) (lf 5829873768000938803216)) (node (node (lf 981886983952621706) (lf 1157562553120800788) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 119860593516682) (lf 945837291111481364) (lf 119860593516682) (lf 119860593516682)) (lf 69827377979451) (lf 6862972507520915324956)) (node (node (lf 7181131823) (lf 115459526115396) (lf 7181131823) (lf 7181131823)) (node (lf 990910679573217428) (lf 909811794104107034) (lf 990910679573217428) (lf 990910679573217428)) (lf 3326229) (lf 9371927861033094037534)) (node (node (lf 11437260579666835947558) (lf 909804095509135372) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14832853149) (lf 1107976775717650470) (lf 14832853149) (lf 14832853149)) (lf 3457357) (lf 9150548926545760272430))))) (node (node (node (node (node (lf 1220741) (lf 9372026949020989390894) (lf 1220741) (lf 1220741)) (node (lf 12282388647) (lf 1125976880844144652) (lf 12282388647) (lf 12282388647)) (node (lf 16980353181) (lf 909818391979180070) (lf 16980353181) (lf 16980353181)) (lf 3277139)) (node (node (lf 26939175854093) (lf 9372081028500401651824) (lf 26939175854093) (lf 26939175854093)) (node (lf 12819325111) (lf 909805195020763150) (lf 12819325111) (lf 12819325111)) (node (lf 2072749) (lf 1126015363751673938) (lf 2072749) (lf 2072749)) (lf 8043483056850111528976)) (node (node (lf 33537051025421) (lf 1157516374034399258) (lf 33537051025421) (lf 33537051025421)) (node (lf 12249052440094493409292) (lf 1125981278890655764) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 13946306040904549089338) (lf 6862999529118679597084)) (node (node (lf 1417261) (lf 141303753916484) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 8781596019677272358938) (lf 1761367) (lf 1761367)) (lf 3522841) (lf 7600842277067709333544))) (node (node (node (lf 10403029131) (lf 9372026953419035902006) (lf 10403029131) (lf 10403029131)) (node (lf 12416622761) (lf 9224173754562449391628) (lf 12416622761) (lf 12416622761)) (node (lf 17114587343) (lf 7748542335944778924082) (lf 17114587343) (lf 17114587343)) (lf 3309923)) (node (node (lf 1243039680132513813) (lf 141296640262156) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1564833) (lf 801718803561332750) (lf 1564833) (lf 1564833)) (lf 139654084812974) (lf 8043618164838932889616)) (node (node (lf 34636696870927) (lf 91270269943844) (lf 34636696870927) (lf 34636696870927)) (node (lf 16040714443) (lf 8781559987581718446100) (lf 16040714443) (lf 16040714443)) (lf 2089087) (lf 9371864809538799108124)) (node (node (lf 131403519221903) (lf 1157562557281550418) (lf 131403519221903) (lf 131403519221903)) (node (lf 8120901705) (lf 1107976775717404708) (lf 8120901705) (lf 8120901705)) (lf 3326245) (lf 9150539916047970631720))) (node (node (node (lf 112710479093899) (lf 9298276008120105762874) (lf 112710479093899) (lf 112710479093899)) (node (lf 138001394393267) (lf 9076743917160580661260) (lf 138001394393267) (lf 138001394393267)) (node (lf 1826977) (lf 1071967769371164740) (lf 1826977) (lf 1826977)) (lf 3277173)) (node (node (lf 12215107736) (lf 945844441963970574) (lf 12215107736) (lf 12215107736)) (node (lf 178126521434181) (lf 8781559984283183562766) (lf 178126521434181) (lf 178126521434181)) (lf 1675407238955171892) (lf 6420241640352802766872)) (node (node (lf 1319069) (lf 91270270189606) (lf 1319069) (lf 1319069)) (node (lf 14027448521) (lf 945840589646364698) (lf 14027448521) (lf 14027448521)) (lf 1056881) (lf 8043564129339985739806)) (node (node (lf 11879686313) (lf 639588117464072204) (lf 11879686313) (lf 11879686313)) (node (lf 121510733439179) (lf 137447141310500) (lf 121510733439179) (lf 121510733439179)) (lf 3309875) (lf 7822338316140471222316))) (node (node (node (lf 43432789811215) (lf 9372081008709192351820) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107757) (lf 9076464695083194810382) (lf 8389107757) (lf 8389107757)) (node (lf 1621361844068098120) (lf 8781596046065551425610) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3391869)) (node (node (lf 50031738740763) (lf 909808493555621908) (lf 50031738740763) (lf 50031738740763)) (node (lf 1486246156383649867) (lf 1125977980356427790) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 139654554370230) (lf 8043492070646436053020)) (node (node (lf 12215189671) (lf 945853789087875122) (lf 12215189671) (lf 12215189671)) (node (lf 1744981) (lf 7748434236359582302234) (lf 1744981) (lf 1744981)) (lf 3293453) (lf 8043681222930297585694)) (node (node (lf 64324987412501) (lf 9224038646573628030988) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241869909) (lf 1126030756914511908) (lf 6241869909) (lf 6241869909)) (lf 3260741) (lf 9150485876150976970798)))) (node (node (node (node (lf 13490069637) (lf 9371765743541136310324) (lf 13490069637) (lf 13490069637)) (node (lf 16577388711) (lf 7748380185467472363532) (lf 16577388711) (lf 16577388711)) (node (lf 6376087583) (lf 8781596026274342125606) (lf 6376087583) (lf 6376087583)) (lf 3318163)) (node (node (lf 10035389090458612408332) (lf 17247830049) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12819292335) (lf 78073110495246) (lf 12819292335) (lf 12819292335)) (lf 1957999) (lf 8043492064049366286352)) (node (node (lf 85837127663781805736230924) (lf 909815645750247450) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 121509793849485) (lf 7748380189865518874644) (lf 121509793849485) (lf 121509793849485)) (lf 1144052860663316666) (lf 9371765730346996776988)) (node (node (lf 11068316686594672459788) (lf 141300801011786) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1777879) (lf 1071941381092343834) (lf 1777879) (lf 1777879)) (lf 3375389) (lf 9150368779262130241576))) (node (node (node (lf 13624369291) (lf 8043699252721969889338) (lf 13624369291) (lf 13624369291)) (node (lf 16711622809) (lf 1071933684510654476) (lf 16711622809) (lf 16711622809)) (node (lf 778329) (lf 9224281861844227407922) (lf 778329) (lf 778329)) (lf 3309929)) (node (node (lf 117108525670533) (lf 1157562552583929868) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548449) (lf 8781451897892126474254) (lf 1548449) (lf 1548449)) (lf 1974385) (lf 7822338300747308433424)) (node (node (lf 10551960966121102983182) (lf 141300800765988) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 14966972559) (lf 945837292588253204) (lf 14966972559) (lf 14966972559)) (lf 115457138711704186634616894) (lf 9150566931048665137180)) (node (node (lf 1071961176731410598) (lf 141303753916520) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14564384969) (lf 945853783786012708) (lf 14564384969) (lf 14564384969)) (lf 3326247) (lf 9150666016837537234984))) (node (node (node (lf 112709673787525) (lf 8855392028460266979400) (lf 112709673787525) (lf 112709673787525)) (node (lf 855787295844221082) (lf 1125976880844701708) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1810593) (lf 115455700910148) (lf 1810593) (lf 1810593)) (lf 3252619)) (node (node (lf 14362787998) (lf 1071945231530573838) (lf 14362787998) (lf 14362787998)) (node (lf 1687752) (lf 945833994053369870) (lf 1687752) (lf 1687752)) (lf 1684415537923154006) (lf 8043618169236979400728)) (node (node (lf 160531650773029) (lf 1157540564095877158) (lf 160531650773029) (lf 160531650773029)) (node (lf 16174948553) (lf 1107970178647621658) (lf 16174948553) (lf 16174948553)) (lf 2105585) (lf 7822230222052832739358)) (node (node (lf 32439284441139) (lf 8781289767206029213708) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003542139035) (lf 111058459639844) (lf 138003542139035) (lf 138003542139035)) (lf 3359035) (lf 9372026947921477763116))) (node (node (node (lf 43433863667727) (lf 9372026966613175435342) (lf 43433863667727) (lf 43433863667727)) (node (lf 16980091067) (lf 6567734522651896659982) (lf 16980091067) (lf 16980091067)) (node (lf 7449960523) (lf 1071967769371410506) (lf 7449960523) (lf 7449960523)) (lf 3506557)) (node (node (lf 87421711769739) (lf 88520618999828) (lf 87421711769739) (lf 87421711769739)) (node (lf 113813212455051) (lf 7453178241490100633620) (lf 113813212455051) (lf 113813212455051)) (lf 66528440393785) (lf 9371657643955939688476)) (node (node (lf 57728185999397) (lf 97867340349490) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734814781461) (lf 909811792090791962) (lf 46734814781461) (lf 46734814781461)) (lf 3440913) (lf 8043708244528061857822)) (node (node (lf 103366442524850) (lf 693631312992616460) (lf 103366442524850) (lf 103366442524850)) (node (lf 8389369941) (lf 8781451911086266007590) (lf 8389369941) (lf 8389369941)) (lf 3457353) (lf 9298086850338686091310)))) (node (node (node (node (lf 13490135185) (lf 9372026952319524274228) (lf 13490135185) (lf 13490135185)) (node (lf 3825639465) (lf 9076545758776975998988) (lf 3825639465) (lf 3825639465)) (node (lf 8523603999) (lf 91267250585638) (lf 8523603999) (lf 8523603999)) (lf 3473761)) (node (node (lf 7674638256168252850316) (lf 725164211797442572) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17114325167) (lf 747675608032788494) (lf 17114325167) (lf 17114325167)) (lf 62129856700463) (lf 7600833256674315042832)) (node (node (lf 121506572230797) (lf 88521021653018) (lf 121506572230797) (lf 121506572230797)) (node (lf 990906280989769868) (lf 7748434233061047418900) (lf 990906280989769868) (lf 990906280989769868)) (lf 68727732084797) (lf 8043618171436002656284)) (node (node (lf 1433647) (lf 111061479882826) (lf 1433647) (lf 1433647)) (node (lf 16577650899) (lf 1107970178648277018) (lf 16577650899) (lf 16577650899)) (lf 3408159) (lf 9371765736944066543656))) (node (node (node (lf 42333143965709) (lf 9371873833230728282170) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228341787) (lf 7748542315054057996300) (lf 4228341787) (lf 4228341787)) (node (lf 729169) (lf 9076743938051301589042) (lf 729169) (lf 729169)) (lf 3285391)) (node (node (lf 954848893111279748) (lf 88520215789582) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 2105529) (lf 945833992576860174) (lf 2105529) (lf 2105529)) (lf 1153054011731607728) (lf 9371927853336512643088)) (node (node (lf 10671579279) (lf 141303216980004) (lf 10671579279) (lf 10671579279)) (node (lf 5436465169) (lf 81371645935636) (lf 5436465169) (lf 5436465169)) (lf 140204578824415) (lf 9372080982320913285148)) (node (node (lf 3288719377) (lf 1157562559160598638) (lf 3288719377) (lf 3288719377)) (node (lf 1794139) (lf 1107983372787269668) (lf 1794139) (lf 1794139)) (lf 3260715) (lf 9372080988917983051816))) (node (node (node (lf 112711552835717) (lf 9371927884122838220872) (lf 112711552835717) (lf 112711552835717)) (node (lf 1126004372998078618) (lf 666610812592488462) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2105553) (lf 7785480260) (lf 2105553) (lf 2105553)) (lf 3449251)) (node (node (lf 10330573028833030774804) (lf 1107974028549603342) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 57729796874309) (lf 9224317870850037137422) (lf 57729796874309) (lf 57729796874309)) (lf 140204444672215) (lf 9372026936926361485336)) (node (node (lf 30239724216359) (lf 1107976778603741222) (lf 30239724216359) (lf 30239724216359)) (node (lf 1522266157846528083) (lf 7453232287984164061210) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3416479) (lf 7600896314765679738910)) (node (node (lf 102816619602099) (lf 666609713080860684) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003407855819) (lf 1071972167417741348) (lf 138003407855819) (lf 138003407855819)) (lf 3440961) (lf 9371756733043346669614))) (node (node (node (lf 113810124955787) (lf 9372026969911710318676) (lf 113810124955787) (lf 113810124955787)) (node (lf 16980091037) (lf 693632414920163342) (lf 16980091037) (lf 16980091037)) (node (lf 876619) (lf 1071967769774112842) (lf 876619) (lf 876619)) (lf 3473791)) (node (node (lf 981871590655615114) (lf 141297177231380) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 981897982156300426) (lf 801722100888141844) (lf 981897982156300426) (lf 981897982156300426)) (lf 140754200232120) (lf 7822194192156302082076)) (node (node (lf 3959808045) (lf 1157562555134066738) (lf 3959808045) (lf 3959808045)) (node (lf 119311307530389) (lf 1107970178647883802) (lf 119311307530389) (lf 119311307530389)) (lf 3178773) (lf 8855419026968287068190)) (node (node (lf 103366442524820) (lf 747674506507878412) (lf 103366442524820) (lf 103366442524820)) (node (lf 14832853205) (lf 91266444984358) (lf 14832853205) (lf 14832853205)) (lf 3260747) (lf 9298113871936450363438)))) (node (node (node (node (lf 109961364504708) (lf 9371846809433940754486) (lf 109961364504708) (lf 109961364504708)) (node (lf 8120639513) (lf 801717706465624076) (lf 8120639513) (lf 8120639513)) (node (lf 14967070879) (lf 945853783786160178) (lf 14967070879) (lf 14967070879)) (lf 3162467)) (node (node (lf 46732801155093) (lf 141296639967244) (lf 46732801155093) (lf 46732801155093)) (node (lf 96718788214909369626001440) (lf 8781397854696597929998) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 140203907735727) (lf 9297942718657935556624)) (node (node (lf 8117414157133615939732) (lf 141297579884570) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14027448523) (lf 81370840334356) (lf 14027448523) (lf 14027448523)) (lf 14020102025498824769596) (lf 9371783744745506291740)) (node (node (lf 7449468967) (lf 141301337882706) (lf 7449468967) (lf 7449468967)) (node (lf 5973401673) (lf 945847186716147748) (lf 5973401673) (lf 5973401673)) (lf 3195173) (lf 9371846801737359360040))) (node (node (node (lf 1207006484530069517) (lf 9298140900131284402234) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8254873651) (lf 9224281840953506480140) (lf 8254873651) (lf 8254873651)) (node (lf 1827037) (lf 1071954575634579506) (lf 1827037) (lf 1827037)) (lf 3482023)) (node (node (lf 12282224793) (lf 88520216051726) (lf 12282224793) (lf 12282224793)) (node (lf 9445588753034933305504) (lf 1107963581578117134) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 68727329169461) (lf 6862891440528599253016)) (node (node (lf 270365) (lf 137449758998564) (lf 270365) (lf 270365)) (node (lf 7583965257) (lf 747682203089272858) (lf 7583965257) (lf 7583965257)) (lf 2105473) (lf 7527046288075924013086)) (node (node (lf 7583703057) (lf 5460875833932270125068) (lf 7583703057) (lf 7583703057)) (node (lf 50033349713947) (lf 6979878948) (lf 50033349713947) (lf 50033349713947)) (lf 3162419) (lf 8855220876281263800364))) (node (node (node (lf 7527046286980976582788) (lf 9372081006510169096264) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8389107771) (lf 7453151216593801478158) (lf 8389107771) (lf 8389107771)) (node (lf 66528037642313) (lf 1126030756914511940) (lf 66528037642313) (lf 66528037642313)) (lf 3277179)) (node (node (lf 1269787) (lf 747686058761961492) (lf 1269787) (lf 1269787)) (node (lf 1712329) (lf 1125977980356329486) (lf 1712329) (lf 1712329)) (lf 139654621749462) (lf 7379409283991684235292)) (node (node (lf 1324087980348211239) (lf 909824986230177825) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 120410953392339) (lf 747682208323780634) (lf 120410953392339) (lf 120410953392339)) (lf 3547567) (lf 8855274911780210950174)) (node (node (lf 12483739827) (lf 7453151215494289850380) (lf 12483739827) (lf 12483739827)) (node (lf 9224371956933029675210) (lf 130849266532388) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3547567) (lf 9150422825756193669166))) (node (node (node (lf 927837190414786698) (lf 9372026973210245202010) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4228309023) (lf 9224065669270903930894) (lf 4228309023) (lf 4228309023)) (node (lf 16980517069) (lf 1126010965705261130) (lf 16980517069) (lf 16980517069)) (lf 6420169578360718196752)) (node (node (lf 1286173) (lf 88521021095962) (lf 1286173) (lf 1286173)) (node (lf 1679437) (lf 81370840072212) (lf 1679437) (lf 1679437)) (lf 68727732002875) (lf 7527055294175667142684)) (node (node (lf 163831125229612) (lf 17247830084) (lf 163831125229612) (lf 163831125229612)) (node (lf 990910679573217428) (lf 8781559990880253329434) (lf 990910679573217428) (lf 990910679573217428)) (lf 3408153) (lf 9372026940224896368670)) (node (node (lf 93696104730989123407855654) (lf 945832893064970252) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832804045) (lf 1125991174495567910) (lf 14832804045) (lf 14832804045)) (lf 3539277) (lf 8855419035764380090414))))))
set_option maxRecDepth 524288 in
private def p21879 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21fc04b81211a7a21bc35c87350efe019c07188b4991f186c2c24951991e254266bc02d0005207e134810e8f4312ec40f479f8a9e15243cf845f0f411e7e2a785490f3e2162308c8910c21185621e85718b02195c30a455b8ab615c2652c0070179224633a859490cb036436c486381ae20ac087464d8cb61932430c2bd05a6032403b80ef1a7921361ac8cf303a120c62a68549073a137a414c0d9019520861de8d4e90270f046a747a188ca1ec23cfc4610f3d15d631d81508abf157c2ba45538aa632923b6c5e10591187e30f845c8e4f117466b82e684c7098c369c54b0a9e1ace410848c8adb0b1428cc63b029d098e414854b0a9e15242a6886510ce218c29f844d057a0ac401988610eda204c1318219135a224422f8461109a1e8400c801b0d661b4c0df83430756023c2b6856f0ae2155c2ac855b0cce16042ec851f0a32035c14f83f5013208e4393811f01e220c23b6c0330a96153c2468861105215242a6886510ce218c15e82b7056226b444881f708be118404c884d0f42006400d80030d661b4c0138025008a06fc10f8d3d123e23543938d29024e1db2430c54d0a9221942a58867056e0ac425d84b9102621840fb8099016202ac39386d3027e0fd4134810f0756087c6ae482b8b2219a42bf463d8ab618f2414c54b0a9e1234002882185760ac40ca480f8a9a1524270470f800a000a366c099070913be004800289db00a4001410b805e000a079c5490a9a20a42a5882b0a7e114c22682b705620aa407984e1111e26bc4d684ef097212ec2768821101e0e1405881ef013202ac38781df0d9a0fd413480d70afe155c2c886670216147406f84f904a535861e1898c9a37050406b4827837e0d0c259481f84c6147a3cbc6690ccd1a9635282c88aa311742a8861e8d4b17ac68a81528c7716942f4c60f0bd1169e2d38d1b059103ce31d85490a9e209c2a6882908be207c23087970a9620ac22682bd056e0ac40f78019002a006c40786a50d9a12ec10c8143037e0d0c1d589711276078c47b80d70b0202d42ac80f30ade0484019808e8c7715242a788270a9a20a422f881f08c21e5c29f82bb056e0ac415481db02ea07dc00c801b02d2026435286cd028606fc1a1821f0756035c2c085590ade18ec04684b100c2123c0d945878abe161a6afc015000523ee47d84eb11e135762c885570afe035a6adc9bb047e25c26acc2c50bc311742f08d578cb2187a6aac0070005209606c80c6903b164c2ae866f0a3d03ce2a585491056000c07880f3103a20946a9c5010a1e26ea6a8c24d03bd353e11f8cf49a9b00ac07e4d4b84a203f26a4c24d01e9351e09b80f699970c046654d45872a0b4a6a1c02b000535060f481529a7f061c64b44278a92109c22d46fb87fa03cc090426784ce097c12d86fa84cf1bcc133871c9a7b0aa4222813881e303c4001489f828e0ff444f4d3b804e000a44fc41b08b5227644e889f057d34e62ea829e992f117464b81809a6b34d414f4d378abe187230cc55d0c3210f269ac5d30ce719d4339493f97ba0efc5e9492d925a24ac15f41c7838e09c40ca48e1927e250415f48df91be238415f4d33850e093a698c6370b6d34be1738cc7998e060a696c5f50c0934a61348d289a5714d427345cf8cea173a299c5410a6534a62a183f5053e043c2ea8d278cd21642692c29f0c7a18fc2ec4d238c0a3486327865c8c43188422e4d1f99be16a2428c54d08a611341c2837510a1347618c8cbc8aab15542dd4d1b8aaa17aa311c6230a9205542a782bb0552129425383310359345e23b82eb198e06122d7c5550b5d34462a78549094917d632785f48c47152c2a4850b0a9615241db86230a1a344468b45b58b6a053c2a985a09a330db467e4d17934226040aa854d0a96114c22682bb056e0dec4d9893702ea26a41b6816d0f521e9c1ad84bb0c16054468ac5550b4d344e2388ca29a2308c464845518aa216740a94d0f99be16c2686c36d1a170d6c684c2c91a0f32dc30045778cb215da682c10101d5340e1c3835c9a03074c679835a99ff183c30446258c4a117267ec45d06b6189631286078c6e181a67dc2d5059d33e60cf818099ef0bc40014cf586ba0754679c6090c1e171a678c1e519df05b40a846238a9615241eb86230a1933b60fd8cd588ba33540ea4ceb8202029a674c1fb03a9339e312845c99cb0794671ccd919c3054c2df8cdf8cb2167266eccd919b7335422e4cd983ca074a2b1c6590ac5335e64a85f499ab1894669c6370b89334664c8182999f0bfc6614ccd88c2263a65eccbd05d5188e1188c910c45332e1748cc999720b12663c5b9198b183c2fc4cc3997a0ba2648c4711921330649d816d13591ebe2a7854d0a921ed43d784950f1d188e1db854f0a96265423b8937135205b422e861f0c4615442a9859d0bea053c1748cbf830e0bfc2464cbd993e17d265dc2e9059232e62f88cb78cb2178265ac025012201fa659c457088a0e5416882d30196033c19980771963004c0014caf8a9a1524656c39709bd1ffe2a785490ffe200c24982ea995704040204ca9800a329e0128002994b16d40c14ca388ba325c0c24ca18c9e16d264fc553193b188c22e4c9b872a0d92648cc911933117464bc5b5192b193c31145ab8cb616aa649c19f08e20612648c19f0309323e0cf89a8991b0aec15b816102e9) (ReplayFast.packedGroup 6 0x1fc43f787e909fa03ca24bc499092e011221bc91b078626da209c91b048626da1f8c69d0d5a01bc34643ef80ce01a43a343a78a9e15243b98771092a1d121d0ccc50c710d4620e853c851708140ef828b018d0d361a683f908b50cee1a880968247051c09142ef84d2147216ec8910cc906f621e86110269043e09f8265006a043a069c21f075610f42b880d2802b06f40028ca7002906f62a5854905760ac40de8007032a104c3e8893b031a22aa0dec44d08ae1b4c18b8cd70029035e28c82c6813f0654029c3170919005e0048d3a802b0b742a585490a9a22240228453089a0aec15b82b1002a07dc19d881908c21edc0ba801b00a60e1436c809f10f1005616e854b0a9215344448045074211843db804505760adc00a85490a96006435d8099037a005c2a6888900361b641d5821f0a7e050c06b85850c361904258848f02ea0ac41548003074e323410382ef03de0b2c43080b4874f06cc0b443a181320b742a5854910ca152c2a4854d11120eac00b854b0a921534444821f111e011429f80d7037a161430d864109650b762a585490a9a2224022885f067e117c1d382dd0bde18fc2c1888f067602641d086d9043e035a1d0c5490a9601142a6888910be117c06c833b935a24d42a58549056e0ac4255421d872a0b42029c54b0a92153444482b705620fbc47b81f711ba011c40c81e511c5014604e83f10b29005e2a585490a9a222402282bd08ae114c22682bb086e10d41a1833b0d76219c04b8019002e014c02880330f6e1b643e88737043a09942ca809d074112ae47881f703d220620dec0450a9615240de81bf0f6e006435d44138a9615242a6888908a6113415b82b103ee0e1440c84bd10f10e8604c838510f10bbe2a5854910e6011440684970a961524439854f101a12ac03488d08433186c2b941fd837e0d0c0454131801213b2097c13f04d20fd440e881e825b0e54064411f8c36164a043c0870e661c7c07386ee810f021c3b280e3108102fe05f8243047a25da079c0e7124903062a58549089a111428683e4817f249411f890a816734942594089808a15342a4884908c21e72043c0e501c21df2022c2b1008a113415e85490a9e021c39a8123000e0224090854b110e000c07886fb108a354c43f40898562011422682bd0a92153c04387350246152c443854d110a12e425d81fc810f152c2a4854f110e0fd40438557056e14fc2a688850cce1e8440b82b104d2147c0fb84b910ee02cc044804505de000a044c54b0a9e011435940878a92153c09f854d110a15fc04386d70756087c06a40878a92153c043881701b20adc15881f6810f165c2bf85490a9e04fc022854d110a115c15e82bb023e1b5c043842f074221ec06080c30efe03cc13f813500c2025c35c85490a9e15344428087074e21641d0887b0afe047c36b82190baa152c4438269027e14fc06080c30efe03cc13f829f0376006c3d840878a92153c2a688850a96221c25d804511560af42a4854f0a9a22142bf811f0dae04c410c854b110e12ec29f865509e217542cb8269027e011422b82bb0202022443d80c101861dfc079827f025a0a7c03080870ab1022630985970a9615242a7888707ea04fc022854d110a14fc22b82bd0576133407980bf0efe104c21e812f00c202242acc0970d7104c62a4854d0a9e22142a58887097615fc08f86d701b223da08fc219027e0eac04d80d2808b152c2a4854f110e1534442803302621b5c0a083ab043e011440b8561000a21bc0014045808a00142ac80030a92153c22682bd056200940138029023e22d439a4559808a15242a7854b110e15344428453089a12e41c2887687df23ec47b40478a9a152410484e0808b00142a4854d0a9e221409886d7043e0eac0a080330a96221c04c83ef0006035c2bf85810aae15642c8856f103e1cd40228043008e1f3c35c826303720cf404745958282218a1f7c54b0a92153c44383f507de1cd405888768b1f195c2c045618e6a0fd404d8d5d103d15762eb829e8a37050406b808f06ff160432b856e83fb21dc0588816826300cc002854f0a92152c443853f000604c443780990e6a04fc1fa8269103e164c2ae866f0a3e152c2a4854f110e153444284b9097621dc055881682630014019854f0a92113422282bd05760ac41548003004a009c014886f1a7a1cd43bf837f03fa03cc061887b082604c407180e110fe21141f2824f0c46081c0d688bd100e129c10ac1a312a504c62a585490a9e221c13483f5027e14fc15882a9021a163c2c985610aba165433781310a3609ec27c8253108907f62a585490a9e221c13483f5027e14fc226844504fe07f4086858f0b2615842ae85950cde04c428d840f09f20f9443f41fd84fe15242a6854f110a08542a5888704d20fd429f844d088a0ac415480e301c221fc42283e5049e13e431181cd0a3607f433286750b9522d62a585490a9e221c13483f5057a34f43bf854d110a14fc226844505620aa448f88d501c60384093887f108a0f9412784f90c46073428d89550cca081c2b080f30b9608540fe437f8a92153c15e8d3d0efe152c443854d110a114c2268445056e0ac425c84bb10ee205c1bf81f1072a033c1b2820703ae0f94422862301c2241a437c54b0a9e011c022848c85df153c2a48457089a0af415d82b1062e0bc4016802f05de)) (q (ReplayFast.packedGroup 6 0x124c40547cb996a027e2a7854b08ae113415d82b1013d1f060b6816b02ca254a24cc7cb09321f023e5c4970a9e15243e584950f99358e014831105f11c7e0c6871e9ac308fc3a24d5d8a9e15242534d5785760aa468881b29aa7000404b81c90041353608e812104e602ea69ec3f707c934de0d881b30382059a698c2950271230645f88c108b534be1ed836288d313ac2344817832e205a431c23d10c534a616a82d09a4b1e5c69c487383f221ca691c1f902cd33ce1b3836099730f6c1b24c9f87b6326a48ac5150985229645288a3057d244e48a8913057d3256275846a991b07ec0af492586da131a48fc1fb03a1130e27584c292370db4589490b849a1b5a47dc0d9017523de0c3818291e30e1c16648e3877e327422e85f519fe183a46ec359116b0b541c382d090d721ac2fd4891870e1352447c1f903b5221e17f82e8910b17a4164487f872a0d8202fc1970309017602f800100b90d46288850d05260d422a9c5530b4121ee0fc84d090f308f4674487786f20d8a3bfc4eb0efd196e16a865a87a70f241e9845a8f6b0d6430286010bea32dc17387b505851ffe3ff835c90e707840e848718ace0102437c2eb10db34b41ad411781ee051c08b845a90d715540c04867843e1772432c1a30301218e0fd873490c3166c14f485f81b2001c010485b83ca074242cc19d0301214e0fc816b02cd21460f0884d89d61312422c149028a032241bc65708b920d60158827826e01ea40fc3bf1985207618c87269033079c0e84277880e09dc09145378a6e129232dc65b059d205e0fc81688ee732746508181032e187c66f816502d6053a307c60f05d60e1c3b94807877e0b3c1688319070e0bac696860e8fff34b43a347fd82a61fee118861a8fdf0c642fa82ea8fd733fc2d247e9835605923f3c331059d1f961b881e710991f460fc87cf82d2059c0cb816b0f611f0e1df860f047a181467a87bf99421eee0fc8185032e05a23dac2d506320b3a3d8c5b50301191e1b786468f4333840e8479f840e05a23cec14f03021e460b5878f832e05923c4c4eb0c421934269478786da0d623c2c0d9016d1e0e11881848eff133c2338527095e12923b9c31905a519a627583710989196e18c82e68cb309340ee465799fe0d62327cd2d05d1191e68483588c8b009c08880fa8c7f0b9c65c82c28c6f0efc11e82eb03aa17242fd462d877e0baa315c1e102a5186e0f081dc8c1f0efc1ae45db896218f42ed45d188de1ffa069c14101a50e9604c885080a30e9402842ef8a860bba2a0c5450f41043609f810c8a5f150429745318a8214c2047c143011d022e0a1808a81ab050406a451f8a86147a28ec5430a3912c62a384b08b37186c2cd45c98ba217222c6c5d10b1915f62e8857c8ad317442b4458b8c1e162a2bdc60f0af5159e30785668bfb18fc2fe45bd8c7e16f22f6c6570bd9173632b85cc8c1b19a430646278c6e191a2c4c6370b1115e631b85788acb193c2b2461d8cb618b230bc6590c89184e32c862a88bb189c22e443d8c3a10f22edc61708791766309843c853f176c14f413d8bb20a7a099c13d026502360a1808c826b04f409a43518a920d4219dc14b067507f60a181fc8ee3151c41340978296025a08ec1470239046e0a3811a8243051c09044b78a9e12da3a3c47705d113de2a684f68a7b152429e44f58a9a13d2279c54d09e504e60a281388a77152429d45398a9214e2292c54b0a491d160ea85c503051cde28a85108bbb0a7c21e8d370bb9174e2e9829e8bbf0a7c2ef85dc8e6b07540c285c59a621712048c13700f9016e012809100b518d619882d28b0306040ac814e854b00ac2c041b588ba325431a41b183620a940da458388da160a399c4ef03ed1c7e2ce814e8b2715342a484e103f211743138cd50c1e15842c946fb815a07da377c46d08e626522acc54b0a9214322abc5570ac2156235cc54d0a921ae22acc54b0a92156236bc1371a991b4e0028d3a8d73082c27040118022031a359c54d0a96216c27d88528d5b13ac26946518c6e194232fc6370cbd18462a7854d0f0e1fb423087ea8bf315342fc86110f1e117c3c24215833a085234ec0c90d27003403d459d88ba355c2ce468d8d1a358448a468d87820ef448846758a9a1524022888308c21eb2333c54f0a96011443e84fd1075198e32786348cbb11b429486388cab14a4283464188e60f0c17546398a0e327c32e45f98a9e15342fc463390e21fb424a886c8b0b06340c144638a9a1524022879f0b0a118c42e46298a0e348c1ae45d78a9e15342eb461188c2118c3f346098a9615243c9879109f61e2a2fcc8050f1a11943f245ef826e033a2ebc7fd0f1211843fd45d583f233522ddc5bb0a0e174433145cb8c4a0d722c9c60906b9164623a8ca28b0b15342a4879f0f69160e294849a8b0304dc041457f8cb618ca2b9c60f05fe17e417345718c5211722b0c5030a0200522acc55710d613f443445578a961524419883709f620d228cc4770e4d13c60b68782896711dc69744ab8a92005440185010fc512663df84930f750e9e3e186f3006e1a4a15ec19d192d03ce15d8061055206cc171844d088a0ac412983e501e60af43ec8833034610da15ec2e3089a11141f282bd00c234f418d84370eba01bc3ed40f385c6113422283e5057a018469e854b0a92104c0d1831b074e) (q (ReplayFast.packedGroup 6 0x32bc26f89a1070e0db41ac860119be32dc25c814e84c710dc2388262886f0bb4255854f0a9a1524229844d135e10dc65784df06f6267c4d683870ff21fcc32b849084c70cd417684ab0c3e337c65b84b90aa2053c0f081e502d605b4131816512b1098e229844d195e0dec268836d04c60b1c16a846289a325a4023894e89730cd400a82ed0956153c2a582bb056e0ac41548187031a123417f8311059222b41b68caf114912ae418898685db00546ae854d0a96152422b8453089a1114176898112fe11c42758633065223040d1880b0a5215c44c484998aaa104a176c335002a35742a7854b05da26a40a084eb093215c468a814f030e06342468311115112662a6854b0a92114c2268475136e142c1eb83b713420dec1b687f501e605e42d2814e85db11c400a861f19ce184c32882ed086e13ac3198329117a05a40b281f902d6134424a8468886f00546ae81a312a223346b6816485db0cd464e86630ae2155400a82bb05620bb421b8d63032a229c24bc18d093110de2a585490632160c4d884138f061432176c335193a198c2b88555002a153c2a584eb0f9a18cc2c182ed0302061c0c6848d062222ba176c54b0a9a202419a80150a9e1524229844d0a160f5c176837b091a1fd40c384bf0aa10cd600a8d5d0a96152415d82b705620aa449b8471066a24f42b88c9d0aaa198c49a84eb0f9a18cc19488b9034606142c182310a1a238219acd5d126e11c415b82b105760aa4496854d0a9232bc26f8933070e0db441b42e586ce21fa131c54d0a961fda079ccff0bd203ca10ac8b5058d071e1b6835681e70db416388b506ad013e1808726802b071c2a4854b002a142c1db804f08e2188c4a580f31939071e2a4854b002a143404f82b102d2001469d82071a65005600a8941009e153c2a6854905760adc4d881c712b605d40cf816d0bf21e343d787930926184416584df0bae132c4de41c7809e00544c48941133a11c42a7854b02ca05ac4dd845d0c3e1dcc2f48cdf030e054424682ff0e4e0b2425e87cc81e7153c2a58ca10bea0bac3a384970185013e00a8d5d0a9615244ca89b70a1a142c11883b7126e11dc0a0804f030e03062da8182809f153c2a58ccf091900566ae86ef002a26544c0804f0632027c49b80c10282071c0c380f3002e23ca0e3c14f0b4a21d42d041419aba1f044d440f38a9e152c24682ff05ce17c465b82c906ea26ca060cd5d002a013c18c89950dde13e42a5854905620aa4209843704a603044208805107d013e04f8d5d09f200544ca814111a203cc02782d3089a11140e38d4507bd071e013816909f20ac41548207018a352a0a0c04f05a6359c167404f809e357400a82150f962342027c0151aba2654377804f0a9e152c22e8571198a15543a380c3997e0602027c5611945005600a86d3013d013665783de802b005427c854f0a960ac41548253018201342b084fb108612543f0404d8a96199c24a85570fb5005627c8d5d05620aa40278253002a030c6a18141013e153c2a5804c828313e415482b1009e094c6ae8015106a030e22b84450666351200ac4f905520ac402782530972071c0eb844d088a0f7c00a802b00060116002809e802b357422b844506660b4c3198015008a152429f82070186031445e86cb0e96200c3eb87f102820eac20a83eb0a820cd43cb85d8838f113427c844507be12e415482b1009e094c0228d5d0a92115c0b481db09560ccc45e87ed10061fc43698317038e098c3c982e5199912ae09b802b1a861a4c063404f8972077c25c820709550136026804f0919071e2a7854b08ae113418b81c7091912ae27c8d5d08ae113422287a5033e12ac1f283df1a8a0e54199802b026e1a746a147a59aba1bbc4a58d4f129613e42a4844d088a0f7c4a784ab077a22f442086d70486241a2f0c3670ae717841634557892a1e9225cc4f905620aa41288d5d0dde113422284b90aae32bc40783df0ae5155e6ae86ef12ea266c11f8d7512d912e61588d5d056e13242948d6b013e07bc2ab8cb30971155e22b8445056e0aa41088165097235141ca833305a200946af44b9802a13e415882a904a215342a4845708a61134222837b07be12e424b855706661b5c05f868d108135ae29484f905620aa41288d5d0dde15244cc8d5b1aed353e6a2831911ed25b66b588f68ae707e42b989650ba308fc66a4573901e15242a684df070e07e46578d5d0a9e152c2e889a112d208fc39a874503aa125c0c385c70ae612322e8c3bd1a9e25b41ae86050bea0bac24b85d09aef1f8c6bac49711ed35ce45a846a8c671f342a7854d0a9218ca3f6c7cd0a9a115c2228333117a1fb266dc3bd06b933061de85ca91ef117466285710aaa153c2a5872705d60bfc2b088f7091921d66628ca105d615840c147d599b6074225cc4b919821fd225cc4b9097e1f52427c7db0f4b13f440044638a9e1534231849510ea1e94232884e935b267c1b689ac9ae30e741694d6b8a9e15246b587e29adf0e741684d6d805a0ca403f801980320b3a3fbc7f50fee330625d87d28c1326ec660860891ab068c46a4d6b89261f72248c49108b935a6310861d08d5359e0b48165003235960628080917b068c0cf88bc8933153c2a48498996b061c0c04c97833e325a4a9c18d0ee519de31e8676900b13ec65e47cd892e153c2a68549100a) (ReplayFast.packedGroup 6 0x16ee1d685b58842095a2d9c4750ba1164e29a84de8aeb0f5c17d4559805a0bea112c22509ed155e1cb8360845b08b427b454f87ea1e5c693851d04860432149c4230526137429c445b800e001409141198232002405a43d39056346a1dac3b509ed045e1fc83ff06c5005600a8116869b00541e942bf802a0d32155c015113d095e00a845a84ab005415f41f584aa0a8412b41f383ea0aac0f942bb85761dea2a6c0e30e39152e11f85908a931f843f184fb0fb514fe16485e90c91143667f864889cb15d416344e186520bf2269c3b71a0513461b88cfc8977079c40a44b9850a14c2255c1e70fa912660fc83870fc9115e391876b01c220ba154c2a90de9114e36d874101ca1cf2226c61d0c9a11ac42984d2888b0e1c68e82d2874b090c0c2409180560242176c39d04210aee41f80e10e610ac611f87348553038c39f4263840e031a02dc00500b5094625d859d02a108761df835a82c30db4163414199a60742088c009022202f2041c02d0105030e0d18ca2817f00bc1ec82fa813f13ec3b240898aaa061202fc4c90a5d014e30b861e808b0b5410e40158282014c2a58549002a26742868053028200544ce804505aa152c2a4844d088a017c4b2824d0a1608741f0405f85620aa40e6824f0da6027a00ac475002a065c2a7854b193a3284131814100a611d464e8ca108ae113402f824312221b4c18b405380a60c64061405399f60112026c1e902a1011e0c68d40808b011c00a82bb0552013418c8d11036601146538141131e11dc00a81970a9e152c22b844d062e114a026c0470282030c4c74047874a011c128804d0ab205044ce8475047e15342a485d509c101361d28047002a065c026880f03f20bb2026c3a50a9a15242708047039a0e941288559017e013400a82bb055207e402981610dae06b2029c047074a09442ac81cd1ab602fc02682bb0562022424c88fd0c8a065402944998a92153426f83870fca12e2026c3a5008e09442ac8141089a11140264251839a050400a81970a9a152c2a482b1055208c4128824f0a16137c27083b707b60e1c0fc8cf5131a0bb623b8734808f0e9415882a9008e0bb435c825085db1ae40a0849912c9011e1d28141002a0aec15485590aae12ac0d7804705da2592255c3a50ab2155c2688141002a15342a4844d088a344429f8caf02c2011c1ef896909ca25941de82cb0955155e35c897689a315640a0854d0a9211342228089195a0f7a25cccaf134d119e1b6857287cb11dc1f240c3802a065c2a7854b08ee15c4393855501850e961d2855713760e942ab89bd09a200540cb854f0a9613ac23b8c9d0c42328430e864d030211ac233818702d6123417f8727063234444db84b9092621ea2abc4d1093300540cb854b0a9211dc24c44d1828225ec1d2899d133600540cb854f0a96152415882a909a22634311850d0a16252c11883db125e266427585570bd20b1416382ff06ce12341b08187049e0e1c0bf85b30b62193466f84d302a615860fc81e103b5155e2758231002a065c2dc862f0c92194c235816b02ce07e4269838702fe0d840a68367109913460a0897b0a961524226844506aa24bc2ab85eb0b9213444b2850d0a1609341f044d18a96152426882310a19155e0a082c706da2662268c14119b2266202fc05f00290f9643582e6874b0f941d2408989a202221f2c015008a000c23a84f90282065c2a78549089a111415d82a9013e009401381b307ca129418c82cb06ca1a342ab85b9030a090c47b89108aaf3314175899912f603cc4c6453f802a153c2a482bb055206bc0d68331094901160a08044811302242b0867480a705042a7854b08ae113402944d18a9e15342a584d10ac213ec421884708c21e6a268c54b0cce134423087ab09fa1e62268c54d0a96133e44084fd107906d60da858289730aec1548167035d0e9623a82cf063223dc1d2409f8282027a1d2c4b909f205042a68549089a11144bd899b09d621741d286b311d60f9400b809e8973050417689988957152c2a4882d10ae13f442a42ed88ea11742b88cc50aaa11d400a81970a9e152c0c08185030e1584443848c856f19dc258414185da0adc4c084b9131211b40a08015032e133c29484aa899f25fc310864d0afe0bb44c0849b06320b4c1c384ab09d6133a25cc4b9002a065c2a58549093312642b844b9856e0bb42388980892f11b422e42b782820054176819705760aa40d9802d0652358c16782d305f20bf416a838705fe0edc16285e50bce328430381c71a8a0aec15b82b10552268449988a5031a11c40c0449188ea0602231c3291ac50bb62a7854905d90cd616a8d6e8283005415d82a9066a0502229cd3f0919050600a8d57028234444d9846d130a00b417c82ff059e0b546ac44378b760612209c00f00f90cd61938329036505064dd854f0a9205044d982ed864e12920a0c48f002a0aec1548471028206ca131ccb509190506016832905fa0b4c1db83d7070e172c4d240158a9615246ae8015028226cc2388263137232746508663066a0ca417688d5082626ea19ac141002a24ec6ae89b305760ac46b18195092e22aa176c319065223542c14263995e26942a4854d09be0e1c238854b05760adc673860706ba0edc28589bb0b2625c4023895502ea067c30441419aba15342a4833505da12ac13189b50282)))) (q (q (ReplayFast.packedGroup 6 0x145c25cc21f10c112560a2814701f2247422a82b50a4e140c20684fb0a921d8c14180650266166c33c8533099213d42e641ff821a05140a380f91246111c157844f054e14ec354852503fe125425c85490a0614aa25cc919056a0abc15c82a7034622cc25c890f077a244c1c98364892b05140a380f91232248429484950a571524280880c892b05140a380f912320ad415782b9054e068c45984b9121e0ef4096891283ff05140a380f9123211d40ff89210a52200c1d481a3197a22cc25c890e83ff05140a380f9123a246422c82b903fe242411f85491082125425b883a83ff05140a380f9123214ac0ff88028a5705140a380f9123214ac0d1884e8a5705140a380f9123214ac296888d027605242c885490eba1b3c41f81b7033e145c3fa89030412206a2c8c145028e03e448c84fd100207fe0cf86bb120504360a2814701f2248c157844f05720a9c0ff85250b2e16442cc85030d6e24640d9852900c2043235bc2af089e07fc2928591028a051c07c89230b2e166428184fd08aa0ad435b84f711011ade24782af089e07fc2928591028a051c07c89230d52165c2cc8503029213f436a82330472223409d821f0d6e201443e46b7828a0abc22781ff0a4a16440a380f912461aa42cb85990a0613f43bd891d094221a448b806709d6043608689208b3305140a380f9123a115415a86b7124213d43ca85010b32220a3cac145028e03e4490859911111ade0a2814701f21e5435d82b50572240c48b81750d6e23fa3cac145028e03e415a82b90a02077c1048903122e05d447f816d0f5916460a2814701f2164449145cd828a051c07c88470b3313ac48b4597828a051c07c8923028a051c07c8909047e16460cb859083ff065c0a2814701f2248c23a844705720a9c29c81ff035a1aec484823f030a16dc6698489923a242466c88fe83ff111c1538539055e113c244852503fd12260a2814701f2111c153853b03562424491823f123a242448182b5055e0ae448b88ff03de05d40f2816d0f2907fe22382a70a7605140a380f90356240c491847508aa0ad4157844f0572202448e8913122e13dc47f8175121a0dec0b6836d0f5209443d3410d899205140a380f912460abc22782b9054e052429386a90a4a043411c823f09fa242436a877b082e04cc2cc859b0b9a19e4299848f035e05541048823042607fa086c145028e03e448e875d0e2e20fc142841707ea145c09985971a4e043401a80370f8a1224417477d837e12c235dc20903bd176e3ee87df075606fc1a185da8d6f05b43db46b58756219a355c02906220bea354c145028e03e4491814b055e113c35585250d511aae0a2814701f2248c0a582af089e1a9c35b84fd0a4a1ad2354c6a90a0213ec35546a98d52140c35d44b9805a052c0a284b88e770ef466143e58636068c1f2409f813e140427e877c813f027c3ae43a9832e052c0a2831901020ea225cc19700f50ea603488b28477161c2af880e83fb0e4c4c5412b887a157c0464127882e12e2069c1bf0756087c13480d3025604a414f8219191e08ea069c26907ea0d0c0df83ab043e177421e81270abe07f408080d284ff05143ae8147050a09fc04384d910350d06647821907520d0210dc455028a086c116873a9057115415a867b101714bc26484f489af115415a84d709e9157610d81bb053e157410c880a902b115415a84f489b3115415a84d909e90d061a0880f9a36202e080808e8abb06ec2ae480983be13741b24731828a051c07380e50a021bb2397c14b028a1a2c0df875e8e3705140a3876101c61c6a2a6c145028e1532361c14b028a1a2c1a183370ebe12743ab46bf828a051c0a486bf01c61b0a11dc1fd0202346a11ac14b0276051c0a487170e621cbc34386c10e5a08d411d8543043e20160df83430bbe190c25847798e5e03843bc47f981c20fd43bd46c5828a051c0a486c501c21b023fbc08d0ab604f23fac2130fe7218409a47f1873a083c06647ed828a051c28184fd05751f8e0a2814709f615362a687628fc3067c43147d78762095a3e6c2cf05a61f2e16a83870ce91f063e08b0306de2f0a3e0c36d06e22be20a1c18d029d04fe09f8143007908a611484f6868f0b441a382d28f5f0bec1a282fc8f5703940e947a58b8618140e9835b03c202f61b380bc8f3700046a3479986da21323cbc47108b916ee0ee822103bd045e1a2811706ca16ec1b1479386de0d6a3c6c18d19d6054c3b9c5790b450bb615a8145054e052406382ed0191008e0ba80228e97052c0a48741800a007a0e3c36d0cce071a39fc38701911cf61b78d0a8e6b052c0a2832900f91c8e67081d2825b05140a4812c8e3b1d1c23b8cc68deb11542238459089e23041b788c68abb346c2c7855c8137027404d84e48ddf07e406346cb844e08840b346b987820d72359c02b026e1b5c07a869d87fa048a349c1db04d6077a1bfc21f075603541bf808c8d1b0f041ad43b187620eb4168467786da19d61ac86679a0e0b1a32bc5e90c5d17e6016832905f107160e283490bf20b3a322c20d02d118ce2be85ea8c470b3c16982bf88320afa309c301058918462128d308c130ef44374405880a048a2fcc34f096d175e0d581688bab0e74065422b8456031a15fc3af057d17461ba82c684c705140a482628b97051c0a480b686930d2425081c5096d) (ReplayFast.packedGroup 6 0x40c27e808701a61cac03384150fea1ad438684d90911034e27c8447054e05140a380810576022c38b84fd010e14ec2478455056a034c27b82348207051c045871704be150c0a286e704f60524360808108aa0ad409d851d0cca19c433985df0426087c386848909b2021c20b880a81c3051c0458717028a1b9c13d81490d82052c343808108aa04ec21d8435067a0d0c19b8457092a1cac241847f0576099c069851d0ce2177c109821f02061c32069c081088e05140a382a709f213f4043849d0a75022e04080d3020a038411b808a81c3052c0a2808101a6038434781470a8e150c24a877b08fe12043b5805d006e222a084c5110a7504160a581450102034c070868f037e12540a381b908fa114a045c1450102034c070825d0d8a04ec0a382af089e022c21783a307561dd424484d70436021c2ef882b09f214943f6408b828a020406980e10d8a051c0458213043e1d4c24484d9010e027c15d87f90fda0bbc3328673020a10443ba84db1029041629784c91029027e157844f0137144c292408b8296051404080d301c21a3c12e86c5027604f42ef8d39053e16f42fe863d0ce2349c647834104c21574045809b0bba041468d409b8102034c07081450ece052c347825d08b20ae421681090962125425b809b0576147404f849d093e0fbc3b7409b8296051404080d301c21a3c12e86c5028e120423f84530ed600d40c7810f01360c1a084c42d00c2051404080d301c2052c3478447028e1164153848f063a1dbc19982e305961dd420880870a761444242876b006e0c12045c13b01a6097469c82610bbe19c409e863d0ab6052c0a2808101c21a3c2238147054e0424045842d006a00dc22984570916120c15d84950a3a1df427c809f091e14ea130c14b028a020406980e10d1e09740a3833d0686115c24a847f09060aec22980350a9d042609e85dd0ab604240454233893e12da08fc3f50a3d034e0a486cf08aa034c109821f0466040e112848881a7113c0a486cf08aa034c04c809d070a20e2069c14b0d4e034c3e281b90206052436780810276098421c84330756043c244811f04fe0a7a130c14b0d4e034c3e28035037205243678261086a146a130c14b0d4e052436780d30f8a0f4c087410788aa0ad427b40d3890e0aec069847d1075034e2a1814b0d4e052436781450eba020422a82b50276034c27b84888207020414d829d04ca041c130810304d21f14408883f090220ec0a586a70686052436784550a360eac1148488816706fc1a180b2892b05140a3872d01c21dda244c081091220f215dc081028a051c15d4489828a051c3bc4233810205140a3881b0ea2038c385410d86f6172a040c233021a05140a380f90102225c288836306ce1454355890f08ee247422a844f02920e1400480b503c2187c30b84c6846708cc422423980520bea119c2a7055e05140a380f9056a0ae44898145028e03e448e8081112e243411987cb0e95020622c844f0066020418b8238889b13ac2264239821a14440a2814701f20204487891d08aa0ad40a58239124213d448b848709d6243418087c90d6200d43924239821a144c0a2814701f20204487891d0a6a2464237890d060208cc3b64081810205140a380f9021a247411c82f50a26122429a86bb1232242423888ff03ca06342a84489888e0a9c193853c847304340ffc4850a2102060408145028e03e4481891d121a08cc11c82ff059217a43cb891903fe0c9c17e41ff805a07fa11cc55903fd08ce15a82af05720a9c1b3836d06c6244a0ffc00b116506d62388c96810305140a380f9121e11dc0da8727028a051c07c890f120602040c688fe810305140a380f9063211dc64c814b028a21640c088b3032e02020dac145028e03e44878301121904ce23681b4821b05140a380f90266248c22a8447056a0abc22782a70a4a247408689210a7213d448b84eb099e220a086c1ff099205140a380f9123a0abc22785250266248c086848f111a115415a82b9046608e435484a7036e245c27b8489047e05dc48486bb120605d447f847d09e112260a2813b02921d74367883f108220f414284170a2e14cc10f8d34847305140a380f908ea052c2938239121208fc3ae85070d4e019433083a911663314419832b05d6243a11cc145028e03e448e8455056a0abc22782b9054e1aec4048903122623fc48b817502da24341bd836d0f4508ce0a2814701f20ad415c87db047e242435d890311fe245c0ba816d0f1504ce157844f0a4a05140a380f9124607fc086844702960a9c09986a90a7212241198909047e242448e82b502960abc47f81ef03ca1a82119c145028e03e435d82390466240a244c69b0a021a7a099c1ff021a05140a380f91246111c15381330a72122424a8239116512564468455056a051427b84950a02018c3a44495891e051409d814702921d0c36486fd081e019c1f687d9093a176a244c145028e03e448e82b5055e23fc11c88b3033a019448186bb121207bc11f81e50e9908e60a2814701f211d415a814b055e0ae415380810656243c1de891319ce20246698909047e1222119c19d116504ce2478495028a051c07c891d111a115415a852b09ee06dc0a2813b029214b411c82330a021b643c08889081e019425c81328a5b06dc0a2813b02921d94368884b1092103c03282810266)) (q (ReplayFast.packedGroup 6 0x18da070c47705cd017e146805e81ab00b439a40d3876608b2059c22f0769027e3c181dc811f0d2c04b408d840e023436581da811b081c0ed81df04d607da045c20f02d1021e10581da81030d2c387809680bf142420e853a80a3111c0a28147054e020402f805101ca039c0478087013e0234216843108161b8c04586ed04be1474336863d0212051c0a581450cfa123c24e877d0dd1022e0a281470102017c02880e701ca027c04683bb086210b404581490d7a087c0a5867d0a8a04ec24286e1090e114c01c83050bfe08dc059409f855e113c27c85250e6102360408051046e05140a380810116017c02880e50292039c35e83ab0a8a027c069845304b602341f583e90dda1214370408d8ce2051409d8147087a147404686ec81a7051c0a581450cfa04ec069843d067a0d0c37084830dd1034e0a2814701a5027e045808100be014407281450292051c07386bd043e052c33e8545027602cc229809f01a70fac1f486ed09161b8204fc081028e051402f805101ce04ec045854501ca052c33e81490d7a087c0598453013e121c37640b384b606e42ef409f8116020402f805101ca05140a4814701ce1af410f83ab029619f42a2813b04be14742ef866f037e06e430c86e908a60cf424186e0811f022c040805f00a203940a28149028e039c35e821f0756052c33e85450276140c206827d011e1bb41f5825f0a3a19bc33886190bbe0cf41a181b90dc21ba42418452811f014413e805f081a140c045808101ca05140a4814701ce1af410f814b0cfa151409d808f07d21b8423f848b0dd2114c0df825b0166177c22f867b0dbe14c4297849309961b8c16586e4811f020402f805101ca039c046840d011605140a481470d7a087c1d58545027610f42c381450292051c06a86bc811b051c0a581450cfa0cf41a186e108fe1ba2028c08100be027c02880e3028e0f9c38a814b0d02023c38c808b0d7e018c0a581470d020d0c0df821f07561154227808d0ade163c3668d1a813f052c0a3805f010201440718681011e1c641a181bf081e022c35f821f0756151409d80d2811f052c0a3805f010201440718681081e022c35f821f07561514223814502760a9c082809f087a18642af85870cde040c37981b9011e1c4423f80e10a9a099c27c84fb0bba021c140853b093e1bf2081c105028e1afc10f83ab056a0abc240854d0a821c1c0fb80991a35023e0a581470d0206e401c808e81c304140a3848308fe099c28e854c813f017c040805101c6051c0a5868101161afc10f8545028a0cf419b87110e26120c37980e10372021c1428103013d04160a383eb07d2153423f871081a7034c095409f8296051c340813b086a0cf4388848308fe099c2a6809b8bbe19c428e40518116020402f86bf043e0eac22a814b028a051c227868b0dba0fb404f809b067a0d0c3aa875f0906114c132803500a216543668758813f051404f873902961a2c045805f0102111c1538105067a0d0c36187550ebe14ec23f8510820b1afc0a2814b0d1606ec0a386dd07da087c1d58545027608ec321843d08161d5c08280e10ebd04162308770813f05140a5868b0102051c22c82b9013e1cbc0dc81b708a61d0c2418755067a08cc04d409f80be05140a386dd07da052c345808b01021afc10f85450276027c043810301360cf41a183370eaa1d7c3ab848308fe0d24229854d0e86099428e82831a49026e040805f028a051c0438103081a1b741f6808b0d7e0eac2a2813b055e113c30c866f05de026c2a64103855e113c27c85250fc5027e02f8145028e1b741f6808b01021afc10f83ab0a8a027c0a281470dba052c345813b08b20ae4082875f096e1b0c081410582760d0c081c23b0879027e0a2808100be1afc0458447056a0ae4153843107760ee420584090eae1d6c070875f020614f429d81fd09ba144424281750ab2027c0b44103828a051c36e814b0d16087c1d5848f0efa08ec32140e188b20ae424e84b68117020402f808b01ca051407181070ec1022e02f808108aa0ad427b8145028e1c6c07386ea80bf02040a5814701161c5c343805f037206fc37c847d0929034e094861501a9027e15c82a7094606ca02fc1470296022c34381450dce018c0a3814b01161a1c070808d04320524360805f06fe122202fc05f028e022c38b81450dce09ec09d809f01a60a7c12d84870df1034e0a3808b0e2e02042a384790929027e0a4814701161b04109870d09b2027a02fc0e1028e022c38b8081028a1b9c13d814b0d0e034c2168103020a021c087808d0ad6049c339805e824f051c04587170576097c2a181450dce09ec0a486c108aa0ad409d8219053e087c27a8488821f05140a3808b0dce052c34382b9054e018403287050366022c0a381450dce052c34380670e5601943828081020a021c08180e10e2e123c2508127056e1252082c147028a020415d80d307e6115c04586e702961a1c22382a7020a1cac08780650e0a128c0ff853a821f022c0a382bb01a60514216871704be150c373827b02921b0409d87f50e1a1364244821f0fe504160a3808b0576034c0a2842d0e2e097c2a180e10dce09ec0a486c102961a1c09d80670fea1c3426c8489043e1fda081c14701161c5c121808081a7051c04587170576097c2a180e1028a1b9c13d81490d82052c34380810276) (q (ReplayFast.packedGroup 6 0x21e11d8086832311c42b8416395560db4558412b861604aa040c1070101021e0438191010e0dfc0b14341850e0d021c0c2e105a10856673845d0ca217a410a86ac86ff0e241d8836082c70e540b1435f847a0d5e2b88cd50aaa1eea1a5c47708e22b1a1a4c23d03a50d0e17e87af0b6908ae101822b02cd0d061448168867b10fc2208384866f112c2288384866714d428542ab82e6059a0e2c4a508f2142a0b1c36102c60d920c8c009072a0d84169834706ca0de41d8841b0556095c0a480b482c70fdc1c2414183f2058a088c151021305042d1409f8326064412a4087810e04440848ad3038a005c53a81311586027c55582e7847a11dc66e41c595a6298417381c508ee2b0a0e2c8c70052043c2388ad082130714082c105045a2b22082c029021204142388ae0838b04440e280170262027c15d831d83ca0c3c2f583079a2a172411242bb860e08e467e41c58222023415d831d0bd6179c2f48d150b92189c22e815102a6131c0b581870a2a05940b381f9038a074411c41c582120c440e2848c863b0aec187c2c9058e0bfc16a82d1059e0e1c187860106b10c3e66f861702a2054c263816b030e14540b2834909190c1e55483bf14dd0aee0f281e914b50a7e0f2822484cb11dc22e423988ee2aa2119ccdf196e185c0a882c708ca1312117c5a50b8e08960a8816b1a460742088c111150e08b4544421b94d60efc0dfc47719f9044654480bf827a22dc014810f053d027e10381da810f021c05f82e5013d03ce16f82ce813f0a0c1b380f3013e2b4c564810708de339c22e81110c0e331453d83bf0c1d027e1b3836d06ea2a6c5618a6108de04442b88a750aaa067c649809f047a2aaa0dbca8f06da2a22079cae106da2b4205fc0bf08e208cc07940bf810e03cc05f8235158d02fe0798087044a02fc2388029062215d423a8ae2817f00a422e876d0bd20bfc163823905f20b541e383d1063e02fc469822e817f099401481bf0eda0bfc17c831f04720f441e38575017e15c468a8c9d19420aec183816d043601341c4835f036e095a183c29d14ed0aee46c82570712086a0dfc029119e06fa14ec2431925099601488bb04ca06fa117c25707120b42112c02901e6021c45b829f037f11742f482c905fe08e417c83c707a20c7c12b8389043103ce043829d01e608bc1128ad115a62b0c23785711a2a16bc0df8acf02da076c0fc819f02bd089615d847104490afe12e82d085772b1c23b8cfd077e0afa117ca8d15122a1c2378cfd077e1b4c53540f3810e00a415d80f315a22b4c117847105cf07a4673845d0ae2189c2f48d15098a0b1c173804c81e70aec014829d01e611c408240f380522b842778a6303d21aac56c83b702da03cc177c5a502a10b9e2328ace857f1b4c53c42bb951204f414fc47115190a7654f8a9b053a2a642378224853b2a6c0148265020909ee1fb83ff05f509962388a9e810f021c11dc2e506ce08ec13d8ad284770d9c1b6837504c22982043c28304ca021c11d829f11a60a7214fc08704ca0a0c11d829f057e0e5415d42bf91760a7214fc8d7053b35141ca8c9b06420cb4140c36107ee1f5a11dc281070e0a7414f82bf04762b2215fc38705770b4416a82c70bc617a430e845d057611dc56242bb82da325214fc38715422a6454d82d305a20c6416a82c70bca179c2fa8627053e07a452c801714da0efc15bc47705d50a7e4268a9c853b0a041c3823b15950a06140829d053e2b4c5648477106d0a7e14f8ac308ee339c2b886511a2a2b3c356888f037d0a7e41b8477158a05b427583590c06180430e8cdf196e185c234814f05921304257818705fe1454246429d95422a6c1ac86030c02193430b8a9d0f321ab40f281f903b62a52140cae515962a8c56a829d14ce005c53e8477077e0a04403429d86b2180466f804d02da2b7214dc32705a50a360f2891e850b0c9c6a2428380521c3a140c2d5038d09fe684835684fb0e2c1b04265951e09941b682e5151109960848a87045a2a2411ac477046711742f48395043108b623b822588ba17a412e8218843f188c17e411787ae15d408b82fc810f042411a8225010e0d9c10f822d04ca05b41ce823308ee15c43108d150c3a054425e846b05aa0b0440e82cc84cb0d9c2ab8ace845b0d9c1164087844a09f41328ac9158a2b0c0b68393010d09f61128a9915360e4c10c85e50bea11dc169831905d60edc1b24225844a0d9c13dc10704c3002447d4225844a0994130426788ee187a132c4771ade0b542b9426195922b140b6839d010f0b4416a808709ca07945544225953211dc12e82190bce181c1ad83bd05a20894552425d870e20da12dc5bf19b108d65438a8f046a2a241c98cf3047711dc10dc21b08b908d61b6847719ce181c1ac835b070e0ef41688a93044b0b8469582250b2508ce2ab8ad2845f13bc530422d8aae2a6a10fc3670aae2b0a10dc5e9043334a41634213870611241c041fd90da0ba20dfcacf19e22aaa0ddc3670aad06e61de847319f906de0a48147017222c20c7c38703f213a4271413d8052041209dc3271ae104ae187825682531434262412784820f04680410f864e0b3c16982f9057e0bf2040ca6106ea2b4a02ec02905f2020402e4109864e358a083c36d06de2992082ccfd0eda040e1db82ff05f5039e23a8436802b009c00a40e388ee) (ReplayFast.packedGroup 6 0x145c5a88b47077a2d1228bc93f07860f045e4427b84f6145a292c39d0416139a28fc3970416033a050c0a1025d13ce2f9857f0b05072e0e58bf517f60dc458541cb8396246c58741cb86ea0dbc60840978396025a1d9c3b309e5146e19685368a2f0eb41a1450d87ee0eb420c825685d30c041744509833a068c60744058652096a02ac055015a10121e6c02f0799140e23a8d60825f150c09743a588ea0e921fac02f07e9096e017825a8a030edc11880fc89fb078405d44fb864e0b3a27bc30707a1063e1b681e5098a0d640c781d089e306343a241038c1617ac08144e986520b3a26fcba909bb002c549421f805a087a26dc319093d13660f384b889af0dbc0dc44d3976611b45dc44cf80162a0a265c46f08e63102260c52901cd12f6312879289730dd442644b7833a2b4214cc2990a7912c62398444895f11cc47144a788e20222251c46d0ca90e061c78380863b0db418e449f86de0be417e82ff076e127a250c4710fc1127e6848792893b08fc64e87bf0b65109e0f181d10b92109a24ac47508e2322a05cc4550171124e23a847718d902e6227837b01710f3618f832504ae0c341e682fa89170c040c6871c84530db4114448983ca11fa222c3bd088a330210ec21d05aa201a243c473077a346210ec36d0cce0872241c0df00f1026e04d81508903002c5544109821208da23fc3070ae111e6121865c85ef134c17b446186520b4a22fc00b14b5115e16a88f088a70dbc3e6443d80162a1a21dc00b15a103365cf808b80162a2203cc0cd011601e46b884291a6110e616a82cc80f335c40668079011510de1ce8634886b067c3d84433809a34542134431993a068c65083a4885f0e7427140e388ee08f41df87c3070e0b4c18c80e3102e345a101c203055510b60b58d2303a9022611e8cd50ae2057404440cd841e0e746b7816700360332213c36f07a110760058a6a81a70b4406984e2862706ac5e640818626020202ec1e906ea0c0402e432f88ee0d7a191c32f0646095a1ccc399065e0b4a20ac26708b90e0e0f1838288230c0416443ab87fe2d2a0c5c3ab0315103e237831b197910361df82eb1a5a1e4a205c399065a0b4a1ffc46f08b90fd61ee82fa838b14d40e2850b065a0c84290825687df11c415f438b878233f205cc149055e051c15a81ef017106ae238835e82570e2c1ea83cb0255006631a83310356175c3f480191ac90fb63da838705a20b4c16a83190c7d0fae67f865287cf08f4649438b85fa0e2c17d438d871a0e0210fc0d5043d0f4630585eb04510eae1b78234857f0dbc15f83aa82070b24081835a857f0b5415f421f8bf20ca410f43c786e20d6a1c1c5710faa34541c143bb82da0aee15d8570876b08f40c485c519b10eae1b7857287470efc327821d86da087202ec05d19d50e0e429823686ff0dd4119437982da050a1b9c8850f2d023e0e4808e8697007419d8020862b0dbc1b689e281570794055430f83ce0d2215dcd15046d096e1ee82fc846f078c0a8422f876e086e39b84c6836f2de411e8c248317078c1174189847a060a0b7c16b0039058e0b6804c820b007c00e82d502d615b205fc20f02cd02ae2d28152814b11c42ce409b8ee60292046c7eb0099021e68a804c80bb18cc1644045810e011402e808d00120e541bf81e105a20b4c1b08365068e0b541b383790156106c12b814b116e00740b584e481030c5412b405d83c202fc02e83830002009c08280810756026c0f6827302c605bc5698a7508ee08f466c85bf0b86337c65081510f2206120b7c36d14f611dc1df87c3047a0e1c3d287ef05a5026e08283b500ba0eac1c18027017e1b2c0f081ef036e2b4c46288c914ea0dcc23b85510c3e15c40c5818919be185c2aa815102d605bc0b28167032e08240c28ad5046e090c04d84c2836f0db453d810d88ee238a082c383004e017405f81e1036e04340f6810515a62b3c53a8aab046608f412d4105843607e415d81050b7e074210dc16901b220a430880c6821b06dc1c1800100ba02fc36581e1021a086c082860106b20e1c16882d509ca05ac0b28167051e09540d2834b0c3d06de02e80bf0d9607840fb827504d606dc10dcad3159e0f4456141b7820a18041ad861f076e14441884105996e0c3c082405d8d9600a402e8732817f2a240db80bf04350b962d282678bd2331432d82c48477169411ac5e919fe08a646e82c6808b0e8c172808707460a0c0f08229047608d40b6804509c908d611a8ac48477078445d8aa1153a08ec1198267153108a604383a303c22a3c45b8a8b04762a1c1bf822908ee187c30b884d15220e4c26f836106ca0b4c1a383f7084d08ee6b186ab078e21fc192812b06ee08ea1d1c08703c20a0c1dd81b707460eac1da83d382da054466f82668777021c14181e107760f4c387802707ce11dc30f8cdf196e0544163816d05aa2b3c4038a7687cf2b245618ac502da08cc272860111b90f4e5508a99153a0f46119826687770a0c544821b950e1c3c013821a876b2b3c1b68ada825700a40958257063e0be2086c44f02190eae564836d1585043622a810c87472a841b68a9a87170c94095438983de09cc05b423b83e601741ec83d703ee0a8c110823a862311dc23a8acc832711d430f405d86220ab4139819300b90e0e277808c86170efc0fe408d811a07ca11dc25303bd))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc0f78221018d083e1ce820f019602cc2714321870204aa0a4c3d902920d9217ec053098909be6a680b682930f64017814906c5019e0338364824312b41698527112103c613784070242116c07841b385420ab40d94297852e14e2134c32705ea0c34184847b05a60b3c28d83af0139047e134811e85f71e6c6a142f38a122a6a176c507030a149c0cb84ac859715540c842b985be027215ac32101390abe297813885531f045de8bd906ea2bf2153c00b154d0a060f489da84ff2bcc0f18b6a84f72ca40f18c2a84c7098c513823d13e9098e121823f13d9095e09b80f481630f6c6a880b10cb1095609b80c884a706340a9424f883e10941b241fd81b20322073c24301cd05ce0b8817300f907161de8cbc82df2e3411f8b668297326c1ca8066802b00541d64149802a09ea0a3c0150685051600a850c825b00542994081802a0202095c0150799045e00a8322821f00540e24105802a04aa07bc015022d035600a810e813f005404f40b9802a0d3204ec01504ad01f600a825480df0db40fe4067802a0b4c20d83470501019610581de80c711bc40f4057876e009a028c18d0aa6050a024c18d0c55009e180874680470dbc33a40158172009c0118049002a226a024c06f028a015c01182b5055e0ae4153814901920e1c0968d5500060014450889d112a228c23b836f106d008e01380510296051415782b9054e008c024824f04c6019403d8063035d0196157802700a20a9c011804900de093a024c145028e1512011c2b9054e019c13181ad089e116402b8033062e012401380510462052c0a28147004622dc46188bf031a122c18081050d2a1ee415484b3000203dc1d440238292051402b80c900ce0ae41538263035a113c22c8033062e012403282cb0045019e02b802700a202e40a28147055e0a9c127896112ba24a407b8301031a0004082405780ce015c037c1490002098c15a814b05721502033c02705fa0c9c0138051054e0abc0a2814700ae03dc12982fb00de111c29e84850a15015e0138051028a051c15782a7049e0ed407b40278296051415c82a705da098c0138057005a01ec195807c80af04b40a281490e7e0ae415382ed04c606b40138455056a051c157844f0292019c003800506fa065406a8057118e22944768931033a06343de86c7013a1bc202bc44f08aa0df402b83b700160ae415781950296051c44988b7117e1bd40c6803704fd035615c82af032a113c22a837d056a052c0a382a7129a22644a388df124e0dbc0c68647006f1bdc01b869880cf05140a486ef05da01bc01384ed05720abc0ca82ed05720a9c13181ad004e019c45d889901aa0bcc00140d599ee0192033c0d505da0ae41538263035a009c1db800305e6002c463835d0c0616ac32684d50a4e019c0cf84ad119d019e0a5814902de057a032c14b028a051c03383f100ca1ee401a86fe80cb0194034876881ab0bb413189570016235a013c2ed04c6111c0a28147089e052409683e107be3524015802701920e1c06a83b70932253444c87ff0602251a24cc3b70016231c44987ff060222fa176c0b9025a259c1db814502920bb406480c70a8e0e1c0fc897306ba180c326896b0d5a25ba05cc12d01710ed615782a7005e093a084c1e302110e16000801e80470ad40a582b90292008a0f8c007016d02e60e680b903e20e1447a81cd05da236c18e88e4870b0e140f181e712710e160f8814502920e1406380c903f20e1c0e885c719fe0d641b78982870b05140a480c7093203220f8c14502921bbc4be81cd08aa0ad40a58147055e113c0a489a306f602e447681f11032079c1ba85c70e121a8c2f482c9058e00dc16a8741114501be0a281490769019e0a58145070a019c2a4803b0d1201bc3484549829605140a3867f00de19f2033c145028e00e403380370db50e162a48037070915260a581470d2e00ec3414547828a05243f84545805603da2a1c47703010ed610580c6870b05140a3870100ca1b8a06ac9490016230a031c14b028a0cc403e405988e22192024c04905720abc0ca814b028e01640c382b9055e06541da8001004e00942a1814b028e052406a88cb00c602dc1b3854480c726ac22a82b502960514157844f070a07dc47781e906ea1d3c03186a281ab061c15c82af032a0ed40008027004a150c15a814b028e05242a38367016e07dc06a82d5003a05ac0ba814f0b3e1684650854906ea0db44768361070e0e4c22688f88a93265c48e84770312060c4b7823103b9151e0c382b9055e06541da8001004e00942a1814b0292151600f814b02920b540b780d68a87111c22788b7025a0f8400a800b04c6249a1dac04905720abc0ca81870a86009c01288bf121a25e423b892b13060ed44ae800b04c6251a2a1c14b028e0166002805880930ae41578049032915060ba801c8a7735041ba85a68a6f0784391432b865606ba06ac14b0292007a02bc00b01aa22c2024c0570092000a00ac455088e05141578459054e014400a824e820b052c0a481048a6707040b4829504a910061808cba8383059c0e08168875b0eb420082568a630a8c15081f68a5f0a440654247848e07721e2c5d90c1a0f121a9c0ef0271025e1a9809681f304dc39f40c581b202d2058c1d706ca0d8c05880c501f106a60d486448a5b02d405d8403024114ae3d5835a8a2f) (ReplayFast.packedGroup 6 0x5ee523824710be283c078c9e106ea021a00dca4709d60b541d9846b0c5e18c42f48d15058e07c40a883670036078425f817b0f6603c40ee41ff82da091c50741f182a201340f089e1000e10ba0bdc46b0c5e18c42f48d150ba205444f081e11949052606c81f08197082c05940b7945a07fc5258485089228e2039c78707d61ab2033c073029228c403381e5016e04440b68a0b10b617240b585c10c9a334c0c88a2f017e28cc3568ce7070e11dc14d8a28816f01cc0fc80b7141607ec0598a32816f07e40b3816b00e628c403381e502a2168c6698cd90c4e167c30e8cdf0292083c0a58a33145613ac234884d0986187c235833f06d60da412f84ff0a3a0b6c2f6866a80e701cc0bd83b1142a07e405b832d019502de039817b076228541c382c1039a052c522867506ce02dc18a42c185aa052c16782d1148a0c641c383f313e6113451d8477106e0b0428c444d871e04aa1f9c0e3035628ec27d8a50876307e40fd80b314a905ee0a4806700e605ec50a816d02962914213811113c60c160f080c5800e03120bdc14b00e6019c522842713c6001c0bd825183c2031622a83b106f6100c062417b8222109c4f180d39aaa05ac22c407380ce05240f280d302d605b40bd885b0b8216fc326823306fe0d9c1b68251029601ca128ca0f06c20b741c386ad142d05ee0a4806701a605ac0f281f902ce05ec119836d091505ee0fc86010292019c069816d02d6059c0a58a0f02f608a2069c25106ce034a128c14b00ce079408881cd01a60db4226848a81a7052403380d305ae07940a885a319a6336431385a50bd20b2426284c704be094427f83f30a3a19b42fe8477060911361ba836d13c202de00380b681a707940a885a50bd2167c30e811103f213940b08367091611341c3836102ce034c64a8a46889b07940a885a50bd205840a581e5022205442cf848b089a083c523448b83f2052c50781fb0166291a039c9e102ca01cc6aa417b80ce07942f585e91a2a172422e815302f63362033c9fb140a126403382d105a627fc16a834d02c232dc245861e8967002c4e14499870e0d4e4fd8a0506a6052c4ff87870c0232dc0b082d5059e1174245c79708ee280c19389fc86a717a467f848a844f0d343cb402181b202f401081c900e205d4151822706a602d2245ca050452052c4ff442f817602d41d8812481671754059842e88b30594039c0d900e5115600388fa8677036427e815080e70004010801d00e6070c19d40558002093432c83f507ba015407d40f7805e03da224c377089107fe0ff8a39043e11264e681490892287a0ffc46f08aa11720a4c1491402079422c81d3046208fc11e8a4f13e2121451c83f507ba07fa242c149145a11dc0a58a4108b70d3422e44598b8e28b422ac149069a052c52044498016091c508426583ca11dc23f4149889229341328adb029231c40058c170da6091c0a58b911876038c641444984ca2b6c224800b182d11265f08c57029231c4224822488a30d9c47d444982d605940cb8448889f0b5442f4449829231c462b830117c211dc19182670b71106e0a1879106450b961808477044a099c0b585b902ca065c1914265829231c462b8ca9149a0c0423b826702920994638422588ee0c0417281428293052460b800b089105260a48283149905261128be118ae06340a48b91048e30ec11e814b1906106c1e88b3706ce001c06c8537017505261128c57005e05246aa8c83166e0dbc0814225844a112610f8ada844b172468a8be100c2002c60b8247187608940f081e3166e001c06c8131021614b452682ad028605ac1a5441b98ae0dbc20d8be083af078448a81d6888f05cc0b244438636068c68b4209841207020f5c1ed00fa07ac10081da845f08c4117442b885630e41e18c2688570efc1e08c2e885306ac63b442583f60422117c22f06b5108e23a847718990f1e1e7810e811b02341e344218356311a199c3cf0665107e29580a68837078c3c6440780162ae21fcc4eb1ae61ab21f8c39d1ae207f406c8429055d0f864e5818d15110f66239873a879b11cc30441d187f2074214cc42b05310ed60c8855500b10eb666b8003003e00a46a943a983c62a321c9c47718150a5614a828f018d0e46210842309490d460c681b4850f075c1a8828704210c5e2248451062d0e261fc841901390c7e20d83cb063e027202fc20b00ca0e5c02f84e6815307640548002870b001c6a14377805a03521a6c5e919fe08a205ec0d9070901062b18cb700820b2407f80bc80ab09cc02a4247840e0702043c1e9109a05b4043864a8173027422084430172091a0a2c2f5028a0b4a123c39106c907060ed81df04d60d040e0834c83db07b4123405380a621321a6c6cb00f9086e32c824d03c2086a196c2d10036059a136c2fb0dae09b409141c588e6071215ac32d0569046e08d8273048d08662bc85e704310496201837a819f04941c380ce868b00b427042dd8726019a082c0290209074620d8345013904d61b6867703ca0b1c1e885e70b92189c0e884cd0989047e09a82dd023d0a8615082ad035909f61bb827c868f07940c687a0868713ac6b44323831a150a0f7c22104220a840f741d783ae0d42106c645041a0a5406340b781b202ec05b86cb06450cae1c480ba864709cc0f74113855a0acc0f740ef800e036405b80bb0226)) (q (ReplayFast.packedGroup 6 0x10c03880f303f201c404f8b5f16b60db423b8214813f027c0b6847700161c7c0338ca90089027e5c8847700160db42b88a770eda172417f830102ae27c41028201013e016a02bc279008601c402b81f9033a2d645af8b5b08ee11743c48cc5070e0d941b083b706ce0adc2b98319087106760fc814b170a2e240b684770071015e0fc8b3f168e2d245a6847700161e2464e8a6b070e17d4654836500ae27a2090c00b14e1010e038804302422d3c5b08b77172606745b68b9702da082a0cec1db03c20f4a090c07102422d6c59f8b55033a2d4c5af836d03ca1e6411a8648833b076c0f0847719ce189c3cc8b5e824301c40908b71168605b423b800b0e3e15c453889ef16ea3454012804d09de2bb2090c07101e6048423b86210ae216ac68a85c902ae05b40058379029e0a14646817719d1055e5b4828d172104860ed81df03c208c423b86210ae2328c3268d15032e067c0ce8cef02a22e3c53b815706620482079c47701e5010e021827982962e2a111c16d08ee002c38f8a7103de27ba0e0c17702bd010e021814b16b1010e03881c1044609e423b861f19be0a240fd81e5095605446778af102d62e141ca80428513187c66f8b6900160de4142ca6f195227b213cc1db03c211dc30f8cdf19de052c5c2422382962e220e0c14b168d03ce22d8b4c817f065c0904071968a2dbc05f8b6f168a07045c08b8300e203cc5be834d0c921e640f2822283832dbc5a2827902d62e0403880f3041607045b2427982ce01c2111c20716c902fe05f816b170201c4079820b04122d9205fc0bf00e1082e1b681e5046a0bba0f7c009194d01c65ab8b6f03de01dc57780f306de08d422e800b14e610dc038407780ee35520bac0bd02ea217a0f7cb81170603cc5b78b4516fa2d5c0b6817b05aa0db40438aef0393355405e885f03de05d60e4822302e907be6aa8007004320a4412839b004105ee0b08657192901c62388b7e80bf0d941b0805f0416147c695817a8087001c0fe80d91aaa20a4148801d03de084403880b50566010c1a5426983c223ea127c36710a103ce0a58b7a80ef0e746b883f100ee07f204ec09d056a03ca115c1a31a25026e0f1809a82e302540b8801c83eb050c66f819283e30ea453141d390e602ea064c2af019106b614481ae832b0db417e417b849e34f20b9c24103a505be2dc85671955051e0b68424828b00bc0a2802f02560be20a2c30d06120e240a3413b93be27f451c8a0d147a021c51d40c79a8600ac20940a9826e031c01586d701ea076405482730d3900a60058bfe80470c9c169838f07360b3c09d817b069e02741c380d5005e0b540148269061a0bd41db802306ba180c0a28173032a0ae40b78c60832b05bc62d417382de318a0a2cb7116ea0ae45bb402383e20c9c169838f07360b3c09d817b069e027418682f507fa05143c283b7070e035401782d5005209a40e38023167a2bcc0b7c3c108ea090c35c86290c0a149c65084ad02cb065c1d24029864e00a4167829b075e0bd41cd82da82730ae4310412995ae002c60a4029850a0354014802f05e20a6c20c826907c60ff41fb816f035a0ddc09d817b096a025c0ca8067025206a40b98165027208aa094c0cd03ea04a20d6c26903e20c9c1bb813b0f0a05ec25a8247035a0a8c10281f703b505be13480d5005e0a1414d841907c60c9c1fd83f707fa07c41bb831f02de1a4c14984ad048e0a820b7c1f504f21e140f94129825206341d3824302dd0c7e23e813b02f50a5e0058b9e82f709a419384a9094a05ec14b41ad8a7206b425642db861a0c2404e41b7836e090c11f8b628573193430e877e84d30c9c167829b075e09a41ea83cb057108ae0d2822b00f90b0625989f6850328141b689fa84bf2fd4116c00b156d07c600080d482f70e4414d4129990e04a460a818d00160de456b85a106ee3284645849519f104a60c68247187204a406a81a9064e04ec14d802f07362e3429c823d095a065c0bf85b10b6e337c669842d029d04a60198c8b08e22924078c1910077063468a85550f3900e61a188b50f1100d601a868500721c8201ac03500761aba05bc36d02521e1a033c0f100360b4c1c0806708ee11d405b89fd063e281a033c01b13f603c469480670296119c4ff40f1870e006c1a9407383c2076c0fc8072816f11dc23a847113fa281c1348a0280cf281400dc067003602dc0658a22816f006c05b80670196286407882dd041e35bc50482d502da1394116828081e30d9c1b685571439006e05b806700362894078814b143903c650c8a23069a288c50c836d0c9221340f081e913b60d54062401b816e03c40b6817b016e03c40b6801b0296097c160836d069a07c4128c649000e0944426425f83e2097c160c2471415097e1b6834d09d6192426281e9048e27620f8c247142d03c600d814b016e03c40f88a3304be10cc4f2425f94660db4116c00701b210bc0f084e505aa01d20f8c1f1045901d603a885e845b091c505822d13ba0dc4043422d848e282c6aa822d13de097c10f810d1451097e0ff8a0a845b00ac0ffc00b138d07c61a685a50c5e194c0a8856107f103c600d80f102f7091c50a40f19462002c4e8821f147603c46aa8315045903c610f8a3b005604344f9401b829602dc5158a45148e07fc00d817b048e283c0788075859e355405e8075011d) (q (ReplayFast.packedGroup 6 0x8a60d3802101aa08a408682fd870a00e217dc16d0e3d0aee010838508ee0354153c8e3007108a60d3802104522c640b684770e3e0aea114c02104520a9c0108ca901aa00e41df8477062a33f2114c02101aa00cc1148285854600e2114c3bf0509069e01080d5034e311458e816d03de28a40a1818d0b3e067430e8c470fce10dc16a8c4b192a31220d3c02101aa069c114838500ed08a60658b14834f008406a8229034e008400dcca900350a2e6548a3c834f0d4406a8155034e30b461481c902da0b540bd8c2a834f008417d80d9051607ac0d384b5066212a217dc0d502aa31bc17d863b06f10bee0e482d502c231da114cb251952277c1bc85a50bd233fc1148b2885eb2c7459488e911ce09e40f282f4815f350c05782fa85f3063418086a484db0bec201826c818f04dc06342f58472054a0e9c007026e03640e9882485e3078c177c47704fd0ba66548a1c85b732a450c42bb9952276a15ac2c9052217aa159cca914350abe65489e0855b32a44ee42a78da60a8e1268659005604dc35982731a9105be0c6816f06450a6e50d804718550a4e1738c52852334542aa858082b718d41ca843718d5046e0e68279046a0f442e3857d0236082c0ad885a851b329c51441bf86de06fa142c47705d217c42fd8cdf0aaa0502083c6d31451008606a80210072002c14281070da605644e3410781aa008401c810700160a1423b8159051209fc0f086d308ee05544df80bb8392001c06c82d50bc202ea13fc57104fe1f52144c1e30576056c3ea4159831a11dc2b8871f0aaa05642a14285956a2b141428c9f15850a1614283790b4a17a467f822915910a1636989c884ff34540ad815084731694089c5e919fe0b24163835906b610241f4839f06720f12047c0bd011e217a083c0d5004200e4089800b155a08e40b6871f020d09a61b7841082af05b40a88d1f02bd044e08980d5004200e432c81e107a6002c23b8ab90ae2011468a855502822732092c65903c21b4c0ab411381aa120406a8021007235440fc865903c209340058ac502da05442cf80650c3a193456583f91591041e36989c48043052c01040cf83b6077c0f0823102a2343c0c2408d88ee061202ec2ad022614b2026c1f9019d0086005808d01aa2b0c0108aab05ce2b4a010c08d01aa002c561847700ba2b3c0b68155000a1c3c56980cb15aa0d0c2b882d51a2a00840268a60811b0174005808d077e041c55c847702da2af4268857119fa297468a836700120cea083c3bf08ee0494002857119fa34541b3810704d233ba092cd1915b5023602e800b01aa011455a405d80ba08b402e80d501be002c55a83bf157205b455e808d04fe297205ac0b5024a02ea02ec05d01be035413fc0311aa9017606a800b04fe29844e58ac300ba2b4a13fc00b003609fc1df83010e7a0efc6868a6484ff035452f80d506de2b240f4878c84f30dbc1b68b288377078c20f411b965209ec67540d5823606ec06a81f18016087c544411b87ae326a06ac283043e035408d83f5005e355417f800b150a098452b836f06e5046e08d841d01ab087c06a4055805e015206ac0d503fe0634011800b036a2aea06ac11b04f20a1413f83f51aaa0bfc00581f1137e03541b78373139d07c6005818d036a035453181f106de1a9213fc11b04fd015602a8002850b046c1428279805e008c005827913810a1608d8d55050a000c0908055054d0a16001811b04fe0fd402a82ff08be0dbc16485e90f2e002c06a8aae84ff002c4e080d504f306340da8a7882370d5410f81bb0236002c130c0231519046e253821f0506046c0dd822380162a1208dc1bb011606ec0aa80df004606c400582c115062a2c54684710236001c1f880d903da2a442968a8f03c20db4029411b833e037c52b836f0202084c08d87028403002c4e240dd871e037406441bb8506087c01181bb001608041118406840308041a685a50f2e2b641bc89ce84032b844e8820115b5088e4e38201157508560f2823d19c508060c6819d88e206720ddc1bb0296087c238800b159e067414183e082af11c4520818d02ae054a0ddc023043e052c21d418f805a35520bac36f008505060c687fd030503ce0cb8140810303641b3832a8073020401c807101e611dc5ba824709122d8a079c175007201c4123847708ba0d3422e826706022dac4f9823508fe0d9c0f0826104fd02060ba8b4301e601c202dc38d0732020402d4175807201c40a58b47171211dc673857119a63454123829f16cd04461e4887680bf07840294039807204445aa807108ee116c5af403982222d640888b3f02ea00e45aa807116be11dc02f8b5303ca187c0dd823282eb2d6c088c0390222063c0ba419d82da10d20bac17516e205b4038847701962d8c15d822315d9063e01c811102ea01c4065820106da11dc673861f0eda334c303862719be0c040c7819d00ce00240058ca714dd08065c88b6b02da11dc15d871f00162bcc4f981ef14f505d65a1807102ea002c5358235073a18d41d5417586da2d32088c03902962d1c5c2816d1712032c5b381e5022202ce0fc80b280bf0e5c02f402182ea00820cecb6916d6058c57541579a1e33e204fc30104cd015e1c38cda80870c043b640398086015c5aa8b4316e205b45bb81f900e211dc01c8b7480af015c04f807108ee116c5cb409f80ae) (ReplayFast.packedGroup 6 0x1f60a58147037a30c423b814b175e006c5f68c350702080c30f80dd015a287458b80d902320834052807c837b052c0de8bd500420cbc5cf41bd828e006c0df801b0296072417381bc806335540188119800a148c06c832b02320dec1fb826b0a2106f610181a9022211dc0a5838308fe037459981e1037a29120dfc1bf029607261738c10837f052c13281ab191106f606c8118828f052c5de8293183d036e6228c1d1776051c58e407b826e00ac6a182550bde036c0068211051e01ea0ddc475072506d623884750846069e0118c5e82470c046ac411b8236078c09141a588ee11d4617418588ee06120c3c2431921061623a847118f505f611e8d1282ef0c64099417180162e62061c46d047e030a0b7c47512a504fe09f8b5082af11d424e413988ea04e20a8c47101e104fe11e822a827306343e781f90a0504d6236849c824b2a6400d8a868247079c5d2411b95ea0794589411180fa069422340f98486026a06ec3010829033e0f2805281830c6404d40bf88e6127205dc3190c8102e622080dc815b07a41bf40a5800a05c204dc47505d9022e1108286810f0f0c23c4063831a339202dc4770042006c06a805b00c600e40158ca91aaa27e45d582a90085018e00d8087176632a44fc8bab0602018a043c4770c6a0cc43f38437070e0b545db81391769016e23b802101aa016c01c802b0cb235441268d430b7608a409b82050dae35241e78273015a048c03e80931a3a024202dc10d0043006c0438bdb0116006c02d8baf01aa00845eb819f08de218c01c802b026e32a44ff8bbd060232442808cc2810f006c6b88d6f06320b545de8087060227fc654808a810f3324070405b8036032c5ed802117ae11bc5ec8c9119ce08c431381dd03ae077a010c01b011610dc3f382d50c6a0e1c198802100362f6c65489ff06020b142f182b917b100865de801b810e035404d805b18ca006c0108c9b072a0f6c31a82dd007231bc2508c7280b7008402d838500b611dc04d801b010e008406a8039047a02e403b8ced1909016e04d80870042029405d83db1a5e1b4c02d40bb8da6056452040a58136006c06a803905ce0bc459b409b8176029404d8021017e02e6088827d01720e5407c40bf8042006c06a8c9b072a0b741ed8635165600e42508b268177008404380d5014a026c591801b03de28dc0b6818d06f206742cf8c670b56193405d833103f602fc64640a58296026c0b6801b010e008406a8477014a33b431085710b560a440bb8c8c814b029401c802b015e355459a40af873a04fc6b740a588ee037c11e80c1031a0abc03b81ef148d026e057801b02da08dc2d18cd3028e078c043802101aa029405d83951972026a05dcc6b086e319a057c2f10035026e1a4803880b702bc136401b829602ec04d80870042006c6188c3302da10dc3f38c3705aa11dc1a18c348037026c010805b003502ee06a80bb0072327c06a80bb0072021c01080cf1862067408bc18d05d1033e0cf86591aa207840fc8157024902ee0a580bb02da026c2378087004206740c682e9033e033c0fc815f0b5216b466f8ca102a21fec64940bb82960084043809b033e02ec5978ca9148205bc1808c4e8177067c0aa81ef14820c8c2dc85e90392313c16a86128137026c05d814b010e008406a8c6702b61f9c31a833119520b541c38a3706f2167c15c8c688177026c06a80bb004103e608b82df059902ee0b6819f033a11c40c682b3019e07e40af85a90b5a337c65081510ff6061204dc08701aa052c63240878066008404d8087017611dc13f81e5195228c205dc087013600cc010815508ee0bbc14481e103ca32a423b80bb13c5021e04d802101aa021c07c8a29000a0a3207cc03302da008406a8155195203e44ef8d55039200ac16a8077051605ec51d40f982da078c1b7842509ca0cd451e40878136008406a80868137056409a816d0066008406a8187031a0de438f859f0b4a16842d185ab1942334c0d3823d02fa323404d84371895026e01080d5007200ac67f816d0066355408d836f01360d6406880f8834f07540ae817e823713e408d82f4830f04d4019802101aa13e41bc83510b4a168c4c88993188e15ec67f8cd3030e2c9c1b781bb0225061e06a80071a8600e403b887918f104d606a8c4501aa00cc1a88c6f004203543f3843705aa31cc09a8c70810f32a451c405b88ee327430f8ca119be0502019c0210066021c0658c21086e308c0ce8187031a016c50c40878066069c01080d5010e30740ac82da810f035404381b508ee0ab401041b580420dc465481591461021e6258c450276021c624413b86e23122019c1a7004203541b78033019604ec23b839d1ade35c416a8319058e17942fa862d007204fe6a1801304a904ee6148d6f02da0b5406b80e9831a0aca019c1a706de008406a803301d204ec09f8ca906de28940438a22827f32a450f413b88ee0c040c682b481d30dbc61482b304760de2019c02101aa00cc11481be80670dbc04c8021006632a406a8155027500ce06a8099004200cc0c681b5050a06341b7806102021e340f081e903b607740fc823118e205b41bc80d70b3e169416a82d705b216ac2b3858b0fce057c09f8cab1a0a03a44c9819b06060ee40de42ad81aa33f4114c3b7077e242c01c41a78452069c01082bb163e11dc0b6871f0559)))) (q (q (ReplayFast.packedGroup 6 0x14600c802900e201d403b800b150e01440578bd080a300a403b801900e201d4028800b150e00ac6aa8afb02aa13240fd807b070e1f945e7407780520064038807500a2027436980ab00ee006c5928c7503c611d413f407780ee006c0b6807d015e28f40fa8c8080ef006c0fd85b300ed02ae0038d4300fb006c005807d1599027603a8029003201c404e8c4b00162ad401580aa813b00a403a801900e2002c04e8385156901460a58bc900361b4c6368493146e08fc028816d18c902ae6228d55163a05b408481f91ade32c42ea409d8052036c03ac0e9003200a403886d300ea02ac04e820f17a1027605f80f902720c7463e809d020e00ec0c88c76820f11c463b409d871a102c04e83c718fd03e6369820f147902fe1078c4a80eb00a400c80710da603a403a80ab97e62e74506818d180e0d340554075805203a403a8bbb179602fc57d836f046a2f3c32484d8817f2f2c5dd814b179e0db41a6825080eb00a400c807101d201d40c5831d165203a4014801900e201d405f8d5480eb1b4c0838c4518920d1c0f281f9060e059c318864b02d6325442682d5027601d458e40e9803200a4038814b1802052c6218bc901d2319c63286d3146e04e463680f918d60e34205809d0a420cca07cc14b146e31a41a381e503f20c1c0b386310c9605ac64a84b905aa01d459140e982961b4c0a88a3681031f441a3402981d202040148019022e03e401c8159060211dc021857107b20d9c1b7800b0b922a4c0e98b0681f3045c00c8029010203a40718477001600e407c828900fa279c1c289d4822f0064014808101d2038c01c8089003611dc07cc1550016270c0158d5513ae0dbc41b80af070e01ea074c081005203a4077808901f104460b6822481f3052c03e8a4881df052c01040e98032038e3698038814317a4160826914ad02060148081014203a423b81550da6316c11f80ef01c62efc00580f900f60e1c41081fb18b103e655f89c703f613c2077c14b189d03a623b80ef0056355407440ef80fa037a074c07d178e0eec59040e3815e101a06fc00b1581028604080290036028400580af1509028623b80a0816b03640f080b4819f06341da40cd86de2c12062c1e108a208d2059c31b0799022623b80dc805300640148089041e00e405984770da6019c180838d018a0fb41b3836d04ce0ffc60c840b013a04540a440b38da6019c5fd8b9b01660d1a062c06706020fb41b6836f1625022623b8088817f02fc1b380ee817f0f4418381e1014b052c06240898032022401c86d300ce03740a58bfd17f62e6c5fb80cf06ce072c0778d548113020404486d300ce0374050c14b177e2f145e18ce70c4e02846aa80c5049e03ba050c2a915f2014e0f3805281131b4c033804f8ae234542aa841a805311dc014804f0103006401c404f8da6052c5de80dd13fd00a600c803908ee1b4c027831900520b3a027c6d30296019c2b8804f1a2a17245fa829f18a501ae29d8b3080530b540a5845d0bd2019c3098bf50912314a00cc01900520204241806a81032fac03ccbad003606942b8800b052203a4554406b803200a46168c29175a00a400c8c1d00d6052c615836d069a13ac32484c503c207a40628b1480ef109c596403181fe052200cc077003200a4035807901022f3c1a685c70052037c18788790061020600d808106da082c0f2816d024e31d2040c47518fd01e65dd801b036901de044801880632bec03b8bd0803300a4035808100322e745f98c03180e0db40f2834d0466049c2e386490c02302c1178cd880330294050806b00522eec10181a902220e0406f807909ea00640a58bcb17a211d45e98bcf06da13ac0188afb03e6084c25d40a5814200a418940a180d6029418e80a1003200a406f82030352044423a8c7f017e00c61c0814b006102960148c4501be01ac11e8c4903ca33642df861700f2080c625884d06ce0dc40528b1c814301ac01480a1063a10a205fc27b04f213da050c02908410206040806b00522eec22e834d179d0206014835f047a3374603406b829600a40408c0100d62f240a5801b092501ae0a58029010230040358c271792052c00d8c6d048233b40a5800b02b62b0a040c029029631946218bc9184e08f463481e519ca33640c685bf146e02b41198203000a0204591406b8052052c6338c2708e2052c633806b1802327465083e680d7052c0d58c668043008400d8bd48053043401480a10fce0b54035814b183e11dc091814b05d100ce23784cb176600cc5f740a188ee238c035814b18662ebc618846f00d600a40a581170c3e337c64e8ca10296053c0ce818102d61e3c5f6406b821a01aa03ec54b02ba16ca035c029065e052c6548477047a32746518cd5194205740c48b9f031a283a014c07d005204340a58c3908e62aac215840f19ce30cc32f8c9d197a328418c80f8805300a403e80bf021a052c066806b01c611cc1e182411ae235bc18c82d505d6332c2f885f7196e1624669865f058e03ac0b98cd901421412035c14b01c611cc120806b153633b456a406b84820f0c239806a81c7052c09440bf80fa038c05f406b99ce32f42c4806b01d902fe0a5849306bd00a603e80bf028e00a42578ac08053238c2398028828f052c12f40bf80fa04340a58c1f029602fc62a411982e22a0a03ec10d00f9029606c80070655) (q (ReplayFast.packedGroup 6 0x176028814b00460174031812317ad018e02e802302960a0c0318c5114860634644807702160fd400382ff00d501de10a8b8680c70174141809b0296033c522405d80ba008c0a5806317822f8c5ef836d046a19241078be501422134182809c80c700146aa802f00c606ac1138b4280c706ac5a6405d8506008c03b805d063a28bc1a3806303f208c411e816905562dcc0d983dd005e04b407e405d8506008c62e8a510316063459c8d55000e00bc06c820300ea017419582d506960d9c0b580d680ef11c424481a31a260a0c0118231047a029c08583dd04b600bc07d80fd000e04ac13b838d00ed029e06789f28143079c334409d800a2c02020c3010081016e1e1805a813711c42444091848e03d2043c471163628840238c3e80c731740318a2e810700145eb4079800a2f0202dc0bb0135012e11f858480431ae4409860503f232840b28168802700ec4fa40118782090c260400582960012006c4b11751001600980111792123c002800d00422e7a009c05b091e00140088013009611bc0aa80790016295c1b7879719fa02841df80e280f3016c111801280b7123c04881cd000a004c008804b00b611bc5df8ca915fe28041b7830106160a12025cbbb087a2bec1b7819f08e2123c0488ca913fa0a8c01c8ce71a2615e4118861b19d5004e0088013009611bc0068b9b017e2bd4540831b081a010c01c86d313ed012e009806108de00345cd80bf00860272009c48f0122091c5ce4011891e0244002805501aa087c0068a81173e2cfc57a80bf034611c40c88cfd194615f407282310c36029a006c48f048e0242002c00d17ba00145a38011030e2e7a008c00d000a024408b821f002208245ed401197922f740438b46800b00340028a89022e0a5a002c091001a2ef45ee8d430022004c5e4800513fe0c0402580af17b5012e5cf819f0252160c1d080e08027012c048400d810603e4006807b0122137c009800b033e29ac1e080e70a4e149403c4083801a03e404180b3019a137400584d7150902ce5d480bf01662a02041c09101f2003403d84df002610f40668091019600bc0cf800b15222a1426d8132802702fc5cd8a810346032c5d38133106e15cc18c8456801b03e403d8091001a004c17185170072020c0658243030e2e9c05f80da81072c1c5e3836f06160c046548a068027003407c807b0026020c09381870169049e1db83450a2d02d657484bd1685020e5838bd3178e01f61b7812680272ea405f838b167d0036057801300f603e403e8083033e0ef40068319079a0bac27980b4810702fc09483cc802701f40488d4301f201ec5838bc706de04e41c3825500260b3418c8083193904e61ac8605010604a618c800c824f0974230407d815e03e4048807d00962f4203ec0f900fa02440258b9d033e05dc006407d81222f4c025c329009601f207cc11701f20b8c03d82a7012200466a18207026e00440b340f981f2045e04882070f3e34dc1a0853103b103e610f80f8821309d40fb40db81b61a32048c14b0032024406a821f05c6045c0848b9903622e7c05f81a3023707cc109811b0fa5045e00c8117175e048e0d58b470642096a08bc019022e2eac08cc797069a2ed208bc471022e1e5c1548234822f087c54281a30356344c5a182310c42096c1ee857f0632126c29385128213049406a8a80820f089c54740f99776089c5e740918296024207ac21f003103a60148bc881b7181469084a2819b002c52b40918122003e171800e817f2bd41b78b9a816b03345e24091816a024408c84df047e030c6488a80812301ec0488baf15ee0afc5d54091893a02fa006cd43054a02440e1800d052a06ba05fcbdd178e0fbc58340b5843e2f2457d8bbb06de2f4c055c235092d02a61948452813b2a0465489f6812706ac5a3404d809a03b2046c1ab14d5020e65085f5056e0edc36b8231049a02340cf8b9f077a2ea203ec137010602440e181af04920a3c054404b9a8604dc01780830122012c04981ad01e901ee23a847117cd01e65498529152101de14c850e80e32c8400b8a34809f0db40214033938e0634040402985c607340144019803201440078078803301440078bad17d601440078c1d003201c43698033000e2c54028800f1436013c0a58051001e309c1b7895f12c6006427c81130b4a0a6a019c00f003201c43698051001e286c019804f834a254a019c051001e30744af89630296309c00c84f918560db41c082391436063414d8153016a2c52007c01900a200e4007847700661b4c0a5804f00ee0c0403d8bb107b22ee402d84ce80f70c0400d811107b230f203bc4770da627e400d8a27077a002c22e89c519fe00ac3c98d5513b5013e6108bab05f62862019c14b183e1b4c0a58baf003630e423980dd1439003e00c803900f600ac00180330fce0cc400780908067006401c807b00563554369807700a200cc03e805108ee0b6c0278baa80f711dc00c80390da601dc028807b17d225144a18a95173228240c682250602099c2d285b902a60c8c0c182170332068412c85d30b9e0f64122407b8da601ec04484770da611741a68a22811f063418083e480fb0224033407b88ee2eac0278a1880672fa40198a0902ea2c2203bc05102962fb460f814b00a201dc50e80190da62d9a03bc14b00a20b945d7405386e2014a03ac08f059d) (ReplayFast.packedGroup 6 0x10e011807900d6015c0b687e705aa0444021817b18fd015e0e68057000901e606f80630016008c566801102222b7a031c00b0046018c1888019039a0012031c02300d607346548a3f08ee001202ec01b01aa11dc5e5405788ee11d463a403b829600a46004005800a0174141805700760802002c0af0009017600c803b800a009402b803b001600be02e828300ba008c64e86630ae2155400d80ab13aa273c065819f053a274c4e08583005e016418c849f137d0176005805d0da600e422e834d11c62b2202ec5710156006c4ea89c9090e274201dc057000a0174005814b00462b441a8803a80bb015c002802500ba15c42aa80790016052c031801b0da6028203cc00b00ba327400d814b15ae2b0c02d80e280bb002c0a589cb01ba2b0a02bcca9000a15c405580668087032c6404025800a009402186d300ae017409881210016238c55a405d8da6006c0058ac114e229741e0828309a2029c55a40579952010e002804303fe063417d82bd1571010e0028025015e006c51a861f0ae2337c2aa8043145e0a744f783850125010e22e8cff004618d402b8a28804b00140128ca9029608b2012c14b14560bec6274005804a00440218bb3000a063c027c0250031010e0358025804a0044021804f005a3554008802300fa0272027c011005a355401180788087004401680230296355404140258022009402e8ca9011a010c5e68bcf016a067c2b88c910b5e08c40ef81dd179607e40f0815f08ca0652021c08d0086013c0cf845d0ae232442f485af0462077c0fc815f02d60374502844f02c1013e501804f17c5010e00287c11406010c5e6408d80f22eec046801080bb009400887e705aa017405981ef0f8215ca059c0110fce0b5405980b588ce2f3a059c0110fce0b5403b845d01ba17a414082c280bb009402e8bba811b238c17e405d8022238c0468038804b052c012808317ae067c0a58bc9177a00440f789ff0602328c66180ef0462017428b402582962f2400887e705aa2ef422e80dd0bd227fc01284ef15fa17445ec40af8ae202ae0c68290814f327469085710aaa11742c5824307860e94075863901da14140cd8417023d028653a83a515ad026e2dc85a50281024e51889dd02c628b2048c24b040a077a02dc243194217d4690805a811b1f9c19880c6810f11d42388b3a81030dec137405d8dae00ac09b8257022a01741ef407b80b2006203bc30100cd01c60e6801880c7067c25b4061829603a202fc045173d0036030800c808b02440044011802201140a58a8880bb10640fe4051877a11d42b88ce7038a155432f80c0808b017400880091502035400c801100122a0406a812508ee00445428a8f06da002454080d5024a01144e1830108020e8c16483b714d601442f3405d80222a4c542805d000a09845438487151d01760088a9308ea0024540805d150e098464e8ca1053a0164535405d80222a4c23a83bd00222a1468c8a8e802300240a58297001b0024005800d000a2e8c0118b9d08ee02fc5cd8ba500c61b4c008400d801600245d2805d173a008c5d181a308e22e6c098800d173201640be8b3e801b0db40068009001607b402a80cb000e03645d38ba100be14b202ec00b00122e9423b8b9b06da0174031cb9b008627da02ec2e3002e004610e8038801b002c0048ba9001a2e740118ba300ba008c5d181a3000e004202ec0c3173100460118ba30196042c5d38011167d0036004800b00190146313821a809711dc153403b8506272a004c2470011008623b847517a5004e23a804a80130064004801300422ee4541802309a62ecc002805908622d02010c01300a20064031805900ba008c0a5802101262f5a010c02300762d2c010838701b20b4c19280c88077008c0d1803b03f205a415581b3025a2092031c01900460144003801300122a4c5f3810b027d0176046826080a3004c00480050032008c5f3807b093900ce2c48cd3006500ee23a82b08027004c01d800900a22acc554847502961114555405182962aac5598023155e0144553813114b60dbc0a580ab15550146559816f138900ee02680190012004c01d802302de28840d18d1304c60e04095814505a500ee00980090076289c026c283003100ee0c6801900460ed4620401382ae004c0048029159a008c5718471035606441c18a7f14d2005c01d89d4802701440048013009a055c0a580231916062c59d813114a60634003810b172a08f402e80c50e4501360ab81a68027030c0a5804d0506004c0678a48802711c40c5828306be15c401d801313ce01660178d54809b04d42388357070615c42aa8059031a01c40db40338c0e09041e086b9009a0752004c009006600645d580231766052c08c8bae8067003c0a5800900c6309c0a58aab004630cc0c8855500b206340198a1c80c7018c035c0230031018e004806315622abc1138aa680c700640048063050601ac61f8a21069a06342d2845d029e034c043406b88e21e5c2b8834d0076288a031cc23019e0a0c50c405d831a16942dc85c7028605fc0ea816b01e500ce1c081048013014402e80330296008c568847115122b4c03184ed00120e0c53040638296008c56884711512272c1f08080806701740198a850046041c546403380460174141806308e200cc238831d01e22742019c0331579018e55d831d15c1))) (q (ReplayFast.packedGroup 6 0x2600880070011002e171800980360062003c0730c0e00b419484e905aa011c17f82f708c100160028019001e001c002804d1412063401183b517dd001e0038009047e0122004c023000e01642aa8093005e08ac0074007829600140038bed16b208f401d8023181e08ac04f8009031a118c5074007800e00140058be916a600fc1e0805900e2027c03f80750b1a34840c6836f01d604bc036400b800e00140058039004600fc5ae805901861554004809308c627aa005c007006601ca003c007009e00140098be9000a008c5f7800300fe0db41db809d068a002c5044013802608f403c80028027001c5aa89051202008400f8112800f0b8c02540058026019c1418003002e013c0038025002a121c0024015800a004c00a40178296013c0038025000a02640e58030802b013c1de802b161600e41218051141601045fc4013831a00d404f8cdf0462186c129400f843e0022005c0cf002500160a58005141e002c027814b031a008c607821f00b90016002800b82962fd40018007004a02240a580590aaa01c450782e300162c3c01381ef00720e9402d82f28017052c0c980ad1819001e0218017000e052c00740078296303400180350196002c6098d55000e036400a8a0f012a02f400e82d5006d010e00b82e30085005e0a5801717e9012600680248087003401c80298052000a020c44303de004a01fc23f04862d4a004c009002500f60468058806f05ac04140318372013a017c6d3142500ae3698a0a80530efc03f40278da6283a012cbff02963054017814b182a007e1b68002803707340004017801a04345aa4015831a337c0248040801b003400a84050031005600d8045001a005400980110da62824067806b17dd005600a800d0032096c1c6812a802b003400c814b008a00540e583f505fe01f402280150006010c5858bfd00a62fda00ac07b001b073400080450da619640f0800d1736282c01b8252801b00340228055009e1b4c03b400d801a02c412680450da6000c02a804f0cb20784012801500ce0edc2888515002e017c17c801f06ce00c2012c0451736282c129818d0b4a16842b38cc5194200fc0708323010a0c640348197004a2a5a00fc18d10e2026a00bc36d0a7e249200ac0450e8e17c466f801504a6283c0378a0a802b011402f806f1735003636986591aa208840fb827104e600540228213049a019c00b847b001a00ac12b400d8036025c0e5800c802f011400b86591aa208840fb810904e20154126848d062e0744032808b05460a8425440178cb23544110824d0a22148c0fb4015849a0f6c00a8510801f30345878003006a02b402f4003974a000c60c800f0046013a007c057001e2fec00b8a150da604345af40178122026a001cbfb174a000c0278283142a063402e8003009e052c6088cd7000e02a458940038296304400183bf07fe103c6628013004e32a450a40058506013a001cb5f174a000c60d8497002e28540c6800500b9005e0a58c1117f6005c0e58234800b00ac0028197104e02145d2818d0322027c2b48231007a03fc12b4005974a063460d82cb0921000e5af848f0006004c0d88005029607340d1807b039a072c08d4005974a2fec001801316be007c027808f0da62852001cb5f026e00ac2028003009e00a45f88d49049a196413985bb0df5000600080048137000404d40538002014a04fc00119a10276000813c812700042c240918002027a046c0010521021e000827e810700041a140818002328a037c00100dd01fe0008d1880fb00043b640798002337203ac00119f901ce0008ce680e3000464e406d80021412031c00119a9015e0a58c10809f015c0278c0680bb0ed4009404f8002013a02cc0010ae1015e0a58c00809f116c5f9404780023562009c013152d00de66f80358002187a017c2350041004e00980010296116c54d402180021172009c00100122a840a5801b193a32845738011157a2b4c0028013005e01344e8401b8036004200ac015066e0d8a00ac36306ca0cf400a400d806a00dc3e3400b812207aa000c0010016017406a801b002211dc238814b179a2f2419887e70c6a2f3c5dd82d505c20e1c0e38161076e178c08782b917a1002e0a584750002002c0108184801700042388475034e11d4238800b00461254571802d015235540434001808a000423b800d0296011c23b81bb0a6a01c42928bea808f30046048047070e18d41688c0717e6300c00882d506da0b1c2f386270f3207840f480a51619011e6048c011806301c00c84eb17e601cc05b404381ee2fd200fcb5f00aa2fc2006c023000311c423b8c050296303c5fc8043000232a40168a131aaa2c445d1804702050006238814b181e2fe40218477180a06c454f82831426013c588801f0002040c00680479a2a011c60c401f88e211dc602814b181e2fe40218a9f009e2c441418a1302162d7405c8101003e10fc192837d023a1ca40368702803f042c05c801f06b20e1c06480d10432028a00fc10b0506181430085650aee32dc05182c701a20b541d6801f089602141be811d007a05e4381404f8506355402c80b9009e180465b82c705aa01d2027c0d9000e0d641c380c9087e0202021c36d18310096015807e8043008c0128021009d0096011814b00d6015c012804300c500960e684230049015e0e684930009) (q (ReplayFast.packedGroup 2 0x73c0404007800a00f40014001800200160228005000701140048b9b0006052c00880450016001c027400b8296011402f8029167d001e003805e800701140048b9b0006013c0a5805f000e0042001c14b001201140068ba900be2e6c1de807f00050026004800100c2052c0f840098022002c004821f1775) (ReplayFast.packedGroup 1 0x6000400280590b5e001c0438009029a0704031400980060014000808702ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21879 : (runProg 6 (evenMask 217) (s21879,get4 s21879 0) p21879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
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
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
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
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h57 h68 h73 h75 h85 h99 h114 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u118 (R u114 (R u113 Z2549 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2553 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2554 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2555 113) 114) 118)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s21879 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5579,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u75 Z1389 75),(R (R Z6953 u82 82) u116 116),(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u112 Z2386 112),Z7605,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3697⟩,⟨⟨(R Z351 u67 67),Z5866,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1580 32),(R Z7082 u82 82),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u118 Z2775 118),Z7817,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z4757⟩,⟨⟨Z676,Z6297,Z676,Z676⟩,⟨Z1931,(R Z7211 u82 82),Z1931,Z1931⟩,Z3115,Z5107⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R Z6556 u98 98),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z7465 u122 122),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3434,Z5312⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z5692,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,⟨(R u96 Z1440 96),Z6988,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2432 112),(R (R Z7691 u98 98) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3767⟩,⟨⟨Z478,Z6070,Z478,Z478⟩,⟨(R u96 Z1643 96),(R Z7104 u122 122),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2823,Z4827⟩,⟨⟨Z721,Z6342,Z721,Z721⟩,⟨(R u99 Z2009 99),(R Z7256 u98 98),(R u99 Z2009 99),(R u99 Z2009 99)⟩,(R u118 Z3192 118),Z5158⟩,⟨⟨(R u21 Z1162 21),Z6640,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u48 Z2248 48),(R (R Z7495 u82 82) u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3491,Z5389⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5746,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1485,(R Z7016 u116 116),Z1485,Z1485⟩,⟨(R u112 Z2473 112),Z7729,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3831⟩,⟨⟨(R u75 Z545 75),(R Z6132 u98 98),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1723,(R Z7136 u98 98),Z1723,Z1723⟩,(R (R Z2967 u50 50) u57 57),Z4916⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6400 u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2048 48),(R Z7400 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u48 (R u32 Z3274 32) 48),Z5217⟩,⟨⟨(R u96 Z1232 96),Z6886,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2314,(R (R Z7527 u82 82) u98 98),Z2314,Z2314⟩,Z3555,Z5430⟩⟩,⟨⟨⟨Z300,Z5801,Z300,Z300⟩,⟨(R u32 Z1531 32),Z7046,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2646,(R (R Z7767 u98 98) u122 122),Z2646,Z2646⟩,Z3871⟩,⟨⟨Z621,Z6184,Z621,Z621⟩,⟨(R u99 (R u68 Z1853 68) 99),(R Z7167 u122 122),(R u99 (R u68 Z1853 68) 99),(R u99 (R u68 Z1853 68) 99)⟩,(R (R Z3047 u115 115) u121 121),Z5064⟩,⟨⟨Z967,Z6502,Z967,Z967⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z7421,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3341,Z5265⟩,⟨⟨Z1307,Z6910,Z1307,Z1307⟩,⟨Z2343,(R (R (R Z7554 u82 82) u116 116) u122 122),Z2343,Z2343⟩,Z3632,Z5540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5584,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1401,Z6960,Z1401,Z1401⟩,⟨(R u48 Z2402 48),Z7610,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3704⟩,⟨⟨Z357,Z5872,Z357,Z357⟩,⟨(R u96 Z1600 96),(R Z7088 u82 82),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u118 (R u114 Z2779 114) 118),(R Z7827 u122 122),(R u118 (R u114 Z2779 114) 118),(R u118 (R u114 Z2779 114) 118)⟩,Z4769⟩,⟨⟨Z680,Z6306,Z680,Z680⟩,⟨(R u118 Z1953 118),Z7216,(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z3147,Z5120⟩,⟨⟨(R u21 Z1096 21),(R Z6568 u98 98),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u99 Z2217 99),(R Z7471 u122 122),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3446,Z5334⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5706,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1452 96),(R Z6993 u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2436 112),(R Z7706 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3774⟩,⟨⟨Z499,Z6088,Z499,Z499⟩,⟨(R u96 Z1647 96),Z7120,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R Z2836 u115 115) u117 117),Z4857⟩,⟨⟨Z739,(R Z6358 u82 82),Z739,Z739⟩,⟨(R u99 Z2016 99),(R Z7269 u122 122),(R u99 Z2016 99),(R u99 Z2016 99)⟩,Z3222,Z5165⟩,⟨⟨Z1192,(R Z6660 u116 116),Z1192,Z1192⟩,⟨(R u48 Z2260 48),(R Z7500 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3498,Z5401⟩⟩,⟨⟨⟨Z283,Z5751,Z283,Z283⟩,⟨Z1504,Z7021,Z1504,Z1504⟩,⟨(R u112 Z2477 112),(R (R Z7745 u98 98) u122 122),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3848⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z6143,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7149 u122 122),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2999,Z4968⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6418,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u112 Z2064 112),(R (R Z7405 u82 82) u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u112 (R u96 Z3300 96) 112),Z5233⟩,⟨⟨(R u96 Z1244 96),Z6893,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2327,(R Z7539 u82 82),Z2327,Z2327⟩,Z3561,Z5478⟩⟩,⟨⟨⟨Z310,Z5830,Z310,Z310⟩,⟨(R u32 Z1535 32),Z7052,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7800 u122 122),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3875⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z6203,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7188 u82 82),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z3052,Z5069⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6508,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2139,(R Z7438 u116 116),Z2139,Z2139⟩,Z3380,Z5277⟩,⟨⟨Z1327,(R Z6932 u82 82),Z1327,Z1327⟩,⟨(R u48 Z2350 48),(R Z7578 u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3639,Z5561⟩⟩⟩,⟨⟨⟨⟨(R u68 Z181 68),Z5603,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1408,(R Z6965 u116 116),Z1408,Z1408⟩,⟨(R u48 Z2407 48),(R Z7615 u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3758⟩,⟨⟨(R u68 Z380 68),(R Z5942 u122 122),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1604 96),(R Z7093 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2789,Z4799⟩,⟨⟨Z702,Z6320,Z702,Z702⟩,⟨(R u118 Z1960 118),Z7223,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R (R Z3156 u117 117) u121 121),Z5139⟩,⟨⟨(R u118 Z1137 118),Z6613,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u75 Z2228 75),(R (R Z7476 u116 116) u122 122),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3452,Z5338⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5724,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1466,(R (R Z6998 u98 98) u122 122),Z1466,Z1466⟩,⟨(R u48 Z2458 48),(R Z7712 u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3800⟩,⟨⟨Z504,Z6102,Z504,Z504⟩,⟨(R u96 Z1651 96),(R Z7125 u122 122),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R Z2864 u54 54),Z4873⟩,⟨⟨(R Z747 u11 11),(R Z6374 u82 82),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u99 Z2022 99),Z7274,(R u99 Z2022 99),(R u99 Z2022 99)⟩,Z3235,Z5185⟩,⟨⟨(R Z1197 u85 85),(R Z6672 u116 116),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2279 112),(R (R Z7516 u82 82) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3517,Z5414⟩⟩,⟨⟨⟨Z288,Z5771,Z288,Z288⟩,⟨(R Z1514 u85 85),(R Z7031 u122 122),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2481 112),(R Z7750 u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3855⟩,⟨⟨Z565,Z6156,Z565,Z565⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z7154,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,(R (R Z3021 u51 51) u57 57),Z5011⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6428 u116 116),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2074 112),(R Z7410 u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3318,Z5247⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6898 u122 122),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2332,(R Z7544 u82 82),Z2332,Z2332⟩,Z3613,Z5508⟩⟩,⟨⟨⟨Z328,Z5836,Z328,Z328⟩,⟨(R u96 Z1556 96),(R Z7072 u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u49 (R u21 Z2694 21) 49),(R (R Z7805 u116 116) u122 122),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,Z3879⟩,⟨⟨Z652,(R Z6212 u116 116),Z652,Z652⟩,⟨Z1906,(R Z7196 u116 116),Z1906,Z1906⟩,Z3075,Z5088⟩,⟨⟨(R u68 Z1021 68),(R Z6524 u122 122),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z2146,(R (R Z7447 u98 98) u116 116),Z2146,Z2146⟩,Z3395,Z5288⟩,⟨⟨(R Z1356 u122 122),(R Z6940 u116 116),(R Z1356 u122 122),(R Z1356 u122 122)⟩,⟨(R u48 Z2361 48),(R Z7585 u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3661,Z5565⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5652,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1426 32),(R Z6982 u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2428 112),(R Z7627 u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3762⟩,⟨⟨Z459,Z6050,Z459,Z459⟩,⟨(R u96 Z1608 96),Z7099,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2807,Z4806⟩,⟨⟨Z714,Z6334,Z714,Z714⟩,⟨Z1977,(R Z7242 u116 116),Z1977,Z1977⟩,(R Z3180 u54 54),Z5144⟩,⟨⟨(R u21 Z1151 21),(R Z6620 u122 122),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u99 Z2232 99),(R Z7490 u82 82),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3463,Z5368⟩⟩,⟨⟨⟨Z263,Z5733,Z263,Z263⟩,⟨(R u21 Z1481 21),(R Z7010 u116 116),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2466 48),Z7717,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3824⟩,⟨⟨(R Z508 u73 73),(R Z6116 u82 82),(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1655 96),(R (R Z7131 u98 98) u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2958,Z4900⟩,⟨⟨Z774,(R (R Z6390 u82 82) u122 122),Z774,Z774⟩,⟨(R u48 Z2041 48),(R Z7287 u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3260,Z5197⟩,⟨⟨(R u32 Z1215 32),(R Z6704 u122 122),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2308,(R Z7521 u82 82),Z2308,Z2308⟩,Z3524,Z5422⟩⟩,⟨⟨⟨Z295,Z5785,Z295,Z295⟩,⟨(R u32 Z1520 32),Z7040,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2485 112),(R (R Z7757 u98 98) u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3866⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z6166,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨Z1832,(R Z7159 u116 116),Z1832,Z1832⟩,Z3032,Z5056⟩,⟨⟨(R u3 Z942 3),Z6444,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7416,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3333,Z5261⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z6904,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2339,(R (R Z7549 u82 82) u122 122),Z2339,Z2339⟩,Z3617,Z5534⟩⟩,⟨⟨⟨Z346,Z5852,Z346,Z346⟩,⟨Z1570,Z7078,Z1570,Z1570⟩,⟨(R u118 (R u114 Z2771 114) 118),Z7813,(R u118 (R u114 Z2771 114) 118),(R u118 (R u114 Z2771 114) 118)⟩,Z3885⟩,⟨⟨(R Z667 u73 73),Z6226,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z7205 u82 82) u98 98),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z3105,Z5097⟩,⟨⟨(R u21 Z1046 21),(R Z6538 u98 98),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z2169,(R Z7452 u98 98),Z2169,Z2169⟩,Z3417,Z5304⟩,⟨⟨Z1360,(R Z6948 u82 82),Z1360,Z1360⟩,⟨(R u112 Z2376 112),(R Z7593 u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3668,Z5571⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z5580,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨(R u75 Z1394 75),(R Z6955 u82 82),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2387 112),(R Z7606 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3699⟩,⟨⟨(R Z352 u67 67),Z5867,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1581 32),(R Z7084 u82 82),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u118 Z2776 118),(R (R Z7820 u116 116) u122 122),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z4760⟩,⟨⟨Z677,Z6298,Z677,Z677⟩,⟨Z1942,(R (R Z7212 u82 82) u122 122),Z1942,Z1942⟩,Z3121,Z5108⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R (R Z6558 u98 98) u122 122),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R (R Z2187 u98 98) u122 122),Z7466,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,Z3436,Z5322⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5700,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u96 Z1444 96),(R Z6989 u122 122),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2433 112),(R Z7693 u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3769⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z6074,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1644 96),Z7105,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2833,Z4831⟩,⟨⟨Z723,Z6346,Z723,Z723⟩,⟨(R u99 Z2010 99),Z7265,(R u99 Z2010 99),(R u99 Z2010 99)⟩,(R u118 Z3193 118),Z5160⟩,⟨⟨(R u21 Z1164 21),(R Z6642 u122 122),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2249 48),(R Z7497 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3493,Z5398⟩⟩,⟨⟨⟨Z275,Z5748,Z275,Z275⟩,⟨(R u21 Z1486 21),Z7018,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2474 112),(R Z7741 u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3832⟩,⟨⟨(R u75 Z548 75),Z6138,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R Z1733 u33 33) u50 50),Z7145,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R (R Z2968 u50 50) u57 57),Z4926⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6405,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u48 Z2050 48),(R (R Z7401 u82 82) u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u48 (R u32 Z3280 32) 48),Z5224⟩,⟨⟨(R u96 Z1235 96),(R Z6887 u82 82),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2315,(R (R (R Z7528 u82 82) u98 98) u122 122),Z2315,Z2315⟩,Z3557,Z5455⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5813,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u32 Z1532 32),Z7049,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2647,(R Z7768 u98 98),Z2647,Z2647⟩,Z3872⟩,⟨⟨Z622,Z6192,Z622,Z622⟩,⟨Z1871,Z7169,Z1871,Z1871⟩,(R (R Z3049 u115 115) u121 121),Z5065⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6503,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7434 u98 98),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3372,Z5266⟩,⟨⟨Z1315,(R Z6914 u122 122),Z1315,Z1315⟩,⟨Z2344,(R (R Z7561 u82 82) u122 122),Z2344,Z2344⟩,Z3633,Z5541⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5585,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u75 Z1402 75),(R Z6961 u98 98),(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u48 Z2403 48),Z7611,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3706⟩,⟨⟨Z377,Z5879,Z377,Z377⟩,⟨(R u96 Z1601 96),(R (R Z7089 u82 82) u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u118 Z2780 118),Z7829,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z4773⟩,⟨⟨Z694,Z6308,Z694,Z694⟩,⟨Z1954,(R Z7217 u98 98),Z1954,Z1954⟩,(R (R Z3152 u117 117) u121 121),Z5127⟩,⟨⟨(R u21 Z1100 21),Z6602,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u75 Z2219 75),Z7472,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3447,Z5335⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5707,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1456 96),(R Z6994 u98 98),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2437 112),(R Z7709 u122 122),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3793⟩,⟨⟨Z501,(R Z6092 u122 122),Z501,Z501⟩,⟨(R u96 Z1648 96),Z7121,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R Z2838 u115 115),Z4858⟩,⟨⟨Z740,(R (R Z6362 u82 82) u98 98),Z740,Z740⟩,⟨Z2019,Z7270,Z2019,Z2019⟩,Z3225,Z5167⟩,⟨⟨Z1193,(R (R Z6662 u116 116) u122 122),Z1193,Z1193⟩,⟨(R u48 Z2261 48),(R (R Z7512 u82 82) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3500,Z5410⟩⟩,⟨⟨⟨Z284,Z5752,Z284,Z284⟩,⟨Z1505,(R Z7023 u116 116),Z1505,Z1505⟩,⟨(R u112 Z2478 112),(R Z7746 u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3849⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R Z6146 u116 116),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u99 Z1796 99),Z7150,(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z3005,Z4978⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6420,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u112 Z2065 112),(R Z7407 u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u112 (R u96 Z3306 96) 112),Z5234⟩,⟨⟨(R u96 Z1247 96),Z6894,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2329,(R (R Z7540 u82 82) u116 116),Z2329,Z2329⟩,Z3572,Z5484⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5831,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u96 Z1546 96),(R Z7068 u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7801,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3876⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6204,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R Z1897 u5 5) u33 33),Z7191,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z3054,Z5070⟩,⟨⟨Z989,(R Z6510 u116 116),Z989,Z989⟩,⟨Z2142,(R Z7441 u122 122),Z2142,Z2142⟩,Z3392,Z5280⟩,⟨⟨Z1336,Z6933,Z1336,Z1336⟩,⟨(R u48 Z2351 48),Z7580,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3641,Z5562⟩⟩⟩,⟨⟨⟨⟨(R u68 Z182 68),Z5624,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R u32 Z1419 32),Z6967,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2408 48),Z7616,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3759⟩,⟨⟨Z382,Z6030,Z382,Z382⟩,⟨(R u96 Z1605 96),(R Z7094 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2795,Z4802⟩,⟨⟨Z703,Z6322,Z703,Z703⟩,⟨(R u118 Z1966 118),(R Z7224 u122 122),(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R (R Z3157 u117 117) u121 121),Z5140⟩,⟨⟨(R u118 Z1141 118),Z6615,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u99 Z2229 99),(R Z7477 u116 116),(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3456,Z5339⟩⟩,⟨⟨⟨Z247,Z5727,Z247,Z247⟩,⟨(R u21 Z1475 21),(R Z6999 u98 98),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u48 Z2461 48),Z7714,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3820⟩,⟨⟨Z505,Z6110,Z505,Z505⟩,⟨(R u96 Z1652 96),Z7127,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z2866 u54 54),Z4875⟩,⟨⟨Z748,(R Z6376 u82 82),Z748,Z748⟩,⟨Z2027,(R Z7275 u122 122),Z2027,Z2027⟩,Z3236,Z5186⟩,⟨⟨(R Z1198 u85 85),(R Z6692 u122 122),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2285 112),(R Z7518 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3519,Z5415⟩⟩,⟨⟨⟨Z289,Z5780,Z289,Z289⟩,⟨(R Z1516 u85 85),Z7033,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2482 112),(R (R Z7751 u98 98) u122 122),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3856⟩,⟨⟨(R Z588 u11 11),(R Z6158 u122 122),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R Z7155 u122 122),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,(R (R Z3023 u51 51) u57 57),Z5028⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6436,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2076 112),Z7412,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3322,Z5253⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6899,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2333,(R Z7545 u82 82),Z2333,Z2333⟩,Z3614,Z5514⟩⟩,⟨⟨⟨Z329,Z5837,Z329,Z329⟩,⟨(R u96 Z1557 96),Z7074,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u49 Z2698 49),(R Z7806 u116 116),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3880⟩,⟨⟨Z653,Z6220,Z653,Z653⟩,⟨Z1912,(R Z7199 u122 122),Z1912,Z1912⟩,(R (R Z3099 u116 116) u122 122),Z5091⟩,⟨⟨(R u68 Z1023 68),Z6526,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z2153,(R Z7449 u98 98),Z2153,Z2153⟩,Z3397,Z5291⟩,⟨⟨(R (R Z1357 u82 82) u122 122),(R Z6943 u122 122),(R (R Z1357 u82 82) u122 122),(R (R Z1357 u82 82) u122 122)⟩,⟨(R u48 Z2362 48),(R Z7589 u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3663,Z5568⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5658,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1430 32),Z6984,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2429 112),(R Z7631 u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3763⟩,⟨⟨Z471,Z6058,Z471,Z471⟩,⟨(R u32 Z1632 32),Z7100,(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R Z2813 u51 51),Z4815⟩,⟨⟨Z718,Z6336,Z718,Z718⟩,⟨Z1993,Z7244,Z1993,Z1993⟩,Z3181,Z5145⟩,⟨⟨(R u21 Z1159 21),Z6624,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u99 (R u75 Z2233 75) 99),(R (R Z7491 u82 82) u98 98),(R u99 (R u75 Z2233 75) 99),(R u99 (R u75 Z2233 75) 99)⟩,Z3465,Z5371⟩⟩,⟨⟨⟨Z267,Z5743,Z267,Z267⟩,⟨Z1482,(R Z7013 u122 122),Z1482,Z1482⟩,⟨(R u48 Z2468 48),(R (R Z7720 u116 116) u122 122),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3828⟩,⟨⟨(R Z509 u73 73),Z6118,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1656 96),(R Z7133 u98 98),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2959,Z4903⟩,⟨⟨Z777,(R (R Z6392 u82 82) u122 122),Z777,Z777⟩,⟨(R u48 Z2044 48),Z7289,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3261,Z5203⟩,⟨⟨(R u32 Z1218 32),(R Z6708 u122 122),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2310,(R (R Z7523 u82 82) u98 98),Z2310,Z2310⟩,Z3525,Z5423⟩⟩,⟨⟨⟨Z296,Z5786,Z296,Z296⟩,⟨(R u32 Z1521 32),Z7042,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2487 112),(R (R Z7758 u98 98) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3868⟩,⟨⟨(R u75 (R u68 Z599 68) 75),(R Z6178 u82 82),(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R (R Z1840 u4 4) u35 35),(R (R Z7160 u116 116) u122 122),(R (R Z1840 u4 4) u35 35),(R (R Z1840 u4 4) u35 35)⟩,Z3035,Z5058⟩,⟨⟨(R u3 Z944 3),Z6448,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7417 u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3335,Z5262⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z6906,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2340,(R Z7550 u82 82),Z2340,Z2340⟩,Z3618,Z5537⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5859,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1575 32),(R Z7079 u122 122),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u118 (R u114 Z2772 114) 118),Z7814,(R u118 (R u114 Z2772 114) 118),(R u118 (R u114 Z2772 114) 118)⟩,Z3886⟩,⟨⟨(R Z669 u73 73),Z6228,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z7207 u82 82),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z3108,Z5100⟩,⟨⟨(R u21 Z1051 21),(R Z6540 u98 98),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R Z2183 u98 98) u122 122),Z7461,(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,Z3418,Z5305⟩,⟨⟨Z1375,(R (R Z6949 u82 82) u98 98),Z1375,Z1375⟩,⟨(R u112 Z2377 112),(R (R Z7594 u98 98) u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3670,Z5573⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5581,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u75 Z1398 75),(R (R Z6956 u82 82) u122 122),(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u112 Z2389 112),Z7608,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3701⟩,⟨⟨Z353,Z5870,Z353,Z353⟩,⟨(R u32 Z1582 32),(R (R Z7085 u82 82) u98 98),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u118 (R u114 Z2777 114) 118),(R Z7821 u116 116),(R u118 (R u114 Z2777 114) 118),(R u118 (R u114 Z2777 114) 118)⟩,Z4761⟩,⟨⟨Z678,Z6299,Z678,Z678⟩,⟨(R Z1948 u54 54),(R Z7213 u82 82),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R Z3130 u57 57),Z5110⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R (R Z6560 u98 98) u122 122),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R (R Z2188 u98 98) u122 122),(R Z7468 u116 116),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,Z3437,Z5330⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5701,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1446 96),Z6990,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2434 112),(R Z7696 u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3771⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6076,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1645 96),Z7106,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z2834 u115 115) u117 117),Z4848⟩,⟨⟨Z724,Z6348,Z724,Z724⟩,⟨(R u99 Z2014 99),(R Z7266 u116 116),(R u99 Z2014 99),(R u99 Z2014 99)⟩,(R Z3207 u122 122),Z5162⟩,⟨⟨Z1181,(R Z6644 u122 122),Z1181,Z1181⟩,⟨(R u48 Z2255 48),(R (R Z7498 u82 82) u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3495,Z5399⟩⟩,⟨⟨⟨Z281,Z5749,Z281,Z281⟩,⟨Z1489,(R Z7019 u122 122),Z1489,Z1489⟩,⟨(R u112 Z2475 112),(R (R Z7742 u98 98) u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3842⟩,⟨⟨(R u75 Z557 75),Z6141,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7146 u116 116),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R (R Z2970 u50 50) u57 57),Z4932⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6407,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u112 Z2058 112),(R Z7403 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u48 (R u32 Z3283 32) 48),Z5227⟩,⟨⟨(R u96 Z1236 96),Z6890,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2319,(R (R Z7529 u82 82) u98 98),Z2319,Z2319⟩,Z3559,Z5459⟩⟩,⟨⟨⟨Z308,Z5815,Z308,Z308⟩,⟨(R u32 Z1533 32),(R Z7050 u122 122),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2648,(R Z7797 u116 116),Z2648,Z2648⟩,Z3873⟩,⟨⟨Z628,(R Z6194 u98 98),Z628,Z628⟩,⟨Z1873,(R Z7170 u122 122),Z1873,Z1873⟩,(R Z3050 u115 115),Z5067⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6504,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z7436,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3375,Z5267⟩,⟨⟨Z1316,Z6915,Z1316,Z1316⟩,⟨Z2345,(R Z7562 u82 82),Z2345,Z2345⟩,Z3635,Z5547⟩⟩⟩,⟨⟨⟨⟨(R u68 Z178 68),Z5586,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u75 Z1403 75),Z6963,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2404 48),(R Z7612 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3735⟩,⟨⟨(R Z378 u4 4),Z5895,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1602 96),(R Z7091 u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u118 (R Z2784 u117 117) 118),Z4775⟩,⟨⟨Z695,(R Z6310 u98 98),Z695,Z695⟩,⟨(R u118 Z1958 118),Z7219,(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R (R Z3153 u117 117) u121 121),Z5133⟩,⟨⟨(R u21 Z1101 21),Z6604,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u99 Z2223 99),Z7473,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3449,Z5336⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5712,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1457 96),(R (R Z6995 u98 98) u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2456 48),Z7710,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3794⟩,⟨⟨Z502,Z6096,Z502,Z502⟩,⟨(R u96 Z1649 96),(R Z7122 u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z2839 u115 115) u117 117),Z4868⟩,⟨⟨(R Z745 u11 11),(R (R Z6364 u82 82) u98 98),(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u99 Z2020 99),Z7271,(R u99 Z2020 99),(R u99 Z2020 99)⟩,Z3226,Z5183⟩,⟨⟨(R Z1195 u85 85),(R (R Z6664 u116 116) u122 122),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2269 112),(R Z7514 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3501,Z5411⟩⟩,⟨⟨⟨Z285,Z5760,Z285,Z285⟩,⟨Z1511,(R (R Z7024 u116 116) u122 122),Z1511,Z1511⟩,⟨(R u112 Z2479 112),(R Z7747 u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3852⟩,⟨⟨(R u75 (R Z563 u67 67) 75),(R Z6148 u116 116),(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z7151,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,Z3009,Z5001⟩,⟨⟨Z894,Z6422,Z894,Z894⟩,⟨(R u112 Z2067 112),(R (R Z7408 u82 82) u122 122),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u112 (R u96 Z3309 96) 112),Z5236⟩,⟨⟨Z1254,(R Z6895 u116 116),Z1254,Z1254⟩,⟨Z2330,(R Z7542 u82 82),Z2330,Z2330⟩,Z3575,Z5487⟩⟩,⟨⟨⟨(R u3 Z319 3),Z5832,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R u96 Z1548 96),Z7069,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u49 Z2692 49),Z7802,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3877⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z6206,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1899,(R Z7192 u98 98),Z1899,Z1899⟩,Z3055,Z5071⟩,⟨⟨Z993,Z6520,Z993,Z993⟩,⟨Z2144,Z7442,Z2144,Z2144⟩,Z3393,Z5284⟩,⟨⟨Z1339,Z6935,Z1339,Z1339⟩,⟨(R u48 Z2352 48),Z7581,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3654,Z5563⟩⟩⟩,⟨⟨⟨⟨(R u68 Z183 68),Z5635,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u32 Z1420 32),(R Z6968 u122 122),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2410 48),Z7617,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3760⟩,⟨⟨(R u68 Z391 68),Z6034,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1606 96),Z7096,(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2796,Z4804⟩,⟨⟨Z704,Z6324,Z704,Z704⟩,⟨(R u118 Z1970 118),Z7240,(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z3158,Z5141⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z6616,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u99 (R u75 Z2230 75) 99),Z7485,(R u99 (R u75 Z2230 75) 99),(R u99 (R u75 Z2230 75) 99)⟩,Z3460,Z5341⟩⟩,⟨⟨⟨Z261,Z5730,Z261,Z261⟩,⟨Z1476,(R Z7000 u98 98),Z1476,Z1476⟩,⟨(R u48 Z2462 48),(R Z7715 u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3821⟩,⟨⟨(R Z506 u73 73),Z6112,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1653 96),(R Z7129 u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u118 Z2870 118),Z4896⟩,⟨⟨(R Z749 u11 11),(R (R Z6380 u82 82) u116 116),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u48 Z2038 48),Z7276,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3248,Z5189⟩,⟨⟨(R Z1200 u85 85),Z6696,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2287 112),(R (R Z7519 u82 82) u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3521,Z5416⟩⟩,⟨⟨⟨Z291,Z5781,Z291,Z291⟩,⟨(R Z1517 u85 85),(R Z7034 u122 122),(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2483 112),(R Z7753 u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3859⟩,⟨⟨(R (R Z590 u4 4) u11 11),(R Z6160 u122 122),(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨Z1818,Z7156,Z1818,Z1818⟩,(R (R Z3025 u51 51) u57 57),Z5049⟩,⟨⟨Z936,(R Z6440 u122 122),Z936,Z936⟩,⟨Z2083,(R Z7413 u98 98),Z2083,Z2083⟩,Z3328,Z5259⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6900,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2335,(R (R Z7546 u82 82) u116 116),Z2335,Z2335⟩,Z3615,Z5518⟩⟩,⟨⟨⟨Z330,Z5847,Z330,Z330⟩,⟨(R u96 Z1558 96),Z7075,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z7807 u116 116),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,Z3881⟩,⟨⟨(R Z665 u73 73),(R Z6222 u122 122),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z7202 u82 82),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R Z3101 u122 122),Z5093⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z6528,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z2156,(R (R Z7450 u98 98) u122 122),Z2156,Z2156⟩,Z3399,Z5298⟩,⟨⟨(R (R Z1358 u82 82) u122 122),Z6945,(R (R Z1358 u82 82) u122 122),(R (R Z1358 u82 82) u122 122)⟩,⟨(R u48 Z2364 48),(R Z7590 u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3665,Z5569⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z5662,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨(R u32 Z1431 32),Z6985,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2430 112),(R Z7689 u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3764⟩,⟨⟨Z472,(R Z6062 u98 98),Z472,Z472⟩,⟨(R u32 Z1633 32),(R Z7101 u116 116),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2821,Z4817⟩,⟨⟨Z719,(R Z6338 u122 122),Z719,Z719⟩,⟨Z1997,(R Z7249 u98 98),Z1997,Z1997⟩,(R Z3182 u54 54),Z5146⟩,⟨⟨(R u21 Z1160 21),Z6628,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u99 (R u75 Z2235 75) 99),(R Z7493 u82 82),(R u99 (R u75 Z2235 75) 99),(R u99 (R u75 Z2235 75) 99)⟩,Z3488,Z5372⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5744,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u21 Z1483 21),Z7014,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2471 48),(R Z7722 u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3829⟩,⟨⟨(R Z510 u73 73),Z6120,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1657 96),(R (R Z7134 u98 98) u122 122),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2962,Z4904⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6396 u82 82),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u48 Z2045 48),(R Z7291 u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3262,Z5211⟩,⟨⟨(R u32 Z1219 32),Z6712,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2312,(R (R Z7524 u82 82) u98 98),Z2312,Z2312⟩,Z3531,Z5424⟩⟩,⟨⟨⟨Z297,Z5787,Z297,Z297⟩,⟨(R u32 Z1522 32),(R Z7043 u98 98),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7763 u98 98) u122 122),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3869⟩,⟨⟨(R u75 (R u68 Z600 68) 75),(R Z6180 u82 82),(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R (R Z1843 u4 4) u35 35),(R Z7161 u116 116),(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,Z3044,Z5062⟩,⟨⟨(R u3 Z953 3),(R Z6494 u98 98),(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7419,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3337,Z5263⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R Z6907 u98 98),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2341,(R Z7551 u82 82),Z2341,Z2341⟩,Z3619,Z5538⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5864,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1576 32),Z7080,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u118 (R u114 Z2773 114) 118),(R Z7815 u122 122),(R u118 (R u114 Z2773 114) 118),(R u118 (R u114 Z2773 114) 118)⟩,Z4751⟩,⟨⟨(R Z670 u73 73),Z6232,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z7208 u82 82),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z3109,Z5104⟩,⟨⟨(R u21 Z1057 21),(R Z6542 u98 98),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R Z2184 u98 98),(R Z7462 u116 116),(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z3420,Z5306⟩,⟨⟨(R Z1381 u11 11),(R Z6951 u82 82),(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u112 Z2378 112),(R Z7595 u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3675,Z5574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5583,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u75 Z1400 75),(R Z6958 u82 82),(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u112 Z2390 112),(R Z7609 u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3703⟩,⟨⟨Z356,Z5871,Z356,Z356⟩,⟨(R u96 Z1599 96),(R Z7087 u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u118 (R u114 Z2778 114) 118),(R Z7822 u116 116),(R u118 (R u114 Z2778 114) 118),(R u118 (R u114 Z2778 114) 118)⟩,Z4763⟩,⟨⟨Z679,Z6300,Z679,Z679⟩,⟨(R Z1950 u54 54),(R Z7214 u82 82),(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R Z3131 u57 57),Z5116⟩,⟨⟨Z1095,(R Z6564 u98 98),Z1095,Z1095⟩,⟨Z2189,Z7470,Z2189,Z2189⟩,Z3439,Z5332⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5704,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1450 96),Z6991,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2435 112),Z7705,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3773⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z6080 u116 116),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1646 96),(R Z7118 u98 98),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R Z2835 u115 115) u117 117),Z4854⟩,⟨⟨Z738,(R Z6350 u82 82),Z738,Z738⟩,⟨(R u99 Z2015 99),Z7268,(R u99 Z2015 99),(R u99 Z2015 99)⟩,Z3211,Z5164⟩,⟨⟨Z1184,Z6652,Z1184,Z1184⟩,⟨(R u48 Z2259 48),(R Z7499 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3496,Z5400⟩⟩,⟨⟨⟨Z282,Z5750,Z282,Z282⟩,⟨Z1499,Z7020,Z1499,Z1499⟩,⟨(R u112 Z2476 112),(R Z7744 u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3847⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z6142,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7148,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R (R Z2971 u50 50) u57 57),Z4952⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6410 u98 98),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u112 Z2061 112),(R Z7404 u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u48 (R u32 Z3284 32) 48),Z5230⟩,⟨⟨(R u96 Z1238 96),(R Z6891 u98 98),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2326,(R (R Z7530 u82 82) u98 98),Z2326,Z2326⟩,Z3560,Z5474⟩⟩,⟨⟨⟨Z309,Z5816,Z309,Z309⟩,⟨(R u32 Z1534 32),Z7051,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7799,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3874⟩,⟨⟨Z634,Z6201,Z634,Z634⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7171 u122 122),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R (R Z3051 u115 115) u121 121),Z5068⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6506,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2136,Z7437,Z2136,Z2136⟩,Z3378,Z5272⟩,⟨⟨Z1317,Z6916,Z1317,Z1317⟩,⟨(R u48 Z2349 48),(R Z7563 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3637,Z5548⟩⟩⟩,⟨⟨⟨⟨(R u68 Z180 68),Z5597,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u75 Z1406 75),Z6964,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2405 48),Z7614,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3756⟩,⟨⟨(R Z379 u4 4),(R Z5930 u116 116),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1603 96),(R (R Z7092 u82 82) u122 122),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2787,Z4779⟩,⟨⟨Z697,Z6318,Z697,Z697⟩,⟨Z1959,Z7220,Z1959,Z1959⟩,(R Z3155 u117 117),Z5137⟩,⟨⟨(R Z1121 u54 54),(R Z6608 u116 116),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u99 (R u75 Z2224 75) 99),(R Z7475 u116 116),(R u99 (R u75 Z2224 75) 99),(R u99 (R u75 Z2224 75) 99)⟩,Z3451,Z5337⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5720,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1458 96),(R Z6997 u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2457 48),Z7711,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3799⟩,⟨⟨Z503,Z6100,Z503,Z503⟩,⟨(R u96 Z1650 96),Z7124,(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2840,Z4869⟩,⟨⟨(R Z746 u11 11),(R Z6372 u82 82),(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u99 Z2021 99),(R Z7272 u116 116),(R u99 Z2021 99),(R u99 Z2021 99)⟩,Z3234,Z5184⟩,⟨⟨(R Z1196 u85 85),(R Z6668 u116 116),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2273 112),(R Z7515 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3506,Z5412⟩⟩,⟨⟨⟨Z286,Z5770,Z286,Z286⟩,⟨(R Z1513 u85 85),(R Z7026 u116 116),(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2480 112),(R (R Z7748 u98 98) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3854⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z6154,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R Z7152 u116 116),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,(R (R Z3020 u51 51) u57 57),Z5007⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6424,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2073 112),(R Z7409 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u112 (R u96 Z3310 96) 112),Z5240⟩,⟨⟨Z1255,Z6897,Z1255,Z1255⟩,⟨Z2331,(R (R Z7543 u82 82) u122 122),Z2331,Z2331⟩,Z3589,Z5505⟩⟩,⟨⟨⟨Z320,Z5834,Z320,Z320⟩,⟨(R u96 Z1549 96),Z7071,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u49 Z2693 49),(R Z7804 u116 116),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3878⟩,⟨⟨Z646,(R Z6210 u116 116),Z646,Z646⟩,⟨Z1901,Z7194,Z1901,Z1901⟩,Z3056,Z5072⟩,⟨⟨Z1004,(R Z6522 u122 122),Z1004,Z1004⟩,⟨Z2145,(R Z7445 u98 98),Z2145,Z2145⟩,Z3394,Z5287⟩,⟨⟨(R (R Z1355 u82 82) u122 122),(R Z6936 u98 98),(R (R Z1355 u82 82) u122 122),(R (R Z1355 u82 82) u122 122)⟩,⟨(R u48 Z2360 48),Z7584,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3656,Z5564⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5649,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u32 Z1424 32),Z6969,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2411 48),(R (R Z7620 u116 116) u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3761⟩,⟨⟨Z403,Z6042,Z403,Z403⟩,⟨(R u96 Z1607 96),(R Z7097 u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2797,Z4805⟩,⟨⟨Z706,(R Z6326 u116 116),Z706,Z706⟩,⟨(R Z1972 u98 98),Z7241,(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z3165,Z5143⟩,⟨⟨Z1148,(R Z6618 u122 122),Z1148,Z1148⟩,⟨(R u75 Z2231 75),(R Z7486 u122 122),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3462,Z5362⟩⟩,⟨⟨⟨Z262,Z5731,Z262,Z262⟩,⟨(R u21 Z1480 21),Z7009,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2465 48),Z7716,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3823⟩,⟨⟨(R Z507 u73 73),(R Z6114 u82 82),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1654 96),(R Z7130 u98 98),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R Z2891 u116 116),Z4897⟩,⟨⟨(R u75 Z761 75),(R Z6388 u82 82),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u48 Z2039 48),(R (R Z7280 u116 116) u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3251,Z5192⟩,⟨⟨(R u32 Z1209 32),Z6700,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2295,(R Z7520 u82 82),Z2295,Z2295⟩,Z3522,Z5417⟩⟩,⟨⟨⟨Z292,Z5782,Z292,Z292⟩,⟨(R Z1518 u85 85),(R Z7039 u82 82),(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2484 112),(R (R (R Z7756 u98 98) u116 116) u122 122),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3861⟩,⟨⟨(R Z591 u4 4),Z6162,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1830,Z7157,Z1830,Z1830⟩,Z3031,Z5053⟩,⟨⟨Z941,Z6442,Z941,Z941⟩,⟨(R (R Z2105 u9 9) u33 33),Z7415,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3331,Z5260⟩,⟨⟨Z1281,(R Z6903 u82 82),Z1281,Z1281⟩,⟨Z2338,(R Z7548 u82 82),Z2338,Z2338⟩,Z3616,Z5520⟩⟩,⟨⟨⟨Z341,Z5849,Z341,Z341⟩,⟨(R u96 Z1561 96),(R Z7076 u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u49 (R u21 Z2700 21) 49),(R Z7812 u122 122),(R u49 (R u21 Z2700 21) 49),(R u49 (R u21 Z2700 21) 49)⟩,Z3884⟩,⟨⟨(R Z666 u73 73),(R Z6224 u122 122),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R Z1919 u97 97),(R Z7204 u82 82),(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R (R Z3104 u116 116) u122 122),Z5095⟩,⟨⟨(R u21 Z1044 21),Z6532,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2166,(R Z7451 u98 98),Z2166,Z2166⟩,Z3412,Z5303⟩,⟨⟨(R (R Z1359 u82 82) u122 122),(R Z6946 u82 82),(R (R Z1359 u82 82) u122 122),(R (R Z1359 u82 82) u122 122)⟩,⟨(R u112 Z2375 112),(R (R Z7591 u98 98) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3666,Z5570⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z5671,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R u32 Z1432 32),(R Z6986 u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2431 112),(R Z7690 u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3765⟩,⟨⟨Z475,(R Z6064 u98 98),Z475,Z475⟩,⟨(R u32 Z1642 32),Z7103,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2822,Z4824⟩,⟨⟨Z720,(R Z6340 u122 122),Z720,Z720⟩,⟨(R u99 Z2004 99),(R (R Z7251 u98 98) u116 116),(R u99 Z2004 99),(R u99 Z2004 99)⟩,(R Z3184 u54 54),Z5147⟩,⟨⟨(R u21 Z1161 21),(R Z6632 u116 116),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2247 48),(R Z7494 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3489,Z5381⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5745,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u21 Z1484 21),Z7015,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2472 112),(R Z7727 u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3830⟩,⟨⟨(R u75 Z544 75),(R Z6130 u98 98),(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1658 96),(R Z7135 u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2965,Z4910⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6398 u82 82),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u48 Z2047 48),(R Z7398 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3264,Z5213⟩,⟨⟨(R u32 Z1221 32),Z6884,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2313,(R (R (R Z7525 u82 82) u98 98) u116 116),Z2313,Z2313⟩,Z3553,Z5427⟩⟩,⟨⟨⟨Z299,Z5788,Z299,Z299⟩,⟨(R u32 Z1523 32),Z7045,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2645,(R Z7765 u98 98),Z2645,Z2645⟩,Z3870⟩,⟨⟨Z618,Z6182,Z618,Z618⟩,⟨(R u99 (R u68 Z1851 68) 99),(R Z7162 u116 116),(R u99 (R u68 Z1851 68) 99),(R u99 (R u68 Z1851 68) 99)⟩,(R (R Z3046 u115 115) u121 121),Z5063⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6501,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z2110,(R Z7420 u122 122),Z2110,Z2110⟩,Z3339,Z5264⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z6909,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2342,(R (R Z7553 u82 82) u116 116),Z2342,Z2342⟩,Z3620,Z5539⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5865,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1578 32),Z7081,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u118 Z2774 118),(R Z7816 u122 122),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z4754⟩,⟨⟨Z671,(R Z6294 u82 82),Z671,Z671⟩,⟨Z1924,(R (R Z7209 u82 82) u116 116),Z1924,Z1924⟩,Z3114,Z5106⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R (R Z6548 u98 98) u116 116),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R Z2185 u122 122),Z7464,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3433,Z5309⟩,⟨⟨Z1382,(R Z6952 u82 82),Z1382,Z1382⟩,⟨(R u112 Z2385 112),(R Z7596 u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3679,Z5577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21879 ok21879)
