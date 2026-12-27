import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s25612 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 8855419025868775440412) (lf 1138821) (lf 1138821)) (node (lf 11879702701) (lf 1157532866306408468) (lf 11879702701) (lf 11879702701)) (node (lf 8929206032956583854226) (lf 7305793440084505690132) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1117028513516011702)) (node (node (lf 43433863553039) (lf 7600977387255553949740) (lf 43433863553039) (lf 43433863553039)) (node (lf 16845889723) (lf 1157536168062566468) (lf 16845889723) (lf 16845889723)) (node (lf 138003542139091) (lf 90170288537626) (lf 138003542139091) (lf 138003542139091)) (lf 2105597)) (node (node (lf 972878685320454292) (lf 8855392020763685584954) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 178126521466949) (lf 891797393312530440) (lf 178126521466949) (lf 178126521466949)) (node (lf 9445732885817342951584) (lf 137452107808836) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3227987)) (node (node (lf 160532187643941) (lf 9372081016405773746266) (lf 160532187643941) (lf 160532187643941)) (node (lf 5167996941) (lf 9529638926) (lf 5167996941) (lf 5167996941)) (lf 13503584176538449985582) (lf 1144046259834699888))) (node (node (node (lf 188431) (lf 8855364983772758523934) (lf 188431) (lf 188431)) (node (lf 16308986039) (lf 141300532297750) (lf 16308986039) (lf 16308986039)) (node (lf 119311307415701) (lf 1044919782924828694) (lf 119311307415701) (lf 119311307415701)) (lf 69827377979483)) (node (node (lf 114910844559503) (lf 9298140892434703007788) (lf 114910844559503) (lf 114910844559503)) (node (lf 12684992669) (lf 1157559258209747018) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 8560181047596826542106) (lf 6241869853) (lf 6241869853)) (lf 3457297)) (node (node (lf 120407194820755) (lf 8855419050058031251528) (lf 120407194820755) (lf 120407194820755)) (node (lf 5839118407) (lf 14093533192) (lf 5839118407) (lf 5839118407)) (node (lf 66528037642313) (lf 137453047332946) (lf 66528037642313) (lf 66528037642313)) (lf 3162467)) (node (node (lf 100617059377319) (lf 1318920) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028197556295) (lf 111060204470286) (lf 61028197556295) (lf 61028197556295)) (lf 111225898279995991730552880) (lf 9150666003643397701648))) (node (node (node (lf 13624270987) (lf 9150422822457658785832) (lf 13624270987) (lf 13624270987)) (node (lf 12148056213) (lf 1157562553523453978) (lf 12148056213) (lf 12148056213)) (node (lf 135804116164807) (lf 15570108438) (lf 135804116164807) (lf 135804116164807)) (lf 2072701)) (node (node (lf 1243039680132513813) (lf 9372026949020989390894) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819226783) (lf 1157562559697469558) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 134151425392676) (lf 6376087583) (lf 6376087583)) (lf 3522845)) (node (node (lf 103914386186389) (lf 8855419052257054507084) (lf 103914386186389) (lf 103914386186389)) (node (lf 119310502125765) (lf 945866977925742600) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117020815994978472) (lf 9224317901636362715206) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3457393)) (node (node (lf 828759099802173604) (lf 738678858970333196) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8191291231262545068174) (lf 9003083042754686468110) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2007157) (lf 7822338305145354944536))) (node (node (node (lf 95118293082253) (lf 9298275998224501112872) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639513) (lf 1157555957258895398) (lf 8120639513) (lf 8120639513)) (node (lf 14564384921) (lf 1126008766681628694) (lf 14564384921) (lf 14564384921)) (lf 115457138711704186634747998)) (node (node (lf 7822122132367603810436) (lf 9372026952319524274228) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515697) (lf 909808493555515400) (lf 1515697) (lf 1515697)) (node (lf 778329) (lf 137450094542886) (lf 778329) (lf 778329)) (lf 3506497)) (node (node (lf 86441664369572614550798350) (lf 9372062995410194464846) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 129206509478091) (lf 84671790792716) (lf 129206509478091) (lf 129206509478091)) (lf 8389533773) (lf 3539321)) (node (node (lf 61026049777679) (lf 1157515273717448718) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432081) (lf 90169885884436) (lf 14027432081) (lf 14027432081)) (lf 9298262528114529304756) (lf 9297933718055750565916)))) (node (node (node (node (lf 1597587) (lf 9372026939125384740892) (lf 1597587) (lf 1597587)) (node (lf 11879686313) (lf 1157552657516003348) (lf 11879686313) (lf 11879686313)) (node (lf 46734814781461) (lf 9002902902068126203924) (lf 46734814781461) (lf 46734814781461)) (lf 66528440393785)) (node (node (lf 113811198828687) (lf 9150503889449974857772) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094124061) (lf 1157559257807093828) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066907) (lf 111061009776666) (lf 122610245066907) (lf 122610245066907)) (lf 3252619)) (node (node (lf 32437673631771) (lf 9298239979323086733370) (lf 32437673631771) (lf 32437673631771)) (node (lf 125908377215173) (lf 11006148616) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 130855172161606) (lf 1876163) (lf 1876163)) (lf 3391829)) (node (node (lf 99517145063557) (lf 9372081032898448162936) (lf 99517145063557) (lf 99517145063557)) (node (lf 5167947789) (lf 1098956382188781582) (lf 5167947789) (lf 5167947789)) (lf 132507191861423) (lf 9371648630159615164432))) (node (node (node (lf 581655) (lf 9150666011339979096094) (lf 581655) (lf 581655)) (node (lf 133053122248850) (lf 141303619682326) (lf 133053122248850) (lf 133053122248850)) (node (lf 8117540287063797563540) (lf 11006148630) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13946306040904549089338)) (node (node (lf 10403094675) (lf 9372026947921477763116) (lf 10403094675) (lf 10403094675)) (node (lf 4228341791) (lf 1157555960211685458) (lf 4228341791) (lf 4228341791)) (node (lf 14832853197) (lf 8781559990880253329434) (lf 14832853197) (lf 14832853197)) (lf 3277077)) (node (node (lf 8043492070650799079562) (lf 9298276015816687157320) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117661167575234) (lf 16509747208) (lf 117661167575234) (lf 117661167575234)) (node (lf 1621361844068098120) (lf 137454926381166) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3309923)) (node (node (lf 1384489) (lf 141300800765960) (lf 1384489) (lf 1384489)) (node (lf 114912858300615) (lf 134149948997646) (lf 114912858300615) (lf 114912858300615)) (lf 9445818464106941382832) (lf 9372080975723843518480))) (node (node (node (lf 24740957921293) (lf 9371846801737359360040) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002857885867424645268) (lf 1157536165915082788) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568621101266) (lf 16778215446) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 8389566557)) (node (node (lf 117108525670547) (lf 9371765743541136310324) (lf 117108525670547) (lf 117108525670547)) (node (lf 516153) (lf 1044912086343319560) (lf 516153) (lf 516153)) (node (lf 6375989279) (lf 7748524313849688014884) (lf 6375989279) (lf 6375989279)) (lf 3260709)) (node (node (lf 8117414157133615939732) (lf 9298239989218691383372) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 128107132035269) (lf 1071972167417741320) (lf 128107132035269) (lf 128107132035269)) (node (lf 1007723) (lf 9224480031222948347974) (lf 1007723) (lf 1007723)) (lf 3309941)) (node (node (lf 1417261) (lf 882794047046451212) (lf 1417261) (lf 1417261)) (node (lf 5436465169) (lf 747678904554274836) (lf 5436465169) (lf 5436465169)) (lf 68727329169461) (lf 9371864807339775852568))) (node (node (node (lf 112710479093893) (lf 8855220876281263800364) (lf 112710479093893) (lf 112710479093893)) (node (lf 16711622839) (lf 17248583748) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 1098989367538040854) (lf 16711885001) (lf 16711885001)) (lf 140204578889967)) (node (node (lf 7822230220957885309060) (lf 9298077847537477845046) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2105505) (lf 90162369576968) (lf 2105505) (lf 2105505)) (node (lf 1827025) (lf 9224263840848648126502) (lf 1827025) (lf 1827025)) (lf 3227973)) (node (node (lf 999903581619609742) (lf 9372026969911710318676) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 129206375243915) (lf 111060070252556) (lf 129206375243915) (lf 129206375243915)) (lf 1639378441600843852) (lf 3309947)) (node (node (lf 131403384938639) (lf 1157533965415399438) (lf 131403384938639) (lf 131403384938639)) (node (lf 50033618231379) (lf 7453232284685629177876) (lf 50033618231379) (lf 50033618231379)) (lf 69827109511223) (lf 9371783744745506291740)))) (node (node (node (node (lf 13221601413) (lf 9371720695450234617886) (lf 13221601413) (lf 13221601413)) (node (lf 16174686377) (lf 1125988427461771284) (lf 16174686377) (lf 16174686377)) (node (lf 102762974726248130400518164) (lf 9224443974938138624020) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 113643749955257345633878072)) (node (node (lf 927837191354318991) (lf 9298086849239174463532) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107757) (lf 1157552660871446598) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855771) (lf 134150754304026) (lf 138003407855771) (lf 138003407855771)) (lf 3449251)) (node (node (lf 102815008792731) (lf 9150503904843137646664) (lf 102815008792731) (lf 102815008792731)) (node (lf 117111747289221) (lf 11140382728) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 115462277578826) (lf 16443580645) (lf 16443580645)) (lf 3318163)) (node (node (lf 125906229502117) (lf 141302814277665) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713566560397) (lf 7748326143371455447054) (lf 112713566560397) (lf 112713566560397)) (lf 1144046262788374734) (lf 9371720687753653223440))) (node (node (node (lf 22541666230281) (lf 9372080983420424912926) (lf 22541666230281) (lf 22541666230281)) (node (lf 64324987297813) (lf 17248239642) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587159) (lf 11140382742) (lf 48934106587159) (lf 48934106587159)) (lf 140204578660539)) (node (node (lf 14161240211) (lf 9298059828740921819182) (lf 14161240211) (lf 14161240211)) (node (lf 8523341855) (lf 1157555961688080488) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 9224470999834437779482) (lf 16980353237) (lf 16980353237)) (lf 3408153)) (node (node (lf 8043618172539877081226) (lf 9150512914241415659596) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 40136939708425) (lf 945863679390810120) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789388489) (lf 9002902928456405270596) (lf 132506789388489) (lf 132506789388489)) (lf 3228009)) (node (node (lf 57727649128485) (lf 141303216979976) (lf 57727649128485) (lf 57727649128485)) (node (lf 122609439695047) (lf 8781532962685419290638) (lf 122609439695047) (lf 122609439695047)) (lf 16443662547) (lf 9371657641756916432920))) (node (node (node (lf 95117487743115) (lf 8855364989270316662824) (lf 95117487743115) (lf 95117487743115)) (node (lf 135802102669479) (lf 1157560355171254308) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901719) (lf 1044942872669356054) (lf 8120901719) (lf 8120901719)) (lf 1153060609606975676)) (node (node (lf 117108525703317) (lf 9298077846437966217268) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564857) (lf 945833992576417800) (lf 1564857) (lf 1564857)) (node (lf 17114587355) (lf 9224263839749136498724) (lf 17114587355) (lf 17114587355)) (lf 3391797)) (node (node (lf 34636696870935) (lf 9372081008709192351820) (lf 34636696870935) (lf 34636696870935)) (node (lf 1044953874766045380) (lf 1099009158747635720) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 8255266891) (lf 9224471026222716846154) (lf 8255266891) (lf 8255266891)) (lf 3277175)) (node (node (lf 103915460010125) (lf 1157540562351046668) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416017) (lf 1044916484389912596) (lf 5436416017) (lf 5436416017)) (lf 1675407238955171892) (lf 9372026936926361485336))) (node (node (node (lf 7526974222789667537028) (lf 8855247897879028072492) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416524441) (lf 17248698450) (lf 12416524441) (lf 12416524441)) (node (lf 67626206978123) (lf 1098993765584617494) (lf 67626206978123) (lf 67626206978123)) (lf 9445881521099733975230)) (node (node (lf 47832447000599) (lf 9150666024534118629430) (lf 47832447000599) (lf 47832447000599)) (node (lf 1663171) (lf 111055640641544) (lf 1663171) (lf 1663171)) (node (lf 1810641) (lf 9002956955159259398182) (lf 1810641) (lf 1810641)) (lf 3457353)) (node (node (lf 270353) (lf 9298239994716249522262) (lf 270353) (lf 270353)) (node (lf 8634004080183119200394) (lf 137448349712396) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1957999) (lf 3441021)) (node (node (lf 8781505959783715618958) (lf 1157552657113350158) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 185823505596499) (lf 108861583835156) (lf 185823505596499) (lf 185823505596499)) (lf 1684412239320891446) (lf 7896125283639350624284)))) (node (node (node (node (lf 122889) (lf 8855355976573503766558) (lf 122889) (lf 122889)) (node (lf 12550840467) (lf 141298384551958) (lf 12550840467) (lf 12550840467)) (node (lf 134705007206611) (lf 882790193923571734) (lf 134705007206611) (lf 134705007206611)) (lf 9445854497302812229816)) (node (node (lf 44531361882121) (lf 9371900847131911159852) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685107357) (lf 1157562556476244038) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675162) (lf 9002893898167406329882) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3383707)) (node (node (lf 102814874558603) (lf 9298086864632337252424) (lf 102814874558603) (lf 102814874558603)) (node (lf 8412634141899923931268) (lf 1098969576328445960) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 135253487173706) (lf 16443547813) (lf 16443547813)) (lf 3473761)) (node (node (lf 1026919682362613892) (lf 141296639508488) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 990906280989769868) (lf 7453223274187839537166) (lf 990906280989769868) (lf 990906280989769868)) (lf 1144045712696787118) (lf 9371864802941729341456))) (node (node (node (lf 9597722763) (lf 8855220874082240544808) (lf 9597722763) (lf 9597722763)) (node (lf 16443187381) (lf 1157552657918656538) (lf 16443187381) (lf 16443187381)) (node (lf 103367511432038939215052822) (lf 13153894422) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9372081034555501002938)) (node (node (lf 46731190542357) (lf 9150512897748741242926) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325179) (lf 1157559260625666158) (lf 17114325179) (lf 17114325179)) (node (lf 16980353181) (lf 111061680865316) (lf 16980353181) (lf 16980353181)) (lf 3391773)) (node (node (lf 85837127663781805736280084) (lf 9371900864724097204300) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 99135754527527676485877828) (lf 909835981346619400) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835670185) (lf 7748542346939895201862) (lf 136904835670185) (lf 136904835670185)) (lf 3211631)) (node (node (lf 101716168335525) (lf 1157503178955145228) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405532717199) (lf 9224281842053018107918) (lf 131405532717199) (lf 131405532717199)) (lf 2023667) (lf 9297933715856727310360))) (node (node (node (lf 112711552835723) (lf 9150566937645734903848) (lf 112711552835723) (lf 112711552835723)) (node (lf 1107989974287311014) (lf 1157532867514368038) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120901657) (lf 909835981346619414) (lf 8120901657) (lf 8120901657)) (lf 69827243729007)) (node (node (lf 117108525670533) (lf 9150548929844295155764) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548473) (lf 693635708220506120) (lf 1548473) (lf 1548473)) (node (lf 14967038111) (lf 108862791794726) (lf 14967038111) (lf 14967038111)) (lf 3350935)) (node (node (lf 34636696838159) (lf 9150666037728258162766) (lf 34636696838159) (lf 34636696838159)) (node (lf 1486246156383649867) (lf 747674506507763724) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 137454927306954) (lf 3424633)) (node (node (lf 103365905588364) (lf 1157562552583929868) (lf 103365905588364) (lf 103365905588364)) (node (lf 16174948559) (lf 84672327663636) (lf 16174948559) (lf 16174948559)) (lf 9298276040563618513108) (lf 9371657643955939688476))) (node (node (node (lf 7527046286980976582788) (lf 8043618180232095678508) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11585104751533025091610) (lf 17248977012) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626072694811) (lf 1099009158747635734) (lf 67626072694811) (lf 67626072694811)) (lf 1056895)) (node (node (lf 84628054252200188107210772) (lf 8855355991966666555450) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1459212463857270853) (lf 134148203397128) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105561) (lf 127556503011396) (lf 2105561) (lf 2105561)) (lf 3244363)) (node (node (lf 1319057) (lf 9150666044325327929434) (lf 1319057) (lf 1319057)) (node (lf 5436448843) (lf 81373390077966) (lf 5436448843) (lf 5436448843)) (lf 62129856700463) (lf 3506559)) (node (node (lf 3288703017) (lf 1157562552718147598) (lf 3288703017) (lf 3288703017)) (node (lf 133605361377491) (lf 130851816718356) (lf 133605361377491) (lf 133605361377491)) (lf 135805995245751) (lf 9371864809538799108124))))) (node (node (node (node (node (lf 1204357) (lf 9371927859933582409756) (lf 1204357) (lf 1204357)) (node (lf 11879702697) (lf 1157533965818052628) (lf 11879702697) (lf 11879702697)) (node (lf 8929206034056095482002) (lf 7453376399873705295892) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1144050111280234678)) (node (node (lf 113810124972175) (lf 7822338316140471222316) (lf 113810124972175) (lf 113810124972175)) (node (lf 16845856923) (lf 1157540566109143108) (lf 16845856923) (lf 16845856923)) (node (lf 121510733439131) (lf 7453223280784909303834) (lf 121510733439131) (lf 121510733439131)) (lf 2105593)) (node (node (lf 118759605141657) (lf 8855401027962940342330) (lf 118759605141657) (lf 118759605141657)) (node (lf 117111747322053) (lf 1044919782924828680) (lf 117111747322053) (lf 117111747322053)) (node (lf 2900074) (lf 111063962566726) (lf 2900074) (lf 2900074)) (lf 3277139)) (node (node (lf 160532187676709) (lf 9298276037806919712880) (lf 160532187676709) (lf 160532187676709)) (node (lf 5436448837) (lf 909805195020648462) (lf 5436448837) (lf 5436448837)) (lf 140203907735787) (lf 1144052856904466556))) (node (node (node (lf 319503) (lf 9298086841542593069086) (lf 319503) (lf 319503)) (node (lf 16308986003) (lf 141300800765974) (lf 16308986003) (lf 16308986003)) (node (lf 121510330671253) (lf 1071941381091704854) (lf 121510330671253) (lf 121510330671253)) (lf 69827377979451)) (node (node (lf 7674638256168252850316) (lf 9371927868729675431980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091053) (lf 1157560357721391178) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 8781541976481743814682) (lf 8389369941) (lf 8389369941)) (lf 3490065)) (node (node (lf 120409073901723) (lf 9150566955237920948296) (lf 120409073901723) (lf 120409073901723)) (node (lf 118211393167559) (lf 15570108424) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642281) (lf 137454523727976) (lf 66528037642281) (lf 66528037642281)) (lf 3195235)) (node (node (lf 11678318759) (lf 2105352) (lf 11678318759) (lf 11678318759)) (node (lf 43435743043599) (lf 115458251046926) (lf 43435743043599) (lf 43435743043599)) (lf 132506789224625) (lf 9298239956233342550032))) (node (node (node (lf 13624369291) (lf 7600959370658021179432) (lf 13624369291) (lf 13624369291)) (node (lf 16443154597) (lf 17248321572) (lf 16443154597) (lf 16443154597)) (node (lf 135804653068487) (lf 15972810774) (lf 135804653068487) (lf 135804653068487)) (lf 8389615733)) (node (node (lf 99516071190675) (lf 9298276001523035996206) (lf 99516071190675) (lf 99516071190675)) (node (lf 17114325167) (lf 76967290437640) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 137449960325156) (lf 8523604055) (lf 8523604055)) (lf 3359007)) (node (node (lf 103914386137229) (lf 9150566957436944203852) (lf 103914386137229) (lf 103914386137229)) (node (lf 128106595147973) (lf 1071967769371164680) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621220008) (lf 9003056051943247773766) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3482023)) (node (node (lf 8560118009301034123428) (lf 1157515273583230988) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8781650092566125297806) (lf 9224443971639603740686) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 68727597867093) (lf 8855355973274968883224))) (node (node (node (lf 112710479126669) (lf 9372062974519473537064) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639157) (lf 1157559255793827878) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 945866977925742614) (lf 14564368585) (lf 14564368585)) (lf 115457138711704186634616894)) (node (node (lf 7822230220957885309074) (lf 9372080995515052818484) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2105529) (lf 945837291111350280) (lf 2105529) (lf 2105529)) (node (lf 106390194915959185433296928) (lf 7748524314949199642662) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522881)) (node (node (lf 122606218076303) (lf 9372081009808703979598) (lf 122606218076303) (lf 122606218076303)) (node (lf 113813212455051) (lf 7305649320498383061004) (lf 113813212455051) (lf 113813212455051)) (lf 8389533741) (lf 3187075)) (node (node (lf 97318524477583) (lf 1157516373229092878) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948553) (lf 7305649324896429572116) (lf 16174948553) (lf 16174948553)) (lf 9298276040562678857908) (lf 9371720694350722990108)))) (node (node (node (node (lf 106662426919044) (lf 9372080982320913285148) (lf 106662426919044) (lf 106662426919044)) (node (lf 11879686289) (lf 1157555956050935828) (lf 11879686289) (lf 11879686289)) (node (lf 64327135158293) (lf 9076689878363098628116) (lf 64327135158293) (lf 64327135158293)) (lf 66528305946681)) (node (node (lf 783713206245908618) (lf 9298077842039919706156) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107771) (lf 1157560357318737988) (lf 8389107771) (lf 8389107771)) (node (lf 122610245001371) (lf 115459056353306) (lf 122610245001371) (lf 122610245001371)) (lf 3285391)) (node (node (lf 50029859676187) (lf 9372026955618059157562) (lf 50029859676187) (lf 50029859676187)) (node (lf 117111478853765) (lf 891802890870751240) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 134153707094086) (lf 1990891) (lf 1990891)) (lf 3424597)) (node (node (lf 125906229469349) (lf 2105377) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912724082885) (lf 84671925010446) (lf 114912724082885) (lf 114912724082885)) (lf 140203773485231) (lf 9371657637358869921808))) (node (node (node (lf 581671) (lf 9298239963929923944478) (lf 581671) (lf 581671)) (node (lf 133053390684306) (lf 141303753916438) (lf 133053390684306) (lf 133053390684306)) (node (lf 9003002018649834406036) (lf 891802890870751254) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140204713140411)) (node (node (lf 1220755) (lf 9298276000423524368428) (lf 1220755) (lf 1220755)) (node (lf 8523341883) (lf 1157559258746617938) (lf 8523341883) (lf 8523341883)) (node (lf 16980353243) (lf 9002920919765170602010) (lf 16980353243) (lf 16980353243)) (lf 3293461)) (node (node (lf 8043618172539944263826) (lf 9372062992111659581512) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 117661570228418) (lf 16778215432) (lf 117661570228418) (lf 117661570228418)) (node (lf 1621361844068098088) (lf 135256305746036) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3342691)) (node (node (lf 22542605918217) (lf 115459526115336) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858300559) (lf 7305793436785970806798) (lf 114912858300559) (lf 114912858300559)) (lf 1153054011328954544) (lf 6346382606463792283672))) (node (node (node (lf 42333143965709) (lf 8855355982071061905448) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 1157540563961659428) (lf 1499191) (lf 1499191)) (node (lf 1108004270019068102) (lf 891820483057057814) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 8389566525)) (node (node (lf 117110136283283) (lf 9298059832039456702516) (lf 117110136283283) (lf 117110136283283)) (node (lf 516145) (lf 1098955282677071880) (lf 516145) (lf 516145)) (node (lf 8523603999) (lf 8781541981979301953572) (lf 8523603999) (lf 8523603999)) (lf 3309861)) (node (node (lf 8117414157133615939724) (lf 9372026965513663807564) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8560262142083443769540) (lf 1071984262045827080) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 876619) (lf 9224317903835385970762) (lf 876619) (lf 876619)) (lf 3342709)) (node (node (lf 4094009381) (lf 1157532865769537548) (lf 4094009381) (lf 4094009381)) (node (lf 5436448841) (lf 9932292116) (lf 5436448841) (lf 5436448841)) (lf 1675407239156768852) (lf 9371927857734559154200))) (node (node (node (lf 112711552835717) (lf 9297942734051098345516) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416622761) (lf 17248600134) (lf 12416622761) (lf 12416622761)) (node (lf 14564270233) (lf 1126010965704917014) (lf 14564270233) (lf 14564270233)) (lf 140204578824415)) (node (node (lf 30238650343447) (lf 9371864823832450269238) (lf 30238650343447) (lf 30238650343447)) (node (lf 9445588753034933305504) (lf 180232) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105567) (lf 7748542329347709157414) (lf 2105567) (lf 2105567)) (lf 3260741)) (node (node (lf 270367) (lf 9372081013107238862932) (lf 270367) (lf 270367)) (node (lf 129207314800843) (lf 115458116829196) (lf 129207314800843) (lf 129207314800843)) (lf 1639378441600843820) (lf 3375485)) (node (node (lf 855780697969049742) (lf 1157536164438687758) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1522266157846528083) (lf 7748380189865518874644) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 66528440148023) (lf 7527172387765978988572)))) (node (node (node (node (lf 11074183301) (lf 7600842271570151194654) (lf 11074183301) (lf 11074183301)) (node (lf 12550856885) (lf 1157562553120800788) (lf 12550856885) (lf 12550856885)) (node (lf 119311307530437) (lf 738675003700232214) (lf 119311307530437) (lf 119311307530437)) (lf 136905775554793)) (node (node (lf 927837191354310794) (lf 9371873825534146887724) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8389107741) (lf 1157555959406379078) (lf 8389107741) (lf 8389107741)) (node (lf 138003407790235) (lf 135250265948186) (lf 138003407790235) (lf 138003407790235)) (lf 3482023)) (node (node (lf 120407194837147) (lf 9298077857433082495048) (lf 120407194837147) (lf 120407194837147)) (node (lf 125907840311429) (lf 882796790993436680) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241477) (lf 127556905664586) (lf 15638241477) (lf 15638241477)) (lf 3375457)) (node (node (lf 810742502202318980) (lf 141303619682337) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 121509793849485) (lf 8559982882616152113166) (lf 121509793849485) (lf 121509793849485)) (lf 1144046262788374702) (lf 7527082309176361648144))) (node (node (node (lf 40133852274697) (lf 7527046293573482151976) (lf 40133852274697) (lf 40133852274697)) (node (lf 11363716799950966136868) (lf 1157532866709061658) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 65426781003847) (lf 882796790993436694) (lf 65426781003847) (lf 65426781003847)) (lf 138004481663163)) (node (node (lf 1728659) (lf 8855355985369596788782) (lf 1728659) (lf 1728659)) (node (lf 12819325111) (lf 1157559260223012968) (lf 12819325111) (lf 12819325111)) (node (lf 14832803997) (lf 91270471270436) (lf 14832803997) (lf 14832803997)) (lf 3424537)) (node (node (lf 1286173) (lf 9298086866831360507980) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 1098986069003108360) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388457) (lf 7748542345840383574084) (lf 132506789388457) (lf 132506789388457)) (lf 3309929)) (node (node (lf 57727112224777) (lf 141303619682312) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532717255) (lf 9224254820455253835790) (lf 131405532717255) (lf 131405532717255)) (lf 2007283) (lf 7527028270378879615000))) (node (node (node (lf 112709673787531) (lf 9150512894450206359592) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819292327) (lf 1157562554194542628) (lf 12819292327) (lf 12819292327)) (node (lf 5973401625) (lf 1071964470836232214) (lf 5973401625) (lf 5973401625)) (lf 1153060609606779068)) (node (node (lf 117108257235077) (lf 9371864822732938641460) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564849) (lf 1044913185854963720) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 8781559996377811468324) (lf 14967070879) (lf 14967070879)) (lf 3424565)) (node (node (lf 52228882915351) (lf 8855392031758801862734) (lf 52228882915351) (lf 52228882915351)) (node (lf 1663051) (lf 1126034055449444360) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 9224480033421971603530) (lf 16846282987) (lf 16846282987)) (lf 3309943)) (node (node (lf 846773498580074636) (lf 1157552656979132428) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965201) (lf 1071938082556788756) (lf 7583965201) (lf 7583965201)) (lf 139104664461493) (lf 9298275989428408090648))) (node (node (node (lf 7527046280383705464964) (lf 9371756731943835041836) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711622825) (lf 17248878696) (lf 16711622825) (lf 16711622825)) (node (lf 52232909905995) (lf 1071984262045827094) (lf 52232909905995) (lf 52232909905995)) (lf 9445881521099197104318)) (node (node (lf 1253401) (lf 9372026953419035902006) (lf 1253401) (lf 1253401)) (node (lf 1728707) (lf 115454224023560) (lf 1728707) (lf 1728707)) (node (lf 2105565) (lf 108864805060676) (lf 2105565) (lf 2105565)) (lf 3490121)) (node (node (lf 1319071) (lf 9372026971011221946454) (lf 1319071) (lf 1319071)) (node (lf 8634058123378647646346) (lf 7748524300655548481548) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 69826572574827) (lf 3506557)) (node (node (lf 3288719405) (lf 1157555955648282638) (lf 3288719405) (lf 3288719405)) (node (lf 120410953392339) (lf 111060607123476) (lf 120410953392339) (lf 120410953392339)) (lf 1684415537855774774) (lf 8043699236229295472668)))) (node (node (node (node (lf 188425) (lf 9150503881753393463326) (lf 188425) (lf 188425)) (node (lf 16308986037) (lf 1318934) (lf 16308986037) (lf 16308986037)) (node (lf 134704470319301) (lf 891797393312530454) (lf 134704470319301) (lf 134704470319301)) (lf 9445854497302006923448)) (node (node (lf 82209907429036952849072140) (lf 9371909854331165917228) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091067) (lf 1157540566511796298) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029609626) (lf 9224254827052323602458) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375377)) (node (node (lf 120407060603019) (lf 8855392028460266979400) (lf 120407060603019) (lf 120407060603019)) (node (lf 8412670170696942895236) (lf 13153894408) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 137452510462026) (lf 15369543845) (lf 15369543845)) (lf 3490145)) (node (node (lf 1026919682631049348) (lf 141296773742600) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 990906280989720716) (lf 7748380186566983991310) (lf 990906280989720716) (lf 990906280989720716)) (lf 7584211049) (lf 8855364976076177129488))) (node (node (node (lf 10403029131) (lf 9371765736944066543656) (lf 10403029131) (lf 10403029131)) (node (lf 12685058213) (lf 1157555956453589018) (lf 12685058213) (lf 12685058213)) (node (lf 119311441748167) (lf 13288128534) (lf 119311441748167) (lf 119311441748167)) (lf 9372081034554964132026)) (node (node (lf 46732801155093) (lf 9298086850338686091310) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292335) (lf 1157560360137310318) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 115459727441956) (lf 6376087639) (lf 6376087639)) (lf 3440925)) (node (node (lf 85837127663781805736280076) (lf 8855401037858544992332) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99135754527527676485877768) (lf 945864778902454280) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1117024664621449416) (lf 8560199086184591867974) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3244399)) (node (node (lf 128104447402149) (lf 1157506477490077708) (lf 128104447402149) (lf 128104447402149)) (node (lf 122609439662223) (lf 8781596013080202592270) (lf 122609439662223) (lf 122609439662223)) (lf 16846315731) (lf 9371720692151699734552))) (node (node (node (lf 86321394720901) (lf 9150666016837537234984) (lf 86321394720901) (lf 86321394720901)) (node (lf 8120639543) (lf 1157536166049300518) (lf 8120639543) (lf 8120639543)) (node (lf 14564384981) (lf 945864778902454294) (lf 14564384981) (lf 14564384981)) (lf 69827243728991)) (node (node (lf 117110136348821) (lf 8855419039062914973748) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548465) (lf 738671705165299720) (lf 1548465) (lf 1548465)) (node (lf 17114587343) (lf 111061815083046) (lf 17114587343) (lf 17114587343)) (lf 3408193)) (node (node (lf 52228882882575) (lf 9298239990318203011150) (lf 52228882882575) (lf 52228882882575)) (node (lf 1486246157188956235) (lf 9395421196) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 8389484621) (lf 3449251)) (node (node (lf 103365704188044) (lf 1157506477624295438) (lf 103365704188044) (lf 103365704188044)) (node (lf 14027448465) (lf 7231817312605183361044) (lf 14027448465) (lf 14027448465)) (lf 9298276040563618513076) (lf 6346436651858344083484))) (node (node (node (lf 1171471) (lf 9297996777246626889772) (lf 1171471) (lf 1171471)) (node (lf 12685107355) (lf 17248993398) (lf 12685107355) (lf 12685107355)) (node (lf 67626072629275) (lf 1126030756914511894) (lf 67626072629275) (lf 67626072629275)) (lf 1056893)) (node (node (lf 84628054252200188107210760) (lf 9298077849736501100602) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1459212463857270853) (lf 738675003700232200) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1777825) (lf 130855037943876) (lf 1777825) (lf 1777825)) (lf 3260747)) (node (node (lf 1351717) (lf 9298239996915272777818) (lf 1351717) (lf 1351717)) (node (lf 5167996997) (lf 7748299121773691174926) (lf 5167996997) (lf 5167996997)) (lf 69826438094895) (lf 1144021519950659638)) (node (node (lf 3288702993) (lf 141297176461332) (lf 3288702993) (lf 3288702993)) (node (lf 120410953375891) (lf 134150351650836) (lf 120410953375891) (lf 120410953375891)) (lf 140204310192311) (lf 7896161312436369653788))))) (node (node (node (node (node (lf 1597573) (lf 9150666010240467468316) (lf 1597573) (lf 1597573)) (node (lf 11879702673) (lf 1157536164841340948) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 8560181044298291658772) (lf 1744981) (lf 1744981)) (lf 2039929)) (node (node (lf 113811198713999) (lf 8043699245025388494892) (lf 113811198713999) (lf 113811198713999)) (node (lf 1126004373065261210) (lf 1157552660737228868) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122610245066955) (lf 107762474844186) (lf 122610245066955) (lf 122610245066955)) (lf 2105585)) (node (node (lf 972878685320454292) (lf 8855419042361449857082) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 125907840344261) (lf 1098962979258581000) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 115462009143366) (lf 1925349) (lf 1925349)) (lf 3293523)) (node (node (lf 99517413531813) (lf 9372063014101892137072) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535388872717) (lf 945833992576483342) (lf 44535388872717) (lf 44535388872717)) (lf 132507192090831) (lf 9371630615761105649680))) (node (node (node (lf 581647) (lf 9371873817837565493278) (lf 581647) (lf 581647)) (node (lf 102266796671122) (lf 141302814277654) (lf 102266796671122) (lf 102266796671122)) (node (lf 134704470204565) (lf 1098962979258581014) (lf 134704470204565) (lf 134704470204565)) (lf 68727731871803)) (node (node (lf 936845490254913678) (lf 9150666019036560490540) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 16980091037) (lf 1157562556744679498) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 9076689881661633511450) (lf 8389369885) (lf 8389369885)) (lf 3522833)) (node (node (lf 120409073868947) (lf 9298239987019668127816) (lf 120409073868947) (lf 120409073868947)) (node (lf 963883583378350274) (lf 15972810760) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 62129453998121) (lf 134156391448686) (lf 62129453998121) (lf 62129453998121)) (lf 3228003)) (node (node (lf 12215189671) (lf 141300398063624) (lf 12215189671) (lf 12215189671)) (node (lf 61029271330891) (lf 127552879132686) (lf 61029271330891) (lf 61029271330891)) (lf 1153054011731804336) (lf 9372026932528314974224))) (node (node (node (lf 909811796654784651) (lf 7822320299542938452008) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 16443154581) (lf 882795697723179044) (lf 16443154581) (lf 16443154581)) (node (lf 9076798002144061571270) (lf 16375513110) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8389615709)) (node (node (lf 117108257235091) (lf 9372062977818008420398) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114325151) (lf 9395339272) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 7305793448880598712356) (lf 6376054815) (lf 6376054815)) (lf 3490079)) (node (node (lf 6936696433977169445004) (lf 9298140910026889052236) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 128107132035271) (lf 1126010965704917000) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 9003083073541012045894) (lf 1925227) (lf 1925227)) (lf 3178869)) (node (node (lf 1044936280432255142) (lf 1157516373094875148) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8781650092566125265038) (lf 693635708220522516) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 68727597867061) (lf 9150503878454858579992))) (node (node (node (lf 112711552868493) (lf 9372080988917983051816) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639145) (lf 1157560355305472038) (lf 12416639145) (lf 12416639145)) (node (lf 16711885013) (lf 1044946171204288534) (lf 16711885013) (lf 16711885013)) (lf 115457138711704186097745982)) (node (node (lf 7822230218758660702340) (lf 9371846809433940754486) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1450145) (lf 1098959680723648520) (lf 1450145) (lf 1450145)) (node (lf 1827037) (lf 8781541983078813581350) (lf 1827037) (lf 1827037)) (lf 3547567)) (node (node (lf 999903581619609754) (lf 9371927890719907987540) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 129207314784459) (lf 7305658327697637818380) (lf 129207314784459) (lf 129207314784459)) (lf 7583932461) (lf 3219847)) (node (node (lf 131403519221927) (lf 17248141326) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027399313) (lf 7453223277486374420500) (lf 14027399313) (lf 14027399313)) (lf 2023543) (lf 7527082315773431414812)))) (node (node (node (node (lf 10000375941) (lf 7527046288075924013086) (lf 10000375941) (lf 10000375941)) (node (lf 16174686381) (lf 1157559254585868308) (lf 16174686381) (lf 16174686381)) (node (lf 64327135043605) (lf 9224281845351552991252) (lf 64327135043605) (lf 64327135043605)) (lf 113643749955258445950812216)) (node (node (lf 927828394321764490) (lf 9371864818334892130348) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8389107765) (lf 1157562556342026308) (lf 8389107765) (lf 8389107765)) (node (lf 138003407855819) (lf 127553684439066) (lf 138003407855819) (lf 138003407855819)) (lf 3350935)) (node (node (lf 50031738724379) (lf 9372080998813587701818) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907571875973) (lf 945846087204503560) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990851) (lf 135253218738246) (lf 1990851) (lf 1990851)) (lf 3359063)) (node (node (lf 125905424130181) (lf 141300398063649) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912724082829) (lf 7305604285601620901902) (lf 114912724082829) (lf 114912724082829)) (lf 131407411798191) (lf 8855193839290336739344))) (node (node (node (lf 2751668233) (lf 9372026940224896368670) (lf 2751668233) (lf 2751668233)) (node (lf 133053390700690) (lf 141304022384662) (lf 133053390700690) (lf 133053390700690)) (node (lf 9003002018649834291348) (lf 909817289648668694) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 139105067032763)) (node (node (lf 14161191059) (lf 9372062976718496792620) (lf 14161191059) (lf 14161191059)) (node (lf 4228309023) (lf 1157560358258262098) (lf 4228309023) (lf 4228309023)) (node (lf 14832853149) (lf 9002956948562189631514) (lf 14832853149) (lf 14832853149)) (lf 3326229)) (node (node (lf 8043618172539944263818) (lf 9372081006510169096264) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1646665) (lf 891820483057057800) (lf 1646665) (lf 1646665)) (node (lf 1621357445551554600) (lf 137455329034356) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3178857)) (node (node (lf 57727112241189) (lf 141301337702408) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405666967751) (lf 7453367389375915655182) (lf 131405666967751) (lf 131405666967751)) (lf 16577896691) (lf 9297861658262689251352))) (node (node (node (lf 42334217805837) (lf 9298077839840896450600) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437260579666835849238) (lf 1157552658589745188) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1108007568621101254) (lf 909834881834975254) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 114852675792889672658288700)) (node (node (lf 86321931657349) (lf 7822338320538517733428) (lf 86321931657349) (lf 86321931657349)) (node (lf 96718788214909369626001440) (lf 9529573384) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 9002902910864219226148) (lf 14967070935) (lf 14967070935)) (lf 3326245)) (node (node (lf 8117414157133615890572) (lf 9298276018015710412876) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 972891882211819716) (lf 1108013059601661960) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8255299691) (lf 9224416983027188301898) (lf 8255299691) (lf 8255299691)) (lf 3211639)) (node (node (lf 3020201997) (lf 1157536164304470028) (lf 3020201997) (lf 3020201997)) (node (lf 5436448785) (lf 891794094777614356) (lf 5436448785) (lf 5436448785)) (lf 1675407239156768820) (lf 9150666008041444212760))) (node (node (node (lf 112711552966797) (lf 9371729710346070769708) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622745) (lf 17248632906) (lf 12416622745) (lf 12416622745)) (node (lf 16711884953) (lf 1044950569250865174) (lf 16711884953) (lf 16711884953)) (lf 140204310388959)) (node (node (lf 47830836387863) (lf 9371900852629469298742) (lf 47830836387863) (lf 47830836387863)) (node (lf 1614019) (lf 107756703105032) (lf 1614019) (lf 1614019)) (node (lf 1826977) (lf 8781559997477323096102) (lf 1826977) (lf 1826977)) (lf 3293509)) (node (node (lf 270365) (lf 8855419057754612645974) (lf 270365) (lf 270365)) (node (lf 8634058124478226456770) (lf 127552744914956) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1639371844128178220) (lf 3391869)) (node (node (lf 1071961176731410598) (lf 945844441963970574) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 185823237144659) (lf 9002758786880050085908) (lf 185823237144659) (lf 185823237144659)) (lf 69826975031351) (lf 9371846795140289593372)))) (node (node (node (node (lf 13221666949) (lf 9371765731446508404766) (lf 13221666949) (lf 13221666949)) (node (lf 12282405011) (lf 141297579147286) (lf 12282405011) (lf 12282405011)) (node (lf 134704738771155) (lf 747682203089190934) (lf 134704738771155) (lf 134704738771155)) (lf 136905641238713)) (node (node (lf 1187857) (lf 8855392013067104190508) (lf 1187857) (lf 1187857)) (node (lf 12685107381) (lf 1157559257941311558) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675210) (lf 7453367395972985421850) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3514795)) (node (node (lf 102814874558611) (lf 8855365006862502707272) (lf 102814874558611) (lf 102814874558611)) (node (lf 8412670172896167502018) (lf 909818389160312840) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 130855440597066) (lf 15638241445) (lf 15638241445)) (lf 3408225)) (node (node (lf 1026919682631073957) (lf 141303753916449) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 990906280989769924) (lf 8781343811501069385742) (lf 990906280989769924) (lf 990906280989769924)) (lf 1080995317913600174) (lf 9371765723749927010320))) (node (node (node (lf 40134926016521) (lf 8855211866882985787432) (lf 40134926016521) (lf 40134926016521)) (node (lf 11363716799950966136852) (lf 1157536165243994138) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 47834326425623) (lf 909818389160312854) (lf 47834326425623) (lf 47834326425623)) (lf 9372081034555501134042)) (node (node (lf 1220629) (lf 9298077843139431333934) (lf 1220629) (lf 1220629)) (node (lf 12819325103) (lf 1157560359734657128) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 7748380198661611896868) (lf 16980353229) (lf 16980353229)) (lf 3473689)) (node (node (lf 15944730714125) (lf 8855392030659290234956) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259970569) (lf 1107993268392067080) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 9224281871739832057924) (lf 128108474212521) (lf 128108474212521)) (lf 3178861)) (node (node (lf 89464347826477860678565896) (lf 141303753916424) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 113813078204559) (lf 9224263827654508593166) (lf 113813078204559) (lf 113813078204559)) (lf 16846348531) (lf 8855193843688383250456))) (node (node (node (lf 95118293049483) (lf 8855392010868080934952) (lf 95118293049483) (lf 95118293049483)) (node (lf 16577388711) (lf 11141390374) (lf 16577388711) (lf 16577388711)) (node (lf 8120901717) (lf 1107993268392067094) (lf 8120901717) (lf 8120901717)) (lf 1153060609204125884)) (node (node (lf 117110136316053) (lf 8855364995867386429492) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564833) (lf 1098956382188716040) (lf 1564833) (lf 1564833)) (node (lf 14967038159) (lf 9224443983734231646244) (lf 14967038159) (lf 14967038159)) (lf 3359031)) (node (node (lf 34636696870927) (lf 8855401038958056620110) (lf 34636696870927) (lf 34636696870927)) (node (lf 50033081294923) (lf 666609712141336588) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943819) (lf 9224480053213180903534) (lf 16040943819) (lf 16040943819)) (lf 3375481)) (node (node (lf 103365905588388) (lf 1157559254048997388) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027448525) (lf 1098959680723664916) (lf 14027448525) (lf 14027448525)) (lf 139104664330421) (lf 9372062965723380514840))) (node (node (node (lf 7527046286980976582794) (lf 9371765739143089799212) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16711622809) (lf 15973228654) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694859) (lf 1108013059601661974) (lf 67626072694859) (lf 67626072694859)) (lf 9445881518900173848766)) (node (node (lf 13745439023113) (lf 9372062982216054931510) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 127550328324104) (lf 1613893) (lf 1613893)) (node (lf 1810593) (lf 111063828348996) (lf 1810593) (lf 1810593)) (lf 3539273)) (node (node (lf 1319069) (lf 9298276023513268551766) (lf 1319069) (lf 1319069)) (node (lf 8634058124478159274122) (lf 9076689873965052117004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 69826572574799) (lf 3359103)) (node (node (lf 3288719377) (lf 1157559254183215118) (lf 3288719377) (lf 3288719377)) (node (lf 118211795902611) (lf 115458653700116) (lf 118211795902611) (lf 118211795902611)) (lf 136905775308983) (lf 8855355975473992138780)))) (node (node (node (node (lf 319497) (lf 9298077834343338311710) (lf 319497) (lf 319497)) (node (lf 16308936851) (lf 2105366) (lf 16308936851) (lf 16308936851)) (node (lf 117112149942421) (lf 909811792090447894) (lf 117112149942421) (lf 117112149942421)) (lf 9445854496202495295672)) (node (node (lf 82209907429036952849055752) (lf 8855419034664868462636) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058221) (lf 1157552661139882058) (lf 12685058221) (lf 12685058221)) (node (lf 6241869901) (lf 7453376403172240179226) (lf 6241869901) (lf 6241869901)) (lf 3408145)) (node (node (lf 120409073885339) (lf 9150539933640156676168) (lf 120409073885339) (lf 120409073885339)) (node (lf 8412670172895966150788) (lf 13288128520) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099005867796758692) (lf 130855977467986) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3514795)) (node (node (lf 1368103) (lf 141297176444936) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 107761669537806) (lf 1695823) (lf 1695823)) (lf 7584211025) (lf 9371900831738748370960))) (node (node (node (lf 13624254603) (lf 7379535391378320605224) (lf 13624254603) (lf 13624254603)) (node (lf 12685058197) (lf 1157559254988521498) (lf 12685058197) (lf 12685058197)) (node (lf 135804250415303) (lf 13556596758) (lf 135804250415303) (lf 135804250415303)) (lf 9298289549712696230074)) (node (node (lf 46732801187861) (lf 9150666020136072118318) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292319) (lf 1157560360539963508) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 127554355527716) (lf 6376087631) (lf 6376087631)) (lf 3473693)) (node (node (lf 85837127663781805736230924) (lf 9150548943038434689100) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 99135754527527676485861384) (lf 1098987168514752520) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1117024664621449384) (lf 9002920943954426413126) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3285391)) (node (node (lf 128104984289447) (lf 141296639590412) (lf 128104984289447) (lf 128104984289447)) (node (lf 131405532684431) (lf 9002956941965119864846) (lf 131405532684431) (lf 131405532684431)) (lf 2056435) (lf 7527082313574408159256))) (node (node (node (lf 95117487743109) (lf 9298239969427482083368) (lf 95117487743109) (lf 95117487743109)) (node (lf 8120639541) (lf 945847192018108454) (lf 8120639541) (lf 8120639541)) (node (lf 14564384969) (lf 1044943972181000214) (lf 14564384969) (lf 14564384969)) (lf 69827243663455)) (node (node (lf 117110136283269) (lf 9150666023434607001652) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548449) (lf 9932275720) (lf 1548449) (lf 1548449)) (node (lf 14966972575) (lf 115459861659686) (lf 14966972575) (lf 14966972575)) (lf 3440961)) (node (node (lf 52231030431767) (lf 9372026966613175435342) (lf 52231030431767) (lf 52231030431767)) (node (lf 1486246157188972619) (lf 1044912086343401484) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 8389484589) (lf 3473785)) (node (node (lf 846773498580074636) (lf 141296773808142) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432137) (lf 7748326146669990330388) (lf 14027432137) (lf 14027432137)) (lf 9298276040563618382004) (lf 7527046286976412385308))) (node (node (node (lf 25840603766799) (lf 7527172396562072010796) (lf 25840603766799) (lf 25840603766799)) (node (lf 16845873339) (lf 17249026170) (lf 16845873339) (lf 16845873339)) (node (lf 104576584825608357357961242) (lf 1126034055449444374) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056889)) (node (node (lf 84628054252200188107194376) (lf 9371864826031473524794) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 178125984563269) (lf 10334978056) (lf 178125984563269) (lf 178125984563269)) (node (lf 2105553) (lf 134153572876356) (lf 2105553) (lf 2105553)) (lf 3293515)) (node (node (lf 29140078370853) (lf 9372026973210245202010) (lf 29140078370853) (lf 29140078370853)) (node (lf 42336231399437) (lf 9002677718788222386190) (lf 42336231399437) (lf 42336231399437)) (lf 13503584177088541573198) (lf 1144026468625399884)) (node (node (lf 7583703081) (lf 1157509776561881108) (lf 7583703081) (lf 7583703081)) (node (lf 8929206034056162730178) (lf 135249863294996) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1144050661371822294) (lf 9371900838335818137628))))) (node (node (node (node (node (lf 1204363) (lf 9298239962830412316700) (lf 1204363) (lf 1204363)) (node (lf 16174686383) (lf 1157540562887917588) (lf 16174686383) (lf 16174686383)) (node (lf 64327135158341) (lf 8781541973183208931348) (lf 64327135158341) (lf 64327135158341)) (lf 66528440393833)) (node (node (lf 113811198697611) (lf 8855355984270085161004) (lf 113811198697611) (lf 113811198697611)) (node (lf 4094124077) (lf 1157555959272161348) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356819) (lf 108861986488346) (lf 138003676356819) (lf 138003676356819)) (lf 3187075)) (node (node (lf 1269787) (lf 9371927876426256826426) (lf 1269787) (lf 1269787)) (node (lf 112713432342661) (lf 1107970178647539720) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 127556637229126) (lf 1990885) (lf 1990885)) (lf 3342675)) (node (node (lf 125905692598437) (lf 9372081028500401651824) (lf 125905692598437) (lf 125905692598437)) (node (lf 6241755205) (lf 1071934784021905422) (lf 6241755205) (lf 6241755205)) (lf 132507192090799) (lf 6346382602065745772560))) (node (node (node (lf 319511) (lf 7896161313535881281566) (lf 319511) (lf 319511)) (node (lf 133053390700724) (lf 141303216979990) (lf 133053390700724) (lf 133053390700724)) (node (lf 9003002018649834406084) (lf 1107970178647539734) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 69827243499579)) (node (node (lf 936845490254913676) (lf 9298239971626505338924) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 4228341807) (lf 1157552661676752978) (lf 4228341807) (lf 4228341807)) (node (lf 14832853205) (lf 9224263834251578359834) (lf 14832853205) (lf 14832853205)) (lf 3178773)) (node (node (lf 6862900449933387776138) (lf 9372026963314640552008) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 113263121064130) (lf 16375513096) (lf 113263121064130) (lf 113263121064130)) (node (lf 66527500509225) (lf 135255903092846) (lf 66527500509225) (lf 66527500509225)) (lf 3260771)) (node (node (lf 12215238823) (lf 141300532297736) (lf 12215238823) (lf 12215238823)) (node (lf 61028197556239) (lf 130851414065166) (lf 61028197556239) (lf 61028197556239)) (lf 1153054011731607728) (lf 9298275985030361579536))) (node (node (node (lf 1155085) (lf 8043681228427855724584) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 1157532867380150308) (lf 134702322458773) (lf 134702322458773)) (node (lf 999917878962176198) (lf 16509747222) (lf 999917878962176198) (lf 999917878962176198)) (lf 8389615677)) (node (node (lf 99516339626131) (lf 9372080992216517935150) (lf 99516339626131) (lf 99516339626131)) (node (lf 516157) (lf 882782497342062600) (lf 516157) (lf 516157)) (node (lf 8523604047) (lf 7453376408669798318116) (lf 8523604047) (lf 8523604047)) (lf 3178789)) (node (node (lf 8117288054694580748428) (lf 9150666036628746534988) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 128107668906183) (lf 1044950569250865160) (lf 128107668906183) (lf 128107668906183)) (node (lf 909419) (lf 9076870049835984470086) (lf 909419) (lf 909419)) (lf 3277173)) (node (node (lf 1044936280432255140) (lf 17248124940) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7583965263) (lf 738671705165316116) (lf 7583965263) (lf 7583965263)) (lf 66528305913909) (lf 9298077831044803428376))) (node (node (node (lf 95118293049477) (lf 7600842279266732589100) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416639129) (lf 1157562554328760358) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 1071967769371164694) (lf 14564368537) (lf 14564368537)) (lf 115457138711701987074490430)) (node (node (lf 7822230220957683957892) (lf 8855355989767643299894) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2105521) (lf 84664140349448) (lf 2105521) (lf 2105521)) (node (lf 1827033) (lf 9076689888258703278118) (lf 1827033) (lf 1827033)) (lf 3178821)) (node (node (lf 8191210140627843104910) (lf 9298239993616737894484) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 120410282221707) (lf 108861046964236) (lf 120410282221707) (lf 120410282221707)) (lf 8389238829) (lf 3244411)) (node (node (lf 105015105872015) (lf 1157532865903755278) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728595) (lf 91269397528596) (lf 1728595) (lf 1728595)) (lf 69827109511255) (lf 9371765730346996776988)))) (node (node (node (node (lf 11074117765) (lf 7600833264370896437278) (lf 11074117765) (lf 11074117765)) (node (lf 11879653521) (lf 1157560354097512468) (lf 11879653521) (lf 11879653521)) (node (lf 102762974726248130400632852) (lf 9003056024455457079316) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 113643749955258445145505848)) (node (node (lf 927837190414786698) (lf 8855364991469339918380) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4094009373) (lf 1157536168196784198) (lf 4094009373) (lf 4094009373)) (node (lf 120410684874907) (lf 130852219371546) (lf 120410684874907) (lf 120410684874907)) (lf 3416479)) (node (node (lf 87421711769747) (lf 8855355999663247949896) (lf 87421711769747) (lf 87421711769747)) (node (lf 125908377247941) (lf 1125990074983677960) (lf 125908377247941) (lf 125908377247941)) (node (lf 133056612303042) (lf 137452242026566) (lf 133056612303042) (lf 133056612303042)) (lf 3359067)) (node (node (lf 99517413499013) (lf 141300800765985) (lf 99517413499013) (lf 99517413499013)) (node (lf 121509793849541) (lf 7453178238191565750286) (lf 121509793849541) (lf 121509793849541)) (lf 140203773255855) (lf 7527046280379342618640))) (node (node (node (lf 4899151881) (lf 9298275992726942973982) (lf 4899151881) (lf 4899151881)) (node (lf 1482805) (lf 1157516374034399258) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 945846087204503574) (lf 1761367) (lf 1761367)) (lf 140204578791611)) (node (node (lf 1269907) (lf 9372080991117006307372) (lf 1269907) (lf 1269907)) (node (lf 8523341871) (lf 1157562557281550418) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 9003056027753991962650) (lf 14832804045) (lf 14832804045)) (lf 3375385)) (node (node (lf 8043618171440365453450) (lf 8855365009061525962828) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259987013) (lf 909834881834975240) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621361843598065704) (lf 137455463252086) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3211625)) (node (node (lf 57727112241161) (lf 141302814277640) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858267791) (lf 8560172033800502018062) (lf 114912858267791) (lf 114912858267791)) (lf 16846332147) (lf 9371648634557661675544))) (node (node (node (lf 86321394720907) (lf 9371864816135868874792) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416639143) (lf 1157559255659610148) (lf 12416639143) (lf 12416639143)) (node (lf 1108007568553951430) (lf 945863679390810134) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 139105067245757)) (node (node (lf 99516339658901) (lf 8855355988668131672116) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564861) (lf 891790796242665480) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 9076689887159191650340) (lf 14967070927) (lf 14967070927)) (lf 3522857)) (node (node (lf 17044242358287) (lf 9372062994310682837068) (lf 17044242358287) (lf 17044242358287)) (node (lf 1044953874766045382) (lf 1126027458379579400) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7449960523) (lf 9224444004624952574026) (lf 7449960523) (lf 7449960523)) (lf 3252619)) (node (node (lf 97318390243469) (lf 945844441829752844) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965257) (lf 909808493555531796) (lf 7583965257) (lf 7583965257)) (lf 1675405039931916340) (lf 9298239960631389061144))) (node (node (node (lf 6346382602072256233604) (lf 7527082324569524437036) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16711622837) (lf 14094180434) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 1071972167417741334) (lf 1794139) (lf 1794139)) (lf 9445881521099734106302)) (node (node (lf 5838675991) (lf 8855419040162426601526) (lf 5838675991) (lf 5838675991)) (node (lf 1630403) (lf 108856348950536) (lf 1630403) (lf 1630403)) (node (lf 1810649) (lf 8781596026274342125606) (lf 1810649) (lf 1810649)) (lf 3342661)) (node (node (lf 270361) (lf 9150666042126304673878) (lf 270361) (lf 270361)) (node (lf 8043708269824413548682) (lf 135249326424076) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1639378441197944876) (lf 3416479)) (node (node (lf 1071961176731410574) (lf 1157540562485264398) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 185823505580115) (lf 107762072190996) (lf 185823505580115) (lf 185823505580115)) (lf 1684415537923154006) (lf 7822338307344378200092)))) (node (node (node (node (lf 13221798021) (lf 9371783745845017919518) (lf 13221798021) (lf 13221798021)) (node (lf 16308953269) (lf 141298250317846) (lf 16308953269) (lf 16308953269)) (node (lf 121510330785989) (lf 10334978070) (lf 121510330785989) (lf 121510330785989)) (lf 9445854497302812360888)) (node (node (lf 9346855575561) (lf 9298113870836938735660) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107373) (lf 1157560357452955718) (lf 12685107373) (lf 12685107373)) (node (lf 8191345281055680184474) (lf 7748515301152875118618) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3547567)) (node (node (lf 120407060603027) (lf 9150512912042392404040) (lf 120407060603027) (lf 120407060603027)) (node (lf 7822338331541218279556) (lf 945847186716147720) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 134153975529546) (lf 16443547845) (lf 16443547845)) (lf 3440993)) (node (node (lf 1026915284316102788) (lf 141304022384673) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8117504253868195217548) (lf 90169483231246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1144046262788145326) (lf 9298077826646756917264))) (node (node (node (lf 40134926082057) (lf 9297933724652820332584) (lf 40134926082057) (lf 40134926082057)) (node (lf 93091568025198314593222676) (lf 1157540563290570778) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426781003799) (lf 945847186716147734) (lf 65426781003799) (lf 65426781003799)) (lf 9372081034555501134010)) (node (node (lf 29139004497941) (lf 8855364992568851546158) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325087) (lf 1157562558757945448) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 108862657576996) (lf 14832738461) (lf 14832738461)) (lf 3375389)) (node (node (lf 85835946946058649289785356) (lf 9298113888429124780108) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729796874249) (lf 1126007667169984520) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789159081) (lf 9224317900536851087428) (lf 132506789159081) (lf 132506789159081)) (lf 3244397)) (node (node (lf 97318121824421) (lf 141304022384648) (lf 97318121824421) (lf 97318121824421)) (node (lf 122609439694991) (lf 7748542316153569624078) (lf 122609439694991) (lf 122609439694991)) (lf 16577880275) (lf 7527046284777389129752))) (node (node (node (lf 112710479093899) (lf 8855419032465845207080) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802505322663) (lf 17248337958) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901705) (lf 1126007667169984534) (lf 8120901705) (lf 8120901705)) (lf 2089087)) (node (node (lf 99516339626117) (lf 8855392017465150701620) (lf 99516339626117) (lf 99516339626117)) (node (lf 2105535) (lf 81365337014280) (lf 2105535) (lf 2105535)) (node (lf 17114587351) (lf 107763280150566) (lf 17114587351) (lf 17114587351)) (lf 3359035)) (node (node (lf 52228882915343) (lf 8855419053356566134862) (lf 52228882915343) (lf 52228882915343)) (node (lf 12175328519692063703115) (lf 81373255860236) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 16846250187) (lf 3408249)) (node (node (lf 96768634421388) (lf 1157560353560641548) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027448521) (lf 6125012668180596998164) (lf 14027448521) (lf 14027448521)) (lf 134705544077493) (lf 9372080980121890029592))) (node (node (node (lf 7527046286980775231620) (lf 7527109346167288709164) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1531963) (lf 17248927854) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 1126027458379579414) (lf 50033349713947) (lf 50033349713947)) (lf 2105473)) (node (node (lf 48929945346057) (lf 9372080996614564446262) (lf 48929945346057) (lf 48929945346057)) (node (lf 46734412161093) (lf 130849265860616) (lf 46734412161093) (lf 46734412161093)) (node (lf 1777873) (lf 115461874925636) (lf 1777873) (lf 1777873)) (lf 3162443)) (node (node (lf 1319065) (lf 9372081014206750490710) (lf 1319065) (lf 1319065)) (node (lf 1679437) (lf 6124985643284297842702) (lf 1679437) (lf 1679437)) (lf 69826572574767) (lf 3383707)) (node (node (lf 7583703087) (lf 1157560353694859278) (lf 7583703087) (lf 7583703087)) (node (lf 133605361361107) (lf 127553281785876) (lf 133605361361107) (lf 133605361361107)) (lf 140204310421719) (lf 9298077833243826683932)))) (node (node (node (node (lf 581641) (lf 9371864810638310735902) (lf 581641) (lf 581641)) (node (lf 12550856851) (lf 141300398063638) (lf 12550856851) (lf 12550856851)) (node (lf 134704470319253) (lf 945840589646282774) (lf 134704470319253) (lf 134704470319253)) (lf 2056315)) (node (node (lf 97316511015053) (lf 9150566939844758159404) (lf 97316511015053) (lf 97316511015053)) (node (lf 16980091061) (lf 1157555959674814538) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 7748524308352129875994) (lf 8389369947) (lf 8389369947)) (lf 3440913)) (node (node (lf 102815008776339) (lf 9298113886230101524552) (lf 102815008776339) (lf 102815008776339)) (node (lf 1630279) (lf 13556596744) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 134154512400466) (lf 1908841) (lf 1908841)) (lf 3539297)) (node (node (lf 30239724216359) (lf 17247158280) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028331806795) (lf 108861181181966) (lf 61028331806795) (lf 61028331806795)) (lf 7584210993) (lf 9371909838938003128336))) (node (node (node (lf 10403045515) (lf 8855274917277769089064) (lf 10403045515) (lf 10403045515)) (node (lf 16443220149) (lf 1157560354500165658) (lf 16443220149) (lf 16443220149)) (node (lf 122609976631495) (lf 14093533206) (lf 122609976631495) (lf 122609976631495)) (lf 9372076526007534436538)) (node (node (lf 1243039680132481045) (lf 9298239972726016966702) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 17114325175) (lf 1157562559563251828) (lf 17114325175) (lf 17114325175)) (node (lf 8523604059) (lf 130852890460196) (lf 8523604059) (lf 8523604059)) (lf 3490077)) (node (node (lf 86322065875085) (lf 9298122895628379537484) (lf 86322065875085) (lf 86322065875085)) (node (lf 114912455614661) (lf 1126008766681628680) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992018976014504) (lf 9224281872839343685702) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3309935)) (node (node (lf 128105521160359) (lf 1157509776025010188) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092566125297862) (lf 9224317870850037137422) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1990867) (lf 9371765728147973521432))) (node (node (node (lf 112709673787525) (lf 9372026945722454507560) (lf 112709673787525) (lf 112709673787525)) (node (lf 8120639529) (lf 1157540564095877158) (lf 8120639529) (lf 8120639529)) (node (lf 16711885015) (lf 1098987168514752534) (lf 16711885015) (lf 16711885015)) (lf 69826975227967)) (node (node (lf 6641530511650192507012) (lf 9298239976024551850036) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2105533) (lf 891794094777597960) (lf 2105533) (lf 2105533)) (node (lf 17114587295) (lf 130853024677926) (lf 17114587295) (lf 17114587295)) (lf 3473729)) (node (node (lf 86441664369572614550798358) (lf 9298276019115222040654) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 120410416455883) (lf 1098955282677153804) (lf 120410416455883) (lf 120410416455883)) (lf 7181279277) (lf 3506553)) (node (node (lf 1433647) (lf 1157509776159227918) (lf 1433647) (lf 1433647)) (node (lf 16174948557) (lf 8559982885914686996500) (lf 16174948557) (lf 16174948557)) (lf 9150688575524852891828) (lf 8855211860285916020764))) (node (node (node (lf 43432789811215) (lf 9371846803936382615596) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819325083) (lf 1157533969039278148) (lf 12819325083) (lf 12819325083)) (node (lf 121510733439179) (lf 1126035154961088534) (lf 121510733439179) (lf 121510733439179)) (lf 2105599)) (node (node (lf 101165808427156) (lf 7896161328929044070458) (lf 101165808427156) (lf 101165808427156)) (node (lf 178126521434181) (lf 882790193923571720) (lf 178126521434181) (lf 178126521434181)) (node (lf 1712289) (lf 135253084520516) (lf 1712289) (lf 1712289)) (lf 3162451)) (node (node (lf 160531650773029) (lf 9298276025712291807322) (lf 160531650773029) (lf 160531650773029)) (node (lf 6241755211) (lf 9224038647673139658766) (lf 6241755211) (lf 6241755211)) (lf 13503521126143666798638) (lf 1135039060579942512)) (node (node (lf 7583703057) (lf 1157516373631746068) (lf 7583703057) (lf 7583703057)) (node (lf 8929188018558074372242) (lf 137448886583316) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1144050661371822262) (lf 8855401011470265925660))))))
set_option maxRecDepth 524288 in
private def p25612 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a0c47a877b09f20ba417184590f7e0414062800a82af1a0433f88f70526129434288f307a607fc0b8868311ea19dc1748156902b1a0433f88f70526129434288f307a607fc0b8868311ea19dc17485c308aa055e30887570eb21a3c34886b90d3e1c5c09d809b09c6041c0ab807b02ce205270ec67f0d0a23cc34088f70ac621d4732868311ea19dc27c84f305d20b8c16f82f5060623b42e184550946387428f86110eae1a3c3848411016a04143df80b91c9d3876340867f11ee0c0c47684a30d0623d422a85c3060e0c1434288f30ac621d46f9879507a605c43bd867705d20b9c17182df038e07140c281a71192178c1468ab30b362ae40f481d913ea38c402c806d00161f9c05780bd147a059c70e81571029395e33f868311ea1a14479868111ee13f427c82e705c6395c28f852310760d440e385630ac2146c43a88eb030a0c0c46485e30b8a26ca72ec14b0086002a72dc18503b91c9e340867f11ee19dc27582e905ae129414984e302760b340ae81070e4d395e33f868311ea1a14479868111ee13f427985630ac221d44758e651cbe396c1cd804700ca01b43ca87e702e207fc25282931caa1a7434786b9027604f472b84591cba1efa732c67f0d0623d427c82e304c2398e6ee87be9cc301640054e5f8cfe1a0c47a88ed08aa1a0447b85c30d0a23cc2b088eb0ac621d433b82e705be18443ac86910d3e26bc6f989b30f2a14440ff85e31caa07740c2853c9cab011c032879502e2395272ec67f0d0a23cc34088f70ef613f427c84f305d20b8c08280d3018a158c2b0800b10ea23ac02c839a9cb719fc34288f30d0223dc1818e598ac223aa72bc1070cfe1a0c47a868511e61a0447b867709fa13e427982e905be02d421681490b821f9c30881350eb2158c2b0869110ea23ac34f839b00ca1e540ff8e5587a60272729c5ad0891394623d8a9a9c9f1f9c036814c9c9b1d5c725c76f0ed937ce27e82e905ce0194053440f8b8611542518611081e37cc3ab4e498d061a1429e4e478a061b1c3904e4585f21bbc34681828ddb1c443764e438b62143a720c4a5052604ea507ca0f0c0e282271fc625148138f6252813c9c77052471cc0af001538de17e8e358a061b9c3b187209c6713cc17482df029a02a40a54e3193ea19fc27e82e905ce26cc05280970f2938be2de8283015e08b2716c5191afb16cc6be4e2b807e04c26b7c37d1add38a627e84f900220d42713c03f0015389611881829c4719fc26d85009c4312b408d814a9c3f0bbc195412d87ba04b270ecdf5027937fe275867f1bfd059e16b84eb02cd386e08c81150015386627186630eea1c4a70bc6d1046d38560ba829905660baa701c20103b104b6181834c825704b4003812a93970bb41eb84cf1c22380c280835f08c60c722d5c68507c616aa4e4c9c913960baa709c6850b55384625384a90639383e05480de9c1b1b6c1664e0b8b3615fa701c3d71c061402704c2ed0635381e0c281c69c0b16b42ff4e0386820f02700c2ef001537fe1e083c50aaa164a6fec5590a1d37ee2da85fc9bf31a5c38f4df78d221d626fac4e30d721dbc38a44b782ea12dc036814a9be71dbc384471b8d2a1c6c27147758eee1dd2522ca47148a0baa6f8c513063537be22a84109bdb0a042de8253044d37ae14082530b7a08b24e0c209053a06144e189c105d537a60bb8ddd09f20baa6f3c13d046e1aec3ad86d29bcb16d42874de38a360e5207fc17701fd378623183dd14af0c0c1a84a5594aa295c1754dd785da375a233c4671bb9377e2de850e88d705dc23581029bbb05dc08147018df21c0236bc7770dad376e2a9850e864b0bbc19246678cf2199a6ecc76f0d71375e20e84009bab1c043a787669ba714642874dd18b72143a6e7c0ab00151cd63b187349b9b1a1c39a85689b97091c0cd47238e46140a6e4c6850d0219fc4b1857712b5371e340886b116937160f089e4908313cc27580b3015e126241fc2e705be005c00881dc907b1a143418841107a148441f4dc3873a35ea6dac3a31b69370619989b49b7f16bc2ec4dbd8026002a6ddc6850d06149429388f09b73154c6dbc6850cfe16426dac54b1af51be63a786f88e4f059440a47038ac621d2366c4071b351a3634686cc8d17140c393868b0e060fbc6d9ca79080e29a26d8c377060136be178801107220c72363c6870d8e060a6d6c2e705be00f4008839103aa01da6d5c3ef1b530c046d3cd6d0dfd369600a800a9b4703746d0c0cb00151a9e3b186a69b3f10bc1f847058e221c126cccd990a0536762e48d9b8a060fbc6ccc7271b2f1cf43814d95868614ea6bbc7271aed364e55e8407151536461c08d749b1f02ec5064d8d8026039a6c5c4f909e6004c00b842c9b1304d40604d878e4e140a6c2c7630d8d360e2a58d749b03356c37c4d7f86ee35d26bec6830d02090c2ed4d7b9ae20d726b4c50307421ca437e835c90d71a143408d6910d535be1ad8d6f05f91bf638886fc8e4b1c946bb4d7986f60d6a6bbc5470a0535d66b8835a9ae700446b24d718d121be26b7c6f71adb1d8c3734d6b8d0619fc22085fc9ad31a1434085650ace22fa435c86b0ac221a26b3c0271439359601c800a9ac728ec54f847715511a263448d618e4a140a6afc4470bf935762b2856712f5356e3a787249ab3009c0158a209aaf13f427c83230695) (q (ReplayFast.packedGroup 6 0x19fc0f485929c7b2a4454e83a1156129fe149813c91eb02b41ff484f84ba18422f1c84f0bc629fc1998a8481a31a1433f80d10a4223d2068c6850cfe03444934e0785ce0b8c70346d38a461b4a70bc4f305d20b7c72e80e08d271a4c3504df38eee1b0a6f8c4f909d602b42234de7802a0c726d0c0fd0e4e04f23a6c7650e99363e01d816691db1c0c40f48758f92018443a8d811b1e213c27c84fd069a23b2427c5e3066a213a6c7c8751b0213e427e834d00c2269453f8a85066623b26c0c4f909fa0d3472748ed8d0a1a0433f892d0ac2249a43ac8ed0a22253a40fc6850d0219fc40f8875130d253e34186810b6609142ed494b85ce0b5c16f82e31bd124e605387a491db018417382e305be0b5c6f488ec91fb1a14340867f130e1c0c40f48f58a4e217a479c519033123b627e84f906a20bbc341868109d60b9c17188ed038e091c28c81fd0bb60ca420f8e5291db13f427c83510d061a0433f883b0ac2262449687d7006f2194290803690932a2c1bd8aa281a3148c42440cf8d061a0406880cf03f923ae01a89ae91cb1a0433f868313121a144c384fd09f20d444968521006626ba2f5c5eb12e5234e34186810cfe26242f589769193138c3088df70e2d2236340867f0d0a261c17382df03ba21d62b288ae903f1a1433f881e909f0cc4548483b8d0a1a0c2a1867f130a1f4442f89270a4e00de01b89ae903f15843fcc5671151032634186810192031c0fe47c9884a38c23ccc0eb0bd628aa3bec5c51b1d1dee288853c8d2f1a5c35246db8b8a02dc506406180c21c0c44646d3806226ba0c8c2e705c6071a030c67f0d022544342894b10761a0c33f894f0d0a252c030884f0a4629cc34186d303221a14030853c8da71a0c33f894f0d0a252c030884f0a461efc007868112a2234c0cc85c50a321454559469d8d061a0427c84f30bb607f42d8842880c31efc007867f0efa1a0c4a7868112a213e427982e905be01842e085c50b86234c49c818502aa036c0a4842b046f00ec119c0b30015055627e82e905ce01e403b8039014901863df800f008e05ec341867f129e1a044a884fd09f20ba417382e302aa1e64052803900c21fe403b84a505260614469825d046602d43bd423382da379a030c7bf0cfe1a044a886851296018441d41558cfe1a044a88685129621d4342867f12960f4c0ff81710f7e011c0bd8683129e1a044a8867709f20ba417188d3051a097411987c9020a02d411b86d10da61a3c348869d0db61aec04d82cd02aa38f43fc415580f61a0c340867f05d204fc068816703fa207c0aa8a3c84671a0c33f894f04ba1a044a8828d0f7e003c0bd84f305d20b7c46480b5016e1fe40a4803b11ca1a3c368823291cb1a0c33f894f04ba1a044a8828d0d0a252c0ff81710efa19dc36d82cd1c36002c47e810f0552207a464c6830cfe253c22c825d0d022544146868512960f4c0ff81710f7e011c0bd867709d60ba416b82370da21a3c34e86b10db6026c07c82cd00f605640b4881e911b19fc342894b0d0220ec4a84875830a20ee2b1888c902b14543428683037614f23f3c9b3003a298a3dfc2df05ce19fc342894b0d0225442b181d911191e5671a83008e431c84281477b816e04143e4476f8a0636041ac47278d721dbc358470385ce0b7c0ea46cf8d0a1a0c340867f13122614456856100ca253a2f1c9a7134a0cbc4d745dd8e861bc20fec5e30a0e17720dac00f0015055e00b81c680d71a14340867f11ee23cc381867f0d0a23cc34088f71cb219fc34188f500d61efc130816f1b42239422b868511e60f3c0ab81b5008e01b403287e70f2a07fc72a869d0d3e1a8434786910d261ae435986df0e321c9c07d41b582ae19fc34188f50d0223dc3bd85c5119201ac3df82610d0a23cc6d088e50a42115c1e784fd09e60b9c16f839b03ba0bd40bd8185067a20ec37a81fd036a1a5c367477b8cfe1a0c47a806b0f7e098434288f31b4223942908457079e1a0447b867709fa13cc30885610eba23ac34986f102ae0cf440a82f50735055e33f806b0f7e368447280331be61e52035c06b0cfe1a14479868311ea3684472852108ae1a0447b867705ce0b7c43a88ed0ef602d406a80d111921f9c146825d0c22055c3ab81dd0d1e05ec70b48ed80d619fc34188f50d0223dc2e288c901aa1dea43ac67f0d0a23cc340870311ed2056023867f0d0a23cc34188f51b4223942908457079e19dc13086110eb21a440ab816f0d3e1f9c030879503fe02720abc0470cfe1a14479868311ea3684472852108ae1a0447b81570ac21e5403288ea8ef713e417482e3020101ae33f868511e61a0c47a8da111ca148434088f70ef623b42e1806b018620fc38140c3863637c428b8ab280d719fc47684f309fa19fc34088f70d0a23cc6d088e50ac223ac1cd8047072a00f434188f50a421dec27c82e905c6158c43a806500d601b43ca87e7102a098412e87bf1192002c06181009c9f1a1434185110a75368633f868511e61a0447b8da11cb138c634186810a2e16cc2ec4da18cfe1a144798da11076395c34088f709f20b8c2b188751be61e540188e629c3b00f40054da18cfe1a0c47a868511e61a0447b877b09fa13e427985631cca21d46f987951c3a0e541cd8351007a011c035806d0a3e1f9c40a88ed1c62055c2e085c5085a36844644e318cfe) (ReplayFast.packedGroup 6 0x11241f9821312fa18e4485810b1c7d1ade33f868505be013c27982e900ba1e044a587d114c61acc3cc85eb001600ec0a48809007a17040fa882d008e1adc0358213142a042448545eb8166085473f85eb00d51e6602e867f0d0a07d4416894b0fa21e043cc88fd0016085473d8a2891fb19fc34281f5105a00e401d89f5147a053c514479994c61acc027840f00ba19fc34281f5105a252c3e88681130e1e04341898509f213cc17482df0b8625a421580b3001600ec0a4880911fa0424085890b12fa084c1f9806b0f3225ca47eca390c0e28fa3beca0f14191ace341867f04aa0f362dc85fe809f103c02e867f0d061a144c2894b0fa2098422c816f008e1a044c38781016a02ac120877d001600e43bd80fd0d621acc34786910d721a7c53f880900aa013c02b88a90f4a01840fd83cd01391dee342867f09fa0ba417382e3038e029442f80310f49103e02e8a630cfe1a0c342898512961f44130878109fa13cc17182df0a3e20543bd82491cf202d4005803b007a103c4b480db11fa144c381839502a9103e340867f0d0a261c34189850cee13cc27585c3081e28f455083e708ee125c4be48fd8d061a14531853b11fa0d0c33f84fd05ce0ba402e8781102a1dec73c800b007202943d282e305be09243be80b503ea20b44c2894b0fa2098422c816f008e1a044c3867709f213cc06d842710120a4c53f86b90d1e1ac407c80ed12e60c8c1f9895d12fa0f246fa48fd8cfe1a1427e82e705d201743c08a63102a1dec73c800b007202943d2803d05c60b7c124877d016a07d44168683130a252c3e8845902de011c34089870cee13ac73183c112ba132403f84e313ea1c542e1868f1cce25a23bdca63102a19fc341868512961f4434085b3048a14442ec853b11fa1b541818da1042a39fc3bd806a9b4319fc342805d0f0213f427982e905ce0b7c0058d73007602940a481d500f123f6531881500ba19fc342878109fa13e427984290166002c01e88fd072a0182460c16f1b411df6340867f0d0a261c25284a31012036c4b4477b8bd61a0c33f8e048bd719fc3418685130a13e42758a2b089217aa36ac6830d02106c156c5b10bb1093627e82e905ce0214052405d8cfe1a0c342898512961f44007800d00221df42e0826108b219dc17382e30ef6071c28f86110eb21a4436e87550d321b54288869d03ea20b4531819d00ba01ac07582ad04991df6340867f0d0a261c341898509f213cc17182df0ef907d6342867f0f02363c145800b001a363c33f86850f020a2c0058011001e252c3e88681130e1a0c4c284f909e60b8c16f81f50ef90a2e27582e905ae02bc0b241f59cee16cc71685c10cfe1a0c342898512961f4413084590cee13ac17482e705c60b5c001877b038e147c30887570eb21a3c34886b90dba017411681650cfe1a144a587d102de011c3408987020e0444720880880bb298c33f86830d0a26144a587d104c205bc34089870cee084c0d0890b11820a2c15382cd03ea07cc3d2805d11511dee4a586850d0620ec3bd8e289cef16cc7168d8f12961a1433f87810d061a0427c84f305ce0b8c0fe85db0a22145c21480b3001638a40e3883a9cab395454a4e75801a39ce054800a8e4f202425280b714fe1c9c07c4d8f85d200e46c7410f89e60ba416f810f0291298e73b867f0d0a252c3e8878109d60ba416b8a1d1ce639d40058a631cfa02ac34286830d0219fc4708e830a323a042ed4e838d0219fc34289870d0626142e284f305d20b7c50680b7015e05244044a639296287433f86850fa239cc73a87811cee002c73f86810cfe1a144c38683130a23842e287d109fa13e417382e30382217c41d8a6303fa3a042ed851106120d42740c6850cfe13e427582e305ae16b42d88259089239a273fc6850cfe13ac17482d71cfb0854057806b02ca03ac4164e7b81d601aa73cc2e305be02ac1244a6394c6293c0d589b29cef19fc342894b0fa21a044c38683130a13e427982e705c60b7c007800d0022070441d8e290a7a14443bec42d049225a43be88e09ceb00e46b389e29ce7287433f868512961f443c084fd09f213ac17482e705c60b5c03d8169105a03b4075814f12e601ac7398e750016003c00881c1014a20ec3d2834d00fe0c8c4ae4e75807628c2739c6850cfe13cc17482df042a02ac05788e1029227f405b88089ce3144c29d4a1f944613f42798a1f072a0dec0304dff8d0a19fc27e8dff0b2d39be0b780fd013a1acc3ad869e9cdb25a406d88e09cd713f427c82e705c607141a7883a9cd325cc078806a9ccf036c35c8a7f1011399628a853a9cc719fc34284fd05ce0ba405287a509f213ac1e483d1079a2574493806107820e441a64e5f8d0219fc34289870d0626142e185c512d2035447046b78d0219fc3428987052612940b6867709e613ac1568e5f02761adc35f86990d2a1b0c3b9815f0c9a130430f849b12f9397e156867f0d061a144c2825b0d02261c14984a50cee13cc275810b12fa126c30f8d670c9a09343b587770da9397627c82e905c600340824e598932187c3264e5790121fe602b80550ff201826fac16d021613044efcdf502750e5e342867f09fa13cc17482e705be0e5c1b3804100860d8c4be80a30296059c4ae87a5101220b403f810b13bd39564d983311511394e020800a91d714944754e4f8d0a))) (q (ReplayFast.packedGroup 6 0x16dc2f2812f0d6637a43e88e6b04c2147c30785ff0eae084c34788e10da2171405b8234813311bc064804302660264057812e813311bc0648043020e0174099804f0d0a19fc3c084f909d60ba417182d7015e04a40b48153020202643e880b7017223844b48213043601ac07889730d0619fc27e84f909e613ac2ff844d076a0dbc193800b06160e6a0a9c0c9008602bc33f8685009e1e0427e84f30016004c00a839b0e11034e005801303b9026602786850cfe13e417482e3020226ec04c87d08193017402786850d0219fc27582e905ae059441680c912fa042c26089bf01a61f44075806b013202dc47081531482155c109863a82a71a0433f8685130e1894109890a813319fc3418685130a098422c8681130e0a4c252816d009e19dc27e82e905ce04e435c868f0d621c5407e84e3013224e2069c67f0d0a0b5c27582e902ca20b4085804f09fa13e427982e30202397c51e88750f920e6a064c6810cfe1a144c38293094a05b402784fd09f213cc17482e30192034c3e88101016a397c09c8a3d0d7e21d434a87730d6e0e6a069c0c90cfe1a1416b84eb00ba0ba40b2882d0d02261c341898509f213cc07680eb12e601ac0a980d312d20fcc24c84490aae17e431b40d38d061a0420280d282a719fc3428683130a03243408987079225a4069c5c3017228f44fe824503f9032633f868505ae13ac02e82e902ca20b416f81530212242c064896912961f4405c83070c3e0a12064c67f0d0a0b5c27582e902ca20b4084890b09f20b8c1e487d1020219fc34282d709d601741748165105a042448583c90fa2053c72f80d3019201041b3887513e90326064867f0d0a103e3c0800a879319fc34282d709d601741748165105a1a044c38683130a19dc27c84f308b2098407680eb12e601ac1f984490932179430f83850b8a084c4704385852612943268e4d0c19032633f868505ae13ac02e82e902ca20b408480c912150c1e340867f0d0a261c14984a502da013c34189850cee13f417482e70b861154326876d0ee21dcc34786910d2a1c5438586bf09c6104453f83850f7e0d7c4ae83c912710aa6342867f002a0c1c188892712d20aa420740c98d0a19fc27c82e905c6087c055806b02020322384c2df05ce074c06a46b78526129433b84f309d6170428b86d51cb1032607587d080bb032433f8685009e0b7c173805d03ba22a40e68a168d33146c18d45eb89fa13cc17382df00860e5e0ec81f58732035640f806080bb017434786b90d0219fc3428987094a05b40278683130a13f417482e7014e1e9407d89690bd617042e288e1072e29fc02488a9030a07d4493883b01aa103a0fac04f0cfe1a1427e82e705d2029c3d28681130e12940b6805d0d1e1ae42f585c10d0626142e288e1072e29fc02587bf01f625a427c81f514ad0e5e342867f01f625a427e82e705d2013c05387a50d7213e427982e3016a0e5c082842d0d321f422f5c6850cfe017434780fb12d213f417382e9009e029c3d2876d0d721a044c38293094a19dc27c82e30c9a17ac05a81050fa202dc470839703ea0d4434cc30300c2012c40f8999030a00c442f43978cfe1a1417482e309f202d408287d1016e238427e82e7009e029c3d2892710760e5c0c28049115117ae30f867f0d0a13f417382e9009e029c3d28681130e0a4c252816d09e613ac53f81390096041c3df839b0606249c2078425083a1264555847912f9103e33f868509fa0b9c174804f014e1e9427c82e3020a267401987d081f719fc34284fd05ce0ba402780a70f4a1c2435c8681130e12940b68683130a13cc2e18455055229fc208804b05ea03ea154c6850cfe13e417482e3016a02e415443978cfe1a1427e82e705d2013c05387a50d02261c14984a502da13e4171813d133202d401982a9820a1f420fac8150cfe1a1427e82e705d2013c05387a503ea0c0c030804b1ace27120fac67f0d0a13f417382e9009e029c3d284f3137a012c07dc39b0f7d0176340867f0d0a261c0b6804f0d06261433b84fd09f213cc17482e70d621d5c02e88e112961f4422c826101f603e405a80b9014e25a43d280310066217c49382a9030a22a41cb835103ea10b21cbc3030bd50aa633b82e705c60b7c12481c703eb170428f861082bf10940af40c589f20ba41718105018a034c005405d8cfe1a0c34289850d6201744a587d082bf0e5c00540c9809e26f202ec25d02da116405b80f8809f1a0433f8685130e1a0c4c2804712961f440b7845904c2013c470840f0e4e103c02e867f0d0a07d4416894b0fa205bc3c084f305d20b7c0648149020e00ec70d877b0016242c3b5811705521a644be86c30982057a064c40f0d0219fc34289870d06261402788e10b8a01743c086b700160324514477b8d0219fc34289870d06261402788e10b8a0a3402e87810cee00ec70d800b1216045c4be849f0c4a193235bc6810cfe1a143fc8986881f1a1433f894b0fa207d441680ed12e61a044c3804f11c20174531878109f213ac35984490166002c01c803b081e395a2f5c56700c1103e09980b701be27f40a789da809f017433f868503ea20b45318683130a252c3e8826108b2011c34089870f0213e427984eb05d20b7c207804f0d661e6471685b30bd6002c01c803b0ef6052440484a50526230405c89690d6e03b4075897300d6) (q (ReplayFast.packedGroup 6 0x34418d40378a3214440af803703a50c6e0be8a4c860f1a0433f804f058f15944a8415f8a2e057c18340378d0219fc3418989009e0b9c1718e291cba24b43eb81c7006d074e0e986810d0602cc28885170cfe26243c1804f09fa13e400582c7069624b42908a72858f141c0e986810cfe1e0c06d82e30d0607f405984010a2e141417484f909e613ac04c803d1b1e00ec0808a1f1062126c3eb80eb0c6e084c47b41d38a22145c06d86810cfe1a0c4c4804f09fa13e4279842912d604342908351125904365048a8508122a9a06dc6810cfe1a0c4c48783009e13f427c84f310ea074c06d82c70a0a141c28b8511021a0e541a5800d007a24b40058521015a37c45488aa7144a10d44bb42c783a6036c340867f0f0613f427c82c7069e24b42f18425002a0c6a163c1d301b619fc34088750f061a0c27c84f309d636040fa8425002a25ac2ec85af0b5a11144bb82c713020fa453842c7892a12641b38e7283a70b1c43a84fd09e6074c212839a83a70b1c341868105ce0b7c0fe824703a50b1e43a86810cfe1e0c00680591b9d04de0b8807f0992026c34d86a10eee1d0c36186bd02c20b1c09b42fb809e1a0433f84fd09f20b9c17181c7069e219409ec8eb1259036e43a8099001a011c17d803d00ae036c1b483c9027a29ca1e4c5191b950da643a86850d0613f427985110a760d0c1ca413d8d0219fc3418989009e0b9c1718523038e219206dc04f0cfe036c43a80b50b82013c341867f09fa13cc0b684a5052604f435d85630d220e54456870b05ea10946f7889885f70bbc04c80cf801a373a051c03b1ce9026604c80d505de028c06782fb0a2e1a0c34085b3015e1764188800a86c7013c340867f0ac60124405430781aa0bee27e82a989e60e6a0fac5170da9034e340867f11a6034c4bb4167815236f2078c71d0d7d034e0788a2a819f0b7c16b80d3050a0bbc27e84f30b5e033c08685570731043627e84f3021a143a067c0d51c5a033a0afc2e705be14640ee410d8a2e0e6a07dc2ef0a1d034e06984f305be028c17786810cfe13f41738e2d0b66074c07d86370aae07d207dc2df05ce38b40e984f309d61264420800b01aa13f4279839b06261b52069c4f305be0ba40a5867f09d60b5c0af8a3101a6241c07d87e881a70b7c1738e2d03a613cc174814b009e1a0433f80d31302158c45140d38d0219fc08680d31015057e340867f0b5e18e207dc10b02ca205a069c62514f9028e17382df03b2028c02080d2814717ac17382d70132034c06a836706c60da46db81ef09e60b7c174814b009e1a0433f80a31016036e2b187e281470ba40b384fd05ce028c02786810cfe036c2b187a9118e258c02480811371036e027867f112621b440888a30af2042c51d40d389fa13cc0fa40cf85ce0b7c0ee409985ce0b7c0ec405d8bd6002a027c0d3009e017407d89d480bb0264027867f0d0a01744048e3305be13cc174814d0d021e0434180d7019e057c0fe40cf8cfe1a1402e880905be013c27982e9029a035c06780991c661e0427e80db1c2e0e6206bc6830d02035c06c81fc81f7026433f868509fa0b9c174804f014e1e9406984f305be0174404814d1366025c4fa80fb002a0e6a07dc67f0d0a0ba402784f305be0174404814b007e38cc20740998cfe1a1427e82e705d2013c05387a501a613cc16f805d1012052c719814d0f0221d44d989d5012e27d404c803f10be00c43e880cd0015034e16f804f09e60ba433f868500ba20240a68681130e1a0c4c285c30b8a39b204cc67f0d0a13f417382e9009e029c3d280d505be13cc02e8809029a21d434089870d06261407d88e10b8a26cc4ea809713ea13cc02782df05d219fc342805d1012052c01f814d1c661e0417380d280bb013c340867f0d0a261c341898509fa0ba417382e305be0b5c02e80a71bd21e943e8809900c2012c4cc80f5006226ec42f887513aa1714470881f01f70b9c16f8e5a813313cc04c804f09fa0e62064ca35070226fa04cc0c90d0a19fc04c897d0926210407d423583b2035207dc6850cfe032408380fb12d20b9c16b82df05c637a404c897d091e010c3c0868309f213cc11a8507055220ec29d800b038e004c00b842885531a1433f80c9020e03ec4b484fd05ce0ba402780a70f4a02644be848f00861e0419682a9133226b402583ef00161bfc1858687134a1b9c17d42a98d0a19fc064810701f625a411a8683130a0b9c16b82df05c601746f487d104c2116404c897d091e010c3408987052612940b687810cee13e427580f502721ae434787570552147c308860f0b8a17944708449042e39a2154c4fd09f20d44185800a81f719fc3418685130a0b9c16b82df05c637a43e8826108b213f4174804f014e1e943408987052612940b6867709f2170c05c80fb02721a3c35d86b10eae1a4407e86110e1600cc28f8411124e0bd41a842358cfe1a1406480430f02002c202867f0d0a0b9c16b82df05c637a43e884fd05d2013c05387a5019202644be848f02a6249c0198999135a012c1f787bf0dfe0aa434389a50dce0c0210dc4f909d60c9c22341538d061a0427e84f909e60c2c1a88429084e037428885da8133032402186810cfe1a144c3829302661a0c4c2867709f213ac17482e705c60b7c16b846f0132138425e84c109762574416897302d20ed4223844d0162) (ReplayFast.packedGroup 6 0x2943d48095002601a44d780970686011c340867f0f0613f4279805d0736202c0258950812f1a143418e64812b1a0433f82e909fa0b9c04a80a50f510256340867f05d213e417181050fae025c0078095133a00c4432812d102a359c4ff412d806e1a0433f868313120b9c171877d01b71acc0e240d58b6e35aa04ac6810cfe011c06a892d05d20b8c27c81050fae025403480370d06262402784f306d2202c05c896b085a0d0c183831a81ab19fc34082e905c613e408287d7006e1a0c4c4804f006602744d981f71339025e33f868105d20b8c27c81050fae05ec01b804f09e60b7c0a68137101602e405b896b11c610b428d80970092012c4578951030a0c0c4328e490279025e17a86810cfe1a0c4c4804f05c60b5c4cc809d006224b4432830313820352034c1d30cfe1a0427e82e705d202943d486850d06025c17d851301b601a429d40db85ce0b5c33f868109fa0ba405287a909d60f140f7808080d31a1433f868109fa0b9c17480a50f52025c17d81d30a261a0c06d853d0a3e01a402783d303fe262433b84f909d615c46ff85a103421d0447b874304b61c243ae812d12d6115430785e5089a234a06dc1d30cfe1a0427e82e705d202943d482fb0a261a1434182e3038214f204bc67f0d0213f417382e9014a1ea427c82d7012e0d3c40a81f103d637fa04bc0690cfe1a0427e82e705d202943d486831312013c496852101b627c44d7809713a5036e0e9851b01b5074e034867f0d0213f4342868309f20d340e9892d1cca178a0e9c4fd0d0219fc279839b111a254209bc9bb133a025c4ed40698d0219fc17484eb05ae01a40b4883080d31a0433f878303a60034034803d1b9d01a60e980b50d0219fc034880b008e013c27e82e705d202943d483d303fe1a1427984eb0782258c03f813713d6041c08581091302243424d89e9074218cc2c889f283a71a0433f80691016011c27e82e705d202943d486831312013c27c84eb05c604143eb81d3058e0bd404e892d069e0cf40188865060e276c501807f12c600ac1e089ff102a36b219ec67f0d0213f417382e9014a1ea4034880b058e13e402786831312011c17181050fae0bd404e892d069e144c0e98685133a0c1c29e409d88b20f4c0ff81710a4200cc04e833d0d4a1b9437a42c78cfe1a0417482e309f204143eb803709fa13cc1a6842d125a25ac01980b91339074e01b86810cfe13f427c8011001e0d341448e55125901a6340867f0f060d8c163800b00d2019c0e943638d0219fc1b1892d09fa0b9c17480a50f5202ac01b86810cfe0ba427c84f309d60b8c16f810502921f5c0588117006610ac2238981135a25ac1f4897686c71a0433f878309fa13e41a68011058e0d8c00542c78cfe1a04027805500ae0b1c4574363815613e427e834d002219fc34082e90f0613cc16f836286d31a0433f878305d213cc16f80b506c7052401d8e38860f02d401b86810cfe0b8c16f880b017202dc4b588e3060609240c28078854f011c340867f0d06262401b878300ba202c1b1804b115e25440c2830311c60a9c4b585c71419017617484f305be38cc02e814a854f039471980e883ef00dc340867f09f213cc17a840d03ed07c627e84eb05ce0b5c0f84289806e1a0433f8683131213e427982e305be092421688e30b8e25aa143c5b90bf907de216896a83e30f140f880818d0219fc4b1804f118e15e4340867f12c61a144638597010227ca0aac71d0d45054e0ff83d30135036e3418306806f0da427e84f9082200dc1a68099861638c201bc41106d21a0433f86831312170417482e301b613e408287d704c2055428f867708b218443ac875b0dba1c5c0b78037009e0b9c04c83431c92003c34e81c10b661acc2ec8153078e034c47b82130342243446381f7054e0b3414482871016019c45743c7809e1a0433f867706460fcc4b18981078e12f427184a1093a202c034895088230da4340867f0d0626242e082e905c6036c27c81050fae09840aa851f0cee116430887590eb61c5c0b780370f06013c27982df082202641a184bb0646258c1e385b30bb210a41f983f51302002c25e803b09c60524250880a8977055420883690686026433f868101b613e401b87830d0613f427984eb1c3e16cc2ec850f085202cc0058403007a00ec01c849b0aa60f0a208c3690d0219fc34184f9006e13f41a68d7d0b66176418188ed12a1103e341867f0bf90f262d685fc86d31a0c0aa8037060f1a1429d415581b61a0433f86831312013c17484f905c604143eb83070d0219fc17480db05be13cc0aa814d029200ec3c18e291c710d9e3d4831b8da621920aac67f0d02036c3418989009e0ba427e84f905c6055408283510fae0c1e496852106d1074e18388ae82bf0ba427c82e303a5055633f868101b60554496804f0d0219fc34189890a42282417484f905c604144d783670fad055633f868102be238c40580db0d06262402782e909fa13e41718105069e1f5c04c80110636055470388650a460da650489af06cf03d4512431b83ea00dc06d86830d0219fc27984eb06060e444b585d9017216bc5038a13140a125423a898083a704143eb415f806e1a0c340822f0b66176a01bc6810cfe146401b8703115d00de33f8681006e175c47185190a22145c340867f0d06262427e84f905ce0b8c0e3835110ca)))) (q (q (ReplayFast.packedGroup 6 0x58206cc06701b1038e33f80e2812f0bcc04b4699802e1a62019c2f100651b7614b8e0282a705c40a946d585da379a368c2f311e91b0e1768e108d7f05d471045a9827a3722053c179014d02960bc80a4829305d40a4431985da0c620a3c175028d05160ba8144829705d40a5437185e20dc20b4c17302d105960b981648b4f1a142d445a58d0a169a201c6850b490c5e1768316863b0bb418e43ff85e60ffa1fec2f307f90c56176831486530bbc194432785de0c9a200c2f308010dd6179840286db0bc41b6417785e20dd2080c17702010dbe178836e86e70bc41b946558d02195230ec6830c3919d633f86748c371a0c30d46198d06186230bc6830c2d19ce33f86728ce319fc338466f8cfe19ba329c6810ca519463408650896f0a8425b46b9865a14a235bc2cd09c637e437146b5859a1b94371432b85de0ef419546b188661abe23a835d0d4b1c041f846a38a06356c39d46a1804227e234dc4f309fa0e544f589e706f6040a185c54d06151a56217834c8d2300a401289dc8c4b1a0c33f84f909d61892347c54f1af51a2631a846f1af51a1e3218ab28c4f368c12446258b72357a174c2e909fa0b9c052433d8d0a0cf431285270a462452312c6850d06256429289168c23123c1ba46098d0219fc24686348bd71cf43a8433d8d0a1a0c19e4493892618d22bcc6830af116863108abe8af7148c55b457986d2138642c8521108d1326538843314d5131632180308983153c6b444bd897a394451b44bd88f211d451a44bb9582181c55f44a189e613ac24d80b1092911365338027145910e63428681009e25ec3118904882311bc1f8440f8b8621521f4c74f0e750f162a6865907890f3e2b08060878f0cb40d48542878b18a43448766819b397417484f305be03321cbc47906990da63428683124225e4293885686cf258445c857712b10d8e21485d885531a14341868105510c6e17382e305be0b5c0158a5481a31a0c33f804f01a20c6c292892a829b18a46ea83f0819b03340a6434d9b320fc219ec85110a61484421431b8d0619fc0688862861719642c043078eca1ce217dcabd155a07d454542c78e56140a154c98310ba149c49242a78c4e189401842899ab2295211ac37b146507de434857510cd07c6310887a83a723e42b188fa838b21e431188a082bf0e044ec413d8af615e402741378d0a19fc41288210aee204a096c5511ae904164a289410ac62212081c0610d0a1a0449780fd8aea22042b1893281f3363c3428681116e20844ad807d0f36014c028892f0ace223a079c60714f1036606c82a1017503a62a7857f06b21bf439f40e389a219d2069c3dd0952140205dc1750299025e2dc80b308050256074800301c501a627284e90731017622e84d507ae140201bc5b105e602b420f8400806700f41b7403180d200dc019803100721a0433f87831b9d00de340867f006600c401c878300ba202c01b800a80bb0b7c33f868109e60ba4019803100721e0c71d40338066003c00680ba806f00cc01b86810cfe13e4279842d12d6017405c815e80d30b9c16f823509fa0aa4019c031006601a401c804109fa13cc17382df072d00ce01b86810cfe1a0c4c482e909fa13e427982e705c60b7c0088017002a05340538249020a202c3d488e30fae02dc506899d0b8e00cc4b5830b125901a6340867f0f06002c055806900bb00dc340867f0d06262417484f905c6283408287d700ba25ac2e388e3042a0a2c47b89fb01d620c2034c6810cfe0ba427c84f305c60b7c05a81050fae01744b580b910160da40a6405d806e13e427980b30855012e3428683068639c2018c9e505d213e417181030cfe1a0427e82e705d201a40798095014a1ea41a1804b09f213ac17182d70fae025c02e803110ca07043598169089220c4069807d11ee068446340978d0219fc3eb867f0d0213f417382e900d203cc05287a909d60b8c16b8169106201f403f88c712c60c8c4bb809701da034c4cf88f7006209640d08864817700dc340867f05d213e427982e305be09240828289085a238c3eb8a0d017625aa04ac6810cfe0ba427c82e3012a012c340867f0d06262402782e909fa0b9c17180a5038e0d9a079c0f3009e1a0433f8683131224b429089af009e1a0433f892d079e1a0c4c4845700d20c7c290833b0de61c743af804b006e1a1433b82e305be14ec28980f904920a2442788e281f31a0c34280690a76144c340867f0f060ca4027892d079e262422b831f0a420cec37887430d6a00dc17484f909d60b8c16b80b502d220c40b5805d088226cc08189b50fae182407e40f38d0219fc49682e909fa13e417382e3014a1ea4019809582061f5a040c9f513e2181c4fb404b809619fc34084fd05ce0ba405287a902e2025405a8069063e13e427582e305ae040c0b487d7106200cc018892d10ca03cc1918963010201fc4ee80eb11ee06840f540f38d0219fc341898908b2098401b82e305ae25dc07684c5145203e435787770e1a10e42f2860711a6289447b881504b1012e340867f0d06262417484f905c6040c3eb845904c2012a04bc5b7081d01764d2803713661a0433f84f909e626b4213840712d5012e027867f0d0213f417382e9014a1ea41e981ff012a004c05a8683131203cc737804b0a3e148429188e5125a0a9c432404b8cfe1a0427e82e705d2) (q (ReplayFast.packedGroup 6 0xddc6e6872081031a04341868513060cb427582e705c60b5c0e38e2d064e0ef42c6816905d2020445f882b00fa1e8a06dc2e705c6036a44fc22f0b5a176a2e5c5cb0a42158c3218561115a188453c861f0d0613f427984eb05ce0b7c71681d5113e22241ca81f5092922b6341867f05ce0b7c45681d51c5a29e23b6c76d064d172e53685210c3e0cb428f86830d0213f427984eb0a4a36f42b2894d072a27ec2e5849512fe1bd623a8a708b97101427e84f30d021a0c4a683950aa207d439086f50b9629e26dec5510a3e36f4423c8470add36f61bb837b14d236b60ab83189b431bd43904d81830a07520abc2e705c6055a4fdc2ed13f535f627c84eb0b7635e62da84489ae7359c52c4d6b94d20cd44d14525865a1a0c34082a90a4a1484430491d8462060248dcd9707dd21163428683123a2114291891a9ad322f451649bf937e29aa6afc4f309d60fcc24a4d5b9c6a0be264cce4f18e727945f5c02114392f6e125822f04512d2e31b86350506125a589c607154120de3428681106e148c453430b8d460c2a577c4f909d602cc22449e793ce29da574c6850cfe0b9c16b81ed03d60ee42c845ef8c0e17ba304c5bb0c112a462a6850294c70ed45314a7f8d0a19fc1d9859094cf0cb471b4a6393e600845134a6186ee0bf238ec71d0ae5295e3598a5e948313e427983f3084d28f60d481ad0346297a51dc40707d528e644683ea946f02cc1ba4a3386fa1dba512ca9d074e27c2511c003031e08aa50fc53b14e5285e2028a159c6a0bfa4fec9fd0be522f600d89b686cf22f434286830cfe0d9a507ca23004e296a501c475069927fe2ba88be93fb17ac6c349fb85ce0b8c34c81c693f32a9c2038ab293ef27dc5558409141927de203840d140d205640a83508bf317e44e849eb955a196455749e985ce0b8c16f82d71b8a29524f3ca7d0cb229ea4edcab70cb22ad22b9c5730a05274627c84eb0b7e11224e7c7230e1214ba4e0c03f02c926fe00f89a283ef1a1433f81f6918b18846bd48bd827a1a14341867f117a15d446249bd953a2a3c1978a8093732a64546832f156d22ce2ba88b290db068c53041f7937207dc43649b9827a1a1433f888f0aee224a4d6c1af1345267e2c78674933b09a430d4989894e126a4c3c0170631261615081d8930306fc0d2497d903a04243fb49778b36211c2b64973803a009c576496b8b761244058840092d3181c295496381260234102c205014d23de00e88f692c308540c9475783be1d5a4aec6f906b125460558bea928b19347258e0c927310142378400925b06ec0d2492b8482218a493c491016220ea11bc2f3046d245e0b28092922b0a7410082ea921b00740138af292170c9c22e844890d318fc31b84ab10d1241e4e889cf05d524161bd871291fb16bc2ea863c8b9b181c2e643df87be384a3bbc5bd04761dda106c20d0b4923ee057872e91f30cc458148f7804e2bba47ac4771af123b6013802b003a2bba472c3d9064d238e0dd81a28db30cd436c48e18df20d6a469c24304511ca623b8d610a061be43828728918f10bc70f48c188ba136422448b98dee22de6b68726915f003c6b248a987da2236196842f0651220630285d890af02cc116407990ae30ca03ac079000201d243dc5bb08020ffc21d848690f318f431b82bf01c521d60d0854290d30a7c32a486784d218621d6c3ad10cb0d141934863816608aa42fc01f161921661bd88309083210420044878902121c280485780362c4a429c0110631213e2b588478e6a1c82421c41b07fe2106001831c907716ec1ba48318a061d0e37687bf073a1d0a04fc09f00dd20b60df81a2904b35b417e482187421dba40fcc2b00362c2a40bc3d90b491c0638083ee902700a400f8ae88823104431c452d8b3614b2405c1e5101306f40d147f99932102c5ed47e988160fb23a7c4770e9d1f5e19f83268c770d0c19346398c76142c31c47d1835605fa3e4c34306511efe1bd876e8f5338d436c47a58a7e14ec139879b88be18623ccc2ed0a26143a3c1c3351601173e30385ce8f031c74281477d98e6006c5a5477b8c8215ba3bbc27d04551dc61bd84771ae91db61ce876e8e2f146c38b42a589720a9405d4767836e068a3b2c433086e30aa3b1c3d90422384a3adc37b08120c023acc1b302fd1d5e12581a68e5319ec1ae842f0e511d4623b832706520e74217874f86ba1c0433d47478e0a1b2a3a2c1e903451d0e1938741865a0bf239ec3bd064d1cee1968739873a0c9a389c4090e251cde0d481df03451cbe01d801105da002a396c6070e461d342f847118aa60bbc388472b865a0c9a394c39d1c3d1c9e1bd83008e3f16f414180af04551c7638283ec8e33366433d4717802e066a38ac70106b51c4e6d483ec8e2316bc6e946e587020d6236cc37b05f919f623b835c8cf711dc1f843858cf60e12061c2ed0185184602186108cf305b453f460f8cfa183a09dc16d027504e60b681388cc719e433146658cf21992330c6790cc1183633e860c813705c404d464d8cf61932360c6e50d811b1638e86c48d5b1b6435646ab8e221aaa387c7770e1d1c3639e87468d531cf4354470b8e9e1cda384c7650e5d1bd63b187448de71d8c39645038e52140a271c71f09c51bc638c84e28dcf1c5427146e18e26138a166c6e105991b7e36f82cc8dc70bb46b9416182d6) (ReplayFast.packedGroup 6 0x149c34282df03aa20d453e852505220ba408e804f09fa13ac16b8171078607b401c8839055e07cc4c580810a4a127c08e82ef0a42013c25f852708ae0cb43428677134635ac19b821b0d6e031413087b482e31a1433f82e705ae0ef42a981eb0b2503a608e8521009e020425f84570a4e0134196851f0d0a19dc27e84eb05ce0b8c16f832701d2071c0ea8525034620d424f8291049a0ba43c6804702e20f440fd86e709c61c6c72586970ef2193404d860700f619842b883c281d30474196832705de013427e84eb06ba03a41e1858d05ee143a074ca6d06ba04741968327077a077c1ce852114ee35ac4c3837701d10d7608e832d064e13f427583c907860d7400b8d6a879304740d1832d064e0e74026851f0d0a19fc2c985450aa62a944db83350ede2a341bb8dac86bb04740d3832d06520bbc040846f009a1a0433f8a7d0c721acc17dc2e705be2bbc109800b033600e40ec42f78d6616f42d984ba85d3290c0e689c681e703cc53d42ad89e60b7c01c803f0295097627e84eb0b1a021c1e1411d8a3e1a0c33f84f909d6047414785b50bfa097422381f50bc50976147867f023a16d434185fd09f213ac223811d051e16d4040846f055a0974164c0b308010ab654a80291451097608e867f0d060a3c2da85fd07ea0974510801b134d097627e84eb051e19fc340808108de04742da86350aa60efc2a285270a420cb428f832f066626a4342868105ce0b7c156825d06aa256c42885c50ace23546c0888e84bb1a14425892f1b5a0972156c4fd09e60ddc1cc8395004a208437189f2851f013454c8333136d0476290804f009a0cb428f811d13722b0406d821b0c0e179c2028d87157e365c0fa83ed155d04762de8681010211bc33f863514d614840278553023a179c30384fd09d60efc28f868509f2178c5368a7714f20e840fa844512a904766e08a9681b3028c21440818a420134196851f01b602041548d870e42140c6cb87350dfa15a41bb8dad04b603641ae839d064e178a06cc51f065a0aa41bb8dad0d0a1a044bd89bd15020bdc4b38329085e0fcc06c8a9a8103036c2938521065a147c04083770ace047411a425d87422a1a12dcaa506f62a3211aca6d02db0dec53440db8a9629b2040cd75009a2a94290832d09fa13cc06d8395043610140408aa103ea361c48d8a9a81031014341867f0c0e171455185b50bfe17f42178081153636641f540818d0a1a0433f83f3010218e206dc04d154a149c290832d0a3e1a1434186811282212c6c38dad1b2e26f45408329085e036454d85bb01aa0fcc2ec8b1315450366341868107d628ec2028dbf1541013619686850d061a0427e84f309d6187c2e5804f0a920134310864301b2036c0b683951282125411a8d75055a2a8211ac68509fa13cc1ca87211ada13ac4a08495009e1a0c33f840507ee357c2fe893b0bce0c04545416d843608d40b68d871b2e101417a81f504b610bc1f58d751535096e02786850d0619fc4b685e707920fbc17d42358c3e13cc275849503ea05b210dc4fd09e6382418a8011073105b66ba8aa081b71a1434184fd09e613ac4bc89470942126c1cc872f0729036602686430b960cb4342868306ee159c06c88a501b620fc18c40db85ce0b7c0ea8e2d05d1036602685cb009e188430f84f309d60b7c16b80d9020e126c142843881b3147c19685cb06ee01342b38527023a190c2a4804f0d061a0406c84c70cb621240b6837b01b6227c550416d809e231454040db8a3e0cb42e58377009a159c293811d009e036432d884902da190c2a486830d0213e4279837b071226f455089cd1c8e0bbc06a85ad007629242ec81670851036628f832d0b960ddc02685670a4e04740b6821b08ae0f2c32286770dce03646ec80da843726341bd898e82db08d451a411d8d0a0c6441f8dad1069036e279861f09d60cb42e5804f009a188432286470a4e036c24a86430a3e1a0c340811d06f626f455085b10bb2357c194411d89e613ac24a804f0d0a1a0c340867f15022a241c085b10bb204ec6af85fd0ffe179c42440db86ee147c3428579100236b409d838907022a0206cc04d0c8a115c33b83cb0e36149c1bb86430b96013c310861f065a147c34284f909e613ac06d80d9092a15e46d688490bce11244b640d98a4e01342b383770b96013c310832d0a3e1a1427982f3016205b408c811d0af222746d688490bce25b44e8840101b2002a0b6c52706ee013432185cb009e1884311861f065a147c34286830d0220f421c8dad1092179c48183f91abe176448082f71511036e3af8779009e187c27984eb0bca1834164825b04ba199c2b880db092a0bcc2db8dfc81b71a1421c88ef0103084c46d404d8a92172c027861f065a147c34286830d0219fc33b84f309d60aa44c1877f08ae020424a897b054e12fc25e87211212041c39a85690ad60ddc1e5849d1b5a036c2f2804d100e0444415821b050d01360b6828f009a277a10dc67709fa13ac0b582b10e361b843bc8df30cce05842b8807b0786086a06dc6850d0213ac0278683130613e442485e7089225c2040c6810d061a142e589830efe0cb415485490a3e036c040850f0b621c8439a856906ee36b4424860705d32a841bd8a888103142c34086850b961dfc287851f065a0aa406d861f0ab202042a4832d05ce0b8c2f181c7130e))) (q (ReplayFast.packedGroup 6 0x145428c851b14ee141c28286850d061a0433f81f915662a141bd8061089a10e455a8659156e18d424e8949128e0f1c2f38a411275127633f86810a0e141431a846f0a8e15d4249cd7106ad113627e80cf09e6378c03085150a8e1a1427583bf1c7a0d6449786fd0ae510e6283867f0d0617f421784fd019e13cc6f180610a36145454285190d0a13e406a8427154e27e438e893483f307e41a5c37b0a3629a20fcc59b009e13f406784f31bc6145428c851b0a8e141c34286830cfe19dc27c8289128e212c12f8527121e0d2c21c8993089a24d422a84a303f22af430685fd0ebe355c49784c7073e1c6a0fcc25f0cb2197c4bb829103f22512226ca89080a356a21cc6850d06251c27c84f30c0e0f1c2e184270e4203546b682f915150f1e3428683128e170c49a42898d0a1a0c3408949109a148c4a641c18d0a1a0c34082e705be25340e0894683f707ec43e41f18dda152c28141c18ac6075444440cf8a0a1a1433f80cf14fe164406cc3b90d2229aa067ca77051229c406785470a0a03642cd81c11ac21c2c2b4837703e20f1c28c8438878f14142a380cf038203642cd8d610e1615a41bb81f105120f1c21cc2e9007a0dcc23782a6878f1a0434284f909e6146c2138db312cd07c6249861f0ae210e20e0c49301b2187c2b884390b36013c3108547054d03662498a730a22127424980310cb213cc539851109f20a242898427019e151c342868101b22af4545840712ce1c842b2844c81b30a243128a730a0e19fc34185fd0a0a1acc06c81c115d2071601886850d0227fc45d41c18a2a1a1434182e705c60c8c0e0854281b316a41da89e8819f124c0e284c9098a124c14481c5009e166c018864303e2132403085070cfe1a0c06c85fd085e142427e84f30a261444544839b0e2600f40678a0c83e32a9c2888aaa838b0a2424981f1078e187c2a3850509e613ac2928aa70b3615b42b583770c86071455584990a32010c5258371073a358439083e91b0a15fc0bf81df14791496144849303e20f1c30f85470a0a13e427984eb05ce0b8c16f82d70a26144428a842715062aac52586430ade1c841bb83891b0a07144838e2503061264503822f001a04fc05480e6878f1c2c39241f181b207c42498547054e188442342a78a0e19fc34186950bf907c624985070cfe1a0c06c85fd085e151c2828377038a11bc1a641c58c3e1a0417382df05ae0dcc021803d050a07640e282a703e10366249861f0512141434082e705be0b5c1e38377099219644f580d906e6010c01e8285147e076423c81c481b3187c1e384c913d619642a3868109f213cc27582e705be126406c8abd0c86149428985151516109c20381d5112d14962a38ab50b36213a06cc5090d061a0427c84f30a2e14645458a510712391c4eb822f01b207f2264c04f0ac200c21e3c5470d0a1a0c25e86590062190c26285130a2214545448a4f0e4236146b6817f078e0bf2262c04f0b36151c3418681098a145c28c8a85149a1c846c28d6d03060c04117840503f9131602780310b361a1a25ec5470e4225dc39a8ab50ade14443218abc892719fc34085070a0a124c31a8a7c8927124c25e846f0512141c28286810cfe13cc27584990c6e29c42a38a7b0a4a1444539859b009e1c8c6c387091b2e0fc421784c5099114962a385250a8e1a14341868114f229cc2cd8607009e260c3918d871b3a1c246cb88dd12d214a41f882130bda36ea292c5130d15131619485e70d71124e25e846f0a8e0a242498aaf1582361c6cb83f1086e28b225ec46f0a8e0a2428386830cfe17f421784bd069a2aba25ec6830cfe141c2fe82890a0a13e427582d71ace124c22381650d662ba450c802113c60ed425dc0410125124e28385050d0219fc24943d1886e0d32144c5050c120f442b88288893b190c53c43d197d60f42222c043091e0dca1e8c445097612741e884450772279225dca270772277224ec4450a0a29fc531444d9ada0c02222c5051b6e1824144c2e705c60b7c16b843901aa1acc144443994ee279c1f5804f07ef14442cd8a7280bf017c05343eb94fa279c2628a7887a300a454943cd807a0e441b843c983aa01ba1e0c3770a961dba1aec4fd09e60b9c16f81d90732271c1c0810314ed0cde1d38a7686372aec06a8aa885ef0e044e341fb8d0a1a044878563122507ce00d8998838710cc3c041718d0a19fc27e84eb009a05c40e185530b220f04727831b14d5070e026808109fa13ac1df81f3038607ec147c3a114d507ee34286830b3625620f9c04d15260ccc4d841c3951e0ccc4d4419f8b7a1a0433f84f309d62d2a0b8c04d051d03162a58d60809b0cb402680c502e22a942a5876c82e32a941bb825b10a6057a08ec6830cfe0f32062c0c501b7154c6db83bd18e5031653b8a6d018a02041968329085e166c39c80db1ac21c8c6c386f907d21c246cb8e0b0a56077c0d481a3135a297c33d8a2f06b21efc1c08a6911f6271206dc54b0a8e2a7a062c0db0b7603a4040832d018a29dc17382e305be0b5c2cd87391ac21c8c1f487090e9a0ca4705852b085e077c0d485f10346067c52a40e985de376a062c0d514f5020606280e9023a0204026844d08de1a0433f8639141e05c406a82831ace28bc23b8a5e82e3359c5328e2d0c0e1f9a062c11d065a0c9c026852101d2147c17382e30386) (q (ReplayFast.packedGroup 6 0x1a14341868109fa13ac2a1803512be218446189290786021447587a6806b1a143418543035600c453b81250aee166c0b681f9019e142434084fd09e613ac01a8913123222c41ca8313061e0f0c04385170016030c48f8e790b8e232a01aca77024a166c4c881ab006215dc2ce816d067a0c7c06785470cee115c01a85dd1ac2127437c8ab706ae197423886f0806b1a0427e84f309d60ce419d82f5072a24cc45a884d0786021401a8796824b06ac0b6833d063e07e406785070d0a1a0c340867f09fa13cc275898312b621741e1825f00f604942f285fd0646150c49282a908ae2a74307875d0bba0c244a483950a2e0a9a184c3cb06f60ce2092c4fd019e13ac3408685035605b44ad83c30d06260c018833d03f229dc27981250a2e14441ca89491092179c4b884c51aae0dec1548a84824b01ec06786850d020b9c16f82a712920c2409280470702077452481cd114d0c2634086830d0a260c01880cf0a3a21242a185e7064625c2092c07b0d021a1442e8683130600c4289812506120c8c4b38971070e179c52881b31369049628980310a0e1414340867f05520ca44e989db0dc6049431a42a7819e1a1434084fd09e60e641ca8305061e011c28982a9070e259a0d5c16d067a07e453b80cf0a0e1a1434184fd09e60a9c1ca84c5061a14742a181ab009e0e941e78947125e0c8c49d85e714f50f3e0678547109219641cf825a874b1a14341867f09f213cc2fe80d50646109c4ac892f12a60dec2e18a8883570cb427e80cf09e60e5428386830cfe0b9c16f8561035617f419181d5020506ae2b1856109fa033c279839500c2151c1e781ab157e2a342b68a528357141c28286810cfe06aa1b4c49d13b50c3653b83f7061a13140b683a514ed0c360278511098a13f406784f3054e0e540b6833d14ee151c3428683061a276c1b483cf819e151c32c86211092124a186c04f0a2213f406784f3072a1a1427580d5092a0c345428ab706f618844a0430d89e6033c27580d5092a141c33f86830bfa013c27e83950a8e1a14186862106d32a3412d8526861b1a144ab832306d10a9e19e81f9019e1a1434185130a2e0c341538a49153a2a843218aa5079e2a8c303856f10b50f3e28280cf01aa067a153c30d009e145c0b6833d14ee0f3c15383a5157d0a9e2a386590c422af406a82a715550f3e53b816d0c8629f41d2c67f0d02141c282863508de1a3a1cfc67f0d02141c2828688861b145c289816d019e29dc2a385070a0a1a0433f859b0ac22a745598643156e06ae31a846f092505b619e8a77073a05b418681ab079e0c1419341ab861a05b428b851303560e7419e81f9074a387c193830506120fec20781250dc60e7c55989d307020f1a207c5070a0a1a14340867f05ce0b7c31a840f06aa159c0ea889c881f013c34283c70b4225021cfc6850e061b8c1cf82e90702221a1fdc6851096159c3818834874b0c340b685170a2629dc0d583a7073a0cf40fc86850d0627844f889f5064e0c24207899a861b05b428b851314ee06ac1d3813d073a0cf40fc86850d020b9c16b8031038a15d442e8e1f064e0c1418683091292259c1c0835512f60e1c0928e01073e00e40f7439f938606cc4cc4125819e141c28286810cfe13cc27583fb0942125c0928636870f1a043418685130627c455989d30dc6171c73c88de82db05b427e839d067a13e41a8832683630594046416d89fa033c279839503560cf40fc8a770d0a1a0c28f85110a860cb40b683cf073e0e941ce854705ce0b8c16f82d703621ea452241b189fa033c27983950a8e1a1422a8387109621541bd81b088ab1ea428385050d0219fc5448643151a387c5208634870f1a1417382df070e24d42b381d511290e1e34286830cee128c0d8837b128e0f1c12f8455132623220d8ca89078e17242b38e4682db1a1434080310aea05b44a441ab94ee0e7419e81f9019e142428385050d0a1a0c340867f09fa13cc275898f149214940188575098e260c42e8327065a15bc1ca8a8112920e244e681b1153a144455089a90356296c0d2838312ce171c203840d11be2a6c5028e790146084c200863709350e0e0678a8114ee151c50b41b18d0a1a0427e80cf09e60e544a48383070e1a0c4c1825f0a8e147c0d8851d0af210142eb82ff11be1ba40be870b0ad515e62e086810d061a144c180310cee259c0fe8455045e1c6c271875f0c1a197c72381cb0d6915be0678513153a06cc4d44525819e07e4524839d067a29dc34286830a4a144c28b8a9d1542166c19383091352103e0d9840f10b5149653b80cf09fa13cc1ca8525079f15d41e74525819e07e45248a8114ee151c34286830a4a2a8428e8543065a38dc2b3856d858e1c843468d6d0306172417f452594ee033c54084fd09e60e541ce85470d0a1a0c2888a9d0a4a159c293c84b128e149c71b4525819e2a040fc8a49067a29dc2a386830d021c847238d6d045e07f4202872b05fd0cf60678a77067a0a3e1478a6c867b07e416f82e703aa033c27e84eb077e29dc342868109e60cf4448895b0b3615942928932867b07e416f82e703aa033c27e84eb077e29dc279856d0ace040c1ca83050a260cf4539456d83f20b7c17381d5019e13f427583bf14ee1a14279888f0b3615840818525872a144c53941f983f213160678a6c83f313f406784f31bc6) (ReplayFast.packedGroup 6 0xc42b180d10cfe19dc063806300b21ec43d787bb02d60a4c252813b00ca1af40788dd90f0a1a4c3b981ff07a6054c326815902b60b3430586e680b3008402c407f8fc601943c4406b894a128c3f683030ff9016603180c709fa13cc0308399008e013c01885630cfe016440887d900ca0a4c252878b0276054c34986bc80b31164130816f09fa13cc0308399008e013c0188a6d0a9619dc07580ed00d6014c02c806500fe07fc1e981530d3e1a4c6fb80cb13fa1832065c64b0c921b7c0ae86f080ff116413084fd09e601841ca83990022011c0188a6d0a9626fc177867f0f3e1e242fc8293094a002c09d8aef0d76179406a8df70c1a097c2e1878080a713f42798061072a0e640088047009e00c42b180d1137e0bbc33f84f90fc6226c14984a502761af407886930ee6054c32687910b82170c2e28053113221cc00583f5019610aa031c4fd09e601841ca82f50732011c02780310ac626fc01a86830d0219fc02b806d00c620443dd879101d603b404e806b113621fc2fc832306061764449808d113201fc2e189f4818f13f42798061072a0e640088047009e00c42b189bf05de19fc33b82df020e0a1c0a48057096e018c40887bb0f22002c0b5814f02a209840ff8153018e0554439828d05990a1e27e84f300c20e5402780d1137e00d414381f5051e0a9c303859b157e2ae42dd80e8854f26fc27e84f300c20e540258a72851f26fc06a83e709fa13cc03083950096013c068803515822ad42dd859b01d20c6a143c1070062034427984eb092e0a9c14385c3051e29b427e84f300c20e542a589bf0cfe1d4423b830312c90a9e536854b137e13e427585e50892387c1ce82a7055310dc3a742a781a2097c2de8aae850f13cc08384eb092e00c40688a6d0cfe0a1c23b828f955a097c2da8aae850f200c3e5826108b20e1212fc9bf09fa13cc03083950096013c0688035155e2a9c074859b15510436340867f09220a0c31c406189920182044c6850d02022444288a10ac22272044c1c90d0a1a046ae808881a303444df804b021a29a20bec6e9073a2572086c0d114da00d434286830a760cb42a887a881a304340688a73006a05c453685510d061a0453c81f50b621764534840506f6356a096c017032d04364df80d101aa29cc01a817114da1544341868105ce0b7c3218a7b0c0e24a43918d870e121c3429785cd035208bc0868195033238a40ec410d8d061a0417382df03aa290c0be88aa81a304b40688aa704be29b423a8551137e00d40fc8d9b021a0ddc1bd84050daa2a12086caa7137e29b401a81f91b360ddc202831d0219097e4df8a6d1c5200440068329150a2824217890481a30344536855114e211d44df8a6d006a366c20281f906ee0dec18e8a6883f3358437c8d871b2e097c1ab40d1806a05c409684f30c3e13ac24a8a6d09fa0b9c1718011001e07e40688395038e11d43108287051104b6536828f054e13f4279839914da154409680730702366c01a84051c621b544ea840b13750a9e2a882e705c60b7c16b8d91120d0a3e37a8a6c850f0dec541425f873a367c70f41f98d0a1a0c17382e31c52003c4918921038e148c27041ab885e370c70f419194da0dec1c08a850dc6274a0c5c0350b6a03a20c3c6830cfe0a1a092c6a31c1504160568dd681a30b9c1718e29038e0342081c1cb128d033e2b18934806b141401a82e705c60b7c16b8d6719322952061c10b101902263428681020901ce17382e305be0b5c1c0837b139100d627e84f9006a01cc29a80890a360d42044c073006a14d40c84073819e29b453b80c30a2a0b7c17381d509fa033c2798513072a14440c5837b02060c9c53c837b0a2a0b7c17381d509fa033c2798513072a152c09284fd019e13ac1e184f30a260e54030851505be0b9c0ea80350a0e1a0c340867f05ae0ba401c81870aee072c2b18dc703da022404281a1103a01d403985ff11d203342f487c701d628aa081c4fd09d60efc14781028317030c2898a68830f13f406784f30a260e5428a85110a121a1434082e305be05b44a48627078d04960308685110e15d43b740c3824a14640614125806a033c27e84f30186146c6f1818b024a2ac45598a8506f61134030816d08720da2092c0350186062c27e80cf09e6378c0c3851b024a06ac543837b02da072c29081fa83971a0c340894d0ac622220d5c125006a030c0c584fd019e13cc6f1859b069605b634286830d0225244a385c5119d049627e80cf09e6030c6f1851b15721a1454489b30b360dec19a890e8187064401a408788ee0fba01ac6850d0629dc092859b006a150c5394035824a00d42b28a77035600c42cd816d03f2021c539837b0a26291c4d2837b0a8e0b1c1cf868d151a1f4432c8a590d662a2a043c32d024a00d42b28a770356166c0b6833d03f2033c2a385070d061a045248a9d0a2614445408aa10706140c16386ed0d1a0bfc0c18e25080e171c5028a9b12be0c8c368403594ee04942cd80cf0a8e1a143418035153a144c2a18a67150100d653b81ab006204942bb859b0b3e05b419e81f9019e141c34186810cfe19dc27e84eb006a021c49988b5109a25341e183230112097c2fe893f103a179c22884c302d60ac4528860f0eaa1d843ba86b50cc6072c25e4087819e13f42798305072900d60d5803114ee04942bb816d019e))))) (q (q (q (ReplayFast.packedGroup 6 0x13f427583c313de27cc6eb869a80e71a040a780f90ac6208a032c049137e0bbc340867f00da18e400584f305be0454032406d937e0bbc27984eb05be002c08b8149015a125a033c9bf05de002c08384f305be0196055814880b3297c1548a648093034445e404781a21a0433f84eb05ae05940238111022618e453e4047808e13ac16b816502d200fc4df82ef0092012c031809d00161b8c41f8157002e0ba402c8681111620dc0c8404980ce011c27582d702ca05a401f80d10d0213f427c84f305c60e54024806b015202c404e8101142610a412d87c7017224da024c4fd09e60e5402384eb05ae05940b4803f01a21a0427c82e30092096c0368101142601943e3406d81a226fc1778681001a059c05d89d914a60734445404989fa13cc1ca804709d60b5c0b28169007e26fc1778a6d0d0201240068167017601cc174888a809313e4171810109fa13cc1ca804709d60b5c0b280350d0a1a0c34082e700da1f1c04c800f014e1e5c05b88d1031e0624445853d051201244e940b7806a1a0427c84f3045e02dc34e8a0d085a171c49b40998e3e01fe01a86830d0213e427982e305be09242d7810d06c501b627c82e3020229b4342868105ce0b7c1bd80731402003c4d280f50f9e15940ea87b880cf011c27582d702ca26fc1778a6d0d0213f427c84f305c6019c1ca87f706f601cc051810114021eb407a89a480cf011c27582d702ca05a401f828b0d0a1a0440389bf05de002c02c883f0fee15943f0404789d60b5c0b28169007e1a14023828d05220a4c145806d00d6019c02c807f107e1f742b087de80ff034417382df00fe096c3ee87e5031e075203fc0350d061a0427c84f30b5e176c2ec80dd0179011e27582d702ca05a401f8053137e00d4341868109f213cc1718047051601ac02c806d00ce01fc2d785db0bb203740808099017b043421440998d0a13f4173804b107e00440ab8017014e0ba43ed87870fbe1b4c3d5407f8b8203444df8a6d006a01fc05e804b0022026455b815f02e21faa05ec10701a21a1427c84f304b62a343fa87f30ac612fc24f87dd0c9a1dac387847d07ce02ec509842908121fba05dc9bf05de0b9c16f800d02ce077203fc0d1137e00d4341868109e613ac24a80d503ea16c4560825b0bb2179c6af87f080cf13ac16b816902ca00fc035805901a21a14340867f09e60b7c06680d70222044c05d86390dc6019c509825b136e03d43e185630f6d01b627582d702ca1a0433f806300da0444089863880db018c27582d702d20a2c0b2803f00d6016417182df00da10142e1896b017a27dc5448017049201fa05ec9bf05de29b417382df001a059c00a807303ba275452781cd0fb901b6536868505ce0b7c03680bd001a005403981dd0fea158c3ee40bd94da01b417182df04921c7a02cc4fd09e601641cc406d801e005c6c580730fdd018e0688a7c808f0b5c17382e305be37a425284eb05ae05940838169007e034453680350d0a1a0c27e84f305ce0b7c023839900c6170c326877301e204e409d80b9017a0e043e187bd0ac61edc0ee8185031e01ac29e87b3013a15ea031c4eb05ae05940b4807b007e011c03184fd09e60e64536803509f201b406580cf002e1a74039842d119a1b6c3e040cf806a0b9c16f81d90335032e03684eb05ae05940b4807b007e011c03184fd09e60e6407580cb031e033a087c4370f0103ae252810701a226fc17780350d0a1a0c27e84f909e6276409d809d01e2002c3b980170312193429e85c106a2274c21681711089032e53680350d0a1a0c27e84f9070203ac00b8189019614f4504835102e207ea075c4eb05ae05940b4803f019f26fc177828b0015032e5368381045e152c4df80350d0a1a0c27e84f9002e062429e8351064e0e741ac86f70d4e35b405f80f50602269204ec6810cfe048408f863880db13ac16b816502d201ec01f804700c613f42798399094a041c02980d114da0b9c16f81dd00da19343b587730dae03c409c813b0702027414182e910ee0aac13c409d94da0e040688a53039a01943db407f81a200d4341868100fe176c2d788bc80ff034438f8abe80db1a1417182df0b821714124806d10e2159c467406d8ac2158c437406389fa13cc1cc84a50266041c06889bf05de29b417382df016a059c09c81dd0d7a03c434987730c9a170c2e2806300da383c00a80a700e61e4c0b6886f0092054a036c9bf05de368a031c4fd09e60e6453680350d0a1b5403980cf1105011e25284eb05ae059408380d1137e0bbc023813b01e21dcc32685c10b86171405184eb05ae05940b4803f0d0a13e427982e305be018c145806b0022003c2168249119a158446b406b9c0226fa032c0f5136d018e14584fd09e60166371839480a713ac16b8031129601640b4816500c60a4c029406389fa13cc0308399018e01ec1ca82f50022011c02780310ac603444df82ef14da1a0433f867700ca01b43d7806300fe05bc22c8121023e02c41e9809d02a6200c31c806b0d2e2abc23984e280cb19fc3f1810f0dc5014e27e84f300c20e64063810700f60e5400880470062013c06889bf0266129409d86bd01e21a4c3b981530c9a17042e180cb00ca020c4638052819719fc27c84f30f3a08dc21540c789fa13cc0308399137e0bbc05140639cc21f8a02cc4fd09e601841cc8047009e) (q (ReplayFast.packedGroup 6 0x2cc0ea81d90dc62052025c42f008e011406889bf0d0a1a0c27c82e3009a114c218805901aa2124560804b00a62ad46ee859b0f990166557805915590136068842f009a26fc70f80470992130c536837f07020de402286830d0219dc27e84eb0e361bc43bc86930cc2198c2b882cb05620abc1e1807b013601b42b088c3010a1e9a036c6850d0620a404187a080cf166c2948e0b07d21cc2026c99700b22652023c049008e014c02640598d0619fc6fd4053937e00d42dd80e914ed01360238a770092154c0cf4047809a29b42a5804700a60d6437c80c514d9011e27e84f3009a0e540238399009201943718055001e011434286831052016402b80450d0a1a0c27c82e312de03b46ee87cc80af1a0c340867f09f213cc2758d7d00ae125c2248639043e17fa02bc00700ad01962b8804509fa13ac17382d7078607bc1b34059809e1a0c023804909fa13cc0268399072a0154342804510520ac4265800f01a226fc1778a6d09f213ac1718107046e028c08087cd01da25bc22485e50cc61de43628161074e0f0202ac4eb05ae05a40b2809d0dc5014e27c82e309fa13cc1ca89bf008a37741ce804b07321a0c33f84eb05ae166c2ba8a25135e00c43ea803901ea158c50486cf018e06c2026c0450d0a1a0c030894700a624c42ba804900a636e44df8e1f0d06011427c82e3006a01346ee87c5008e1a144a381cb05ce0b7c0ec800f063a0bbc4d880f51416028c20e80651ac6250a029c683008a13e417189bf006a01346ee87c5008e261c342894703960b9c16f804903b213ac16b8067064624f4076881b013a0592026ca69008a1a143418947009201844df8a6d006a0154029853b1222013404c8ab080ab152c2ba87be80a701843428683128e0cb4536854b05fa1ba437686f90ae60d641ce8db914ed011e0688a7d008a011c27e84f300a60e544df80350d0619fc27c84eb00aa0ca4193821b00ce0fd422485b50bfe02bc340867f00ca0162033c4fd09d601b202ac2e3137e13f42798053072a012c17381c705be011402381d500220154191807f015e001c6dc84eb05ce0b5c0b28067012607b43598aee80cf13f417380a51462019c037407f9b720b9c16b86e303de359c1b3886c80ab00444df84fd09d6387c02a806d8dc602641e14055937e387c340867f000e01540d281a3049a01bc0368059843e18e202ac187015e02cc02c4053808a0702023c6850d0613f427982e705be0e640ee8102808b26fc27e84f909e60b9c1718045008e012c00a883f0022005c02a81010732029c02982e90d0a1edc3c788870da620ca029c045008e0044536838103e5011e53680890d66011c1bd8d72808f02240228053008e01fc53489bf01aa29b401a86850d0602dc17e8727065a020429d89f8816f07c4536408980a6011c022807f046a00d4536854b0d0a1a0c0798a6914e6140c29d86ed0e8101fe27e84f3072a26fc17780350d061a0417382df129e38b42d9869d0a1e176405c840501aa02f403f81d5029228c411a80c30c66084c04480bb016e17a453d40b78d0a1a0405b40bd94da152c0688a8d04b61e5205cc0350d061a0427c84f30bb2176c06e8428816f23a42b188e680ab012c0ab4045808a01ac05980af00a901ce00d8ad480c71c8c384852c80ab015402280b700c626fc01a86830d0219fc27e84f909e613ac04c84970c72087c10c8223023a176c2248a7100b2387c03981a7010a01c41ca804b01e629ca02cc9bf09d613e42248e1f073a29b42a58d6700b228ba05bc04500d6015c05782e705be076427e84f3073229b42758497016e022202bc9bf05de08ca022c055008e014c02b8063008a02e42378283025502e64df8053008e015402b8063008a00fc17382df03b213f4279839914da152c01a8089092202f41ad86fb1b2e02e40c580e914e216bc1f783f1080a10dc18e8d92817313f427583c313ca29b419b835c808b0b9c16f81d909fa13cc1cc86810cfe011431c846f017202f4061c6850d02030c0e986850d0225f42b1881902121fd2061c8770fba042440640b994da03246c14045813201146b382e705be076427e84f30732001c4df82ef006a16f42878633011202e4061825d14620b9c16f81d909fa13cc1cc80cb017a02ea065c2e705be076427e84f3073229b4342868114ee032c2b3856506aa256a065c6850d0203f440c810b0fe9030e17382df03b213f42798399011226fc5368a31018611dc06a8a5681870b9c16f81d909fa13cc1cc8089137e0bbc536803505c60b5c4e38a550702069c05d82fb05d102f617b8a6c8177030c3ee40b985ce0b7c0ec84fd09e60e640448a6d107602de53884771461015e068803900ae1a8404cc0db137d015e02b8a7680e7359c4df84fd09d60f0c70f84f907ce1124359802113c5019627984eb07e6125a02bc03905ce0b5c0f784fd09d60f0c01d804700ae04dc4f2814f1461015e53683a713c901560238053137e00d427e84f309d60b9c16f82d70092019415680990d7e046c02b80550292125c2dd80e9078607bc5188e1f07e61b5453b81f7016e01cc34d40b7827a21ac05b4099855a011c0298a6d137e00d4340867f09e60b9c16f82d70c7204640a4814b00ae01542de808901d207bc518847701320d5453b80b78d0a04f4459409989fa13ac1e180070132053c039880e8133) (ReplayFast.packedGroup 6 0x4ce203840916f903066cd879508de0ddc1b940778182389409981c900ed088e23c85491b3504962a3812482a30acc0a840638a8e018a026c54b0f7d00f601e804c81871464061404f8a36013a062c33f0189019e2a38066829309940a4421d8aa63792042c54b0109086e28b884282e714640b942198b7e28da08ec0030239056e020815a82df00f40b7406584020192052c515014902062d98080841716fc49541db8572076a0ffc2bd033d0576020815c830b0b140c2413b858a04ea06ec2ed01b90276059809c81d30ae407441fb8b7e215a0fbc51b130d07d62df886283e70cd417f41f1854612c432941dd8b66177a0edc63109a219ca0ebc5bb0a1d075601e837283a7153418541d1877205a20e5c6590be50716352835a82b315240ac40978b7202cc11685fb012d01361c88011079a0dcc089804d063105e6131825882eb0b9416e817502f20f220e0c3271c3e0cb42178118836302bc13d822a833f13640b2419186520f5c70f418f9c4a08c4281818b8aba17420c4c37307aa05da0c3c6eb1b2e05b20c2c4df0ce105ce12185b30bc105c617880b10c22123c285837482df0e441b740c38566066c06188f282db10241f7416b8a8e1c820b4c55502ed058635486c880eb0d0c289853e80e305e40ba82dd09fe13d4172839500ea07540bc8175001e01c20afc24311e505760bc817302b70ed404641598c86211a0abc5b3045105561358263034904562068114805f1aac37680bf005e0bfa08ac3350c0e0bfc08a852e82a711e41f8415184f600c20a7c1d705b6076a0a4c2e105b2098c0ec8192827b113c273844a8277137c0b4413988f20fba09bc50b034e0694114822d056a080c135823f0061048e231845b0651047e21f8e1e823b141c10e819a8237073c0e8803082330fb46d382fe822f0afc26b85fb0ce904563768732822701041da8370809f0bbc191804f130e12bc34c41119c3e16542cb855300d9035606a88e50b4d04362d588e51c25042e1938e1f08ba0d4204dc2070136035419341038aaa0ee41b84101886a0fb207ec1a50576098c00540f98a36066207bc6510caa139425586750c7d03ce255865281e3099c0d240ed837609a40d240eb88d217f2074c4d10c6219c206ec46908ca1a62066c2c30199036e26d82bf0ce1013e02784d50d32116c01a40d9864e387c028c4cd00a1035e19a82fc81ab0f8c2d340d383d2069a068c4af0069033e0cb829d0331033626d899e819714e40e340c988661d3a063c2a30061014622e8050818b0e3c1a080348187099405c40bd856e05a205dc4dd09be166205cc209052e00c205bc40d05fd02960dd8540813b16fc1ff409b87b2162410385a68133135401a40918b2616643b181a2811316f4115408586f60d62041c2b709a6048c0b240818486089a03fc5bd045101f6020855706e501ee22f861a80db135c036406f8122023c26c82bd138101b615f85fb0ce101ae2d9823f044d01962c385a480c3003406f405d8a2a065202cc4a9095e100202bc07700e2082c052400b8016245202ac00b10f5014e005848680a3002c069404f80160172026c00b1395011e0058e14806b002c280403185d6002e00580310aae0bc401a8dde8063002c023850b006229fc06c8db68063011c2d98a79009a00c43218d68809b011c2dc89e6809717441f787050e9101263a383ee808f0124023800b05e200d428740499ad2012402586430c42013c26480610b36158c01a86850d061a0453c8a730bb2176c29d8405045e0cb41818a691c8a38b4521404b8ae2002c17382e305be0b5c01889e7009616a43598a5513d20ed46ac404b8ae200c44f380350d0a1a0c34082e705ae01340f688bf0b36012c50f404d8ae200c435989e6809719fc34185fd0ae20b9c17182df05ae07b452a804b00560c8c535404b8b520712024c03500160bc428785710cfe0b9c16f804b07d6279c716804f006201840ea85630091012e6b485490d0619fc17382e305be0b5c2fe86b3085e29540158a6b01aa0d34538404986ca228a023c00b0aaa29da022c40b1b35002e50e86850d061a0417382df008a011c0258049001625d44c18565115607640ea800f009a01ac0578056809b011400586830d02013441789bf0092012c4ba82e705be011c34289830aca22ac0ec80351afa03a416b803900a201940f787a713e601f4461404d80921a04341804500160b9c16f80470d0a260c2b288ab03b2075400784eb05ae05946c7809d00d5002e022804709f20b8c6ee804d134605bc4df82ef0d0601140258685008e15844b782e705be159c45281d903aa003c536837f07020de426480d10cee03d407b80551052132c15880530e36138c2f287790d822bbc332867900160194156880480ab26fc17780490d06011434280470ac20b9c16f8567114a0764536837b09d60b5c0b2805501462802029c4cb05623862026c6850d061a04029404b808e0ddc02280d114da00d434286830d0213e4171804b086e013412d815f155e00446ee89b7063a107450980f500a71f342b087d2809b012c21b8a71008e26fc2178e1f008a00d4341868109fa13ac17382df0b7603a41e1804d0ac2159445581d503b202cc007803900d5013602384c9009617b42f289bf085e0ca402286850d061a0427e84f905ce0b8c16f82d7130623c42b38259114a))) (q (ReplayFast.packedGroup 6 0x362226c0211751112e00383b304ba13fc0854431877a10c221ec409061d10e62a3828f88120a3c1cf443180422e62216c02719b50a3e196828e8853001c19581e901a60ef40ff8092881f0d6465b43fb8a0a001c53a80d9174d05d60018007076609741b884f509fe05d41cd43f7990602a45f243f5990202a45f043eb86b2321a1f4c02116f10f661ac8bf087a710f419440d982260ed406c43cf8166313a043c54b010d0f2e20583ee810f0dec043438781660e1a1e4cc2f0162304a1c6c38d187d0f1e1d0812487872f2c0548c1687832f240548c14877f151c68a43a58a8e33b21cfc40914290e665e880a918410c8623b85031af61c14190867a810f11dc38a8407010d0e560138cea8727009c5f4438d815a2f2a1c3c0af183d0e1626e81648707146c614437f80520de60578c1686e70734712436987121e521aec40906b90d9e2048407181d0406205810086cb00a460b435d880e2fea1a6c029003e2bd21a5c02918910b7601282dc866f02bc60c42df841e0a1a144c331065e2c8a143c1a3034e09940e340eb8a8e152466a407780362b3a017c231081601da016c0b305be03ac1ac802d0a22145c1a580af01560d6c143834d015e00bc23b801b18960a2462e4287965a2b7c58084770a960dec143875a8513102414481f2805b02cc1a580b3015602bc075802d0a26207c1ae8337069a006c60d8c5f18ba0d8e23b840b03660fbc3a3891c866f2cf456f833716010d766018b3918b234f469d816181ea08c420581b300ef02fc0b0891c805b0d2c40f835b00ee00b41a6c01b179900b6016802f8036306a016c4770036312c62f8409046205b401786ff0d961a9c48e802d017d01de5968b3d15be2c041a6847702da1bfc3538d851ada36c403b435b9672006c62c42898a960a221acc029003e2baa1a6c40908162cca15bc029003e2bc2075c0b301d60adc1a5cc5b00362cea19dc01b16610ade07580b30307007c0148af281d703ac28b818306ae060c15b80ab06762f3400d8ade867b318400d8b3e860f11e42a68d9a856f0ee40c180ab054e001c11a840917e10a9e2a38d08830703ac0c182a683ab095430041838306145c1a3833b0052063e0558bca8307145c1ce83b90306063c28b8511015e141c282802918a230642cd8d7702d604942a38d970de6077c39183070afa195c0ea83f102a600ac2378c57186618fc10f81a683ab141c217843318aa17f4301860504aa14ac0d68c32831f00a46294183815614441dc839d0306063c0148bd1065e049403181df035206b40d18bc8831f02ac19e41838772001c2048029046a151c62140eb854e02ac0c781830a0a0d6c0ea846f06960ee41d5839d00060adc0758d311a8635140b585470de61c8c6cd8307080a0d34196831681d714140ea846f0006141c1ac8bcd18023014603859b1aee151c6cb87231b360fc41838405085e10dc2be831718160d3c32b80ea86b70e4428e43598816075423783ef0dfe1a9c6c280778006001c11880768307063c153851303060d5e625801b1659060e0558355030608ca1aac407081230220c1c0ab000e0ee40c18c09180e101c2a3823483070ee40038409046a060c2a38d44830708c40c1418f831e0a9a1a6ce0b0a5a077c0d481ad0366068c58c418f8156063c014801f15ad063e0c7834d0052007c57c434d8006001c2828231081614741c881d508de0fbc37f86a71b0a01da1a5c505079a14720c7c18f0a260d1e00f802915d9063e0c780ab0466101c2048346831f0ee4055818f067a02ac0038547046a101c1a3c02917a90cf60148bd2831f0ee40038409046a00a4204854718f208c40c742a781660a9c66480b310bd0a9e15388130a2e33140558be30812001c28282330772332c2a380c085830b040b2433b881208ca153c0ab0a0a204c6668be3054e0adc66283cd07220ee40ea8ccb08de151c02242a781562f8c20580070a26331411983b91996151c1534233800e141411940f781ee21e219cc40b0f010cde20584770a96366a18dc24f034d0c4e2678988861f1bb4382830d91520bfa180c17706e213342548498859b09bc30e418b88ee062a0c7c2cd06021bbc37586ed031d01ce0398b8884c3152c5d0424d871a098208fc3b1023d04ce099824c86170acc18143098a0e10ec09183fe860b2e842a78ba6813305dc0c4809886070ad40d342fb89ca139c21642f789e213dc21642eb8cd218d2174cb8f172a0e845c642e788760d1c19442e3858619ca16fcb9f05bb00a45c042d788ee0d6a166c50506ee075423783ef00961bfc2b386c6859711dc1f788b70dfd0ade17a851c856302ac12a8228855f152c71a875a854f140c3768505054e0112156c0b304510aae2a38ba6855310ec194428f851e0ca2153c46f04d50a7625384af06e5039600680e4831f1a34386818e81b303640bb4293865a2852148c02717010a3e2178780851b152c3b8418b8e020d6a0c1c28f051a0c0437786eb0d1a1c340c58182851b157c2ad8183051a1742147cd87058e1e54386868d0ba2159c0c1428d8e1a1b22145c5490a962ee2144c37b050f238437442798a922ed2135cdb106e509861c9803484bf009c5c2425d8766096e1938e1f06e201440bb424d96f610345de42379bba11ac2308324846b141406040df81be119c073423386e205dc1bb846f1b55) (q (ReplayFast.packedGroup 6 0xf7424c836e80e307ac08981f902e605f41bd8367000608cc2a5800705ea0abc2bb807103760e6471a86d886f7044c0f581f902fa05cc1b382af07810d9e08981eb03f2149c0becc3d02e708cc001800705ea0f641fb817d00e206ec05580af02e6006c56c42f980362bf20bec37b0a9608cc001817c82e702ac1bd854b0466000c23b808711ea1bdc37d8d6d0e6a365c17c840502e62b9436c836682fb02ac0578bd7010e23d40be8bed0dee101439a817287ef0f64055849687b3157c21c81c108c2119a1e1c01b163d07e608983c303f2044c20484a3185a0f0e1e184710226149c65c43c38786044c20484a319a610c40e043c3878613cc1ec83f688e3147405484c2830f1d6c23a818687e316b42b843c38a8e044c2388cb883d7044c1f38233033a0f0c01383f109da13ec004800703d615d227dc3f109da13ec0e083b30a4113ee00383b502ba09740e0857489db0fc411983e7020e002400383011885070620481c087e30fc40118b8087e3151c00383b5064e387c196842f1b0e1c846cb8d6d07e211bc530836e83d70ecc2aa825d1c3e143c16a82e509da13ec0ae81eb089217dc2cc45718c26177a180c3b30aaa097470f850f060213b427d8d788adf02ac5ff43c3804e15bc0898571078515de56b80a915cd15d65e980a9184515c615784090872070463383bd00462e0a2b7c0270226149c61e456d844631aa29ac0af1921121e0578ca882e7090c0b98487033514be203810e83f330b42a5837b03f211dc29a44f38872044a1c3c5bd1bb5044e1c384f30166044c6178233000614bc6364387816613cc1c343c9800606ec1e4452f99ba29bc07e44f3822602cc29784f283e3177c0f885da8a5f08cc001802700362d1c4d580fd162d13ce05984f28a57155c6ef451d80362b6a271c021174d130e00d8afa897b006c581445380362c5212fc02108a503f647181bb033203f40cb41d782aa002a089c4c30a8e044c12f81130ada130a089c4c30a8e15240898233001202b425e81d7000e284412e8c108987044c05984c3099608cc28e81a90a3e0bd4271844b0a563472271c7211ada138c68844cb89960e32261c0b31975044e05984c30aee044a12fcd1d000e15d2089c4c30a3e0bd422581130a5e02cc65d825f046614740d4852b8ade018a28ec0030793066410a81a484bf2d2400d852a8227130c0598007022615c412e85550a3a057401189ec82271c843798d6d098614bc05982330006001c1e4825f19de30dc0108b9b076a0c9c19682fd05fe0ddc202840d02260dbc678850b0aae15fa12fc25f0e421bcc6b682330006001c1da8327065a0bf417f8377080a1034089836f0a16155c013852b18e215fe2cd80630a5206a430280cf01e617622b6c54b1a210f262b683c88afb0ef40f4811101a501c60cc8197019e06940d181550402076415d8071023515ee0578c8a8af31904440426f8bc21764137807a8a5f130c059852f0aef001c2b9857594de09722b9c5471a39112e2aa844a8a5f02cc26181070a3e1c846b6857309d713ac010852e89d713ac5c24573800e0bd41da83271c3e0cb422e82fd06ee044c1b78557099a1264278835084bf008c12f456f866a2c822b6c0271969158e0138c62898702cc1198009098615142a4854b0a1e16f46a54395820e21646318021176e10a41ca44c381661c846b685630986318a12ec55504b915ae63d8021178515962a4854b1a35075e2ab81d68ac70dec17e873b00991586623855d80362ca216bc0af183508ce16b823306b230ea16bc0ab05ae08cc5e54387803a2bca16bc2d704660e1c2ae85430abf152c147455d84660e1c20481c108720ecc2adc0af1845150e0578c1c85af08cc2a1840903820b5c291c3b30872310a16bc2d70a45150e11980b3187d0f662a5837b07b114d65e380a9182514be00c8af28947152c251452b984602c463745278a9611c61bd84708a4b110419442d78a96102416b4523846630f2290c023170d14760038a5d04ba33ba284cb8700322bda280c0b31a0907860f0812489fb0a640a241f3881a07ca27cc35919b113d60558ae289e7006c58644eb80362b42271c6d9164108ce11980b309c3006c59043d98e860f62042c8b9010913762068bf489b7006c56644d980362c421dfc54b077d0e962a583a489a7006c58e44cb804e25421ddc3bb075e00d2264c4430776387a263c54b10b1130e00d8b4088af2e8c2278d1087f70d6468240ef81de0fb21ecc54f0a0508d623c8d9a84670f64204823307f6152c22b83fb0a9608d222bc1c108c20efa1fdc3d9055e130c11ac45704670f6420482350a8e08cc01084c707660fea263c359173e0ee415344c5815e321a261c28f07b112fe2e98636846b0f64204800704690b5e1bd847705ae1bdc37d8d6d1b2e0be651c82f8897b152c5f944b78a0a1296003844e89470dec0be43d987b20dec2a5849d08e2127e05780ab17b10f6605583d9093e125a250c54717f1127e2828007089e0fa224ec0ab07b1125e00d8ae089270084016448783921dea195c01b16090b7e19583bd03d2034c3a282df00dd11f600d8adc88e72fc40548c8682fb1c9c0be81c088e30b5c3a886f7065a2092235c7050ea5119e00d8b4288c30ef422cc0211741115e1ac845580362ce203bc02100ed114e00d8ad288a300845c6444f82ba) (ReplayFast.packedGroup 6 0x2221d9c4c9193a0ecc69c44c98992350423d8c9e899311dc23a8ca689870acc12c44b983460962252c51b032d112e2d982430895128e10489848943106421c449783c61d9a243c5b3045506be5a2801b18d504560d7811488e72e445db847b177d11c6238847308ee11e469a44739a6e11ec69944719936325c23a8c9488cf1d9421a8cce81f3005c07c44618006066a164c5bf0591026614e809886bf12a41af849a88b3090c28c819488af16e412a860282f307ec0bc81f488ab242c09e4127815e049c15e822c870b022c1c2808e855b16fc1564451832a064c28380030451052e25c814a889f16e42de866e8897030c11544398b621002218c2bb040e00c2032c1bb0a2a065403288e2817f03d405f409988b60262175c55305d510b6253845b099a00d21fbc3f71c1106260c48e2302ed10a613182690bb50fde18e805108010346704831908b603421fac39106310fa620384dc87b3003c1ec417387ae05ca1f1c2f10a55063e28a818e843716c410d430185de359216bc57d0e8a0436108810c83b3082415181d88597006c56f801316150abe1f1820c81fb145407e428d804e136213cc01b165508762a88ce0831f001407e415d85e2394a060c041089d02160ae80c1093e102403882d7031e150c13c808502fa10cc48240858466002410e855b074202120aec18f0182057420482cb1879063e00482330a5609e20aec0c1031d042647f87fb0212209a08cc43302310306014815d018201c4157845482bb01c4146847281830a3413c8071000e155c23980c106020fa40578ca502ba328c1dc845082bb01c40ae847287d308cc004821d015e151c65140c1851a01c423982790aae0302146c02904f20fa42ab807100360a3459c41078b36041c29443e9801208cc6ef827887b306640cd81b902350ef612b81e7034d0b8e0d385ff0c02135c17143218a8208442d24307803e2c3a16ec4d3187509e616e802904f2063a16ec279015601c45f8427985ba00a413c837885bb01c40578c8704f309e416e8409005215b41ca832085bb09e416e8029081231241838c4285bb001c2aa830107720b7213cc40900e209e41de8d9b067b343c2a88d0284f301c413c83c10812366c23c833c8783343c2a68d0884f3001c2aa8301077201c40608c3b004209e21dec47908ee34fa1d9c4791a7d0e9621b811286a30f941a843958aa23122162c2c50ce90e4e2a78c4282eb15440ba41138a9a044a180c40906e205dc1bb846f06010e36575837b80322e02186c02109b50c066d4816c85fb006c59142e580362d32147c01b160d088e68d854d1a2907e600d8b268383006c5a941ab880e0c320bac4750356280a099c6750c69041e2bc85688183102406040d98812043a038c0b300e203644868cdc80e3002411981750a5601c4099810705ca10240e083b5051e088c2a3856a81b304cc083817505ca07e42b98133020e05d417281f9001208cc295835305ea001c28186ed187e008422b8ba30a160ed41938e1f065a117417e837706de1334224825501b107e60ba81f900e10a2e2a384e3188505d60598301098e05d42b18cea82eb0a2c180807106f605d4147437b8516131c038843918cd0a2e2638133046600241c3828b1a9615241ca428b801208cc1c384c7026601c420481c1077a0a3c111828b004231aa180c0b3098e08cc004830106f615142a485470a1e16f46a7437b898e01c41478d1086cf135c33943018266041c21480b304d604cc29384ea83d710b461e4133816604ca0bac027074904ce2bd83670af604cc03881c1073a05d41de81eb055e01c20f5c439090d05d62048085004202bc5c74133987e01c41578c3c80e302cc03884cb000e0024119849f020e063c0ba8301015612840f580710a1e12942d9837b004604cc0604175831e127c146807102e907ae0c7849f051a01c42a281750aae02ac5f3856f0a06008c3828b7902a60ed4463417581560e4a038c49f07660e340c7823301f601c40bd82f5051a0e640ba81eb0a8e02ac2dc85b317fa0d7408743b387660e361c6801b09e90ece2858545093e041c17a828d073215542ab856f08f2063c1e880ab17fa095406c83e8873302ac5f94335876a387a172c2330012001c18042d5804e30f2135c4591879096e1de874505be15f429b83268183001c06041eb81562fe20bec0af184d05762a38409000e0abc3908d9b021e35b4237826b0a85044e6c385eb039503660d381a5076a13240f383270ce617fc29c825a80e301c42a38113051e0362038c07105ea05f40f58cbe81b305f406c8b97004230a206cc11302fa01c416a83b5000e057406c85450aae387c217839719850b560be83f483d715540ba417d80e207ac08982d506ce05f40e083b305c9015e259805685cb10e466f42d5822607ac038836702fa02ac5f3425f8aae05da0f7c01b164905f6119810707ce0bd40f7844b02fa096c1cc839d04be138c09281df034606a4031833500422b320f7c0090006001c07e88e305aa0b940ae830103dd0e66620810705ea147c225817d04b60e74284812503be068c0d48063066a2baa12dc007064e042c27884e909fe0f7412d836f0aae12620bec15d02f907e60fc81c086f700845bb4367893e07041d981f9876a07e421c84e283f3148c0e0417d800e0ed406c83270216155c0b9c4f109d2)))) (q (q (ReplayFast.packedGroup 6 0xa5c002822104aa087c2b981a100da063c338837508b204b40c98e1f09ca139c00080130312021a002c00b00ce0b0c27d81e500620a5c15a827d04f6163c13b8657055a24b4002819b0a0e146c28c8229000e0d6411983df08e2159408d8e1f085e3404119814d06760f3a002c4fb00ce002c0f282b5058600c414b8451125a0ab42c581e904f609f42c782770cae000400180050026005c0c684ff1ba219c407484e902ee042c043c11b0aca02dc0438d2f1a42348c6968753086617ba05bc0b70c521da438280c919ee33f461c810117dd0326382836503060d7409c40b786ca11e423d8d10810f1c1437680c9016e021c06640c999362ecc0648d34819b2dfc6da8c0c810f05b40c1400b80160b0c22784fb010e19cc1b3866f09ce09540ea892d0c3a1464121846109fd021e03381db00160b0c2cc862f0c56080c04384ed034a033410b81770002064a043c08700ce0b0c2cc800b040604b422c828309da19d4066845709ae387c08d408780ce0b0c2cc800b0c5e080c22c844f031e078c14181df0cae021c2768456810f0c7c0678087004a2e4c5ca82e90249021e01283051742038c5dd80871781038e1d085810e7e1bf433e8ba2819f04b40678bb1175a0f1c5d740cf825a33ec0848cf880cf0b0c0ef84fb019e113c00580f9048208ec12180310406081c0f1812d023a08b412a867501c619bc066845701ee04ec27384d705f60f8c0cb86191c3e000429e813100ce04aa0a2cc1900362bfa064c021074631540648c4e825733ec67c8b9d021333d41d3812480cf04b407b8197001e046c0a28109191e32345c583331922324c64483a700cd042608484ea823b085427140f9844e08ac0d08594819f0b0c27d81e5006208ec10082c309f60794018823b03d2163c07c82270456068403685951c3e033a07cc2c309f60794018823b03ea162c0f4858f0a0e16cc2dc83d9030a19c427284e909ce135c2688e1f01f206840dd8225000e02ac08e80af02d2051c21581c900d20d3c08d80af0156056404282a3190903e627d81e50062387c11d83d903ea07a40ca80f903320724150839b084e004c095836d023605641b282a382122e740108c3882b334845b58d1f02b23442084c35d021210cc21a411b9a0634146438d0b010e33ca05bc0b7023611e423b80251771046e0128472816f156c19782ff016e158a067c0f9144608ac0678359023508060f4858f03ea19a42de87770cd6089c004835908aa06841c38e1f01f2046e1198c4b00422eaa005c2c309f6080401882a302361b74005844f1446089c12a81a101c619bc06785050c79166613e803103da13ee12784fa81ef141407b4595800625820b7ce1f0fae05ba2c6c44103230dd41ff8e1f0322133c25381230069135626783d500690cce57e8c8706663232234c4690c31034626a80d08a4b0d0c292418f8a2a063c28744998566066c0cc826501710f7e282837102ee0f7c254859101d219b4318849888431f2431d834309aa10820a5c5b30a2e178417680150156121c073829b1c36052a2c1c607139d085e109821710f1108600a83191c120f54210404f864e0ca41ea804e865f160c19788f88b071e0c65040bd825202f409740998a0e123c1ba85070a0a123c0218099080112fe2838505042612fa0acc38102b115fe140863f057e08b22bcc5170b6221022bbc317062a000c28384008aeb0db41b7850500020c7203ac5131b2a01d4139879b0f910d3e1a783148847108c27f446d8b62107c368427584ea11b46ee457384aa03a2257c4af07ba00d2252ccb7039a2d9a181cd070b36342215ac295056a00c215dc3030171075e00b81a3034a03e425282bb03ad132e2098034885b14143d2416f9b5e10b40b743db87b6132a221c4431c3d15c61f985e0886b10d4623456f8052311a2b6c43f00690fa61f48cf708162fba2b5c35d19f9158e2038bdc8abf009c614455b995632b423a8cb086930f541a4831886270ffc18983748187004c061454388ea35ea2a0c55701810fde1fb83fe889708b4114830b052a00c2211c42308950fde21183f683af108c0eb40d188460342210c4230841031e21180c68993108c2644431884610c204cc423013106262118188885b108c216418f8846063a1ecc42307b103f621180fc8777108c1dd424d8846093212ec42304b900f6211803c8237108c08d415188460542028c42300a1030e21180c2826f108c09b404f8846013a05cc4230171031621180c48017108c005405588460152029c42300a500d621180348063108c01845398aa211d40e241d180820742295c03f02c6258a096c51b025914a60e687588623000c18845278b7e107c12285e08207010408145238aa21aba290c0af1c4d147e2a586e486230c4420041078a8e041a28ec5ff0b0614ea211c4231435019e30380668847006c4d042eb8b6a0baa210c421084600d2284c5b904510ae615c828489ff16cc46944fb83720692063c01701f2066c0db80c689eb135422440dd81ba186a0eec4250a2e07721f6c3ed08d617c2279c2430a320772276c25509c512c63288655090212c4164407b8c3601ec23283fe89c7069410181a689bb078c0d144db8536134e32880f30942194a22bc67501c6135c10c42cd8b7217fc22b845f05990ac62dc82b08997083c05344c988b612c401a408984fa) (q (ReplayFast.packedGroup 6 0x76c0e7831306490566209834104ce0c2418a405f841e0f8402f40e7883616c41fe4033806610fc21d815907520c8c09880e70aed00ce3eb843f0876056409880e70ae90046019801101dd016602080e7006a0dbc12680590162081205ec3b501790806020818d04020c9a13ac5170b6209bc25a84ab054109c619f831507aa1f5a136c3430a260b32133c003005a3822131c34301ed08160c680a7040a0b4c48b4159871e056207cc04101f1065e0cb8237861a0e32086c537021908b611682950451039e24282bc81c30384073826d046d077616f814b86861cf2072c14b084a0774055824504ea039212ec583111a1cb2128c5b3048613cc27f822b04a2185426141378a2216cc09b880b049e094c01881ab04560a6c2f04231848a121a0fec5af0c9e176a0fdc5050b7a0a040fd81f5057e12fc43441f98a96088a0c9c00b0325011e009804682f308ac116817904c60b3c12441e1890a11fc265809c8233101c08c41df887e106401a407b805a141c20085110456060c03d41b18356015a08bc5bd045a18f431c8553022d06b605982cf05b609f401e86390aa6115a044c0b309620a7c044414b848a052a06dc433072d01b603680db1c3d062e11e81b080f702cc2df83ff055a07f413485f500f504ae095822882df00fc049416188ba111a0a1c2d3031504f6016850704ce09b411441238a32390a077c2f11c3901fe12a84e3005a141c22581550451015e044807f049e00c201ec5bd045a18f4115829f04c600c2019c02d0006001c1c88daf052e00f40198123067e0ed41d88057006900f6016803d06d605ba062c02d000e36bc14b83cd053a118c1db803480ef09c40168003000e0c9c22180c5006a1b0c1b7402d80ee00b41c180ee824b0d0415440ff81e203fa03bc02d01de146c00d8b08809706940d381a903be0492016c04b093a012c1ac8c3b009603bc28b83591a16012c1ac850103c208c40b08143009603bc28b851306b20f9c01781a9005a06941278255042a185c09e80771a8e181c21b88d8805b00bc0d683e7081608c402580ef0a360d64672825d0d5a00846c4802d03f10976383874b05d507860b0804b01de146c1ac81e10166097424981f884bb02cc118814300960d641b986cb0d56009c6c4840b19c507e65b282ff16e507860258359016634142a38231009603bc28d8359081600bc723810f0352073401081a5005a09545ba416186b203bc02585131a0d050e02583590989012e07785170a2602bc02581430a6a127c1bc8c8d02c22bf20a1c04b016615ea025c0b3009601462708c3e80970ccc07785170a26012c0fc833301de145c28984b700a20e7412e8c41188a2e0420581e1028630c212ec4b701de144c1998517089a00bc0108acd03662e920fcc00703f2097418f41f9866603bc28b851300970cec02581f8867730f46208aeb06c63112025c40b00362c7c2a5847700950cce055847d1795062e1078384809701240258567031509c61a083d281e309c40784125824a1cec031432f91da0c62190c359173e008461d431f83de310a03bc74500ed0bae20583cb08de173c2e88ce70c82190c1758ce886331364618431180362cd217fc1ad005d08ce1ac8cf28287151c0b587810de610bc1948e1f065a0e740a1852c81df0bfc1198c38805f24743658705081603bc017430586a2063217fc23305d3006c58d41778a961ca2028c3270a0a001c70f817700a20dc2166c3210a750af623f80348393176c2f08465133904ae095822c82cb0af40b24069895201a424d40b783c6072405b42c583660602161c5050a3902f605880bc8017099400542c189d214aa15ac2550599031e28d80c68093102c024427f8b7a15fa0a5c4250295049e13f812685631544358406181520182151c3dd00bd0a8620d85788533144c21040c3848e030a0eec24503b90a5e00883f484f7133c1af42578a2a0f22128c51107e104ee055813a83070a6c0c1423f8952135204cc0b1013108e623184ae844b137c16242218c02135c2ff409b8136068a10fc2ed1b4904ce2de857f0265081e00180d083cb000c0038093011a081c0f28204840f001c0848962840311741f2803483cb0f8418c41db80a620ea0e7c139091200d20e4c25704a200c20d5c239047e00c204bc49112d61c7c1418e2f0baa23f431c82bf0aa6025c22b4197808209720cac32d00c5063e3768705035501260248e24817b123c021844506de142c1d883a908020dd405e845b096600d2068c34301a1063604682c1011d06261f4856b1a3d060e31680f282db005c07e416989d213dc2234159871600d20a3c1470559055e1d487d6829b08a40a3c12b03f5050e39b812482570a5418584e3025504ee11e808880c304fc030413986ea1004098c43f082e00d2096cda10b9d012e2058231009500960128acc82570554018411d8b6218b42b8411b84aa38ba084c3d707ca0232080cacd00422baa07cc3ab06e103462898329064e0d2428980d081ef145c20d85b1062a0c4470440e98aa2150a071c2850449033e1228156819b050c06f40c98a962c7a023c09f09f60904115822901be0acc14c80470016064c0d181cf1c0502de1de84e30061027e12082b0810f00e404f40678166108a005c259036e00c2002c65709f60b0c03382770016163c0f4858b03ca00c415a827b04fa) (ReplayFast.packedGroup 6 0x8ec0324145828a026462681e180362cba0a2c237016601342df814500f2051e27d812b092e0544129822a828b051402681e1187208dc05982ef115e0c2c178847b028d078611b80b300f2076e3bb84fb1bd6125c01841479aea006c1c08ac6822f2c5400d8c348223051c193406d9612006c614404d823a0c6402681170b7e02cc0c8842f0256092c036811105f60bfa0d6cd1b0226345208bc2370b7e02cc0c8824509e20bac2408117035a0a0418c812b049e06f426e803083ab0864110809c831b2d743968b5e828f063411b411f80362b2c3968ac880df078c0a181a2809b02cc2df8237009a32cc65e820505ae0264095842f197e32e4125854f0e5a044c660806f198501360268099846e047c1da82050132042c2788200809b02cc2df8237009a30c46208c3d15d6081416b81b3025610bc1c9824b04ba0be40378c44809b013400d81468327087416b8308828f051c2178204828f08dc588814705ae092c179404d829a0224026406f849a01bc0d8404d846e01340c982d709b1064e0f781930a9e0f0a0c9c3c3016616fc0fb801b158901361e18205046e00e421d843f009a0e74182832681ef0df43ca81d51ae901d60ed80748087010c0c940d78712035a056c0ad043d01d611b82e705a60d0c3e4807503c2073c1fc80f683c3098c03ac23705ce0b4c03a863a832b047418c416984e230c2058c23700820ed4246825e80870b7c0588237091e010c0b48de10871064e2d8823700820ed406083350a0a10fc100847f08320dbc25a826e82b30b9c0ac8236813302c411b80c10a1602620acc3b50182056408f850b00b1063621d818c82af06a40ca41238ab2048a019c1570066078410c4159875221920a4cd4d0e5a354204cc0990086123c0c880fb080210fc1b0815881e311a429e406181e23772023c5bf008e0182005c0b30eee16fc150824103f608a40c981490016380c25c422d857e08b20bcc0b30b7e05e2116c229045a0924168828484370864154809c80ab04942dd80ad083a08fc02a41938482004c0c98228841702cc2df84ff048614640fa82b304b20b642698428827b16fc059821a80c302cc2df82a10482082c00982290566096416c813d00c1086e10d84ff048614640e484db03e90186142806102910c366c681990946066a185c5511a010c262a785511a510bfe624811318850bee00d82f3964a044c59542f180362cda10bc24f04a6015c018829f042d082610481a284ff006c5a842658e5a31e40898c7c845700c411d822a8443101423782211af508fe05e8105047e1f5a128c37d1061086e05985bf04a2106420a8191075a15b2101c00f0845060e059818281e7142c10d407b80f603ca0dec265037900f613f803c8287080c0a141e5805a0792023c0ab008d0bae27282f083b7081c0ed4131882604c202bcdeb00ad02260578088806f02cc01b412385e6048a067c0ab019d08c60558230839f02c40e74245887609120e9c75703a501d603a826d102e0b8430c42e9966e006c62b414d85d230e209bcba500423102088c0b3029a0b9c14e82050b7e04dc175811085f331246218113188d0bc625584c905910446088832305e2162443a42f18646068c17885330b0a03ea178c42d0b25044619381110a6214dc07d85870345044608885910342141429e42e58efa0b940898c7700362d3a172c2e518e9073e0e7848302710bae30c886713010b7e058848309410b6e2a5827a85a70ebc3eb418d86a210fc0c642cf805a000c13d429188ee09ee13d8d9a84e30074575407180e233d2122c43f059d047600e8290812f10cc38c4089924e124404b82830112045a01bc03708da01ec11882450239076e2dd87990a2614941a1855304e2106c209807503b6168c40b863a8523009c57540f98aa61e62011c02b0aae23dc0608022818b0e4407c80c48047008c148427b880a09ea110c39d04410a6e13e803081e702cc293803704620a6c079407f80fe081c15e426384c6039a14ac2f9182d077e0f18808821b11d41e840a18e7a15f4086874480f7091420f807a80df10fc21d8035041e078c050806e826f0eb414a82e7016608140ef8136852b16c414a42cf806a0d140b442cd874203a2161c39d01d10ac6006830084f735fc18e42638686144c20d82630c7609ec18a427587420ac2138c27100a9039e13a80e68527154414942bf85660a1416c8258855b0df43a142938866280a110c293064907de1be8d7512721e520eac40508de0b220b4c2ad0651013e02781f680ff09542dc82ed00fe06942768dd1038e0b640aa82730436089a0b0c6130b5a09540ea822102d2058416182cc836337ac0d842bd8b7209540954119866204620c1c5bf0a32090c27f81f50306072215cc1bb0486019c22c81f5001e1b7447142a180260904150421b8bfe18bc15c40e781ce086c092823f1c3d09d6220843f0876145c20d827504e200d2156c20f064d05362df814c85530bec4c440d1802e0342150c2ad093207d2040c2530616020214ec5b70b190a5628880fa849b120425041bd806206f412c42398a92343a107c43b0775056611c832681c30cd41da804107e60dba05ec0bd002a056420e80ad087e0c5c18e833f0646141c09c8035095a038205ec015083a02b418e850707fd010e021848f017a0dba102c5bf016606420edc4170262))) (q (ReplayFast.packedGroup 6 0x31ac21b8148802b009c00a8295057a025416e80970aa20ada04bc0db0add02566878095015200a41ca40958152025c05e408b9a320b34693408781aa352202dc0a908ee025c0584015808a057400a8232804f011415e808700b6096c005807503f20e74013808b16d628cc688408b804e011401f804319ed009e15e8045010e016c03a839d0016096c0fc808b012a026405680271a3102b60fc8437021a34540e981ac8133310c5ad8c3d055a2a4204ac1f916e228cc68d4079886e01e2045c03f0086022c04a82bd007e010c04c84370621026629181e0812b03a4626408b807e010c174405b80b60fea030c05f02b9016e045809505ba011404382bd013207a43a2805b0352058c0c28061050e08442c98545014700a43908d8502fe07345ad409980520af40564095808a057402f82bd014602540f1809901be0f0461d8d0d0a5e342a06fc029188e2bac08c8c44812b057402f82bd034e092c05a8095187634241d28d0c812b00a46218095188d02d61a58d0e813308c404c80ce814700fc0218357007e010c1a340958866044a045c0450116021e01f80a3001a04fc28681270256062c127803103c60824043408b81160af4022803f008602540f4874500b6058c0c280b500c20a1c1088597073a204c6158cc708ce148a030c0d304a607a418d8745057a00fc0ef81bd02a208f40a08061025d02d61838cd0812b03ac4098cd1198a30ac5b18cc708ea119c1be81c48117011405a815d10260b2c615407986fa14e2030c1e90636037c02f849509de129c030809480b700fc0b7808b07b6068a022c05101c2096c0058079052a01140338bf2808b03840058079052a096c03382bd0446345468c8d1b08f2011468b85b30256092c02d8c3c80f3038400582bd04b601e45fe8bf317fe2f2c184810c80f3038415e825b01ce0c24078847501c601e41e882bd030e33fa03cc2bd0dc601d41ce80790ab9038e0c380e3187103c613c8c4881cf002c1e18c3c81c71b8c161807480cf0c24394400b8016019a070c35905b903561e88c60817b00a463f40b189823552056cc3d188e312413a8c42815300a4635409d86aa33ca04dc1a5034e138c0e381e705b205540714099849e0542049c0f10a7d02362a48d2880bf01041dc81e900be040a044c0291885017e047805f0345020e08d807e80b710dc02d815280f70b4c3e4826d0c76117c27a4079886e148a03ace1f05821152034c40906d100461da801103c9019e15e815d01820cd41da80410a160c9c095845d03fe1124037815b099a0a8c1b7405b88d6072a005c0af057a00fc1778521066a0ed4193800b08ba112424581630582016c09440658136084406a405988ee0b6a02ac32702e6042a029c02d00060b6a01bc03700f5013615282250c71009e697802716dd011e263814c808702a410f403580020142019c2470619009e23a837d1ade223429c400b807e000470f808d02c61152000c00101660a72000c5bf000200cc013800b0166146c00b83f7046e0b4c0988190804f08dc0a58074801715840058001006607ac0598237000200cc2df820503ba04ac09282d3085e092c09c80530359002e013800b000202cc2df8237024a039c1698179039e04e4029822c804f02cc11b80010dc616fc10281dd0256049407382d3085e10fc1258139006a11bc240830905ca09946ba8381023d002e059823700021b8c01985bf015a02f4082803f00aa01a2000c5610086019c0268001046e02cc28a82ef02b222bc16a85bf0a1e151401380648003010c033823705de0134000803f02ce022402c800b008e15943908d6d004e2bc46328bcf03e631a2032c0f7003a2b0a005c04d046e000401f82df01660bbc45784ff0086067412181f50566096413484f3082a0eec1608083085e022409e824b004e0be2000c043033a019c11b80b305de0134457800100160194049842f01c20b540ce800100f10196033804d0016010c0ce80010162011c0138af118ca2f3c08a8c68808f01340058043033a0004033823701660bbc45780470a96019421781d480cb02cc2df8064808f009c021400b846e02cc17788af0016011a000c001041501e611b80b305de22bc02385bf0aca009c032c0f716ba2d545af818d081a2f6c0964043846e02cc177804d0b7e010c17385150322143c12284f100ca0c62021c23701660bbc02685bf00f200fc0b38147013201640218c3480b3016411b40438086086424784528087010c2294099809a08dc03c85bf0166051c17788af0112019c0c984d901ee2d6203cc23701660bbc02688af013a011c03c80990416024c08b80e1846e01041da8110813308dc10282d7013210bc11180e080f3013411b809d008e0d4c0c98079085e0c64070c04d046e02cc2df82d70256092c09182e50e5a099413f81130381027611b80b3009a076c18c4001846e02cc0ed81830002086202cc3b502e2010e21f843b0b7e08dc1da804300b2123c17b82c8812708dc10c809d043611fc07082f70735020e04e8219046e090c20a81f5077600d40418109064901e610c81830435019e4b98078800308dc059808900ce090c27f8711049a00040fa82b303fe083c12c809305c207b2005c013001501e611b80b3009a16fc0a282e70a2a064407d824509e201e4032c51509f606ec47184970572186429e81e70062) (q (ReplayFast.packedGroup 6 0xe40ca80b3000e001400180fd09f6037403080ab001234345f8843700320154685840509e500260ca80b3000e00140eb800d03520cb400480570ab900260188195001a0cb4059800703ae06a4002800301fa13ec06e80611a5610dc0044031816606540188006801302cc0ca800700c200b40048063009a01546cb840502a613cc69683871a4900e60ca80b3000e000c07e8c41187630f40eb800d02ae00e2018c08100610116030847700a500c605980070006057c0db802d0486066c2d9800509f603f41ec8031017207640e4806a800b011412a800480c302cc028405f81da14f2000c00101c1002e005825080b7002c09640578016160a02ac00b0f0101360058d868097002c1cf4033802600ca00cc0190fd101260058068808f002c087404589f616e412a8509034a089c001802d0576066a01ec0350b66146427d80dd007a176c6f680c6808713dc30c80a4800b24b412182b5000a069a01dc00b0a5d00d612181bb04ae238c02e82030dba121a012c40900470c3c00ec00b0a0500660058d98802300ec0da400d8002013c003400b803a00442a2802500160a9c06080190555002e00e80250016008c008819719b2003400c8b9e8017007400581970471007600883bf003a010c13080a1003e00d200ec54b003a336a021c0190021007600e8010804b007c008c11d019200440218197004a2c72021c28b00230324021800d0021010e0218045032e13e2022c54b19b5010e2a38cde807b146c01e4041800e32ca01ec1f10e2d00e661d8197188500d62a58d02800f001c11b402f96f2006456e40278032040200ac01915f9003600680608017151c0464007805e00d40038045057a01440178007008e01b4005802f0a823464005802f0a82096c1df80071b0e365c391874d19ea01c461e80d9086e2fcc02482b10071001e028802f04b600541038007001601b42a083bf015602bc07f829500de0a1c39480650732344c58f8c3d1a2a03d40d9859b009606843da4015801600bc041800b005e096c03d8541077e01b4371803d1ac21ca437c8295050600fc0218075002a0e74237802707a2157201ec3bf00730b1c3468b691a2614a458f402f87f6002c01c802f005a00241c3402f807202bc016800906b2103c00585bd093a30ec684803d1a1a0ef427682551ba201540d28227035206ac0178d0a807b151c0428cf31876127401680030b7a10dc0b5810f06721bcc39a84051a16099c18e804d065a0ddc0838d06807300e4069824b001601842a981e9057a0d646868d03187610dc2a5803d0122195c4fe403d80721d140d4800b0aa6034c15e8deb06b2103c2de81df01f206f40d8805704fa04ec117803d030211bc3658705013a0fba01cc2bd06b2103c0058d091a1a35dc0b58d970bd6361401c8d03187610dc024867b1a0e0a5438f822f00b500e668482bd1a1a05ac39a85470aae010401c830318760f44237807d04be0ddc1db85690c8204ca02dc2c51639015612a81a7034a09f40798273016d01360ef802d0b7a01540f381ab00b60694125824f0099016e2de81a1037e0a6c1134055805a16f40d3882d0496094c10a804d8062193c0fe85e10c0a10141f640499bd616f40ef812b00ae092c12782130be600c432b829f082100e615e85bd03be085c09540278a3e2d6a00ac03f025e013471540118a8e2c92005c0510016021400a825b0022009c01c829503f2026a022c085029900e60058027002a0cd421780c10a8a00440428039072e321201cc0851a01009e057800a8023002c00a801104b607e401380af052a01fc0ba84790131009e00580150022096c0fc802d000602bc14a8291035d004616983b5066a00441938077118100560058085002a0d5c0058039002b002c0578015004e01141d9833d059d011600a835b004f009c022855108ea0b3c00540458052005461e40278016005405480af005a000c14a84770aca09ea00ac00b010a0114005800d005a02d40138015009203146d782970a1601542028c3b021e3432024c015016a002c207814f094a02bc055800d004e00b400484c508f22d9c61d849d07a204d40248d0d1a160ef427682551ba216e40b081ab08060c0c11384fd0fbd0056005800d016a009c0168015018a36bc14b850b00aa10140148235038605f200ac027081e005412a81a50352028a00ac02706fe036c00a405589da095417181a504e6032a022ccf3007302141a340278a9a023200ac56f1a1900360f480d303a20ee42aa84bb024202ec0b2400b801600d41fd800b804e003412d800b052a07e400a872908f20af404c401580ce346a005c00d008a0ac400582f5004e01041da8335064e01540b981df014e056c04781e7033d00360058027008a005415e805b03d2034c3a2831b04a6003401c8d0f1876340c686807916cd00e61a58029188e0a4c61e400d807200340a18031047a033202dc2bd004e0054005804503f2016c14a8479011207e406d82bd0115016e01382bd002a07e414a805b0766021a02dc1f9057a016a00ac00b004e01140ae805f057a02d41f58479002a0f04044cd0d1a120f1436682770462342a00ac0970a9a0222005c027008a005412d800b052a07e404a809b8e5233d204ac2bd01ca0a6404d809502ea0a5423c825b03f2026661e83d11a310256125829904b607e414a80671aa6) (ReplayFast.packedGroup 5 0xe10002001401e800d000e000c00e8023031e1014013803300e5000e002800d000e008c204802e800300f4000801905de000c002800d04d605dc00a8030800b001400580010052001c17a800903d5002e0068025000d00160068001005a0014005817716c1002e00580068003003400380390026003c5f084090022000400780208023008c16e400f801e14540ca81bb125a238c27d8037006a024c218823b00ba00440f482368027000401c8012801f000401c800f0027004c00d400f823a0004006800700720104007801717ee01245b64017800200e4020800f000e003400e801700960a2421e82dc802f001c00e86ed15ba035c5ab400d80020142003c00100a205340008039000e146c00d4007800e005c0068320802f001c0158017001a0b7401482b70076007c015403b80560bb400b8521001a0faa015c001001a0b74010c03900560102006c0010072003400dc55f0081003608e801b1862006c575801b06f6075c0d4800d065a02840318c428037008400b803b02ee006c5668029163d00ee00b82ed00362b342908afc806300c40018b8a800f001c67c8137007232f400b82ed0a4200a46468d13069a00ea003c007007e047466b403f800e0cbc08e800100720344020403d807201b2003c14d000205b4003403b82ee0b7201cc001007205ec0038168807300040bd8007051900ce28c8032803f005c02c40098002001c6888bf319ea002404f8d171a3200ec61e4011802214540dd8093055e010c10640118a2a007c07682af0149000e00180108067000c019403780060af2018c003115d00b600183008053000c0ae401f8372017a00cc00301dd002611880cf018600dc0034005800600fc7004003815e02cc0018195000e03f4004801f097a0014030801f086e000c0598195000e00b400c81990352002404280ab015e00c40148039080a099c1968057065500e60308005008e007a014c7f900a9007e00180b3032a001c0168019033206a4002800901fa018404280af066e3084573801f0062309200fc057003e0cb40278c1a8033001400480b3032a001c00180fd00c202ac057822f048600a45e28c2100323092014c0b3032a001c121822f000a002400180fd00c202ac0578437005232bc5ef840b0fd21bfc35380bf160500a60598195000e090c11780050012018405580af19222f6400cc40b00b5001600481950166001c00280af051e05f2004c1950166001c0028061010a02ac0048cff187210dc018818900a9002600480b3032a001c0028061015600e40148bcb188e311421980188073090c01e4009808a06540598007000603f401c82fd008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25612 : (runProg 6 (evenMask 217) (s25612,get4 s25612 0) p25612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h75 h85 h89 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s25612 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5183,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1229 96),Z6196,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2134,Z7248,Z2134,Z2134⟩,(R Z3049 u115 115)⟩,⟨⟨Z310,Z5473,Z310,Z310⟩,⟨(R u89 Z1505 89),Z6540,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2327,(R (R Z7399 u21 21) u85 85),Z2327,Z2327⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z614 u75 75),Z5734,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6784 u68 68),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2487 112),(R (R Z7651 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3701⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5868,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u54 Z1934 54),(R (R (R Z7056 u21 21) u75 75) u85 85),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R Z2813 u51 51),Z4720⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5288,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u89 Z1293 89),(R Z6260 u75 75),(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2177,(R Z7301 u75 75),Z2177,Z2177⟩,Z3108⟩,⟨⟨Z389,Z5501,Z389,Z389⟩,⟨(R u96 Z1559 96),Z6620,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),Z7455,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3395⟩,⟨⟨Z657,Z5779,Z657,Z657⟩,⟨(R u3 Z1783 3),(R (R (R Z6822 u21 21) u68 68) u85 85),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2645,(R (R Z7672 u21 21) u85 85),Z2645,Z2645⟩,Z3765⟩,⟨⟨Z967,(R (R (R Z5982 u21 21) u68 68) u85 85),Z967,Z967⟩,⟨Z1989,(R (R Z7110 u21 21) u85 85),Z1989,Z1989⟩,Z2865,Z4898⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5370,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 Z1341 89),Z6348,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2229,(R (R (R Z7337 u21 21) u75 75) u85 85),Z2229,Z2229⟩,Z3158⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5583,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1606 96),Z6712,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),(R (R Z7509 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3458⟩,⟨⟨Z703,Z5807,Z703,Z703⟩,⟨Z1846,(R Z6856 u68 68),Z1846,Z1846⟩,⟨(R Z2678 u115 115),Z7781,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3829⟩,⟨⟨(R Z1036 u68 68),Z6046,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z2025,Z7167,Z2025,Z2025⟩,Z2946,Z5022⟩⟩,⟨⟨⟨Z287,Z5415,Z287,Z287⟩,⟨(R u32 Z1432 32),Z6436,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2275 112),(R Z7369 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3232⟩,⟨⟨Z507,Z5649,Z507,Z507⟩,⟨(R u96 Z1652 96),(R Z6756 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2457 48),(R (R Z7577 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3618⟩,⟨⟨Z748,Z5836,Z748,Z748⟩,⟨Z1900,(R (R Z6934 u21 21) u85 85),Z1900,Z1900⟩,(R u54 Z2748 54),Z3864⟩,⟨⟨Z1167,Z6116,Z1167,Z1167⟩,⟨(R u112 Z2071 112),(R (R Z7203 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2997,Z5100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5189,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1238 96),Z6212,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2145,Z7262,Z2145,Z2145⟩,Z3056⟩,⟨⟨Z346,Z5478,Z346,Z346⟩,⟨(R u32 Z1522 32),Z6560,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2334,(R (R Z7426 u21 21) u85 85),Z2334,Z2334⟩,Z3322⟩,⟨⟨Z621,Z5748,Z621,Z621⟩,⟨Z1752,(R (R (R Z6794 u21 21) u68 68) u85 85),Z1752,Z1752⟩,⟨(R u113 Z2509 113),(R (R Z7656 u21 21) u85 85),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3708⟩,⟨⟨Z923,Z5872,Z923,Z923⟩,⟨(R u54 Z1943 54),(R Z7065 u75 75),(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z2823,Z4767⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5307,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u89 (R Z1304 u81 81) 89),(R Z6284 u75 75),(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2184,(R (R (R Z7308 u21 21) u75 75) u85 85),Z2184,Z2184⟩,(R Z3131 u57 57)⟩,⟨⟨(R u65 Z437 65),Z5505,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1575 32),Z6640,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2376 112),Z7464,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3417⟩,⟨⟨Z666,Z5786,Z666,Z666⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R (R Z6827 u21 21) u68 68) u85 85),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7684 u21 21) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3773⟩,⟨⟨Z989,(R Z6000 u68 68),Z989,Z989⟩,⟨Z2004,(R (R Z7115 u21 21) u85 85),Z2004,Z2004⟩,Z2891,Z4903⟩⟩,⟨⟨⟨Z261,Z5381,Z261,Z261⟩,⟨Z1359,Z6372,Z1359,Z1359⟩,⟨(R Z2238 u75 75),(R (R (R Z7342 u21 21) u75 75) u85 85),(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u54 Z3175 54)⟩,⟨⟨Z492,Z5597,Z492,Z492⟩,⟨(R u32 Z1628 32),(R Z6725 u68 68),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2410 48),Z7532,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3493⟩,⟨⟨Z720,Z5812,Z720,Z720⟩,⟨Z1856,(R Z6865 u68 68),Z1856,Z1856⟩,⟨(R u54 (R u49 Z2686 49) 54),Z7796,(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,Z3848⟩,⟨⟨Z1095,Z6062,Z1095,Z1095⟩,⟨(R u48 Z2039 48),(R Z7175 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2965,Z5028⟩⟩,⟨⟨⟨Z291,Z5427,Z291,Z291⟩,⟨(R u96 Z1446 96),(R (R Z6456 u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2285 112),(R Z7374 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3248⟩,⟨⟨Z511,Z5678,Z511,Z511⟩,⟨(R u96 Z1657 96),(R (R Z6765 u68 68) u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2474 112),Z7604,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3635⟩,⟨⟨(R Z775 u75 75),Z5849,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1907,(R (R Z6974 u21 21) u85 85),Z1907,Z1907⟩,(R u54 (R Z2755 u50 50) 54),Z3871⟩,⟨⟨Z1193,Z6136,Z1193,Z1193⟩,⟨Z2084,Z7219,Z2084,Z2084⟩,Z3006,Z5147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5221,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1245 96),Z6230,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2162,Z7289,Z2162,Z2162⟩,Z3078⟩,⟨⟨(R Z351 u67 67),Z5486,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1534 32),Z6580,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2340,(R (R Z7431 u21 21) u85 85),Z2340,Z2340⟩,Z3333⟩,⟨⟨Z647,Z5758,Z647,Z647⟩,⟨Z1756,(R (R (R Z6806 u21 21) u68 68) u85 85),Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R (R Z7660 u21 21) u85 85),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3756⟩,⟨⟨Z927,Z5930,Z927,Z927⟩,⟨Z1957,Z7075,Z1957,Z1957⟩,(R Z2834 u115 115),Z4812⟩⟩,⟨⟨⟨Z158,Z5312,Z158,Z158⟩,⟨Z1327,(R (R Z6304 u21 21) u85 85),Z1327,Z1327⟩,⟨Z2193,(R (R (R Z7320 u21 21) u75 75) u85 85),Z2193,Z2193⟩,Z3147⟩,⟨⟨(R u65 Z450 65),Z5549,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1582 32),Z6660,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2386 112),Z7487,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3433⟩,⟨⟨Z670,Z5793,Z670,Z670⟩,⟨Z1822,(R Z6841 u68 68),Z1822,Z1822⟩,⟨Z2666,Z7738,Z2666,Z2666⟩,Z3795⟩,⟨⟨Z1002,(R Z6016 u68 68),Z1002,Z1002⟩,⟨Z2014,Z7133,Z2014,Z2014⟩,(R u113 Z2927 113),Z4936⟩⟩,⟨⟨⟨Z276,Z5393,Z276,Z276⟩,⟨Z1395,Z6396,Z1395,Z1395⟩,⟨(R u48 Z2248 48),(R Z7356 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3206 u118 118)⟩,⟨⟨Z498,Z5623,Z498,Z498⟩,⟨(R u96 Z1644 96),(R Z6741 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2430 112),Z7538,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3564⟩,⟨⟨Z736,Z5816,Z736,Z736⟩,⟨(R Z1870 u68 68),(R Z6878 u68 68),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u49 Z2698 49),Z7816,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3855⟩,⟨⟨Z1138,Z6076,Z1138,Z1138⟩,⟨(R u48 Z2048 48),(R Z7182 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z2971 u50 50) u57 57),Z5053⟩⟩,⟨⟨⟨Z295,Z5439,Z295,Z295⟩,⟨(R u96 Z1456 96),(R (R Z6468 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2303,(R Z7380 u75 75),Z2303,Z2303⟩,Z3260⟩,⟨⟨Z522,Z5702,Z522,Z522⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6771 u68 68) u75 75),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2478 112),Z7615,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3656⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5858,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1920,(R (R Z6981 u21 21) u85 85),Z1920,Z1920⟩,Z2787,Z3876⟩,⟨⟨Z1199,Z6148,Z1199,Z1199⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7229 u21 21) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R (R Z3023 u51 51) u57 57),Z5159⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5281,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u89 Z1286 89),(R Z6244 u75 75),(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2168,(R Z7297 u75 75),Z2168,Z2168⟩,Z3101⟩,⟨⟨Z366,Z5493,Z366,Z366⟩,⟨(R u96 Z1548 96),Z6600,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2344,Z7450,Z2344,Z2344⟩,Z3341⟩,⟨⟨Z652,Z5766,Z652,Z652⟩,⟨Z1761,(R Z6815 u68 68),Z1761,Z1761⟩,⟨(R u113 Z2557 113),(R (R Z7665 u21 21) u85 85),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3761⟩,⟨⟨(R Z933 u81 81),(R Z5956 u68 68),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1974 u118 118),Z7087,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R Z2839 u115 115),Z4875⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5336,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u89 Z1337 89),Z6328,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2214,(R (R (R Z7333 u21 21) u75 75) u85 85),Z2214,Z2214⟩,Z3154⟩,⟨⟨Z472,Z5563,Z472,Z472⟩,⟨(R u96 Z1602 96),Z6692,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2390 112),(R (R Z7504 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3452⟩,⟨⟨Z694,Z5801,Z694,Z694⟩,⟨Z1839,(R Z6848 u68 68),Z1839,Z1839⟩,⟨Z2674,Z7769,Z2674,Z2674⟩,Z3820⟩,⟨⟨Z1017,Z6032,Z1017,Z1017⟩,⟨Z2019,Z7151,Z2019,Z2019⟩,(R u113 (R u89 Z2934 89) 113),Z4964⟩⟩,⟨⟨⟨Z283,Z5409,Z283,Z283⟩,⟨(R Z1411 u75 75),Z6412,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2261 48),(R Z7362 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3222⟩,⟨⟨Z503,Z5640,Z503,Z503⟩,⟨(R u96 Z1648 96),(R Z6749 u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2434 112),(R (R Z7569 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3613⟩,⟨⟨Z741,Z5832,Z741,Z741⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6919 u75 75),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R (R Z2731 u85 85) u118 118),Z3860⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z6100,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u112 Z2064 112),(R (R Z7190 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2993,Z5072⟩⟩,⟨⟨⟨Z299,Z5459,Z299,Z299⟩,⟨(R Z1489 u25 25),(R (R Z6484 u21 21) u85 85),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2314,(R Z7392 u75 75),Z2314,Z2314⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z588,Z5721,Z588,Z588⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6776 u68 68) u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R (R Z7646 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3665⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5863,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u54 Z1927 54),(R (R Z7041 u21 21) u85 85),(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z2797,Z3885⟩,⟨⟨(R u32 Z1212 32),Z6168,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2121,(R (R Z7234 u21 21) u85 85),Z2121,Z2121⟩,Z3041,Z5164⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5186,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1232 96),Z6200,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2135,Z7257,Z2135,Z2135⟩,(R Z3051 u115 115)⟩,⟨⟨Z335,Z5474,Z335,Z335⟩,⟨(R u89 Z1511 89),Z6544,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2328,Z7403,Z2328,Z2328⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5739,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨Z1749,(R Z6787 u68 68),Z1749,Z1749⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7652 u21 21) u85 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3703⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5869,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u54 Z1936 54),(R Z7060 u75 75),(R u54 Z1936 54),(R u54 Z1936 54)⟩,Z2815,Z4732⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5290,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u89 Z1299 89),(R Z6264 u75 75),(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨Z2180,(R Z7303 u75 75),Z2180,Z2180⟩,Z3109⟩,⟨⟨Z403,Z5502,Z403,Z403⟩,⟨(R u96 Z1560 96),Z6624,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2360 48),Z7457,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3397⟩,⟨⟨Z660,Z5780,Z660,Z660⟩,⟨Z1796,(R (R (R Z6823 u21 21) u68 68) u85 85),Z1796,Z1796⟩,⟨Z2646,(R (R Z7677 u21 21) u85 85),Z2646,Z2646⟩,Z3767⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z5984 u21 21) u68 68) u85 85),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1990,(R (R Z7111 u21 21) u85 85),Z1990,Z1990⟩,Z2885,Z4899⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5374,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 Z1342 89),(R (R Z6356 u21 21) u85 85),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2232,(R (R (R Z7339 u21 21) u75 75) u85 85),Z2232,Z2232⟩,(R u54 Z3163 54)⟩,⟨⟨Z488,Z5584,Z488,Z488⟩,⟨(R u96 Z1607 96),(R (R Z6715 u68 68) u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2407 48),(R (R Z7511 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3460⟩,⟨⟨Z714,Z5808,Z714,Z714⟩,⟨Z1847,(R Z6859 u68 68),Z1847,Z1847⟩,⟨(R Z2679 u115 115),Z7784,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3830⟩,⟨⟨Z1037,Z6048,Z1037,Z1037⟩,⟨Z2027,Z7169,Z2027,Z2027⟩,Z2958,Z5025⟩⟩,⟨⟨⟨Z288,Z5416,Z288,Z288⟩,⟨(R u96 Z1440 96),Z6440,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2279 112),(R Z7370 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3234⟩,⟨⟨Z508,Z5652,Z508,Z508⟩,⟨(R u96 Z1654 96),(R Z6757 u68 68),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2471 48),Z7598,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3619⟩,⟨⟨Z765,Z5837,Z765,Z765⟩,⟨Z1901,Z6950,Z1901,Z1901⟩,(R u54 Z2749 54),Z3866⟩,⟨⟨Z1180,Z6120,Z1180,Z1180⟩,⟨(R u112 Z2073 112),Z7206,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2998,Z5101⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z5192,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u96 Z1241 96),Z6220,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2146,Z7263,Z2146,Z2146⟩,Z3068⟩,⟨⟨(R Z347 u67 67),Z5479,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1523 32),Z6564,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2336,(R (R Z7427 u21 21) u85 85),Z2336,Z2336⟩,Z3324⟩,⟨⟨Z622,Z5749,Z622,Z622⟩,⟨Z1753,(R Z6797 u68 68),Z1753,Z1753⟩,⟨(R u113 Z2515 113),(R (R Z7657 u21 21) u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3710⟩,⟨⟨Z924,(R (R Z5906 u21 21) u85 85),Z924,Z924⟩,⟨Z1951,(R (R Z7070 u21 21) u85 85),Z1951,Z1951⟩,Z2828,Z4783⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5308,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u89 (R Z1305 u81 81) 89),(R Z6288 u75 75),(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2185,(R Z7311 u75 75),Z2185,Z2185⟩,Z3135⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z5506,(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,⟨(R u32 Z1576 32),Z6644,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2377 112),Z7465,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3418⟩,⟨⟨Z667,Z5787,Z667,Z667⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R (R Z6828 u21 21) u68 68) u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7685 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3774⟩,⟨⟨Z992,(R Z6002 u68 68),Z992,Z992⟩,⟨Z2007,Z7128,Z2007,Z2007⟩,(R Z2892 u118 118),Z4906⟩⟩,⟨⟨⟨Z262,Z5386,Z262,Z262⟩,⟨Z1360,Z6376,Z1360,Z1360⟩,⟨(R Z2239 u75 75),(R Z7353 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R u54 Z3176 54)⟩,⟨⟨Z495,Z5615,Z495,Z495⟩,⟨(R u32 Z1629 32),(R Z6728 u68 68),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2411 48),Z7535,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3495⟩,⟨⟨Z721,Z5813,Z721,Z721⟩,⟨Z1865,(R Z6870 u68 68),Z1865,Z1865⟩,⟨(R u54 (R u49 Z2687 49) 54),Z7802,(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,Z3849⟩,⟨⟨(R u54 Z1113 54),Z6064,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u48 Z2041 48),(R (R (R Z7176 u21 21) u75 75) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R Z2967 u50 50) u57 57),Z5050⟩⟩,⟨⟨⟨Z292,Z5429,Z292,Z292⟩,⟨(R u96 Z1450 96),(R (R Z6460 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2286 112),(R Z7376 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3251⟩,⟨⟨Z518,Z5679,Z518,Z518⟩,⟨(R u96 Z1658 96),(R (R (R (R Z6767 u21 21) u68 68) u75 75) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2475 112),Z7605,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3637⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5852,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1911,(R (R Z6975 u21 21) u85 85),Z1911,Z1911⟩,(R u54 (R Z2756 u50 50) 54),Z3873⟩,⟨⟨(R Z1195 u85 85),Z6140,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7220,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3009,Z5148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5227,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u89 Z1281 89),Z6232,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2164,(R Z7293 u75 75),Z2164,Z2164⟩,Z3080⟩,⟨⟨(R Z352 u67 67),Z5487,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1535 32),Z6588,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2341,(R (R Z7432 u21 21) u85 85),Z2341,Z2341⟩,Z3335⟩,⟨⟨Z648,Z5759,Z648,Z648⟩,⟨Z1757,(R Z6808 u68 68),Z1757,Z1757⟩,⟨(R u113 Z2551 113),(R (R Z7661 u21 21) u85 85),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3758⟩,⟨⟨(R Z930 u81 81),Z5942,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1959,Z7076,Z1959,Z1959⟩,(R Z2835 u115 115),Z4829⟩⟩,⟨⟨⟨Z159,Z5318,Z159,Z159⟩,⟨(R Z1329 u25 25),Z6312,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2203,(R Z7322 u75 75),Z2203,Z2203⟩,Z3151⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5555,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u96 Z1599 96),Z6664,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2387 112),(R (R Z7489 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3434⟩,⟨⟨Z671,Z5794,Z671,Z671⟩,⟨Z1828,(R Z6845 u68 68),Z1828,Z1828⟩,⟨Z2667,Z7741,Z2667,Z2667⟩,Z3799⟩,⟨⟨Z1005,(R Z6020 u68 68),Z1005,Z1005⟩,⟨Z2015,Z7136,Z2015,Z2015⟩,(R u113 (R u89 Z2928 89) 113),Z4943⟩⟩,⟨⟨⟨Z277,Z5394,Z277,Z277⟩,⟨(R u89 Z1397 89),Z6400,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2249 48),(R Z7358 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3208 u118 118)⟩,⟨⟨Z500,Z5624,Z500,Z500⟩,⟨(R u96 Z1645 96),(R Z6742 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),Z7542,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3566⟩,⟨⟨Z737,Z5819,Z737,Z737⟩,⟨Z1871,(R Z6882 u68 68),Z1871,Z1871⟩,⟨(R u113 Z2718 113),Z7817,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3856⟩,⟨⟨(R Z1142 u85 85),Z6080,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2050 48),(R Z7184 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2990,Z5054⟩⟩,⟨⟨⟨Z296,Z5442,Z296,Z296⟩,⟨(R u96 Z1457 96),(R (R Z6472 u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2306,(R Z7384 u75 75),Z2306,Z2306⟩,Z3261⟩,⟨⟨Z565,Z5704,Z565,Z565⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6772 u68 68) u75 75),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2479 112),(R (R Z7643 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3658⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5859,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1922,Z7002,Z1922,Z1922⟩,Z2789,Z3878⟩,⟨⟨(R u32 Z1203 32),Z6156,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2110,(R (R Z7230 u21 21) u85 85),Z2110,Z2110⟩,(R (R Z3025 u51 51) u57 57),Z5160⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5282,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u89 Z1287 89),(R (R (R Z6246 u21 21) u75 75) u85 85),(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2170,(R Z7298 u75 75),Z2170,Z2170⟩,Z3103⟩,⟨⟨Z377,Z5498,Z377,Z377⟩,⟨(R u96 Z1549 96),Z6604,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2345,Z7452,Z2345,Z2345⟩,Z3392⟩,⟨⟨Z653,Z5770,Z653,Z653⟩,⟨Z1762,(R (R (R Z6819 u21 21) u68 68) u85 85),Z1762,Z1762⟩,⟨(R u113 Z2558 113),(R (R Z7666 u21 21) u85 85),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3762⟩,⟨⟨(R Z934 u81 81),(R Z5960 u68 68),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1976 u118 118),Z7100,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u54 Z2841 54),Z4879⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5362,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u89 Z1338 89),Z6336,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2217,(R (R (R Z7334 u21 21) u75 75) u85 85),Z2217,Z2217⟩,Z3155⟩,⟨⟨Z475,Z5564,Z475,Z475⟩,⟨(R u96 Z1603 96),Z6696,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),(R (R Z7505 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3454⟩,⟨⟨Z695,Z5803,Z695,Z695⟩,⟨Z1843,(R Z6849 u68 68),Z1843,Z1843⟩,⟨(R Z2675 u115 115),Z7770,(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3821⟩,⟨⟨Z1019,Z6036,Z1019,Z1019⟩,⟨Z2021,Z7154,Z2021,Z2021⟩,(R u113 Z2936 113),Z4965⟩⟩,⟨⟨⟨Z284,Z5412,Z284,Z284⟩,⟨(R u32 Z1420 32),Z6420,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2269 112),(R Z7363 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3223⟩,⟨⟨Z504,Z5643,Z504,Z504⟩,⟨(R u96 Z1649 96),(R Z6750 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2435 112),(R (R Z7570 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3615⟩,⟨⟨Z742,Z5833,Z742,Z742⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R (R Z6920 u21 21) u75 75) u85 85),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u54 Z2742 54),Z3861⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z6104,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u112 Z2065 112),Z7192,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2994,Z5073⟩⟩,⟨⟨⟨Z300,Z5462,Z300,Z300⟩,⟨(R u89 Z1498 89),(R (R Z6488 u21 21) u85 85),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2315,(R Z7394 u75 75),Z2315,Z2315⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z590,Z5723,Z590,Z590⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6779 u68 68),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2483 112),(R (R Z7648 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3666⟩,⟨⟨Z883,Z5864,Z883,Z883⟩,⟨(R u54 Z1930 54),Z7046,(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z2807,Z4512⟩,⟨⟨(R u32 Z1215 32),(R Z6172 u75 75),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2122,(R (R Z7235 u21 21) u85 85),Z2122,Z2122⟩,Z3044,Z5172⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5187,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1235 96),Z6204,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2136,Z7259,Z2136,Z2136⟩,Z3052⟩,⟨⟨Z336,Z5476,Z336,Z336⟩,⟨(R Z1516 u85 85),Z6548,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2332,(R (R Z7424 u21 21) u85 85),Z2332,Z2332⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z617 u68 68),Z5743,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1750,(R Z6790 u68 68),Z1750,Z1750⟩,⟨(R u113 Z2507 113),(R (R Z7653 u21 21) u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3704⟩,⟨⟨Z920,Z5870,Z920,Z920⟩,⟨Z1937,(R Z7061 u75 75),Z1937,Z1937⟩,Z2816,Z4750⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5291,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u89 (R Z1301 u81 81) 89),(R Z6272 u75 75),(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2182,(R Z7304 u75 75),Z2182,Z2182⟩,Z3115⟩,⟨⟨(R Z404 u68 68),Z5503,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1561 96),Z6628,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2364 48),Z7459,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3399⟩,⟨⟨Z663,Z5784,Z663,Z663⟩,⟨(R Z1812 u115 115),(R (R (R Z6825 u21 21) u68 68) u85 85),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2647,(R (R Z7682 u21 21) u85 85),Z2647,Z2647⟩,Z3769⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z5992 u68 68),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1991,(R (R Z7112 u21 21) u85 85),Z1991,Z1991⟩,(R Z2888 u118 118),Z4900⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5375,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u89 Z1343 89),Z6362,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨Z2236,(R (R (R Z7340 u21 21) u75 75) u85 85),Z2236,Z2236⟩,(R u54 Z3166 54)⟩,⟨⟨Z489,Z5585,Z489,Z489⟩,⟨(R u96 Z1608 96),(R (R (R Z6719 u21 21) u68 68) u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2408 48),Z7522,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3465⟩,⟨⟨Z718,Z5809,Z718,Z718⟩,⟨Z1850,(R Z6862 u68 68),Z1850,Z1850⟩,⟨Z2681,Z7791,Z2681,Z2681⟩,Z3842⟩,⟨⟨(R Z1040 u68 68),Z6052,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z2028,(R Z7173 u75 75),Z2028,Z2028⟩,Z2959,Z5026⟩⟩,⟨⟨⟨Z289,Z5417,Z289,Z289⟩,⟨(R u96 Z1444 96),Z6444,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2280 112),(R Z7371 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3235⟩,⟨⟨Z509,Z5671,Z509,Z509⟩,⟨(R u96 Z1655 96),(R Z6761 u68 68),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2472 112),Z7601,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3620⟩,⟨⟨(R Z773 u75 75),Z5846,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1905,Z6962,Z1905,Z1905⟩,(R u54 Z2750 54),Z3868⟩,⟨⟨Z1181,(R (R Z6124 u21 21) u85 85),Z1181,Z1181⟩,⟨(R u112 Z2074 112),Z7207,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2999,Z5118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5213,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1242 96),Z6224,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2156,Z7271,Z2156,Z2156⟩,Z3075⟩,⟨⟨(R Z348 u67 67),Z5480,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1532 32),Z6568,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2338,(R (R Z7428 u21 21) u85 85),Z2338,Z2338⟩,Z3328⟩,⟨⟨Z628,Z5752,Z628,Z628⟩,⟨Z1754,(R Z6799 u68 68),Z1754,Z1754⟩,⟨(R u113 Z2518 113),(R (R Z7658 u21 21) u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3716⟩,⟨⟨Z925,Z5914,Z925,Z925⟩,⟨Z1954,Z7073,Z1954,Z1954⟩,Z2829,Z4795⟩⟩,⟨⟨⟨(R u3 Z149 3),Z5309,(R u3 Z149 3),(R u3 Z149 3)⟩,⟨(R u89 (R Z1306 u81 81) 89),(R Z6292 u75 75),(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2188,(R Z7312 u75 75),Z2188,Z2188⟩,Z3141⟩,⟨⟨(R u65 Z441 65),Z5507,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1578 32),Z6648,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2378 112),Z7471,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3420⟩,⟨⟨Z668,Z5788,Z668,Z668⟩,⟨Z1818,(R Z6839 u68 68),Z1818,Z1818⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7686 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3793⟩,⟨⟨Z993,(R Z6004 u68 68),Z993,Z993⟩,⟨Z2009,Z7129,Z2009,Z2009⟩,(R u113 Z2921 113),Z4919⟩⟩,⟨⟨⟨Z267,Z5388,Z267,Z267⟩,⟨(R Z1381 u25 25),Z6380,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2240 u75 75),(R Z7354 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3181⟩,⟨⟨Z496,Z5618,Z496,Z496⟩,⟨(R u32 Z1642 32),(R (R (R Z6736 u21 21) u68 68) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),Z7536,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3496⟩,⟨⟨Z723,Z5814,Z723,Z723⟩,⟨(R Z1866 u68 68),(R Z6872 u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u49 Z2692 49),Z7807,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3852⟩,⟨⟨(R u54 Z1114 54),Z6072,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u48 Z2045 48),(R Z7179 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z2968 u50 50) u57 57),Z5051⟩⟩,⟨⟨⟨Z293,Z5430,Z293,Z293⟩,⟨(R u96 Z1451 96),(R (R Z6464 u21 21) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2287 112),(R Z7377 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3254⟩,⟨⟨Z519,Z5692,Z519,Z519⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6769 u68 68) u75 75),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2476 112),Z7608,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3639⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5853,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1918,(R (R Z6976 u21 21) u85 85),Z1918,Z1918⟩,(R u54 (R Z2757 u50 50) 54),Z3874⟩,⟨⟨(R Z1196 u85 85),Z6142,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7224,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3018,Z5156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5257,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u89 Z1283 89),(R Z6236 u75 75),(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2165,(R Z7294 u75 75),Z2165,Z2165⟩,Z3093⟩,⟨⟨Z353,Z5490,Z353,Z353⟩,⟨(R u96 Z1546 96),Z6592,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2342,Z7445,Z2342,Z2342⟩,Z3337⟩,⟨⟨Z650,Z5764,Z650,Z650⟩,⟨Z1759,(R Z6810 u68 68),Z1759,Z1759⟩,⟨(R u113 Z2552 113),(R (R Z7663 u21 21) u85 85),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3759⟩,⟨⟨(R Z931 u81 81),Z5946,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1971 u118 118),Z7078,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R Z2836 u115 115),Z4848⟩⟩,⟨⟨⟨Z160,Z5323,Z160,Z160⟩,⟨(R Z1330 u25 25),Z6320,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2204,(R Z7324 u75 75),Z2204,Z2204⟩,Z3152⟩,⟨⟨Z459,Z5557,Z459,Z459⟩,⟨(R u96 Z1600 96),Z6668,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2388 112),Z7494,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3436⟩,⟨⟨Z676,Z5798,Z676,Z676⟩,⟨Z1834,(R Z6846 u68 68),Z1834,Z1834⟩,⟨Z2670,Z7747,Z2670,Z2670⟩,Z3810⟩,⟨⟨Z1015,(R Z6024 u68 68),Z1015,Z1015⟩,⟨Z2016,Z7144,Z2016,Z2016⟩,(R u113 Z2930 113),Z4948⟩⟩,⟨⟨⟨Z281,Z5399,Z281,Z281⟩,⟨(R u89 Z1401 89),(R (R Z6402 u21 21) u85 85),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u48 Z2254 48),(R Z7360 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3210 u118 118)⟩,⟨⟨Z501,Z5628,Z501,Z501⟩,⟨(R u96 Z1646 96),(R Z6745 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2432 112),Z7563,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3572⟩,⟨⟨Z738,Z5824,Z738,Z738⟩,⟨Z1873,(R Z6901 u75 75),Z1873,Z1873⟩,⟨(R u113 Z2719 113),Z7851,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3858⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z6092,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u112 Z2058 112),(R Z7185 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2991,Z5055⟩⟩,⟨⟨⟨Z297,Z5453,Z297,Z297⟩,⟨(R u96 Z1458 96),(R (R Z6478 u21 21) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2312,(R Z7386 u75 75),Z2312,Z2312⟩,Z3262⟩,⟨⟨Z567,Z5706,Z567,Z567⟩,⟨Z1712,(R (R Z6773 u68 68) u75 75),Z1712,Z1712⟩,⟨(R u112 Z2480 112),(R (R Z7644 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3660⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5860,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1923,Z7007,Z1923,Z1923⟩,Z2795,Z3880⟩,⟨⟨(R u32 Z1209 32),Z6160,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2113,(R (R Z7231 u21 21) u85 85),Z2113,Z2113⟩,Z3035,Z5161⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5283,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u89 Z1290 89),(R (R (R Z6248 u21 21) u75 75) u85 85),(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2171,(R Z7299 u75 75),Z2171,Z2171⟩,Z3104⟩,⟨⟨Z379,Z5499,Z379,Z379⟩,⟨(R u96 Z1556 96),Z6608,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2350 48),Z7453,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3393⟩,⟨⟨Z654,Z5771,Z654,Z654⟩,⟨Z1763,(R (R (R Z6820 u21 21) u68 68) u85 85),Z1763,Z1763⟩,⟨(R Z2574 u118 118),(R (R Z7669 u21 21) u85 85),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3763⟩,⟨⟨Z936,(R Z5964 u68 68),Z936,Z936⟩,⟨Z1977,(R (R Z7108 u21 21) u85 85),Z1977,Z1977⟩,(R u54 Z2843 54),Z4888⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5363,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 Z1339 89),Z6340,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2223,(R (R (R Z7335 u21 21) u75 75) u85 85),Z2223,Z2223⟩,Z3156⟩,⟨⟨Z478,Z5581,Z478,Z478⟩,⟨(R u96 Z1604 96),Z6704,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2403 48),(R (R Z7506 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3455⟩,⟨⟨Z697,Z5804,Z697,Z697⟩,⟨Z1844,(R Z6853 u68 68),Z1844,Z1844⟩,⟨(R Z2676 u115 115),Z7773,(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3823⟩,⟨⟨Z1022,(R Z6040 u75 75),Z1022,Z1022⟩,⟨Z2022,Z7155,Z2022,Z2022⟩,(R u113 (R u89 Z2937 89) 113),Z4982⟩⟩,⟨⟨⟨Z285,Z5413,Z285,Z285⟩,⟨(R u32 Z1426 32),Z6422,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2273 112),(R Z7364 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3225⟩,⟨⟨Z505,Z5647,Z505,Z505⟩,⟨(R u96 Z1650 96),(R (R (R Z6752 u21 21) u68 68) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2436 112),(R (R Z7571 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3616⟩,⟨⟨Z743,Z5834,Z743,Z743⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6926 u75 75),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u54 Z2743 54),Z3862⟩,⟨⟨(R Z1147 u118 118),(R Z6108 u75 75),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2067 112),Z7195,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2995,Z5093⟩⟩,⟨⟨⟨Z308,Z5464,Z308,Z308⟩,⟨(R u89 Z1499 89),(R (R Z6492 u21 21) u85 85),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2318,(R Z7396 u75 75),Z2318,Z2318⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z591,Z5724,Z591,Z591⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z6781 u21 21) u68 68) u85 85),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2484 112),(R (R Z7649 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3668⟩,⟨⟨Z894,Z5865,Z894,Z894⟩,⟨Z1931,Z7050,Z1931,Z1931⟩,(R Z2808 u51 51),Z4620⟩,⟨⟨(R u32 Z1219 32),Z6176,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2130,(R (R Z7236 u21 21) u85 85),Z2130,Z2130⟩,(R Z3046 u115 115),Z5177⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5188,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1236 96),Z6208,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2144,Z7261,Z2144,Z2144⟩,Z3054⟩,⟨⟨Z342,Z5477,Z342,Z342⟩,⟨(R u32 Z1521 32),Z6556,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2333,(R (R Z7425 u21 21) u85 85),Z2333,Z2333⟩,Z3318⟩,⟨⟨Z618,Z5746,Z618,Z618⟩,⟨Z1751,(R Z6791 u68 68),Z1751,Z1751⟩,⟨(R u113 Z2508 113),(R (R Z7654 u21 21) u85 85),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3706⟩,⟨⟨Z922,Z5871,Z922,Z922⟩,⟨(R u54 Z1941 54),(R Z7064 u75 75),(R u54 Z1941 54),(R u54 Z1941 54)⟩,Z2817,Z4753⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5292,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u89 (R Z1302 u81 81) 89),(R Z6280 u75 75),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2183,(R Z7305 u75 75),Z2183,Z2183⟩,Z3121⟩,⟨⟨(R Z405 u68 68),Z5504,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1574 32),Z6632,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2375 112),Z7460,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3412⟩,⟨⟨Z665,Z5785,Z665,Z665⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R (R Z6826 u21 21) u68 68) u85 85),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2648,(R (R Z7683 u21 21) u85 85),Z2648,Z2648⟩,Z3771⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z5996 u68 68),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1993,(R (R Z7114 u21 21) u85 85),Z1993,Z1993⟩,(R Z2890 u118 118),Z4901⟩⟩,⟨⟨⟨Z247,Z5377,Z247,Z247⟩,⟨Z1353,Z6364,Z1353,Z1353⟩,⟨(R Z2237 u75 75),(R (R (R Z7341 u21 21) u75 75) u85 85),(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R u54 Z3167 54)⟩,⟨⟨Z491,Z5586,Z491,Z491⟩,⟨(R u32 Z1627 32),(R Z6721 u68 68),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2409 48),Z7531,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3488⟩,⟨⟨Z719,Z5811,Z719,Z719⟩,⟨Z1852,(R Z6863 u68 68),Z1852,Z1852⟩,⟨(R u54 (R u49 Z2682 49) 54),Z7792,(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩,Z3847⟩,⟨⟨(R Z1041 u68 68),(R (R Z6056 u21 21) u85 85),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u48 Z2038 48),(R Z7174 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2962,Z5027⟩⟩,⟨⟨⟨Z290,Z5423,Z290,Z290⟩,⟨(R u96 Z1445 96),Z6448,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2281 112),(R Z7373 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3236⟩,⟨⟨Z510,Z5676,Z510,Z510⟩,⟨(R u96 Z1656 96),(R (R Z6764 u68 68) u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2473 112),Z7603,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3632⟩,⟨⟨Z774,Z5848,Z774,Z774⟩,⟨Z1906,(R (R Z6973 u21 21) u85 85),Z1906,Z1906⟩,(R u54 Z2754 54),Z3869⟩,⟨⟨Z1191,Z6132,Z1191,Z1191⟩,⟨Z2083,(R (R Z7215 u21 21) u85 85),Z2083,Z2083⟩,Z3005,Z5137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5214,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1244 96),Z6228,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2159,Z7280,Z2159,Z2159⟩,Z3077⟩,⟨⟨(R Z349 u67 67),Z5484,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1533 32),Z6572,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2339,(R (R Z7430 u21 21) u85 85),Z2339,Z2339⟩,Z3331⟩,⟨⟨Z645,Z5757,Z645,Z645⟩,⟨Z1755,(R Z6805 u68 68),Z1755,Z1755⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R Z7659 u21 21) u85 85),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3733⟩,⟨⟨Z926,Z5922,Z926,Z926⟩,⟨Z1955,Z7074,Z1955,Z1955⟩,Z2833,Z4804⟩⟩,⟨⟨⟨(R u3 Z150 3),Z5310,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1307,Z6300,Z1307,Z1307⟩,⟨Z2189,(R Z7313 u75 75),Z2189,Z2189⟩,Z3146⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5508,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u32 Z1581 32),Z6652,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2385 112),Z7476,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3432⟩,⟨⟨Z669,Z5792,Z669,Z669⟩,⟨Z1821,(R Z6840 u68 68),Z1821,Z1821⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7687 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3794⟩,⟨⟨Z999,(R Z6008 u68 68),Z999,Z999⟩,⟨Z2010,Z7131,Z2010,Z2010⟩,(R u113 Z2924 113),Z4920⟩⟩,⟨⟨⟨Z275,Z5389,Z275,Z275⟩,⟨(R u89 Z1388 89),Z6392,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2241 u75 75),(R Z7355 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3191⟩,⟨⟨Z497,Z5621,Z497,Z497⟩,⟨(R u96 Z1643 96),(R Z6739 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),Z7537,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3515⟩,⟨⟨Z735,Z5815,Z735,Z735⟩,⟨(R Z1869 u68 68),(R Z6873 u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u49 Z2693 49),Z7814,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3854⟩,⟨⟨Z1133,Z6074,Z1133,Z1133⟩,⟨(R u48 Z2047 48),(R Z7180 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z2970 u50 50) u57 57),Z5052⟩⟩,⟨⟨⟨Z294,Z5434,Z294,Z294⟩,⟨(R u96 Z1452 96),(R (R Z6466 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2295,(R Z7379 u75 75),Z2295,Z2295⟩,Z3259⟩,⟨⟨(R u3 Z521 3),Z5698,(R u3 Z521 3),(R u3 Z521 3)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6770 u68 68) u75 75),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2477 112),Z7614,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3641⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5857,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1919,(R (R Z6980 u21 21) u85 85),Z1919,Z1919⟩,(R u54 (R Z2759 u50 50) 54),Z3875⟩,⟨⟨(R Z1198 u85 85),Z6144,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7228 u21 21) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R (R Z3020 u51 51) u57 57),Z5158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5267,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u89 Z1284 89),(R Z6240 u75 75),(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2167,(R (R (R Z7295 u21 21) u75 75) u85 85),Z2167,Z2167⟩,Z3100⟩,⟨⟨Z354,Z5492,Z354,Z354⟩,⟨(R u96 Z1547 96),Z6596,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2343,Z7446,Z2343,Z2343⟩,Z3339⟩,⟨⟨Z651,Z5765,Z651,Z651⟩,⟨Z1760,(R Z6811 u68 68),Z1760,Z1760⟩,⟨(R u113 Z2556 113),(R (R Z7664 u21 21) u85 85),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3760⟩,⟨⟨(R Z932 u81 81),Z5950,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1972,(R (R Z7083 u21 21) u85 85),Z1972,Z1972⟩,(R Z2838 u115 115),Z4874⟩⟩,⟨⟨⟨Z161,Z5325,Z161,Z161⟩,⟨Z1333,Z6324,Z1333,Z1333⟩,⟨Z2205,(R Z7325 u75 75),Z2205,Z2205⟩,Z3153⟩,⟨⟨Z471,Z5562,Z471,Z471⟩,⟨(R u96 Z1601 96),Z6672,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2389 112),(R (R Z7503 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3451⟩,⟨⟨Z692,Z5800,Z692,Z692⟩,⟨Z1837,(R Z6847 u68 68),Z1837,Z1837⟩,⟨Z2673,Z7753,Z2673,Z2673⟩,Z3813⟩,⟨⟨Z1016,(R Z6028 u68 68),Z1016,Z1016⟩,⟨Z2018,Z7145,Z2018,Z2018⟩,(R u113 Z2933 113),Z4957⟩⟩,⟨⟨⟨Z282,Z5408,Z282,Z282⟩,⟨Z1404,(R (R Z6404 u21 21) u85 85),Z1404,Z1404⟩,⟨(R u48 Z2259 48),(R Z7361 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3211⟩,⟨⟨Z502,Z5634,Z502,Z502⟩,⟨(R u96 Z1647 96),(R (R Z6748 u68 68) u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2433 112),(R (R Z7568 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3589⟩,⟨⟨Z739,Z5828,Z739,Z739⟩,⟨(R Z1892 u33 33),(R (R Z6905 u21 21) u85 85),(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R u113 Z2724 113),Z3859⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z6096,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u112 Z2061 112),Z7189,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2992,Z5056⟩⟩,⟨⟨⟨Z298,Z5455,Z298,Z298⟩,⟨Z1466,(R (R Z6480 u21 21) u85 85),Z1466,Z1466⟩,⟨Z2313,(R Z7387 u75 75),Z2313,Z2313⟩,Z3264⟩,⟨⟨Z574,Z5707,Z574,Z574⟩,⟨Z1723,(R (R Z6775 u68 68) u75 75),Z1723,Z1723⟩,⟨(R u112 Z2481 112),(R (R Z7645 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3661⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5862,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1924,Z7040,Z1924,Z1924⟩,Z2796,Z3881⟩,⟨⟨(R u32 Z1210 32),Z6164,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2115,(R (R Z7232 u21 21) u85 85),Z2115,Z2115⟩,Z3037,Z5163⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5284,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u89 Z1292 89),(R Z6256 u75 75),(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2172,(R Z7300 u75 75),Z2172,Z2172⟩,Z3105⟩,⟨⟨Z382,Z5500,Z382,Z382⟩,⟨(R u96 Z1558 96),Z6616,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),Z7454,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3394⟩,⟨⟨Z656,Z5772,Z656,Z656⟩,⟨Z1765,(R (R (R Z6821 u21 21) u68 68) u85 85),Z1765,Z1765⟩,⟨Z2628,(R (R Z7670 u21 21) u85 85),Z2628,Z2628⟩,Z3764⟩,⟨⟨Z941,(R (R Z5968 u68 68) u75 75),Z941,Z941⟩,⟨Z1980,(R (R Z7109 u21 21) u85 85),Z1980,Z1980⟩,(R u54 Z2844 54),Z4893⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5369,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 Z1340 89),Z6344,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2226,(R (R (R Z7336 u21 21) u75 75) u85 85),Z2226,Z2226⟩,Z3157⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5582,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1605 96),Z6708,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2404 48),(R (R Z7508 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3456⟩,⟨⟨Z702,Z5805,Z702,Z702⟩,⟨Z1845,(R Z6855 u68 68),Z1845,Z1845⟩,⟨(R Z2677 u115 115),Z7775,(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3824⟩,⟨⟨Z1024,Z6044,Z1024,Z1024⟩,⟨Z2024,Z7157,Z2024,Z2024⟩,(R u113 (R u89 Z2939 89) 113),Z5001⟩⟩,⟨⟨⟨Z286,Z5414,Z286,Z286⟩,⟨(R u32 Z1431 32),Z6424,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2274 112),(R Z7367 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3229⟩,⟨⟨Z506,Z5648,Z506,Z506⟩,⟨(R u96 Z1651 96),(R Z6755 u68 68),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2437 112),(R (R Z7574 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3617⟩,⟨⟨Z747,Z5835,Z747,Z747⟩,⟨Z1899,(R Z6929 u75 75),Z1899,Z1899⟩,(R u54 Z2744 54),Z3863⟩,⟨⟨Z1148,Z6112,Z1148,Z1148⟩,⟨(R u112 Z2070 112),Z7196,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2996,Z5098⟩⟩,⟨⟨⟨Z309,Z5472,Z309,Z309⟩,⟨(R u89 Z1504 89),Z6536,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2326,(R Z7397 u75 75),Z2326,Z2326⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z5732,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6783 u68 68),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2485 112),(R (R Z7650 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3697⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5866,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u54 Z1932 54),Z7052,(R u54 Z1932 54),(R u54 Z1932 54)⟩,(R Z2810 u51 51),Z4716⟩,⟨⟨(R u32 Z1221 32),Z6184,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2133,(R (R Z7237 u21 21) u85 85),Z2133,Z2133⟩,(R Z3047 u115 115),Z5179⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25612 ok25612)
