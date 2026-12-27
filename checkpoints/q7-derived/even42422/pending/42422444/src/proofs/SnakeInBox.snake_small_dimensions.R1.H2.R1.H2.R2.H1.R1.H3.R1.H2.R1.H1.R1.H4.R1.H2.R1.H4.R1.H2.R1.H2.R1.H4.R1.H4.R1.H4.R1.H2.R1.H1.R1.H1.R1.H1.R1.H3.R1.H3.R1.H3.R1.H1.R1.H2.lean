import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s24216 : Store4 := (node (node (node (node (node (node (lf 106505) (lf 9298140884738121613342) (lf 106505) (lf 106505)) (node (lf 9224227824150619963546) (lf 13154656324) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369885) (lf 111061009776666) (lf 8389369885) (lf 8389369885)) (lf 3293467)) (node (node (lf 10671562903) (lf 7527172400960118521908) (lf 10671562903) (lf 10671562903)) (node (lf 1630279) (lf 141303619682354) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 137455463252086) (lf 8255283307) (lf 8255283307)) (lf 3293523)) (node (node (lf 161631833489447) (lf 1116994970625966138) (lf 161631833489447) (lf 161631833489447)) (node (lf 43435743043599) (lf 111059801817096) (lf 43435743043599) (lf 43435743043599)) (lf 66528305913909) (lf 3539327)) (node (node (lf 7583703057) (lf 141300800765985) (lf 7583703057) (lf 7583703057)) (node (lf 65426780905495) (lf 891803990382395404) (lf 65426780905495) (lf 65426780905495)) (lf 2072701) (lf 8043591149838238384156))) (node (node (node (lf 4899151881) (lf 7600959370658021179432) (lf 4899151881) (lf 4899151881)) (node (lf 12685058221) (lf 1157518572789252118) (lf 12685058221) (lf 12685058221)) (node (lf 14967070879) (lf 107763548586026) (lf 14967070879) (lf 14967070879)) (lf 3506473)) (node (node (lf 50031738740763) (lf 9150485880549023481910) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729259986953) (lf 1157559257941311558) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 9076563787469136674854) (lf 1941613) (lf 1941613)) (lf 3195235)) (node (node (lf 15637815465) (lf 9150666034429723279432) (lf 15637815465) (lf 15637815465)) (node (lf 5436448785) (lf 9076545756577952743432) (lf 5436448785) (lf 5436448785)) (lf 69827109511223) (lf 819734305474789392)) (node (node (lf 1499191) (lf 1157540562082611208) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 108856349179916) (lf 8120901719) (lf 8120901719)) (lf 9445872510601273245884) (lf 8043699236229295472668))) (node (node (node (lf 42333143965709) (lf 1116985075021316136) (lf 42333143965709) (lf 42333143965709)) (node (lf 516153) (lf 1157536165243994138) (lf 516153) (lf 516153)) (node (lf 1826977) (lf 16509747250) (lf 1826977) (lf 1826977)) (lf 3391797)) (node (node (lf 990895282853224602) (lf 9298140897932261146678) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1663051) (lf 1157560359734657128) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416012) (lf 1062942977795964970) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3539313)) (node (node (lf 128655344107691) (lf 9150548944137946316878) (lf 128655344107691) (lf 128655344107691)) (node (lf 120410953392339) (lf 9224281838754483224584) (lf 120410953392339) (lf 120410953392339)) (lf 66528306077753) (lf 7895981166252251250712)) (node (node (lf 1107989974220062870) (lf 141300398063628) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52232909905947) (lf 1108015258624950284) (lf 52232909905947) (lf 52232909905947)) (lf 3187075) (lf 7895963155152276619294))) (node (node (node (lf 44531361882121) (lf 963864886713696300) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515681) (lf 93469293297706) (lf 1515681) (lf 1515681)) (node (lf 66528037642281) (lf 115462277578826) (lf 66528037642281) (lf 66528037642281)) (lf 3293511)) (node (node (lf 270367) (lf 7896161328929044070458) (lf 270367) (lf 270367)) (node (lf 59928551710733) (lf 1044909887320064008) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161131920359472) (lf 9224434979833511772202) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3244411)) (node (node (lf 11142112670088899641358) (lf 9298239994716249522262) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 119311307530437) (lf 13288128524) (lf 119311307530437) (lf 119311307530437)) (lf 68727732002875) (lf 7822131141761518780444)) (node (node (lf 1531963) (lf 141296774037518) (lf 1531963) (lf 1531963)) (node (lf 138003407855771) (lf 9076689875064563744782) (lf 138003407855771) (lf 138003407855771)) (lf 3440913) (lf 7822257243650597011486)))) (node (node (node (node (lf 1237129) (lf 1116979577463177246) (lf 1237129) (lf 1237129)) (node (lf 4094124077) (lf 14094180434) (lf 4094124077) (lf 4094124077)) (node (lf 16980353237) (lf 137449289236506) (lf 16980353237) (lf 16980353237)) (lf 3490077)) (node (node (lf 14429905047) (lf 9298140896832749518900) (lf 14429905047) (lf 14429905047)) (node (lf 179225630408775) (lf 1157536168062566468) (lf 179225630408775) (lf 179225630408775)) (node (lf 8255266859) (lf 9076545764274534137878) (lf 8255266859) (lf 8255266859)) (lf 3539285)) (node (node (lf 12282355879) (lf 9298077857433082495048) (lf 12282355879) (lf 12282355879)) (node (lf 14027448519) (lf 134149546344456) (lf 14027448519) (lf 14027448519)) (lf 1675405039931916340) (lf 6862891436130552741904)) (node (node (lf 11879686313) (lf 88519812939784) (lf 11879686313) (lf 11879686313)) (node (lf 122609976631447) (lf 1107976775717404684) (lf 122609976631447) (lf 122609976631447)) (lf 68727731888189) (lf 9150404801462079504412))) (node (node (node (lf 10268844169) (lf 918826691416653864) (lf 10268844169) (lf 10268844169)) (node (lf 16980091053) (lf 1157540563022135318) (lf 16980091053) (lf 16980091053)) (node (lf 778329) (lf 127554758180906) (lf 778329) (lf 778329)) (lf 3260715)) (node (node (lf 120409073901723) (lf 918834387998048310) (lf 120409073901723) (lf 120409073901723)) (node (lf 114912455614661) (lf 1157552661139882058) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129722466349) (lf 1062940778772709414) (lf 62129722466349) (lf 62129722466349)) (lf 3342691)) (node (node (lf 8560118009301034123400) (lf 1117002667207360584) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027448525) (lf 8707628889501600137224) (lf 14027448525) (lf 14027448525)) (lf 1684412239320891446) (lf 9298239956233342550032)) (node (node (lf 30239992635415) (lf 1157559253780561928) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385241) (lf 909835981346619404) (lf 5973385241) (lf 5973385241)) (lf 14093889002893577470014) (lf 8043735265026314502172))) (node (node (node (lf 43432789811215) (lf 783720901618548780) (lf 43432789811215) (lf 43432789811215)) (node (lf 466993) (lf 1157562553523453978) (lf 466993) (lf 466993)) (node (lf 1810593) (lf 115461874925636) (lf 1810593) (lf 1810593)) (lf 3408193)) (node (node (lf 34636696870935) (lf 9298276005921082507318) (lf 34636696870935) (lf 34636696870935)) (node (lf 1486246157188956235) (lf 1126029660020228204) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1135039063399170220) (lf 9002893906963499352106) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3252619)) (node (node (lf 90673421238059478307651596) (lf 1117005965742243918) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119861130461395) (lf 675618010907656204) (lf 119861130461395) (lf 119861130461395)) (lf 113643749955257345633878072) (lf 7896161310237346398232)) (node (node (lf 3825639449) (lf 141301337702412) (lf 3825639449) (lf 3825639449)) (node (lf 67626072629275) (lf 91268994875406) (lf 67626072629275) (lf 67626072629275)) (lf 3318163) (lf 8043555122140730982430))) (node (node (node (lf 936845490254913678) (lf 1080958477025542188) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 2105505) (lf 1157536166317735978) (lf 2105505) (lf 2105505)) (node (lf 1621357445551554600) (lf 135253487173706) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3195211)) (node (node (lf 1319071) (lf 8855401027962940342330) (lf 1319071) (lf 1319071)) (node (lf 100344827939109294114897932) (lf 1125974681820692488) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175145137) (lf 1062960569982206002) (lf 16175145137) (lf 16175145137)) (lf 3391869)) (node (node (lf 11745452199) (lf 9150666044325327929434) (lf 11745452199) (lf 11745452199)) (node (lf 134705007206597) (lf 15838576652) (lf 134705007206597) (lf 134705007206597)) (lf 69827243499579) (lf 9150296715071022415900)) (node (node (lf 32439015923739) (lf 1157560353694859278) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675162) (lf 10066739222) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211543) (lf 9150422816960100646942)))) (node (node (node (node (lf 1368207) (lf 7896026211044618059816) (lf 1368207) (lf 1368207)) (node (lf 8389107765) (lf 17248977012) (lf 8389107765) (lf 8389107765)) (node (lf 6376087631) (lf 108862791794726) (lf 6376087631) (lf 6376087631)) (lf 3211559)) (node (node (lf 10330573028833030774792) (lf 7896044233139708969014) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 13893181639) (lf 1157559257807093828) (lf 13893181639) (lf 13893181639)) (node (lf 15906726091) (lf 747682203894595610) (lf 15906726091) (lf 15906726091)) (lf 3375457)) (node (node (lf 10920940896786848227336) (lf 7896161336625625464904) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 13893197967) (lf 6125012661583527231496) (lf 13893197967) (lf 13893197967)) (lf 139104933028021) (lf 7379409277394614468624)) (node (node (lf 168228903354419) (lf 17248092168) (lf 168228903354419) (lf 168228903354419)) (node (lf 9076798002144061571270) (lf 891806189405683724) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 114852675792889672658419772) (lf 7600896313666168111132))) (node (node (node (lf 13490266249) (lf 9150539916047970631720) (lf 13490266249) (lf 13490266249)) (node (lf 8523341879) (lf 1157560354231730198) (lf 8523341879) (lf 8523341879)) (node (lf 729169) (lf 137450362978346) (lf 729169) (lf 729169)) (lf 3457325)) (node (node (lf 119859250954395) (lf 7896161326730020814902) (lf 119859250954395) (lf 119859250954395)) (node (lf 114912455598217) (lf 1157562556744679498) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429734148749316948012) (lf 9224263840848648126502) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3244397)) (node (node (lf 10994736881380318609451) (lf 963882478899740748) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 16174948557) (lf 8560172030501967134728) (lf 16174948557) (lf 16174948557)) (lf 136905775308983) (lf 6862891440528599253016)) (node (node (lf 93696104730989123407757334) (lf 88520215609356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384981) (lf 1107994367903711244) (lf 14564384981) (lf 14564384981)) (lf 2105473) (lf 9298140883638609985564))) (node (node (node (lf 13892722831) (lf 9297996777246626889772) (lf 13892722831) (lf 13892722831)) (node (lf 1564857) (lf 1157533967026012198) (lf 1564857) (lf 1564857)) (node (lf 2105553) (lf 137452107808836) (lf 2105553) (lf 2105553)) (lf 3522881)) (node (node (lf 86441664369572614550798358) (lf 8043681238323460374586) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1053962173398221003) (lf 1157562559697469558) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16108044462) (lf 7748542331546732412970) (lf 16108044462) (lf 16108044462)) (lf 3408249)) (node (node (lf 12684992683) (lf 963886876946251860) (lf 12684992683) (lf 12684992683)) (node (lf 1744981) (lf 945833992576417804) (lf 1744981) (lf 1744981)) (lf 9445854497302812229816) (lf 6198817663272125448220)) (node (node (lf 8120639513) (lf 141303619682316) (lf 8120639513) (lf 8120639513)) (node (lf 121510733439131) (lf 108861181181966) (lf 121510733439131) (lf 121510733439131)) (lf 3482023) (lf 8043591150937750011934))) (node (node (node (lf 30238650343447) (lf 837765196658720814) (lf 30238650343447) (lf 30238650343447)) (node (lf 5167980613) (lf 1157559256062263338) (lf 5167980613) (lf 5167980613)) (node (lf 132506789159081) (lf 134154512400466) (lf 132506789159081) (lf 132506789159081)) (lf 3342667)) (node (node (lf 12148121769) (lf 8855419042361449857082) (lf 12148121769) (lf 12148121769)) (node (lf 130306155323589) (lf 9002650693891923230728) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443662547) (lf 9224281872839343685702) (lf 16443662547) (lf 16443662547)) (lf 3506557)) (node (node (lf 11745419407) (lf 1117012562812010586) (lf 11745419407) (lf 11745419407)) (node (lf 1098997070630109380) (lf 747680004065902604) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 138005018534075) (lf 8043537106642709839900)) (node (node (lf 138001394393259) (lf 10805788698) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241869909) (lf 115458787917846) (lf 6241869909) (lf 6241869909)) (lf 3375385) (lf 9150485867354883948574)))) (node (node (node (node (lf 1630375) (lf 8043618178033072422952) (lf 1630375) (lf 1630375)) (node (lf 12685107381) (lf 16778535034) (lf 12685107381) (lf 12685107381)) (node (lf 8523604047) (lf 134151559610406) (lf 8523604047) (lf 8523604047)) (lf 3326247)) (node (node (lf 1269787) (lf 837769594705231926) (lf 1269787) (lf 1269787)) (node (lf 1646665) (lf 1157540566243360838) (lf 1646665) (lf 1646665)) (node (lf 1925291) (lf 7305676356389798494246) (lf 1925291) (lf 1925291)) (lf 3490145)) (node (node (lf 15637749927) (lf 8855401035659521736776) (lf 15637749927) (lf 15637749927)) (node (lf 8191291231262545068174) (lf 7748380183268449107976) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1117027414004367540) (lf 7895963147455695224848)) (node (node (lf 11363716799950966136882) (lf 141296371384328) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9076798002144061472918) (lf 1098971775351734284) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 139105067245805) (lf 9150422815860589019164))) (node (node (node (lf 900812294652559497) (lf 981877086199955496) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12819325103) (lf 1157518573057687578) (lf 12819325103) (lf 12819325103)) (node (lf 1827037) (lf 14093533234) (lf 1827037) (lf 1827037)) (lf 3227955)) (node (node (lf 10478164998020239958042) (lf 9150548930943806783542) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8560262142083443769540) (lf 1157560358258262098) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104396091597) (lf 9076743931454231822374) (lf 139104396091597) (lf 139104396091597)) (lf 3441009)) (node (node (lf 102816082665643) (lf 1080976069211586636) (lf 102816082665643) (lf 102816082665643)) (node (lf 1522266157846528083) (lf 9002902895471056437256) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 136356019486902) (lf 6862900447727854010392)) (node (node (lf 1107989974287311014) (lf 141298384551948) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564368537) (lf 1107996566926999564) (lf 14564368537) (lf 14564368537)) (lf 1056881) (lf 1116978477951549468))) (node (node (node (lf 927837191354318991) (lf 918828890439909420) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1548465) (lf 1157554857747251238) (lf 1548465) (lf 1548465)) (node (lf 1990891) (lf 129755660517446) (lf 1990891) (lf 1990891)) (lf 3162439)) (node (node (lf 8191210140627843104918) (lf 8855355991966666555450) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128657491869899) (lf 747672307484426248) (lf 128657491869899) (lf 128657491869899)) (node (lf 1974385) (lf 9224281857446180896810) (lf 1974385) (lf 1974385)) (lf 3506553)) (node (node (lf 1062952877965025450) (lf 8855419057754612645974) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 64327672045651) (lf 11140382732) (lf 64327672045651) (lf 64327672045651)) (lf 69827377979499) (lf 6862900449926877265948)) (node (node (lf 12416622761) (lf 10805690382) (lf 12416622761) (lf 12416622761)) (node (lf 138003676356811) (lf 134149948997646) (lf 138003676356811) (lf 138003676356811)) (lf 3244303) (lf 9150404802561591132190))) (node (node (node (lf 1252030385236410391) (lf 1135002772065714222) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 117111747322053) (lf 141300800766002) (lf 117111747322053) (lf 117111747322053)) (node (lf 131957033337000) (lf 134156257230956) (lf 131957033337000) (lf 131957033337000)) (lf 3162451)) (node (node (lf 1474732) (lf 9150666026733141884986) (lf 1474732) (lf 1474732)) (node (lf 1062970472298815690) (lf 93467615510536) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1126035163149394130) (lf 9224480033421971603530) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3408255)) (node (node (lf 7583703087) (lf 1135039055949430896) (lf 7583703087) (lf 7583703087)) (node (lf 65426781003847) (lf 882790193923571724) (lf 65426781003847) (lf 65426781003847)) (lf 1135045111048782010) (lf 9297933718055750565916)) (node (node (lf 138001260044443) (lf 11408850977) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369941) (lf 135249997512726) (lf 8389369941) (lf 8389369941)) (lf 3490073) (lf 8043735266125826129950))))) (node (node (node (node (node (lf 565257) (lf 981871588641816606) (lf 565257) (lf 565257)) (node (lf 1126003273486385306) (lf 13288874054) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14832853205) (lf 115459056353306) (lf 14832853205) (lf 14832853205)) (lf 3391773)) (node (node (lf 118209782161559) (lf 918833288486420532) (lf 118209782161559) (lf 118209782161559)) (node (lf 47834058006599) (lf 141303753916466) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742795) (lf 6125012669280108625942) (lf 7315742795) (lf 7315742795)) (lf 3342675)) (node (node (lf 161631833538599) (lf 1135009369135480890) (lf 161631833538599) (lf 161631833538599)) (node (lf 52232104501263) (lf 115457848393736) (lf 52232104501263) (lf 52232104501263)) (lf 68727329169461) (lf 5829855753602429288464)) (node (node (lf 11879702701) (lf 134151224172660) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151126) (lf 909818389160312844) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 68727732084845) (lf 6863008536317934354460))) (node (node (node (lf 22541666230281) (lf 7822320299542938452008) (lf 22541666230281) (lf 22541666230281)) (node (lf 12685058205) (lf 141297310908438) (lf 12685058205) (lf 12685058205)) (node (lf 14967038159) (lf 108863060230186) (lf 14967038159) (lf 14967038159)) (lf 3522857)) (node (node (lf 1270064576834289691) (lf 900819989488533558) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 57729259970569) (lf 1157560357452955718) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930667) (lf 9224137740059081523238) (lf 68727060930667) (lf 68727060930667)) (lf 3228003)) (node (node (lf 12416524425) (lf 9298239987019668127816) (lf 12416524425) (lf 12416524425)) (node (lf 7583965257) (lf 9224119709167897591816) (lf 7583965257) (lf 7583965257)) (lf 66528440148023) (lf 8043618164838932889616)) (node (node (lf 31339772796967) (lf 1157552656710696968) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401625) (lf 891820483057057804) (lf 5973401625) (lf 5973401625)) (lf 69827243728991) (lf 918820094346887196))) (node (node (node (lf 42334217707533) (lf 1134999473530830888) (lf 42334217707533) (lf 42334217707533)) (node (lf 516145) (lf 1157540563290570778) (lf 516145) (lf 516145)) (node (lf 1810649) (lf 16778215474) (lf 1810649) (lf 1810649)) (lf 3424567)) (node (node (lf 120958896832669) (lf 9150666024534118629430) (lf 120958896832669) (lf 120958896832669)) (node (lf 50033081294923) (lf 1157562558757945448) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135039063399415980) (lf 1125993373518676010) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3178869)) (node (node (lf 128655344124075) (lf 963883578411368526) (lf 128655344124075) (lf 128655344124075)) (node (lf 133605361361107) (lf 9003074032256896827400) (lf 133605361361107) (lf 133605361361107)) (lf 113643749955258445950943288) (lf 819738703521300504)) (node (node (lf 3825655833) (lf 141300532297740) (lf 3825655833) (lf 3825655833)) (node (lf 67626072694859) (lf 1126029657402867724) (lf 67626072694859) (lf 67626072694859)) (lf 3219847) (lf 8043537107742221467678))) (node (node (node (lf 82209907429036952849072140) (lf 8855419034664868462636) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 2105529) (lf 141298653085738) (lf 2105529) (lf 2105529)) (node (lf 62129453998121) (lf 127556905664586) (lf 62129453998121) (lf 62129453998121)) (lf 3342663)) (node (node (lf 270365) (lf 8043735281518988918842) (lf 270365) (lf 270365)) (node (lf 59928551661581) (lf 1062924286097981448) (lf 59928551661581) (lf 59928551661581)) (node (lf 111225898279994892218925104) (lf 9224471008630530801706) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3277179)) (node (node (lf 11879702699) (lf 1080981566769725526) (lf 11879702699) (lf 11879702699)) (node (lf 121510330785989) (lf 13556596748) (lf 121510330785989) (lf 121510330785989)) (lf 68727731871803) (lf 7895918118056491204636)) (node (node (lf 33539064487963) (lf 1157533965415399438) (lf 33539064487963) (lf 33539064487963)) (node (lf 138003407790235) (lf 84672461881366) (lf 138003407790235) (lf 138003407790235)) (lf 3457297) (lf 7896044219945569435678)))) (node (node (node (node (lf 1368201) (lf 1134993975972691998) (lf 1368201) (lf 1368201)) (node (lf 4094124061) (lf 17248698450) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 93469628776486) (lf 14832803997) (lf 14832803997)) (lf 3359007)) (node (node (lf 963870386419859607) (lf 981883683269722164) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 179226167279687) (lf 1157540566109143108) (lf 179226167279687) (lf 179226167279687)) (node (lf 7181262891) (lf 7453250300183650320406) (lf 7181262891) (lf 7181262891)) (lf 3490135)) (node (node (lf 100067236446375) (lf 918844283602698312) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912858267791) (lf 135249057988616) (lf 114912858267791) (lf 114912858267791)) (lf 136905641320629) (lf 8043483056850111528976)) (node (node (lf 11879686289) (lf 141296371073032) (lf 11879686289) (lf 11879686289)) (node (lf 135804116164807) (lf 1125991174495322124) (lf 135804116164807) (lf 135804116164807)) (lf 68727329366109) (lf 819740902544556060))) (node (node (node (lf 13490069641) (lf 7896134297435675148328) (lf 13490069641) (lf 13490069641)) (node (lf 4228341791) (lf 1044923634303172630) (lf 4228341791) (lf 4228341791)) (node (lf 778321) (lf 129753781469226) (lf 778321) (lf 778321)) (lf 3309867)) (node (node (lf 102265185861787) (lf 7896134305132256542774) (lf 102265185861787) (lf 102265185861787)) (node (lf 119310502125765) (lf 1157554860163170378) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792233005) (lf 9076680881059448520742) (lf 68726792233005) (lf 68726792233005)) (lf 3178857)) (node (node (lf 1400875) (lf 1135017065716875336) (lf 1400875) (lf 1400875)) (node (lf 14027448521) (lf 9224137723566407106568) (lf 14027448521) (lf 14027448521)) (lf 1684415537855774774) (lf 1080943083862753296)) (node (node (lf 65424633258023) (lf 1157560353292206088) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901705) (lf 945864778902454284) (lf 8120901705) (lf 8120901705)) (lf 115457138711704186634616894) (lf 8855401011470265925660))) (node (node (node (lf 1216014782356914191) (lf 7896026213243641315372) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1056825) (lf 765703206922960934) (lf 1056825) (lf 1056825)) (node (lf 1777873) (lf 129755526299716) (lf 1777873) (lf 1777873)) (lf 3440961)) (node (node (lf 52228882915351) (lf 1116992771602710582) (lf 52228882915351) (lf 52228882915351)) (node (lf 1486246157188972619) (lf 1157562559026380908) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16175161519) (lf 9224254835848416624682) (lf 16175161519) (lf 16175161519)) (lf 3277175)) (node (node (lf 11068532865974057410572) (lf 1135020364251758670) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 133055269994707) (lf 747675606019325964) (lf 133055269994707) (lf 133055269994707)) (lf 136905775554793) (lf 9298239960631389061144)) (node (node (lf 8120639541) (lf 141302814277644) (lf 8120639541) (lf 8120639541)) (node (lf 104576584825608357357895706) (lf 93468018163726) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3350935) (lf 6862972508620426952734))) (node (node (node (lf 7674638256168252850312) (lf 1135001672554086444) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9445588753034933305504) (lf 1157540564364312618) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621361843598065704) (lf 137452510462026) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3244363)) (node (node (lf 1319069) (lf 9150548933142830039098) (lf 1319069) (lf 1319069)) (node (lf 114912724082885) (lf 78074452492296) (lf 114912724082885) (lf 114912724082885)) (node (lf 9445818463007429755056) (lf 1126010965704917042) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3416479)) (node (node (lf 12819226795) (lf 9298239996915272777818) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834406084) (lf 16375513100) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 67627146502203) (lf 9297870667660967264284)) (node (node (lf 67623924949035) (lf 1125988427059118094) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029609626) (lf 107762206408726) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277079) (lf 9297996769550045495326)))) (node (node (node (node (lf 1630351) (lf 8855256902879259574312) (lf 1630351) (lf 1630351)) (node (lf 4094009373) (lf 16510099574) (lf 4094009373) (lf 4094009373)) (node (lf 8523604059) (lf 111061815083046) (lf 8523604059) (lf 8523604059)) (lf 3227943)) (node (node (lf 972878685320454294) (lf 8043618185729653817398) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 14430052551) (lf 1157560357318737988) (lf 14430052551) (lf 14430052551)) (node (lf 15906726059) (lf 8707610884998695272474) (lf 15906726059) (lf 15906726059)) (lf 3408225)) (node (node (lf 11879653543) (lf 8855392028460266979400) (lf 11879653543) (lf 11879653543)) (node (lf 14966972615) (lf 7231817306008113594376) (lf 14966972615) (lf 14966972615)) (lf 136905641074869) (lf 7600770206279531741200)) (node (node (lf 168229171789875) (lf 1157507576733286408) (lf 168229171789875) (lf 168229171789875)) (node (lf 8191327264458147414166) (lf 909820588183601164) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 114852675792889672658288700) (lf 7822257242551085383708))) (node (node (node (lf 110511187435657) (lf 8855401018067335692328) (lf 110511187435657) (lf 110511187435657)) (node (lf 8523341871) (lf 1125988427595989014) (lf 8523341871) (lf 8523341871)) (node (lf 1056857) (lf 13153894450) (lf 1056857) (lf 1056857)) (lf 3506477)) (node (node (lf 119859250970779) (lf 954863185017077814) (lf 119859250970779) (lf 119859250970779)) (node (lf 128107668906181) (lf 1157552661676752978) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429788191944845393964) (lf 9076707902657212792870) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3285391)) (node (node (lf 1342130966160048171) (lf 8855419052257054507084) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 14027432081) (lf 9002893888271801679880) (lf 14027432081) (lf 14027432081)) (lf 135805995245751) (lf 7895909108658213191704)) (node (node (lf 135802102669479) (lf 1318924) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 1126008766681628684) (lf 14564384969) (lf 14564384969)) (lf 1056895) (lf 981870489130188828))) (node (node (node (lf 11745353871) (lf 837764097147093036) (lf 11745353871) (lf 11745353871)) (node (lf 1564849) (lf 1157536166049300518) (lf 1564849) (lf 1564849)) (node (lf 1712289) (lf 111063962566726) (lf 1712289) (lf 1712289)) (lf 3547567)) (node (node (lf 86441664369572614550765582) (lf 9298059835337991585850) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 119860593524939) (lf 639585914816921608) (lf 119860593524939) (lf 119860593524939)) (node (lf 131957100495022) (lf 8560199070791429079082) (lf 131957100495022) (lf 131957100495022)) (lf 3424633)) (node (node (lf 15906218155) (lf 9150666041026793046100) (lf 15906218155) (lf 15906218155)) (node (lf 48933972369477) (lf 1107963581577674764) (lf 48933972369477) (lf 48933972369477)) (lf 9445854497302006923448) (lf 6346391615862070296604)) (node (node (lf 12416639157) (lf 141303753916428) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066955) (lf 111060204470286) (lf 122610245066955) (lf 122610245066955)) (lf 3514795) (lf 6863008537417445982238))) (node (node (node (lf 47830836387863) (lf 918829989951537198) (lf 47830836387863) (lf 47830836387863)) (node (lf 5704851525) (lf 1157560355573907498) (lf 5704851525) (lf 5704851525)) (node (lf 136904835670185) (lf 135254024044626) (lf 136904835670185) (lf 136904835670185)) (lf 3391821)) (node (node (lf 12081004712) (lf 9150566947541339553850) (lf 12081004712) (lf 12081004712)) (node (lf 130306960629957) (lf 9224011622776840503304) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846348531) (lf 9224317903835385970762) (lf 16846348531) (lf 16846348531)) (lf 3539325)) (node (node (lf 7010555477762724118670) (lf 1135026961321525338) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1098999269653364932) (lf 909809593067159564) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 138004481663163) (lf 6862963500321660567580)) (node (node (lf 138001394393243) (lf 17248239642) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241869901) (lf 127553416003606) (lf 6241869901) (lf 6241869901)) (lf 3408153) (lf 8043699237328807100446)))) (node (node (node (node (lf 1122313) (lf 9297996775047603634216) (lf 1122313) (lf 1122313)) (node (lf 12685107373) (lf 16778272890) (lf 12685107373) (lf 12685107373)) (node (lf 8523603999) (lf 135251071254566) (lf 8523603999) (lf 8523603999)) (lf 3408169)) (node (node (lf 32437673631771) (lf 7822320307239519846454) (lf 32437673631771) (lf 32437673631771)) (node (lf 48933166964805) (lf 1157552660871446598) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846250187) (lf 7748398214159633039398) (lf 16846250187) (lf 16846250187)) (lf 3514795)) (node (node (lf 128104984289447) (lf 9150548940839411433544) (lf 128104984289447) (lf 128104984289447)) (node (lf 7583965263) (lf 8560036922513145774088) (lf 7583965263) (lf 7583965263)) (lf 1135043461982617780) (lf 7895981161854204739600)) (node (node (lf 1387172460931514421) (lf 1157532865501102088) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 9076798001593970114710) (lf 1107978974740693004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139105067180253) (lf 9297996768450533867548))) (node (node (node (lf 1946296333) (lf 9298239969427482083368) (lf 1946296333) (lf 1946296333)) (node (lf 12819325087) (lf 141297579343898) (lf 12819325087) (lf 12819325087)) (node (lf 1827033) (lf 15570108466) (lf 1827033) (lf 1827033)) (lf 3277107)) (node (node (lf 85837127663781805736280076) (lf 9298122883533751631926) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7969930299079227113608) (lf 1157562557281550418) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139104396091565) (lf 9076861025044543668262) (lf 139104396091565) (lf 139104396091565)) (lf 3457393)) (node (node (lf 129205167038635) (lf 9298276018015710412876) (lf 129205167038635) (lf 129205167038635)) (node (lf 185823237144659) (lf 9224263824355973709832) (lf 185823237144659) (lf 185823237144659)) (lf 135805928128694) (lf 7379409281792660979736)) (node (node (lf 1107989974287310998) (lf 141298653020172) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16711885001) (lf 1126010965704917004) (lf 16711885001) (lf 16711885001)) (lf 2105597) (lf 1134992876461064220))) (node (node (node (lf 9346855575561) (lf 8855401020266358947884) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548449) (lf 1157559255793827878) (lf 1548449) (lf 1548449)) (node (lf 1982698) (lf 134153707094086) (lf 1982698) (lf 1982698)) (lf 3211591)) (node (node (lf 8191210140627843104910) (lf 9150503897146556252218) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1679437) (lf 765686706262343688) (lf 1679437) (lf 1679437)) (node (lf 62129722695761) (lf 9224317886243199926314) (lf 62129722695761) (lf 62129722695761)) (lf 3539321)) (node (node (lf 1433647) (lf 9298140915524447191126) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 11408850956) (lf 64327135158341) (lf 64327135158341)) (lf 69827377979483) (lf 7379409283991684235292)) (node (node (lf 12416622745) (lf 17248141326) (lf 12416622745) (lf 12416622745)) (node (lf 138003676356763) (lf 135249460641806) (lf 138003676356763) (lf 138003676356763)) (lf 3293455) (lf 7379535385880762466334))) (node (node (node (lf 1252047977422454807) (lf 9150404814656219037748) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 13691846853) (lf 141301337702450) (lf 13691846853) (lf 13691846853)) (node (lf 136355079848104) (lf 135255768875116) (lf 136355079848104) (lf 136355079848104)) (lf 3195219)) (node (node (lf 1368103) (lf 9298239979323086733370) (lf 1368103) (lf 1368103)) (node (lf 1062970472298815684) (lf 9127215112) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 2007157) (lf 3441023)) (node (node (lf 3288702993) (lf 1135043453995942008) (lf 3288702993) (lf 3288702993)) (node (lf 47834326425623) (lf 891797393312530444) (lf 47834326425623) (lf 47834326425623)) (lf 1135045110511911098) (lf 6862972507520915324956)) (node (node (lf 855787295844155546) (lf 11409825834) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6241820701) (lf 137449020801046) (lf 6241820701) (lf 6241820701)) (lf 3522841) (lf 8043744273325080887326))))) (node (node (node (node (node (lf 565261) (lf 9298239963929923944478) (lf 565261) (lf 565261)) (node (lf 1126004372998013082) (lf 17248600134) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832853197) (lf 129752707727386) (lf 14832853197) (lf 14832853197)) (lf 3440925)) (node (node (lf 14429708439) (lf 8855419039062914973748) (lf 14429708439) (lf 14429708439)) (node (lf 1468220762757857351) (lf 141304022384690) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 7315742763) (lf 7305658333195195957270) (lf 7315742763) (lf 7315742763)) (lf 3391829)) (node (node (lf 100617059377319) (lf 8855355999663247949896) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027448523) (lf 127552476479496) (lf 14027448523) (lf 14027448523)) (lf 1675407239156768852) (lf 7895891089861657165840)) (node (node (lf 11879702697) (lf 141304022384673) (lf 11879702697) (lf 11879702697)) (node (lf 122609976631495) (lf 945847186716147724) (lf 122609976631495) (lf 122609976631495)) (lf 68727732019293) (lf 7896026204447548293148))) (node (node (node (lf 40133852274697) (lf 7896107275837910876200) (lf 40133852274697) (lf 40133852274697)) (node (lf 16980091061) (lf 1157533965952270358) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 111062083518506) (lf 14967038111) (lf 14967038111)) (lf 3195179)) (node (node (lf 102815008792731) (lf 7896125297933001785398) (lf 102815008792731) (lf 102815008792731)) (node (lf 57729796874249) (lf 1157562556476244038) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930637) (lf 909818389160411174) (lf 68727060930637) (lf 68727060930637)) (lf 3260771)) (node (node (lf 15637881001) (lf 1080973870188331080) (lf 15637881001) (lf 15637881001)) (node (lf 5436416017) (lf 7231889363602151653384) (lf 5436416017) (lf 5436416017)) (lf 69826975031351) (lf 9150485859658302554128)) (node (node (lf 31339772796951) (lf 1157554855733985288) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973385289) (lf 1044942872669356044) (lf 5973385289) (lf 5973385289)) (lf 69827243728959) (lf 8043708243428550230044))) (node (node (node (lf 42334217805837) (lf 8855220876281263800364) (lf 42334217805837) (lf 42334217805837)) (node (lf 499769) (lf 1157552657918656538) (lf 499769) (lf 499769)) (node (lf 1810641) (lf 108864805060676) (lf 1810641) (lf 1810641)) (lf 3350935)) (node (node (lf 1302559) (lf 9298239977124063477814) (lf 1302559) (lf 1302559)) (node (lf 58829979639883) (lf 1157559260491448428) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080994218401956012) (lf 7305793452179133595690) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3277173)) (node (node (lf 1417261) (lf 9150666037728258162766) (lf 1417261) (lf 1417261)) (node (lf 133605361377491) (lf 9224470989938833129480) (lf 133605361377491) (lf 133605361377491)) (lf 113643749955258445950812216) (lf 8043618169236979400728)) (node (node (lf 8120639543) (lf 141300800765964) (lf 8120639543) (lf 8120639543)) (node (lf 50033349713947) (lf 82472901722126) (lf 50033349713947) (lf 50033349713947)) (lf 3252619) (lf 6862963501421172195358))) (node (node (node (lf 82209907429036952849072136) (lf 9298140892434703007788) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1450145) (lf 1157532867782803498) (lf 1450145) (lf 1450145)) (node (lf 66527500509225) (lf 129755928952906) (lf 66527500509225) (lf 66527500509225)) (lf 3424585)) (node (node (lf 270361) (lf 8855392020763685584954) (lf 270361) (lf 270361)) (node (lf 100344237589254090412032012) (lf 1098953083653816328) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175177961) (lf 9224480015829785559082) (lf 16175177961) (lf 16175177961)) (lf 3342715)) (node (node (lf 11879702695) (lf 9298276023513268551766) (lf 11879702695) (lf 11879702695)) (node (lf 134704470319301) (lf 14093533196) (lf 134704470319301) (lf 134704470319301)) (lf 69827243630683) (lf 8043492070646436053020)) (node (node (lf 67624059232283) (lf 1157536164438687758) (lf 67624059232283) (lf 67624059232283)) (node (lf 9224371956933029675210) (lf 91269531746326) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490065) (lf 8043618172535514284062)))) (node (node (node (node (lf 1630345) (lf 7379517376979811090472) (lf 1630345) (lf 1630345)) (node (lf 8389107771) (lf 17248878696) (lf 8389107771) (lf 8389107771)) (node (lf 16980353229) (lf 11140481062) (lf 16980353229) (lf 16980353229)) (lf 3490079)) (node (node (lf 10330573028833030774806) (lf 1080962875072053300) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 179226167328839) (lf 1157552660737228868) (lf 179226167328839) (lf 179226167328839)) (node (lf 1941739) (lf 9224281846451064619030) (lf 1941739) (lf 1941739)) (lf 3391835)) (node (node (lf 1384489) (lf 8855365006862502707272) (lf 1384489) (lf 1384489)) (node (lf 13893198023) (lf 137448081276936) (lf 13893198023) (lf 13893198023)) (lf 134706483601589) (lf 6715326490739862650896)) (node (node (lf 16174686381) (lf 1157503178686709768) (lf 16174686381) (lf 16174686381)) (node (lf 135804116164759) (lf 93461844148236) (lf 135804116164759) (lf 135804116164759)) (lf 68727329366077) (lf 7379535384781250838556))) (node (node (node (lf 11342651529) (lf 8855364989270316662824) (lf 11342651529) (lf 11342651529)) (node (lf 8523341883) (lf 1157552657650221078) (lf 8523341883) (lf 8523341883)) (node (lf 761945) (lf 134151828045866) (lf 761945) (lf 761945)) (lf 3326251)) (node (node (lf 119857371906203) (lf 8855364996966898057270) (lf 119857371906203) (lf 119857371906203)) (node (lf 128106595147973) (lf 1157559258209747018) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429788193594314408012) (lf 7748524314949199642662) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3211625)) (node (node (lf 58827831894059) (lf 8855401037858544992332) (lf 58827831894059) (lf 58827831894059)) (node (lf 16174948559) (lf 882780298319118344) (lf 16174948559) (lf 16174948559)) (lf 136905775538391) (lf 1134986279391297552)) (node (node (lf 65424633258007) (lf 1125988426656464904) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973286937) (lf 1062958370958917644) (lf 5973286937) (lf 5973286937)) (lf 14093889002893577273406) (lf 8855419025868775440412))) (node (node (node (lf 1216014783430656015) (lf 819749698637578284) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 96718788214909369626001440) (lf 1157518573862993958) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105561) (lf 134153572876356) (lf 2105561) (lf 2105561)) (lf 3473729)) (node (node (lf 52228882915343) (lf 1135007170112225334) (lf 52228882915343) (lf 52228882915343)) (node (lf 120410416455883) (lf 1157560360539963508) (lf 120410416455883) (lf 120410416455883)) (node (lf 16174932143) (lf 7453376411968333201450) (lf 16174932143) (lf 16174932143)) (lf 3309943)) (node (node (lf 11879686315) (lf 8043744303011894837332) (lf 11879686315) (lf 11879686315)) (node (lf 133055538430163) (lf 78068681129996) (lf 133055538430163) (lf 133055538430163)) (lf 136905775456441) (lf 1080947481909264408)) (node (node (lf 3825541145) (lf 141303082745868) (lf 3825541145) (lf 3825541145)) (node (lf 121510733439179) (lf 9529868302) (lf 121510733439179) (lf 121510733439179)) (lf 3416479) (lf 8043564129339985739806))) (node (node (node (lf 936845490254913672) (lf 8043618181331607306286) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1613893) (lf 1157552658992398378) (lf 1613893) (lf 1613893)) (node (lf 136905372803273) (lf 127557442535506) (lf 136905372803273) (lf 136905372803273)) (lf 3260747)) (node (node (lf 1319065) (lf 9298122885732774887482) (lf 1319065) (lf 1319065)) (node (lf 121509793849541) (lf 6124958618387998687240) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577896691) (lf 9076689904751377694788) (lf 16577896691) (lf 16577896691)) (lf 3441021)) (node (node (lf 11745452175) (lf 1080983765792981082) (lf 11745452175) (lf 11745452175)) (node (lf 990910679573217476) (lf 16509747212) (lf 990910679573217476) (lf 990910679573217476)) (lf 13946306041455445885018) (lf 711654511487467548)) (node (node (lf 67623924949019) (lf 1157562552718147598) (lf 67623924949019) (lf 67623924949019)) (node (lf 9224362949183415074970) (lf 108861718052886) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293463) (lf 837756400565698590)))) (node (node (node (node (lf 1368215) (lf 9150404808059149271080) (lf 1368215) (lf 1368215)) (node (lf 8389107757) (lf 17248993398) (lf 8389107757) (lf 8389107757)) (node (lf 6376087583) (lf 115459861659686) (lf 6376087583) (lf 6376087583)) (lf 3260711)) (node (node (lf 7969822190145161576584) (lf 9150422830154240180278) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 14430101703) (lf 1157562556342026308) (lf 14430101703) (lf 14430101703)) (node (lf 2056427) (lf 765703199473877030) (lf 2056427) (lf 2056427)) (lf 3440993)) (node (node (lf 12416524455) (lf 9150539933640156676168) (lf 12416524455) (lf 12416524455)) (node (lf 122609439662223) (lf 747672308289945608) (lf 122609439662223) (lf 122609439662223)) (lf 1135043461982863572) (lf 7895918111459421437968)) (node (node (lf 168229171806259) (lf 1157509775756574728) (lf 168229171806259) (lf 168229171806259)) (node (lf 9076798002144061571222) (lf 1044928579017981964) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 114852675792889672121417788) (lf 8043618171436002656284))) (node (node (node (lf 110512261177481) (lf 9150548923247225389096) (lf 110512261177481) (lf 110512261177481)) (node (lf 8523341855) (lf 1157562553255018518) (lf 8523341855) (lf 8523341855)) (node (lf 1056849) (lf 13288128562) (lf 1056849) (lf 1056849)) (lf 3457327)) (node (node (lf 33537051025421) (lf 8043744286519220420662) (lf 33537051025421) (lf 33537051025421)) (node (lf 119310502109321) (lf 1157554860700041298) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873101) (lf 9224281855247157641254) (lf 132507057873101) (lf 132507057873101)) (lf 3375473)) (node (node (lf 1342130966965354539) (lf 9150666036628746534988) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 16174948553) (lf 9224254817156718952456) (lf 16174948553) (lf 16174948553)) (lf 136356019716310) (lf 8043483061248158040088)) (node (node (lf 135801968320663) (lf 2105356) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368585) (lf 1044946171204288524) (lf 14564368585) (lf 14564368585)) (lf 1056893) (lf 9298239962830412316700))) (node (node (node (lf 13892837519) (lf 7527172396562072010796) (lf 13892837519) (lf 13892837519)) (node (lf 1564833) (lf 1157540564095877158) (lf 1564833) (lf 1564833)) (node (lf 9445732885817342951584) (lf 115462009143366) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3178821)) (node (node (lf 87421577519247) (lf 900822188511789114) (lf 87421577519247) (lf 87421577519247)) (node (lf 128656686547147) (lf 9126903816) (lf 128656686547147) (lf 128656686547147)) (node (lf 16107815086) (lf 8707773023381373927466) (lf 16107815086) (lf 16107815086)) (lf 3449251)) (node (node (lf 130304812884139) (lf 1080980467258097748) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327403610195) (lf 10066509836) (lf 64327403610195) (lf 64327403610195)) (lf 9445854496202495295672) (lf 6420178592157042720796)) (node (node (lf 12416639145) (lf 137449758998540) (lf 12416639145) (lf 12416639145)) (node (lf 138003676356819) (lf 115458251046926) (lf 138003676356819) (lf 138003676356819)) (lf 3547567) (lf 7896026205547059920926))) (node (node (node (lf 47832447000599) (lf 9298239972726016966702) (lf 47832447000599) (lf 47832447000599)) (node (lf 5704884293) (lf 1157562554597195818) (lf 5704884293) (lf 5704884293)) (node (lf 136355549880520) (lf 137453047332946) (lf 136355549880520) (lf 136355549880520)) (lf 3457357)) (node (node (lf 1409192) (lf 9298140900131284402234) (lf 1409192) (lf 1409192)) (node (lf 8707854109071898132676) (lf 82472499068936) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880275) (lf 9224416983027188301898) (lf 16577880275) (lf 16577880275)) (lf 3359103)) (node (node (lf 3288719401) (lf 9298276037806919712880) (lf 3288719401) (lf 3288719401)) (node (lf 1098999269854716100) (lf 1107967979624251404) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 1135045111048913114) (lf 7895981168451274506268)) (node (node (lf 138001528610987) (lf 11141390374) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389369947) (lf 129752439291926) (lf 8389369947) (lf 8389369947)) (lf 3424537) (lf 8043708244528061857822)))) (node (node (node (node (lf 1677860873) (lf 837761898123837480) (lf 1677860873) (lf 1677860873)) (node (lf 12685107357) (lf 17249026170) (lf 12685107357) (lf 12685107357)) (node (lf 14967070935) (lf 137450094542886) (lf 14967070935) (lf 14967070935)) (lf 3424553)) (node (node (lf 50029859676187) (lf 7896107283534492270646) (lf 50029859676187) (lf 50029859676187)) (node (lf 57729259987013) (lf 1062958374515998790) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 8707628905994274553894) (lf 16846250155) (lf 16846250155)) (lf 3539297)) (node (node (lf 128105521160359) (lf 9298140907827865796680) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436465169) (lf 8707610875103090622472) (lf 5436465169) (lf 5436465169)) (lf 2023543) (lf 7896026197850478526480)) (node (node (lf 16443187381) (lf 1157533965012746248) (lf 16443187381) (lf 16443187381)) (node (lf 5973401685) (lf 1125993373518610444) (lf 5973401685) (lf 5973401685)) (lf 9445872513900345000124) (lf 837755301054070812))) (node (node (node (lf 3020038157) (lf 1080956278002286632) (lf 3020038157) (lf 3020038157)) (node (lf 12819292335) (lf 1157532866709061658) (lf 12819292335) (lf 12819292335)) (node (lf 1827025) (lf 15838576690) (lf 1827025) (lf 1827025)) (lf 3309875)) (node (node (lf 10478164998020239958028) (lf 8855419040162426601526) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8560262142083443769480) (lf 1157554862176436328) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507057627309) (lf 891806189405749290) (lf 132507057627309) (lf 132507057627309)) (lf 3482023)) (node (node (lf 1053944579064430763) (lf 1117004866230616140) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 185823505580115) (lf 9002920909869565952008) (lf 185823505580115) (lf 185823505580115)) (lf 2039929) (lf 8043492068447412797464)) (node (node (lf 1107986675685179542) (lf 17247387660) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1794139) (lf 1062964968028782604) (lf 1794139) (lf 1794139)) (lf 2105593) (lf 6715371534432717832222))) (node (node (node (lf 26939175854089) (lf 9150548925446248644652) (lf 26939175854089) (lf 26939175854089)) (node (lf 2105533) (lf 1157560355305472038) (lf 2105533) (lf 2105533)) (node (lf 1908841) (lf 135253218738246) (lf 1908841) (lf 1908841)) (lf 3227975)) (node (node (lf 8191210140627843072142) (lf 918836587021303866) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 59928551710789) (lf 882780298318807048) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577380161132188991536) (lf 9224416965435002257450) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3187075)) (node (node (lf 25841409253391) (lf 981902374967394390) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544308438262711230546) (lf 409612) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 69827377979451) (lf 7526983236581629083676)) (node (node (lf 16711622837) (lf 1157507577135939598) (lf 16711622837) (lf 16711622837)) (node (lf 138003407855819) (lf 137448483930126) (lf 138003407855819) (lf 138003407855819)) (lf 3375377) (lf 7527109338470707314718))) (node (node (node (lf 1252047979033067543) (lf 819754096684089396) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 14228717765) (lf 141302814277682) (lf 14228717765) (lf 14228717765)) (node (lf 1117024664621220008) (lf 137454792163436) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3227987)) (node (node (lf 1324087980348211239) (lf 1080966173606936634) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1695823) (lf 107761266884616) (lf 1695823) (lf 1695823)) (lf 68727597867093) (lf 3473791)) (node (node (lf 3288670225) (lf 10805583884) (lf 3288670225) (lf 3288670225)) (node (lf 65426781003799) (lf 765703198936973324) (lf 65426781003799) (lf 65426781003799)) (lf 9298289549712696230074) (lf 8043564128240474112028)) (node (node (lf 1126004373065261226) (lf 17248370730) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8389369933) (lf 10335174682) (lf 8389369933) (lf 8389369933)) (lf 3244315) (lf 8855419026968287068190))))) (node (node (node (node (node (lf 1171593) (lf 1080950780444147742) (lf 1171593) (lf 1171593)) (node (lf 4094124085) (lf 13557309514) (lf 4094124085) (lf 4094124085)) (node (lf 14832804045) (lf 135250265948186) (lf 14832804045) (lf 14832804045)) (lf 3473693)) (node (node (lf 118209782210711) (lf 9150566944242804670516) (lf 118209782210711) (lf 118209782210711)) (node (lf 1468220762757857351) (lf 1157533969039278148) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8255266891) (lf 7748380190965030502422) (lf 8255266891) (lf 8255266891)) (lf 3424597)) (node (node (lf 11745435815) (lf 9150503904843137646664) (lf 11745435815) (lf 11745435815)) (node (lf 114912858300559) (lf 129751499767816) (lf 114912858300559) (lf 114912858300559)) (lf 1675407239156768820) (lf 5829873768000938803216)) (node (node (lf 16174686383) (lf 137449759055994) (lf 16174686383) (lf 16174686383)) (node (lf 135804653068499) (lf 1098969576328445964) (lf 135804653068499) (lf 135804653068499)) (lf 68727732019261) (lf 8043600157037493141532))) (node (node (node (lf 40134926082057) (lf 900812292907139112) (lf 40134926082057) (lf 40134926082057)) (node (lf 12684992669) (lf 1157536164975558678) (lf 12684992669) (lf 12684992669)) (node (lf 778333) (lf 115460130095146) (lf 778333) (lf 778333)) (lf 3244331)) (node (node (lf 120409073885339) (lf 9150503894947532996662) (lf 120409073885339) (lf 120409073885339)) (node (lf 99135754527527676485861384) (lf 1157540566511796298) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 68727060930605) (lf 945847186716246054) (lf 68727060930605) (lf 68727060930605)) (lf 3309923)) (node (node (lf 15637749897) (lf 9298276015816687157320) (lf 15637749897) (lf 15637749897)) (node (lf 7583965201) (lf 7453250292487068925960) (lf 7583965201) (lf 7583965201)) (lf 1684415537923154006) (lf 918813497277120528)) (node (node (lf 65425170161715) (lf 1098966828892192776) (lf 65425170161715) (lf 65425170161715)) (node (lf 8120901717) (lf 1098986069003108364) (lf 8120901717) (lf 8120901717)) (lf 14093889002893577470046) (lf 7896161312436369653788))) (node (node (node (lf 25840603766799) (lf 9297942734051098345516) (lf 25840603766799) (lf 25840603766799)) (node (lf 499761) (lf 1157560354500165658) (lf 499761) (lf 499761)) (node (lf 2105565) (lf 111063828348996) (lf 2105565) (lf 2105565)) (lf 3375425)) (node (node (lf 17044242358287) (lf 1080963974583681078) (lf 17044242358287) (lf 17044242358287)) (node (lf 1486246156383649867) (lf 1157560360003092588) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1135037413930401964) (lf 7453367404769078444074) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3211639)) (node (node (lf 59926403964941) (lf 1080977168723214414) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089990970954121427) (lf 9529573388) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 113643749955258445145505848) (lf 918817895323631640)) (node (node (lf 3825639465) (lf 115459526115340) (lf 3825639465) (lf 3825639465)) (node (lf 67626072694811) (lf 84671925010446) (lf 67626072694811) (lf 67626072694811)) (lf 3285391) (lf 7895981169550786134046))) (node (node (node (lf 82209907429036952849055752) (lf 9150666019036560490540) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 2105521) (lf 1157533967294447658) (lf 2105521) (lf 2105521)) (node (lf 1621361844068098120) (lf 134153975529546) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3490121)) (node (node (lf 270353) (lf 8043744288718243676218) (lf 270353) (lf 270353)) (node (lf 100344827939109294114947084) (lf 1107960283042775048) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145169) (lf 1044946171204288562) (lf 16175145169) (lf 16175145169)) (lf 3375485)) (node (node (lf 105015105904807) (lf 1135024762298269782) (lf 105015105904807) (lf 105015105904807)) (node (lf 134704738771141) (lf 15570108428) (lf 134704738771141) (lf 134704738771141)) (lf 69827243630651) (lf 8855148809891132719132)) (node (node (lf 34638576115739) (lf 1157552657113350158) (lf 34638576115739) (lf 34638576115739)) (node (lf 8191345281055680184474) (lf 93468555034646) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3522833) (lf 8855274911780210950174)))) (node (node (node (node (lf 1237135) (lf 7600878305864728363048) (lf 1237135) (lf 1237135)) (node (lf 4094074909) (lf 17248911468) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 107763280150566) (lf 14832738461) (lf 14832738461)) (lf 3522847)) (node (node (lf 84628054252200188107210760) (lf 1135006070600597556) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 118211393167559) (lf 1157554859760517188) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846266603) (lf 6272640667264605274138) (lf 16846266603) (lf 16846266603)) (lf 3318163)) (node (node (lf 57727112241161) (lf 9150512912042392404040) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 6124994647185017716744) (lf 14966972619) (lf 14966972619)) (lf 139104933028053) (lf 6862900443329807499280)) (node (node (lf 32439284441139) (lf 10805641224) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116066455) (lf 882798990016725004) (lf 135804116066455) (lf 135804116066455)) (lf 114852675792889672658419804) (lf 7527109337371195686940))) (node (node (node (lf 13490135177) (lf 9150512894450206359592) (lf 13490135177) (lf 13490135177)) (node (lf 4228309039) (lf 1157554856673509398) (lf 4228309039) (lf 4228309039)) (node (lf 761937) (lf 135251339690026) (lf 761937) (lf 761937)) (lf 3391789)) (node (node (lf 981886983952629915) (lf 9150512902146787754038) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 110514274869385) (lf 1157560357721391178) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788193594314407980) (lf 9076689888258703278118) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3178861)) (node (node (lf 1342104577880981547) (lf 9298122895628379537484) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14027432137) (lf 909801896485994504) (lf 14027432137) (lf 14027432137)) (lf 136905775538359) (lf 5829873772398985314328)) (node (node (lf 65424633159703) (lf 1157562552315494408) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901657) (lf 1098987168514752524) (lf 8120901657) (lf 8120901657)) (lf 14093889002893308837950) (lf 9150566931048665137180))) (node (node (node (lf 1216014783430770703) (lf 8043618180232095678508) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1564861) (lf 141298384650278) (lf 1564861) (lf 1564861)) (node (lf 1777825) (lf 135253084520516) (lf 1777825) (lf 1777825)) (lf 3506497)) (node (node (lf 52231030431771) (lf 7527172404258653405242) (lf 52231030431771) (lf 52231030431771)) (node (lf 129207314800843) (lf 1157562559563251828) (lf 129207314800843) (lf 129207314800843)) (node (lf 16108044494) (lf 9224263843047671382058) (lf 16108044494) (lf 16108044494)) (lf 3342711)) (node (node (lf 130304007577771) (lf 9150548947436481200212) (lf 130304007577771) (lf 130304007577771)) (node (lf 133055538446547) (lf 891790796242665484) (lf 133055538446547) (lf 133055538446547)) (lf 9445854497302812360920) (lf 1134990677437808664)) (node (node (lf 8120639529) (lf 134151224066060) (lf 8120639529) (lf 8120639529)) (node (lf 138003542139091) (lf 107761669537806) (lf 138003542139091) (lf 138003542139091)) (lf 3449251) (lf 6862999530218191224862))) (node (node (node (lf 1237015) (lf 9297996778346138517550) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 1157554858015686698) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905372803241) (lf 129756465823826) (lf 136905372803241) (lf 136905372803241)) (lf 3293515)) (node (node (lf 1319057) (lf 963872583295090746) (lf 1319057) (lf 1319057)) (node (lf 130305886871749) (lf 7453124191697502322696) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846332147) (lf 9224281871739832057924) (lf 16846332147) (lf 16846332147)) (lf 3473789)) (node (node (lf 12819226791) (lf 9298276025712291807322) (lf 12819226791) (lf 12819226791)) (node (lf 1098999269854716114) (lf 16778215436) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 13946297033705294348346) (lf 6862945485923151052828)) (node (node (lf 67623924883483) (lf 10805755926) (lf 67623924883483) (lf 67623924883483)) (node (lf 9224371956382669815962) (lf 111060741341206) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326231) (lf 8043681222930297585694)))) (node (node (node (node (lf 1630359) (lf 819747499614322728) (lf 1630359) (lf 1630359)) (node (lf 8389107741) (lf 16778215457) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 129753513033766) (lf 8523604055) (lf 8523604055)) (lf 3309863)) (node (node (lf 972878685320454280) (lf 9297996782744185028662) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 117661570236615) (lf 1157536168196784198) (lf 117661570236615) (lf 117661570236615)) (node (lf 1925323) (lf 7231889380094826070054) (lf 1925323) (lf 1925323)) (lf 3473761)) (node (node (lf 11342766217) (lf 954873080621727816) (lf 11342766217) (lf 11342766217)) (node (lf 13893165199) (lf 7453232278088559411208) (lf 13893165199) (lf 13893165199)) (lf 1135043461982863540) (lf 8043492064049366286352)) (node (node (lf 1482805) (lf 1157516372826439688) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 1062942977795899404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 114852675792886373586534460) (lf 8855274910680699322396))) (node (node (node (lf 110512261243017) (lf 9298140890235679752232) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819325111) (lf 1157516374034399258) (lf 12819325111) (lf 12819325111)) (node (lf 106390194915959185433296928) (lf 13556596786) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3195187)) (node (node (lf 51129237069837) (lf 8855401025763917086774) (lf 51129237069837) (lf 51129237069837)) (node (lf 128106595131529) (lf 1157559258746617938) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 8707809049979369701414) (lf 130307900154029) (lf 130307900154029)) (lf 3408241)) (node (node (lf 1342130966965370923) (lf 9298239989218691383372) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1728595) (lf 8707754990291166740488) (lf 1728595) (lf 1728595)) (lf 136356019716278) (lf 6198817661073102192664)) (node (node (lf 855785096552431766) (lf 141297310679052) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16711885013) (lf 1098989367538040844) (lf 16711885013) (lf 16711885013)) (lf 1056889) (lf 1080949680932519964))) (node (node (node (lf 13892968591) (lf 9298077842039919706156) (lf 13892968591) (lf 13892968591)) (node (lf 2105535) (lf 1157552658723962918) (lf 2105535) (lf 2105535)) (node (lf 2900074) (lf 127556637229126) (lf 2900074) (lf 2900074)) (lf 3293509)) (node (node (lf 7010483411371519295630) (lf 8043699252721969889338) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 128657491853515) (lf 693629111150673928) (lf 128657491853515) (lf 128657491853515)) (node (lf 15705161902) (lf 9076707904856236048426) (lf 15705161902) (lf 15705161902)) (lf 3473785)) (node (node (lf 15906349229) (lf 1135023662786642004) (lf 15906349229) (lf 15906349229)) (node (lf 51132995625029) (lf 10334978060) (lf 51132995625029) (lf 51132995625029)) (lf 2056315) (lf 6715326497336932417564)) (node (node (lf 16711622839) (lf 141304022384652) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 129751902421006) (lf 122610245066907) (lf 122610245066907)) (lf 3383707) (lf 8043600158137004769310))) (node (node (node (lf 47832447049751) (lf 1080959576537169966) (lf 47832447049751) (lf 47832447049751)) (node (lf 1459212463857270853) (lf 141300532297778) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 136355549880488) (lf 129757942218856) (lf 136355549880488) (lf 136355549880488)) (lf 3490125)) (node (node (lf 1474728) (lf 981886981804605498) (lf 1474728) (lf 1474728)) (node (lf 990906280989769924) (lf 91268592222216) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16846315731) (lf 9224434997425697816650) (lf 16846315731) (lf 16846315731)) (lf 3383707)) (node (node (lf 3288719377) (lf 1117024657439916144) (lf 3288719377) (lf 3288719377)) (node (lf 1761367) (lf 747682203089190924) (lf 1761367) (lf 1761367)) (lf 1135045111048913082) (lf 8043555121041219354652)) (node (node (lf 138001528610971) (lf 17248337958) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241869853) (lf 134150485868566) (lf 6241869853) (lf 6241869853)) (lf 3473689) (lf 7896161313535881281566)))) (node (node (node (node (lf 4899086345) (lf 7527172394363048755240) (lf 4899086345) (lf 4899086345)) (node (lf 16980091067) (lf 1157516373765963798) (lf 16980091067) (lf 16980091067)) (node (lf 14967070927) (lf 11408916522) (lf 14967070927) (lf 14967070927)) (lf 3457321)) (node (node (lf 50031738724379) (lf 8855337975369133785142) (lf 50031738724379) (lf 50031738724379)) (node (lf 40136939708425) (lf 1157554859894734918) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 9002776811174164250662) (lf 15772246187) (lf 15772246187)) (lf 3162467)) (node (node (lf 11879653513) (lf 981894678385999944) (lf 11879653513) (lf 11879653513)) (node (lf 5436448841) (lf 9002758780282980319240) (lf 5436448841) (lf 5436448841)) (lf 69827109511255) (lf 9150404794865009737744)) (node (node (lf 134153036562613) (lf 1157536164036034568) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973401673) (lf 107756703334412) (lf 5973401673) (lf 5973401673)) (lf 9445872513899808129212) (lf 8043681221830785957916))) (node (node (node (lf 24740957921293) (lf 9298275998224501112872) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226783) (lf 1157533966220705818) (lf 12819226783) (lf 12819226783)) (node (lf 2105567) (lf 16375513138) (lf 2105567) (lf 2105567)) (lf 3326259)) (node (node (lf 103364831715482) (lf 9150566945342316298294) (lf 103364831715482) (lf 103364831715482)) (node (lf 8560262142083443753096) (lf 1157559260223012968) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104127393965) (lf 909820588183666730) (lf 139104127393965) (lf 139104127393965)) (lf 3506545)) (node (node (lf 128654538801323) (lf 1135019264740130892) (lf 128654538801323) (lf 128654538801323)) (node (lf 185823505596499) (lf 9076707886164538376200) (lf 185823505596499) (lf 185823505596499)) (lf 66528440393833) (lf 6715371531134182948888)) (node (node (lf 9076653869361651826838) (lf 107762944606220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626206978075) (lf 1108000964973576204) (lf 67626206978075) (lf 67626206978075)) (lf 2105585) (lf 6862945487022662680606))) (node (node (node (lf 26939175837705) (lf 9298122878036193493036) (lf 26939175837705) (lf 26939175837705)) (node (lf 1515697) (lf 1157562554328760358) (lf 1515697) (lf 1515697)) (node (lf 66528037642313) (lf 137452242026566) (lf 66528037642313) (lf 66528037642313)) (lf 3260743)) (node (node (lf 1318945) (lf 8043708259921224646714) (lf 1318945) (lf 1318945)) (node (lf 42336231399437) (lf 891787497707765768) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132188794928) (lf 9003074050948594499626) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3219847)) (node (node (lf 11142112670088899674126) (lf 9150666042126304673878) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 12544308438262711230532) (lf 13153894412) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 68727732002907) (lf 7600770212876601507868)) (node (node (lf 16711622825) (lf 1157516373229092878) (lf 16711622825) (lf 16711622825)) (node (lf 120410684874907) (lf 765690005334343694) (lf 120410684874907) (lf 120410684874907)) (lf 3408145) (lf 7600896314765679738910))) (node (node (node (lf 1252047979033116695) (lf 8043618184630142189620) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 14228750533) (lf 141303082745906) (lf 14228750533) (lf 14228750533)) (node (lf 1925227) (lf 137455329034356) (lf 1925227) (lf 1925227)) (lf 3277139)) (node (node (lf 161631296618535) (lf 9298276008120105762874) (lf 161631296618535) (lf 161631296618535)) (node (lf 44535523106831) (lf 108860778528776) (lf 44535523106831) (lf 44535523106831)) (lf 68727597867061) (lf 3506559)) (node (node (lf 7583703081) (lf 141300398063649) (lf 7583703081) (lf 7583703081)) (node (lf 65427317907479) (lf 91262820859916) (lf 65427317907479) (lf 65427317907479)) (lf 1130536563082215610) (lf 6862999529118679597084)) (node (node (lf 1126004373065261210) (lf 1318962) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241755165) (lf 108861986488346) (lf 6241755165) (lf 6241755165)) (lf 3277083) (lf 9150566932148176764958))))))
set_option maxRecDepth 524288 in
private def p24216 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x231c2de88cb08be228c230881708ba1144226826704c636cc2de88cb0b7e231c230881708be00c44514e038b7623342de88cb116613f450845fb8baa17ea700c5bd0b7603c428b4dff81e2146a6feca150a7e283244cc1fd113137ee5678a7103d62a026fcc44d04d2098c0498009012d37de223826904ba030a6fac25d04ae17240ff4df38b7e16ec24684c09b9f16fc2de8dcf099d37c66a681028eeb18643ba828a9bdf099c12b8019002605ca6f6c1eb14fd1a8e0d4866a8c4f099c12b8015001e05ca2e2c1330c4e1714351848b08ad37ae0a28d028ef316fc2dd849309810e862378554842b085410682090ef108563b982150f3508be1d085b7038a08bc291824d0a8e370c3254de3865e378a6e5c43f1b95036e12b843f01b537a621b85ab1b721a426f3c4ef08b537960c181589bc709e415d4de18cb60a2a6efc3b506dd3736195841f1bae373422a82cd1bbb0ed413f4ddb937e27041354dd984f2101c17b44eb8b7e13aa6ebc403080a09fa6eac4f31b0d374e16683189ba3126426846498c920932681c4571a0604ca6e7c4590a6937361958dcd08a936ee6dd824c9b9b0aac18c4dcb8632372624b84d09b8f06a460d4dc58baa1a726a2c105036d17a66a285e89b87173c3694dc1886e180c37586928c5f1bac3174dbf81d6103c06046998dd61a122e9c5d30d3210da2ebc4370d22175c37a85ae8cef085433b4dbd88760c6233bc3fd0956052c17486330d3619da6ddc6471b731bdc37a4db78dbe17a26dac6eb0c8136ce0948019057917f6051867d0d9217f26d8c1f5028536be23985549b5b03b46cd844d04d536ae279845a9b53127422d40d781d2035a6d3c279057d3696247845a82df05bc26b4a61881a1682526ca6314c209aa525ca4b149a09aa6d1c6b30c51368624581329b3f122c2418c2a93f727ec4fe826a9b3b121409a4d9b81da02526ccc9bd0cf9365e0008b5c9b2b013c6c9cd8d0cb935961bd8d650515364624f845a9b1f126422d4613809e184c6c6c6c90bb1362e24f82d89b13125c22d4d87892a116a2d7c5b30b5d36162da8401049a02f43248d838dd6180a6c0c5b909c2350612686bb0d7a19324b9c6c90dc1240e15682968d5f1b7435748799a9a03fa43bc6a108ad17ae35985ea90e716fc2dd887910ee1294439456b878e35a22afc5bb0abe15842b3856b12e5159627a8d408abf16ec2b288f70abe240a2b2c5650ab223d26bccd79051135fe34786609aeb057409b4d71800e04a2316c5bf0b7a35c22e5c5cb0c59347e1658d1f026d19a633482889a77172c30c4d378c320a343bac5cb0cc5172624a80fb0b7e16f42dd8447087e172427985750aee350426785350a6e0ef40f083e705fa0ddc0d0830d0eea06546a486371532170c32d828c8eeb29ec6b38a768b9312542df85c9099d19ae69d81028b931dd407d825704c606e424a85bf0b76097417e8d750af615d40f081fb09de13dc268815b0272130c2e48d371572291c5518ac7061a2abc1e28483059619ac2e286391aef064c0cb80f89a6f06ac69b8d308b9335ec2e481ab1a6235146bb45c9889a111c56085c905120a6414e8d531525172633085c90c2e357c07f4d7b8b7e16f423a84770532043414480ff1af3198434786169aeb0bf43ba85bf0b7a0ef46ba83dd061a0b345028d79157235ec2e1865b05120a646be8475158135f614c829d04f62a4a6bdc5bd0b7619ec19e835104fe2a4c1ad8acd09de14526bcc4950b7e06ac268815b0206185c2e48661051a0de45054d778b7e16f4308865b02020a34144810d06f20a646b9847d156535d624a8447087e35ac1f34d738b7e16f42318465118535c6231846512bd1dd624a877514f635ae27b845a8eeb2a0c6b78775066e111c21f83bd1ad60f9a6b7c4951adb16fc2674d6b85fa0c3453b8d6986f2359e1468d65867e278632d86df0cf51dd624a85bf0b76097412b857b03f6133c26882fd02b604e40b684c313c229fc3ba8d6514f2120c43a49bd8d9219aa3baca3b05fa0cdc541844d088e10fc134825d061a03044de8a7707220de4146865b0cba170c2e2867b0bb20cfc027804d013a00f43ba4d6594f20f1451d4d6386de22ca6a5c5bf0b76352a6b0c26304ba067a6aac5bf0b7635526afc10d01e9136e26d84669abb13fc27e81931a8e0cf2340c68f0d0135666ac84569ab7115c19e8d598d4a355e359867e9aab054c2614d5386de09f26a8c2ad08e9353e548800513a1353622b86110dbe1a826a5c2ef0981352619f81951a8f1a04347863c9a8b1b7c31b4d43835634a622b8d29032935062de826304ae14d429b838d036d34fe28188c89a7b040469dc6110b8618dc0ca4d3985c234aa69bc10319fa18da69ac1910c6e170c30881009a6706a45184d3183560652697c6a508ad34b669484569a57120c68e4d019a0219aa694c6a51a4f1acc31d4d25805601aa691cd05026934862458d1b85b634724a4c523129121d668d82ca908b16fc2dd88751089347e315866f8d1e19ba68ec2c91a3734243354d19851a19a668786689a2f1b7432a4d158b7a0e2c29a48758b7e16ec25484ab10e9211642384a51089344e22b828d1a231a84687c6df0cb5343622b8d03026d342e36486269a131714683c6a308ad341622b8d038c4e340636486a299ff189467ec6df0c2133ee2df816909a1) (ReplayFast.packedGroup 6 0x10fc1318257073206fc4b180750861358e1e4896c9a6716fc228826904ce0a540068293128e01ac492872b004a01244c64d0184d2098c226809299f7370405d49a986f6258a4cdc1d10a8a24f604886d912731a6c2fc4931853a2a4c1bc8a8a90d7085c05e484d89fe358a3d1c7a3109a2a1c1508a8c904f16fc413845f10d5209e2df88271249170623085c0921710dc2f1c5f50daa1a522e8c5d10bc50206226843f04d2098c12b80811b36001c06e460b8dee182a2e1c5c30cb60a2246ec091115202f2363c6df0d8d232e0f68d28910716f42dd84ed0a6a14dc28b83770342065c43ec33b1a8e06421c7c5bd071e14d23d1c84d05461e8a414ca9f156a0de456347278b7e16ec393882912f121ce036872a90d7119441e485995260b74557482788c2209a414c4a910d51c9e2df87268f470a7c54d40278b7e16f423e89770e9a20f44928465004e268a3a3ca831a662972393c4a5095621a234fc32709c106d60da85388bcf0adc13d45c78baa179a2e0c02313450a16142822f9a22115a01acdf30b7a24f42dd893f0b7e24e4133826304ba08bc22e845f08c2242c41480350e4e171c07385c102b203c444182110d3e19fc094469f8396006c01b8747075e02440cd8db50be519fe24c8cfa8cab1144226826704c600c46d945c18b7a24f42df8939045e117c4858461105200d43938df30b7624fc223826904ba17022e3c5bd127a16fc49c822f08be242c2308829006a1c9c6f985bb127e111c134825d09fe220c07885c190b221f42e0403588a209a4133803500d9170606187a2845f28342de85bf088e09a412e80c30f4611dc1178883141a37cc2dd893f0b7e24e4228826904ce03c4093885900da21f439344a38b7e16f408c8476845f28346f985bd127a16ec49f85bf04c6095c0cb84ff045e2b1428b8a7f09da11dc563811913522962117c5bd0b7624fc0cb8a0d1be616fc49c845104d2099c131825d04ae129c251885902b2266c28b84ed09e211dc23a8127023201b40dc87270862039c0c084570532065c2dd85bd0a360d442df8939127e129c42c8211127a113421f869f0d4a17042e386550cfe09dc465818f11ba04e4439822f12620cec1c882ad1515232e1a88a83119629ea4d4c1b9035610c24cdc5bd127a16ec49f84ff13a228342df8477024e00044d448cb8a460cea463c69f08ad22ce22b8d01058d22a630186eb0be5228e2e886ba90fb129c01f89cc909b26744cd829d1345205e13382631ae11e2e3c582a68e4316fc2de87208f1709b41ba46238222175431146b7824e03d2218c5bf0b7a10c423a86b68e4303c423e46b78b7e231c2de88cb0862228c26ec45f141910c621888a909ba006c228826904ce01b435b8720886310c440b84dd0036113413482631c111d0e13c8374886310c4228844705f616ec46687430b7a232c2d8826d04f222cc27e83a707f21e2c22e85490da21734342835e8f17137400d8451089a099c1318db28c3f006409444dd886216f446585bf118e16ec4668451089a137422e8461102e187c4d282bf094e129442688a901e209e443e851b09fe26a230fc5bf118e16f446584dd08c2205c01a87210c3e22a435bc5bf118e16ec46684a508622734020878a8c3f16fc46385bd119613742308817006a1c842188451088e0bec13c861f0d6e213401f878b9bee1e2a35bc5bf118e16f44658461102e16ec6ff8e028c3f16ec46685bd119622cc27e84310b7e231c4e689d1094e146c078884c89bb10c42df88c70b762334228844709ba129445487430c3e1adc17d47438b7a232c226826904c607447088e0a8c3f16f446588b30b76233427e85bf118e1374253884d0c3e268c4d4851b01e211da30fc5bd119622cc1d385bb119a13f42d885490dae174430f85bf118e137425288a9094e21342188451088e383417d82b7157e044428d80f1102d137621885bd119616fc46385bb119a16c44d28e0d09ba1ae42e786d31c221d0c45984fd074e15223a1c5bd119610c44d28e110b7e231c70684dd0d72173c30e8e0f075e1d0c01b8111102d38460e781d1102e00dc3a14e0f8862269455e82b70b7e231c70684dd0d72173c36985bd119616c422684470a9213ec1ba44dd8b7e231c2d884dc9c1b05fc0c08817006a1c8235bc4310b7e231c2dd88cd04f222a425289a5056e2af2218c48d0b7a232c2df85bb089a111c26084310d6e0e9c1d588b3114609e41b64e0587922a9a700c181064e138a6b1c2110b2d1ade218844704d209746b186b701861e2a35bce05094216f446585bf118e16ec46685b1089a09a41318401042e165c70086e90492073c0e885cd102e1d0c35b809709c600dc19188a29ac716f446585bb119a113422384fb09fa358a700c217080215242cb86d111331bac37444319c1a16fc4638899102e05fc2de88cb039e381425085b1089a09a41318e010a9210c41d784e30e861ae404b85cf003618740884e0d8b7616f446588cd04c6097427d84ff033e21f2704ce090e42008c705c0970e853826228826904ce01b2700c5bf118e05fc2de88cb039e381425085b108a209a413386d30dae173c2e886b90c3e138c0888327003601b439046578d1e195a44cc5bf0b76123426185bd1196233412e82571c02116c27b80f110fa13fc7038dfb1131381e2468d549c0313c47004e058b7e)) (q (ReplayFast.packedGroup 6 0x16f44bd80270b6200cc01b872d10860604193846115662a6c3048ac10a8613b436985150daa09e42f0893f0082019a304c5bb089a10fc28e83790722259a301c5bf0b7a114421f8319052211d22eac40110d6165c37885cf8d3618222e6c4ed08b5025e04b87b30f3a02843b64097812e1fb404e88f68ae709e417d437f86fe15cc0f681ef14c515ce53a81e9150910460ad84d4805716ec01543a78baa183a1bfca39149207ac51d435f8b7e16ec26141cb9a82138a05cc0270b7a2404230881c812f027c04d88028103295c56081ab14f9009e2df844704d2097401380c30f6d00ae247857a804f16fc228826904ce025c036872b004e00d402089b4804f16f42df897704ce095c12e8263005601bc04b8dad0e9a1144134806d0e5602042dd8979017213f427f8955111a37644928027004a26444c540b994221144040844705ee0be425085bd0b7e25dc133825704ba098c015806f012e36b43a681d1075e09a4036872b0b7625e410b840101c616c4226843f09f638542cb86e90b9a1a4c36885450a3a0e544b1837d06fe27244d08061086d025e2df801b03962554390874d0b7625e42008217012e16f44bb83af0171025e040802b00de16fc2268447087e09a4131825701320364403809b013a23f44b683eb0ae6025a0e5c081005601bc2dd85bf12f2085c20085bd12ee16c4223843f04d2095c27e83a70396026406c8807013a25b41f583e70aae0cdc2c986ed0b9e1a1c1ae41cb8b7a16fc4bb85bb12f200ac03782170802113413482630d0a0e9c05cc0e303a2024445480b8810302040e585bf082225b41ef802b00de16fc226843f04d2098c12b8007001a03741c9880712c601cc34240818b7e072c015841112da0f7c32085bf08a2099c134806d0e56020401d898a810316fc0e5809906be255404085bd12ee099c12b825d04c600ac0378dad0e9a07441d7845104d201b4395841112da0f7c1f185bb12f2085c20080e30b62008c05c883d0c061734368865508ba15242a384fb0a3a13e21afc5bd0b7e25dc133825704ba098c015806f1b5a1d340e883af08a209a4036872b0b7625e410b840101c616c422684fd1ac602e42e686050be61b442e780910a921a1c012845d06be249413682be810316fc133825704ba098c015806f1b5a1d34228826900da1cac0e5841112da0f7c226843f0c821c9c011883d1a660e4c040896300e6201a393c5bf08a2099c134806d0e5600ac037844d131637dc0208de3006919062df826704ae0974131806f1b5a1d34228826900da1cac226843f124a009c0128d3313420e4c4d4899c882300ac03785bf087e09a412b8641082210544a3880700aa0372040c43f00de095c13480dd0b7e16f42268081002600443a683930a6a35c2320c1cb013200ac03785bf089a09a41318093136a1d342de85bf12ee07441d785bb12f2085c20080e30b62114413482670172180c2e685f30d26024421b801b00c221ca0e5c9f30b7e095c21f802b00de09a406c8807013623f432081ca8e4300ac0378d00812f025c342c0930e99025e2df8257087e00ac037826901b2201c226807300e2258c2188341012e0e52320c25d04ae127c24d8200839716fc12b843f005601bc13480d9100e00ac06389db00de16fc133826304ba095c0038013002236b43a6807300e235c44b18431012f14cc22d402b805637cc2df85bb12f216f44bb82171c32173437484010b6200ac250859709fa255427d81cb089a111c3a1402b839638642e686850b7616fc4bc84010b7a25dc228844700560bec136827912aa13f41d3835e8057072c04b80350056025c00489b6805716fc020802b0e550b9616e8dda839738642e686410b7616fc4bc82170b7a25dc0e5888d05ca13ec6b042e58b7e16ec4bc8e190b9a16f44bb82170c82072c44682e50e4203c44138a0c85cb16ec2df8979042e38642e686e9080216c42cb84a1012e038c30180b9013221ac228844704ce098c12e825710d21c9c0a3803505f203d408b89f713f6127c6fa8140839713fc0e5819a812f16fc04b85bf08a2099c134806d0e5616ec4bc840101c638642e6860310d6010401a8d6312aa11341728da6932303c401f8868812f24942df845104ce09a4036872b089a098c04b8991004a1d326b1c5bf08a2099c134806d0e561ba434286030b7625e410b840101c616f44bb85b1088e13f41d38597094221ac1af804104da0bec01a42e5894616fc228826704d201b43958e190b9a19cc30185bb12f2085c20080e3088e10fc70d826d04f200d40208321017626e417280990b920b044eb83eb1ac5386e2df845104ce09a4036872b1c32173437485bb12f210042de89770b62113422382bb08ee386c01f804110d200d407882fb111a12844264e1b802e26da70cc5bf01c616f44bb85f31bf21d341d781d10119385e072840110d537f66fe8a1091bb039446e4e158b7a16ec1b28e1389e21452708c24d011e192c2fac6d50be9383e325824c9ba316fc6e84e0d862e1352705c5bf08a2372c26a4e098b7e16f423a4e038b7e099c12b810702e637fe24c84ce9a6716fc2de843f04d2099c1318257002e004c00c80dd0252201c699847512c60a440398947009227726fbc5bf087e09a412b82910026251c4c680dd0092201a6e0c0e50122019c6d9c5f50daa17826b8c5bf089a) (q (ReplayFast.packedGroup 6 0x255607f86170c321a3c32286610d5225544bc8aa5119a2a7a4bcc3810519255651788cd146925262af8456928b2554413490f878e0cfa448c25704c606e42de844d087e1d1c1cc84311122147c44a47d58faa012438e490d94ce29b414e8a64915316f44548949086122a628f8525115d1b5e6af86d7158d020645480808e3f1f64024871e8fe314fc29447258fe2012439248218b7e2084487846508c22432487c5bf0b7a2514231890e92ab2554316497786ee068429c496d87be0b624b3c451088e355417d49638b760f742ba495d851a256e294865f0d971acc3654957919a2962371c6b30dc52556292880c92870f8c2e44897912e250a4a5c539034219aa410c5bf0b7a20824a3c82514e520be2df85bd105d25060868878903b2a9440e8ad09233246452e493f9abe1b5c414493d801204a2495ca9b15820de455949259a0a35d248cca5106f22952412ca6b06f2299a316c5bd0c5a209247ec583005120ce52881af144920761bc8aba8c5b16f4419862d1039170e2e18636904b20cc48d8461104923064608e05148523061e383c3148120e62de802712e2118441c476d8eda1d3c2dd84310eda157446048f78b7e16ec013896b0aba23c2477c3bd067d23b62b08456919b120422b48b79af2040a3ddc5bb0f761d3c477855b11d91eee2dd87bb11cd1b8668486e0915729dc55288cb147d21a654c8aa5147e0f1c43448a983da2912420cad114ba2a0c4208a46911b06ac420c1ed0cd520ee41d888d154520ee420883a9143056c6f8489f82b619aa44bc8ab0a422502447c5bf0b7a257c29088b6911b2a641be8a2490830de41c08a28906716fc419436d86da1452208c2fd08211d1e4208a1f0e8e06b4527479d8b7e16f42dd879c90772ae41bd8a30906720cc3168918904f16f401388271076118c4944873952a21ae00289d68f67068469445678cb61eca2b0c5610ace00a2434cd59067d219636f8de0901b16fc2de880d1ae6227c23088a09087122468648418e8e06ac0d78a228103295c040866b14f920362df85bd1026205422f880c907b3534080482f916e204423088b8905b15742ad8d1e904320b4417845f104120ee2de8827108120d669b8102903b117c41a480b835629ea403cacd1572385454947bb92b615744ae47b78d52115a3d9c37705191e764ba883b08ca248a3baca59158e06ac53f476d8b7610c4449855b112d1d3e2b4856300511d366f584c28e870b6c164472d891622ca395c2dd14791c9e0ae8d028e43130437bc2db1165171624585c48deb213c2ae88648dd3275c1708aca8daf120443c46d388ae1b4668882888be316cc2f886f70dea16b235dc0e3039a024235cc02502f600fc6e0469f831601a2343ccff02611a161948dd28c830cbc202845489c316e4270460982f2137a2fcc5bb03ba14442a840c381d6030a2f1c1391bc9170610b8594863710e421e82f8812b038c109803f017900ce0e883af086e178c046402f89e615da014c5bb00661134014844706ea255c2de897b04c609740178a1080631dd408040298b7609a41318029001e113400380950e9e0044018854308ba16f44bd843f04ae06dc466831b00ea259c1c9856507310c6e1d781d101ca16c40468a23143e17e40d5869b0db2151a018ca0d063616ec2de897b004e1144226845f08c224ac42180310579150e2df85bd1aa10c8e27a8542805f1404017431b806628442dd85bd12f61134223826304ba37f40cf888f0a02255c1b781cf89ea3452017c19f111d00b60e78110805316ec2de897b004e16c4134844d087e095c017892b0646117c1d5831b0036003400480dd1016182454d8a2d0c821d3c014802d0e5a210c0c081cf09c21aec35e86d70b82151a320c0e10b7616f44bd83ab004e117c2d8844d087e074403989670732147449e85468b8314741c085c086370c6c304c02f1c110c6e2dd845104ce09a4035872d004e16f44bd802f1256117c4f389a300b6272a017c5bf0b761144320872d06360bf4148802f0caa372a017c31b0522009c2dd86410e5a0c9c0c080e70b7a25ec2d88269089a10fc12b801b001200c401780dd10861d3c4058461039e0ebc27086bb0d7a1b5c2fb8547011e1474304465582b616fc2de8451089a0af423b81070caa1a146bd899700b626e2342c99d00b6270a32ac9e31af6277a18dc5bf063619546ff86268cab16fc26a431b8b76252c18d86410e5a16fc134844d087e098c12b809501ba1d3c4058049131a008c26a8e0310850c6e013831b0b761904396818101ce16f44bd85b104d210fc12b801b001200c406e88431016118402484e100ca1afc2f2c69b0bc91906134845104ce3492307c181064e018a019c0270b76183c39681810b6216f44bd84fb1bf21d3c0e8803308ba0ebc2a486d30daa1ae434f460f84d21144133806d000e01a2304c0730b830e644b345438b7a14d201bc4ed0a6900ce134844704ba030c2dd85bd12f6009c134845104ce37e43a780330a8624ac03686550e5a170442140338b7616f44bd87bb004e003401b8451089a00cc15c45438b7616f44bd84dd004d00de26e892a806716ec2de897b0066073c0e88843006e1d3a019c2af0036385427d85bb0b7a25ec2d880330e9e0ebc2a185451416182450245438b7616f44bd83af01c624f2019c2af0036385407184fb0b76) (ReplayFast.packedGroup 6 0x126426784d10cfe0bf40448a4f14a203cc27c82690dbe196c2b5828881e7078409c80f283ff343c31b40f38b7e16f42dd84c314b21204694845703421a8429c86df0acd036e040867f011213e422885bf0932133c21f84d102da0c640ad80db03fe2a6c5528a7701e6149407f86110dbe09a2292c10f00122672134c6370cf61a842ec40f3893211442df84cf087e13440b683190102036c552815b0b76078409c84c3153e120422b86a10d4a1b7c35986110c7603cc07f41ff893211442df84cf087e13440b683190102036c50e85bf0932133c17e84d102b602240b681ff0dbe1a8433d86370a4a09a42ecc457011216fc24c84d102da133c2de843f090215842af83bd0d0a1de455a819512ee0cfa134c5bf0b7610fc13484c108ae1a142af4525811216fc24c84cf05fa13440ad81ff0dbe1a8431b85bd0b76078409c84c304d203cc07f86170d1e19841468377129503ce08680f3032e064a27cc5bd089a10fc1318257036e0e4c29c4269919a29fa0ffc5bd0cb6184414689770205022604084510b7e1264267843f09a205b418c82fd0cfe16f404489df14a207fc27c83df08ea116c14c82890cba1b242ec852509ee09a452f452582b604e405980c5818a013a134c5bf0b7a11d413482990da113e633f808914a216fc24c8081099e0bf42dd8a5512320a3432d86df0c6e19ec19f833b077a0d4427c81f90af513e652785bd0b76297c3a78193032e146c27c845a83ff16fc24c84d102da19fc0448a5114ba020422884cf087e0c6417e85bb14ae293c0ff83df0c26149452f84f70ae9184e4bc8289143e15ae1508009132d149632d86df0d4209a409c894884d316fc2dd84c312ad07fe52e8a510b76113421f839114aa2464146865b0dbe18dc33d833f06760ef40ff819303c21d3c2bd8a5e83ff0d442de85bb032e146c52d853f0183140c4b24089810211442df8499099e10fc268816d0632056c17e80db011235ec0604089893211442df84cf087e13440b683190102036c0ad808901832a8c5528a770356040c30c86110c8a1b7c354863711da34c2044c25d088e030422885bf0932133c21f84d102da0c6404080db01120f7c09c80c30161030622885bf0932133c21f84d102da0c6404080db01120f7c22d84f10cfe095c13181b902b60bf42dd84c301822a145688ac3159e06ac29f88b71ae609a2060c4990b7e16ec26184d102b619fc06086d704ae098c0dc85bd0b7607fc218851f117e156c46442698b7a099c1318815127a25520ffc7750356149447e8a8081b716ec0fc89430af5022633f85bf0932133c17e84d102b6022413481ff018224ac2b580db06f2202a2b5c5bf0932134409c867f04ae098c0dc84cf087e05b40ad82fd0eda22dc342829904f624c2134cad1103a262a0ffc4990b7e16ec26184d102b624fc060c5bf093213440ad84cf05fa20d4448828c81131d1c41d8834810316fc24c84cf087e13440ad82fd0cfe16f42dd844704ba095c04080c10aca17342b58a4f146e295452d808909e607fc52f83e904d102262de826304ae14dc29a8089036d15ae2de85bb088e10fc2e48df507d235ec5528a77147e2a8454c826983da0f1c4798d5d11e9030604085bf093213440b684cf02b60bf433f85bd0182277c5288a3708ea0a64144865d0d921764026804f018e287c0048654818302042df849909a2056c26782fd1af61724060408188a216fc24c84cf087e13440b683190cfe16f42dd80810aca09a45278a550ad613cc29b85350aea15dc0d08377077a07846a4456b8aca293c52a8a3714ae16f42dd8451089a111c21f825d04ae07fc52f83e903da0f1c16b88f711e623d422f8d5d11a2296c15c827909da1452134c67f010215942de8447087e17246fa83e904d22a942af886912ee22aa134c5bf093213440b6867f0102159422884cf087e0c640ad82fd0b7a09a4276856b06ee14e40d088b7053210fc22385c907d20b5c4b38447089a354a2b5c5bf0932133c17e84d102b6020421f867f0aca17242de844d106a0a340d0865b0cc214e436f868f072619ec30b80ff0ad62acc561890f148915ae2e4810f001226844ca890f135d09a62de85370a6a06841bb8834810316fc24c84cf087e134417e867f0b7a16ec226826304ae06e40408a5114ba295c22d826909ee13bc1c88a551232296c6b4853f077a257c45c89650af604e4261885d094e1dd2134ca37149e16f42dd825d04ae07fc52f81ed0ad629542788a5b0a7e240444a88ff0a4a156c475834511e502062df849909a2056c2e4808101832a8c5528a77111a28fa040c67f0b7e126426782fd09a2056c0b686130b9202040608ad11082036e4488289054200244d540c18cfe16fc24c84d10b9205b412b8263037209a406d844704ba262c0608df50b9216f42dd87b90862147c44a87d911921e242ae809b14911ee66fa85bd035614942918a3b0f72240404d88089123126433f88910cb50206561808114f9262e2df849909a2056c26782fd0cfe20d414681ab0cb62a14448c6df0d42115c2408d550ee9184e6fa85c90e8e184c4c58aa3154a29dc51f81ed1121262e12b826303721d1c2188df50b9216f42dd88411122147c1c088c90aba28d2309c61313be294450f8a37051a031c6ca4613906a278c51f8a25018e184c08145db8d1e176a4bdcd1704ed)))) (q (q (ReplayFast.packedGroup 6 0xc34267435f90e6353c2488d6d1c0e0c3424885bb0b7e1304166855704ba095c6b181fd0abe0d7c13384ed09e205143508d0102b6113421f826307221eec68989c3138e0de44e948738d4212446a78de710e5358e248845a9a9f1a846a74d5f8926116a1c7c38f036d35760998d4b828a352a6aac8990d2134b60f58d28957f1d3c09a4a119a5a0642299c5331aa9282e0fc81428d6b2acc1ad8abe8c1328441ad8a0a8b1315746ae417982f2182435a86bf0d8236e432985d30b1216b26aac26304ae06ea6a9c8770d4e11aa40ac3c3102919a633482c69a970b6c2644d4591461bf26a0c3bd1a6f07842bc48758ab621d2699c53f154534ae2df85bb091e1d32692c48f1bcd348e5548a97053a2a2268cc4471a2f0bdc2604d15954a2a5414e8ac29397099c131825d04ae272c4e1829d1bb5344e0408d071a1604cc0028a649a231a842df85bd08a2113423a84771a1b049c15d4d0983d61952682c011102d34062df848d09a1335624684ce9573124416a4a6783ae154a073c0e70d2a1a4c2e885f500ca09240484a6188060faa52ac22702b10aae155827c945b07fc0c84a2b945a28ac1354a5191321922527c37d067525060ae89409493051c6914a459a0e342c09a81451a5e349c6bb4a3d87c2259a51dc1451abd096612c825f033d28e60d68194946f08640cf4a298442060c13549c9822e03d24e3c9c9138e09aa512c1ab01f9288e0d58190928325046f580f4943f051c681461986b630621dcc0f701ea065c0a281910c3204ca049c3b9012528360cb80f6940b34bc693887719fa27ee0d58965820204344b249f79a0e115c4de8d7f04a127ce09380f690830de4420496592ca03da4f1c301058d25561be895493b70de414549b99b7616b24dbc1d9025126d624a831709ad26a609289a1833a03da34fc3330d3d19c6315863d101115ee2bd8670933b13dc6c3499b82b604da10fc57f0aea087c2d046d783ae1542128c3010dad070609a8619032506f60e0825103791b5e36b8288932f0ddc145499586c609fa1eac1df0aa10f3e1e783d508a92646156827a93171abc463497786ca09fa4b3c4f7069d205640a833e92cb065c0c841658596366419e411b84a6097c0b2811b0376042a4afc2b704f9255e1a8833c92ab06bc03f457b8b9604ca2bcc57b08b215e24a5c32904f51b760d781028c1b183412646cd8dba1b324a4cdc30df5251e0ae8102908308bc420827d06a223b24a1c22f051524fe16e88b2927b0a641a8827c92631de42d6491985420a2a454c8a904f9243616d835104fd11a60a28d5f05b612a413d829908d123f629f850891db1b7422b48eb8602346416348cd84f609fc14c88b786a20a2c455c9e1067522a61a8833a911b341c6978d0b1a4e20220f9c1f31119225e27784950afd22560ce811501ed224617e88b2911f056c681488d83ee09aa434cb0500022d9a426c30112f1210614c828a904b065c28c48159b321a92405c2290b4120260f486ea8fb314fc3dcc8770d8e14a23c4c4951bcd086e10d81588ef3174c37f46eb832604d40cb814501f11b7e0a382e109651b76340833a8daf0b1c14c82db04f51b566cc82c88bd306442f4807c8d930b8416346b9864a1ae2019c0e50065175607185d48d8b16dc4cd46c381c6361227cc56509f11af6040890c8d7702044a346b381022092358c3a90d7518262dc86088d37223c01345c18b6a1702347c5b710990e862de83a083ab07546a2468b8b7a36ba2a4c5b70a91151e2db85468177038c05d40bd81c602f22d5c5b30b5516b62d985ac8b4f16cc2d345a98b6616a22a2c5b70a8916462da859080cf039c033406381ce018a271c5b909c502460728090811b0394046408f81ca023a2c9c5b50b25165e2da85968b1f16d42c745958b6a165226fc5b909bd199e34d868a8c8b1a6c333460d8d36183231fc6450c7d17be32285ee8c031a3c30045ed8d1e17b233ac6bd0ce918d635e86348c631af431846658daa1992321c6d50c851a36375868c8ce71bac33946ad8d661b122ffc6b30bfd1aae36486b08d4f1b7c356469d8dba1b0a34bc6dd0d55115e3538456886f1a7421b46958d2e10da349c695086d1a4634984368c9f1a4421b424d8c9e0932326c64d0499034607080d080cb039c03240d381c2034a044c49d011109a624d82688d0b107c342469f81de1a7a2f1c21b0bc5183e073860e8da316e470046a98b762982036c0ef00d901ae077806a80d303bc03440bf81d602fa06ec0e901b9036607480d88d4b122c164409381da024a350c4911a9516862dd85a08aab16f42aa45538b7a154a2a8c5bd0aa1153e2de854e8b3f16ec2cf459d8b761672330c2271b7d196e0408a668c970934325861d8daa187232ac1950c3204d2328c24d086e371432846478c8e0932329c24d0ca6194231dc195026e18666d1863a81ab03540594613890e12242408cd48c230b7469545d989e2116a2b5caaf06f22a9a2b3c37b1a2503ce45485bd112d02262e481f9005f16ec01740818b7e16f433f80890aca0204079856708ed016e02d804c8acf049c292c997000226e2079c5bf0932133c26882fd02b619fc0448565010235ec2de8477024e036e4ce80011385020624c84510b7e133c21f84d102da0c64040808904d219fc06d8a5701e6297a134c5bb07c613cc2ba40f38b7e) (q (ReplayFast.packedGroup 6 0x354015854308ea0adc251883105fa036c6bd8524805701340158aa90aca020441c8a6d02fe19741448a9a8acb381c2b24589891a130a2b2cdef1a0105fe2458d0102b616fc2dd8d0b137a04cc6a582c681ab00ac06a817f14da013455483b9907221aa0bfc5bf0b7a1144226847708ea343406a84a31045035602685bf0b76114422384931a2d02e66ab833c8057381c015804d088e10fc44d848d102e07ec01780d5156229a4556817f120202e20bfc04d1a0216f40bf8aa709ea1594082853682ff00bc0268ab1091207ac680815b0b7e16f42dd87b30a720ddc2618145026218ac31486811a4e0cec0c985030a0223fa06ac02b091a205c0fd802f11360134680815b0b7e16ec133825712220ee42c485c50172121c08281d502e6159441880d5098603c417e88c102fe347c53845c5834218ec53a458983f600bc44d85bf0b7a16ec29b853909ea0ddc26184c1028a0b6c2e280b901e205fc55b881514e105fe2c4817f14d516262de85bb0786162447984ff11e90ee6488802b091a205c0fd802f113616fc2de85bb1bf60ee429b84f5098605142e281eb0e9e1db4535818f0b1203c405c45898b7a16ec44388890b12222a2e2cd0102b6171453a43b9902e00ac24681fb005e0dfc4888d0104ce095c0d083b9020a075406a81728773205c015848d03f600bc48880b914ea122c53a8d0102b60ee2488c02b091a205c0fd802f009a111c21f890187ca234e27a845a83f70134680815b0b7a16ec12e825703c207f40fd84f30aea14d429b83bd07c20ddc0d08d49154e29ac31dc48b0c75205e12e8257102e07f4304c04d04ce098c12e825714f218245264817805612340178a8511a6013468085bd088e10fc41888171046073c08283e514f614e453c83c3051e0d7a40bc831005612340178a8511a611740268d0108a210fc18c8171102d234e017804d1a0216f42288447087e02e41f281cf09ea14d41c68831063205c427c489b891a173241ac447087e0d041f246b39576220c542462d8b7a16ec276851506a229ac4418a628057381c01544c98e8e2032015c02b0c5a132430486a190620cdc68086a104ce01346808451087e095c0b9801906311a8617e8a7302b6099c131825d04ae05c418b800f1496196c35987471069132601586a1099115ee245857a90d734040ad85bf0b76122c3db88b30b963572316c6a10c5a00ac264cd0102b616fc2dd8e0714ea122c6838d0b0266051426482db116620e617e88318b7e3352316c02b055e18247038a6a8c1334040ad848b1a550abe27b8da48057013401586a11562123c304402b809a18b402686a1156216ec2478aaf1bce2ab429f88310aee29e427b802b077a271409582af0cf61a0c353863f08d6043407b819710710abe553833f067a06c41a8827d055e00044cf4839809a34040c881ad106f189c5134831809a123c2df85bb09860514680815b03c204e4534812f0c4a18a453c86a71a4e11ac0c9874d821a2832350c6a1091234040ad85bf0b7612343a6457b8af60b1a40dc53f155902e640d80b8904734042df826704ae05cc2468317099d02e605c874f10711a8670386a0903716fc2de85bb10461d3c2ad88fb11fe118440d48238b7623dc3a18461106e157440c47438b7a16ec4b7855d11e51c862de89710e9e240235ac25d04ae07f2350c5bf091a133c17e804d14d2121c2df85bb0e41190e144865a8c5b381c5344609809a16fc2dd84511a31169e278856b891a116a1afc5bb11a2247c2ae891c82ff122422b87b70cde172c0bf41b18ad62a5a0bfc4891a02056c2df85bb026604dc0a2874f0e861322026c5bd0b76114422686a106be258c0408d11057221ac0268557138e234c2448a6d14e614fc493855912510136435862d089a114435089631a220ae41af84fb0922111c21f8831009a2b0c439836b072224ac35a8910809b1244350835f12c63444316886b10622a2c6b682fd089a114415c8d0102b612842df85bd036221cc568853f0622248449489ed0512196432e86971b1a11ac027804d02fe08d420d83270b5a15066a284de836320c44358d010922258c0408a9301f6113422886a11a220ae41af84fb0b7e16f4223843f06d60e443048911122e2454489883b082e14fc2a0846100de169c41186fb020a190c44d8231036118261af84fb0c1218b2545c44d08a20ae427d85bd088e2a9454d8aa310e614fc1b58a8b153120c64358d010922258c0408a930c5a34441af84fb0d4216fc2de844d088e1e8c68a887306d6340c54d8a9915460d6c29f895308c6045c4184d0389221a841af89631a2218b44358d6d1a2a21cc27d82fd053a24ac55986b511ab22ac146486b8922258c0408d110d4209a44e3886b11a71af42448d1490d712444b1808104ba095c13481fd138e113422886a11a220ae42dd886b0ac223542ac88d290d712444b1808104d221ac3164a938b7e099c12b81730622133a545c35b122909a612e8257005e09a40fd49c78d42258c04084911a02056c2df85bb098605146818d131375246e14e86d28c5b0d7c35089631a222a340408a65150e113422882b9092234040ad85bf0b7a16ec21f826704ae116c26181451382344c2448a95099e0c4443984f302e62a2c1c88a9306f214fc316891b022e1e8a4b1c4910abd149e29f852690e713dc4b1455f8b7e) (ReplayFast.packedGroup 6 0x24b428f8d1d155d00de13e8087010634bc6ab835104da385401b8377067234745534037804e16fc2de89590a3e00dc19e8806810f155c223843f07ca3854041cd1d155901a601585bf0b7a114422382f91269013616f80450b0600bc013855b0aba155c14c85bf0b7a0b6c255804d12d223e4433827b088e10fc1f2825d04ae01a422d813b03f901a62df85bd068613c40418952809b011416f84ab005e009c2ad85570b7e111c21f825d04ae013404c83eb11ee218c10081391ba1013614c802f05b6011416f827b0902009c026841900d2009c43a8a8880d30b7c22e8299005e0b6c022827b004e01342d188590b0616f42dd844d088e0b746918aad039e13b41b6404d85be0a6416d804504f6021c05283ab063e16142d8869100d2360c02640a592fe0b744c040878e562902026c557053200bc16f8027008a156c2c28587010e160c22e80a505460b740268d22814b111c21f83e5004e16fc2de85bb15122a4417084f10a2a02ec41a85350f56147c42c408785b616fc3d6827b01760b8c1708a8880d30b7c0228585075616c418f864f0c16174c16d8583005e009c2ad8557053216fc2268447087e01a404383e511ee09ec05288590ffa169428f80d112b201bc1ca4087808a0b7c16d802f004e156c14c85bf089a10fc1318257010e029405387fd046a034413d806f10b2148428f88bd12b206fc00c8398810f0b6c16f80450b0600bc013855b0aba155c14c85bf0b7a16ec47b827b10b2147c4748345106a1454472808384de2a42034c6d90dfe009c28e8545048216ba022c2df090200bc0138557053216fc2de85bb0b62111c21f8975075601a41f2896b0e9e104c46088c711f6026435784ad095e0b6c18f83f304f6020c28e80450f6a02940438804808b038c109804519f5021e2d880e1046a175a041c5bf0b76111c2ab843f07ca25ac1f988c10132009c20985bd12ea16c422688590b4a148428f88c512c20e540378083010e1d2c40280e501a20e9c21b40698b7616f42df802f12ea0a6416f848108ba1044034845b09e2231c35784ad05b609ec42c853f155a0b745484069893200bc22e82df05321e74208848110ee231c35386af095a12bc034800d08ba099c131861e80d30a643ce845d00d211a43d14069800e16ec2de85bf12ea009c228826704ae382c03481730e52041402188c50a42274a282ce0b0632380a208c5bb0b7e12042ab82990b7a073c27a8535082223ec3a788c712d61abc41a84ad04fa348c17089ca8823073c04086b485bf00bc14c802b0b7e16ec555848705be1e74086850512d61d3c47d855704ba095c20881fc8a0b16ec2de85bf005e0b7c4ba80270aae00ac223843f07ca1414563853f0a3e2b144b084f1106a1452282c447087e0f9414c802b0b7a073c27a8a9f0a6a0a7441a827d151d0b7e0158aab090e00bc013855d0ab60b7c537850508ca1042282c08100562aac24385570b7e16f4223843f12d21edc1f2863f039e2b1c53f8a39002e28ba16fc55d090e16fc43a87b705fa172c2b2402f805e0a6423182df0a0a00ac2bb8a6f0b120b6c2848a9f04f62a3c151800d1349142614c802b053a14222c4c48708ae19bc3db85cb058d15de22f84a70b0612942c4855d0ab615dc2ab825d04ae07f42ab802b0b7a1144223843f11b61d0c17a8e1507c916262ab802b08a2111c21f825d04ae00d417a85771c2a07f41f287208aef0ee453845058a0a12942438499112235b2282c487082300ac6e8867f02b621e452c42df805e121c22f84630aae0a6401585bd0b761144223843f0822051416f84a912760bd413e83510aee0f944b783c30f6e34bc68385cb0d5a26f4163850514d62adc24c845b0a1a03e22bbc35108a2111c01585bb0b7a24ec17a84871c2a1edc4638d070d3a172c4de8505058e29c46e8867f02b621e452d42c7890e16fc16386a505fa1d3c2b2c99b09a90b7e22f802f053200ac2de85bb05bd142613d8a8e882316f42dd802b08220b7e284893b139a09ec16f8a8e8a1300ac228844705f1104624384110967262c259441185b60b74170827b13810ee624387b71a0e172c4de8abf05ef16fc0998411059507ee34e88c6805f1174017812f9a46035654482a3009b00344cf402f80562aac14c8451088e0134252802f05f200d2026c02b1556120422f8557053216f42dd8447087e1edc69788c70c7e1ab4357827d06a214145568e1507ca25bc3a7827b05b612cc0a280f9032e064c53c402f80562aac240855b0b062ab470a8aa71a5e355c4ab827c8057381c02680d507722aa401582990b7e16ec22884470aca2ac4247802f155e07ec2bb857909de13dc1de84c109862ab453c8aa70b1214fc19f867b0cf21b1c34e87f1025e0bdc0c7827d06a214220fdc1e1009a0ee42b28ab1091e16fc2dd81fb09ee1304261812f8b1205141dc804d154e29a401582991a02056c2288447025e18ac17b86811151162601783b9009a34046f781b083f70ee402685651b4a2ac2017c3b9009a1594558848f005e07ec3044565809a0ee453484890b7e16ec2c48145009a0ee4534888f1a010ee641882fd0772381c2b28a75090e1bdc6f945659c0e0ee4246845b09ee13cc3508a6a8a87122c2dd85750aee0ef40f08d1e82ff0a642de85bb0f3a118c22f883e81ab00ac14c8e08805734040ad85bf0b7a))) (q (ReplayFast.packedGroup 6 0x299424185bb1a0e029c68583bd026a07843a78579014908be01780d508a2111c01582f5089a117415c80d1006e020411780e305ba2a1c532826f04ef16fc2dd827684df120c43b80a71a1e0b0c14340e38b7e16f42dd89051212241c13784ff08c221540718880845f1134228845d05720204015826704ba2a4416e826f02b2215206ac02b141d03460158a0f006e0204017845d005616fc2de85bb08a2113422380d101aa0a1417a8a6505720b74482890710aa118440f80f10a2e13c411742858cb602042de85bb1c2a29ac11782a50a2a1aec45b40d581a211742de85bb08a2113421f80d505723854117851504f20a941c886bb050a129c254892e854b020431642858b7e16f42dd85350d762584255892c845f02042268447087e097412b84ed09de0e4435d8a7507ca07f43dd40d581a200dc040802f0056114422380d50056114422382f514ca0b7413740d1805e117401585bf0b761144226844701a208bc70a82f5057209bc13bc4a90956248a137c5bf0b7624142538908845f16f42dd802f006e0344137851506a2120c13b853506ee08bc142888305162a62142c28b14ed09de01b80d104de16f42dd851504de0d4424180810b7e111c21f825d04ae09dc17e84d51ada056c24a83e503fa341c22b8d0b137a1a0409b82850e9e0b1c25488f6850b2aec40e833a84ef16fc13b84950276150a13bc43f089a0e4424180810b7e16ec12e825703fa341c45989bd095212ac165896111f61d3c40e426f890616fc2dd844d087e116427684ef09e20e446838d0b137a133c26882fd02b622cc1658137095212ac3a7881d12c1034601b84830b7e034422c8d071a1604cc09dc15b09a1034601b80d11c2a116c2418d071a1604cc0ad84830b7e12541dc84d5014a2242068c5bd0b7614541a88037090600bc2df8d0710ee0ee468589bd1a1e04cc09a82f702b607841de84d50af20bf455288b3050e0294068881c81c703c440f4037805e0204534802b1556121401b82fd01c62abc43b8d2f0d4e1ab46b68495156204ec55685830a7e141c3a6846a8363043407b413b805e2a5c0718aaf00562aac0408a69090a21dc68786a7006e0bf409d85bf09aa0a146b684951562056c22b86571a0e342c2de85bb088e10fc28a8351036200a425284a704ee00d40988a8904f207843a78e1507ca0d7a0d8c15b155e2a5c137808114d200ac5558485152e16f42dd8451088e0a2c09b8133036215742548e1505ea24ea142c02708ce09be28f828a827716fc0bf40e3806e0bf454b802f0b7e038c09d817f88b2133a09dc5bd132e14d2071c08114d200ac5558485045d00de0178036808b147c1424037810229a40158aab090a1b4c54b402f8b7e114421f802f006e125426884cf00ae0c6201bc0e3005f00bc50e85bf092a13446f78d8709e6011401b826304ae19fc0dc813b002e1d1a09dc02b0b7e16f42dd8451088e232446184a505f2229a082c45d01062082022c019008902e60ad848b0b761edc22b85cb0cde04dc6a082ca810f06b43dc404d8b761edc69785cb1aae04dc6a0833e808b00dc14c802b0b7a16ec131825714b217240228da9093a02240fc84ef09ee282c53f8ac70eea06e42bc8141158a2ad40ad8d73119220341de8a2501e2185c43d86810a060cf2022c5bf092a04ec2674037805e00ac2de826304ae117c232804d017200dc5658087054a09ba01bc0b9009a117c013804508261194017845d0b62099c131803705be261452f800d025226bc0bf83f502090b7e2de826304ae09bc27982a5871e14da137c45d0b7e098c12b81b9002e1d1c0418812820b1edc69d83ab08ca0a942e9887902021bfc1198104840308d42d6413b8b7e099c12b8317092a05cc268412f8a3a16aa082c5210b5502e600c804d808a0ef42dd80b901c613cc02640e388ba00bc14c802b08a2111c68a80d585f209ea068ce150d6502e622f8027005e0a6422e802b01722b2c68a8ad1006e09f429f851f06a234bc5678d571c2a0cec55d40b9808a0ef422f8027005e16fc2dd857903c202e422c84ef010e00dc06880d5155e35f426782db1121035629f85211a522a02068cd33154102e62dd8045077a013624a8574808b00bc015804515562b2c0438da9005616fc537848b009a115c33782cb05fa37bc26a4087805613bc2798ac50a7e2b1a026c02b01022a7c5378d210a11011622f802f0532099c131825d04ae00dc02688c70d5e12b425782db04f6021c0a382e50089020e13382630105011622e829905b60112026c02f006e0a6422e804d05b612ac13d80870172029c06a40b99a46029e3db84570b9619bc17b4087805e021c052cab105ba2a52043c0a505ba29946d484ef09e6021c54840a594d236a427784f3155a021e29f8858806f120c2428ab114d219fc5298da9011213bc01b404d9a3a0132041c00d0c3d01a670a819e809b00bc558845f053200ac2288447009a0bd413e835100d22ab470a8d2f01722a9a034c3510b7a13ec29f84ff155e13cc29a837700d22a9c6ac833880d316fc131825d0682067c442404d85321174022c27b025d00de40d8aae805f0a6401585bf0b7a16ec2288447087e155c017802705be1204022855b0b060134034803705ea24cc1f280831a3a384c55640838b7e1144223802b05ea10fc49983e5004e16f41a188350a6a) (q (ReplayFast.packedGroup 6 0x2743cd40f39b1200ba06dca3b0261022643788710ab621b2041c02b1596020453a84850f6e172c01785bf13ae051c099815b1b910206017849f0abe020203ac41b046a37a2039c76300e21cca035c4f31b5101a66dc85ac80af1e843f9809b11ad01561f080ac80a31d4c3e4809f0f8900d61be88ec806316f40da402f8b7e16f4133826304ba095c0288031005e020401a8a4b14da0044034402f80620144133826304ba095c00c8017149600bc13b829501b500be01880190026277c2288267001a01ac21f8257002e03742df85bd04c606fc52e8055052a0a4c23a808314ae00bc0828827101a14843924055806200641318257002e06fc028825d04ce292c2df85bd00aa11dc02b829101b5015600c8263002600342df82670252180c03940318b7e16f402a847708ea00c4009829100e7380c26a40318b7e16f402a8475053211dc08680fb00a2020432d8073001e288401884f914e500c61c081af006101ce2de85bf00aa11dc228843f0a0901560288055010200d4536405581f601441178451089a10fc133826304ae005c00680131b360374035812900aa0a64148829304ee06fc044807513ba26344f4810f035e1ef440880730e7d01d6131825701f609dc0df8075105e03cc08789ab035e264a079c7c11056012438c407584c6095c07d81bf089a366c01580f300ea28bc4c98a310906043c2918d5280eb06bc03b80751356043c39b40f38b7e16f407988ad101e118445740f3886216f438f851f14e6036e24c8d6c8113098c12b80fb04ee06fc21f80dd0b7a099c12e89e714562b0407981af08621f5428f871e80ab003400b80fb00a208bc01580db039e09dc1bb80fd14da2af44d18ab30112120c56183c3067e19f44de82c900060b6c02a40fd81f6005c06d8277052a099c131800d0252004c2df825701fa2034299845b09aa12640b940fd8b7e16f40d0817f0a6d036e133826301f60034094801700a208bc12b81bf099200ac133826304ba095c5368abd14562b0424181af0275015e52b894514b90146095826704ba00ac0ac805080ab09ec546405180a2015400c805701e901a623b8057820e382a02ac12b00a2099c12b81730b7e098c07a826f02560144133825702e6382a028c051045e122c2df85bd089a10fc0088013001e001c07a810d1a0a015423a829900ae0e641c984f50a6e068406d405784ee28544a1826304ae09dc0df869b005616ec54f8833094e22ea02ac00f002600441bb827710761144003844d0b7e16f407a8d0508ea0aec70a8d6101f10146117848b0b7e16f4228844d04c6097407a80f9021a04240088013001e001c6828475057601440ad805700a604cc6b6862508b233f402a83771b9e01a202ac44d04c6366c2de843f00aa14dc1cc87c710c221743a0884b00e214845184055834203f4292405188a204240038013089a16fc2de80f51a0a11d415d829904c6003c6cd80350022043407c828709a2135422c849500aa01440bc85370a6a06841bb80db8a4a00c406d4179889a10fc131825d04ae0e640df817900d301a441d41798b7e16f42dd85b10f8e1c6c430885f10ba216c3a0884b01c208d420d832703020ebc0e88d8100e205e42c38a34850f08bc42485bb108e122c01585bf09a2135424a82fd0af620b44228aca821303d409585bf04ce098c08480191bde09be00681290c061352084c22f091604ac2df85bd08a210fc133826304ba095c01a83191c1635b40ad8173020e189c0848459026611dc51585370c4a279c54d8ac11a1e2132117c22f04de00d42518aa884df0064117c26f002608ba137c28702b6294c2df85bd01022a5c01a8aa908ee11d4086829901fe185c6bf828b04de20da143c02b155616fc2de828701022a5c01a8a691552121423a829909aa0bf43694287845e16fc7064285893a282a13bc5bd04c6095c0db853884df0ddc1bd8381154e0c8c557422f94a600ac55589e5045e29a4242826f156229e40f5892484df1254117826704ae05cc2df84d0845f294c2de85bb04c6095c53c822f156236a42e48089093a13bc27b81f914162abc0dc8aad154e15e40ad81ab077a040c21886170c2a1a04693833f067a064428f8d3e845f08bc00b8080845f29e45298a27035200ac5558481027716fc24c88a109a104d647a809b0f61038e2c186e10add03560a3857a81a30f1419e40b98fc61f4c03a8738814f156c3f640a5890622ca01bc3010da500d6052803501aa00dc040802f005616fc228844705f2034417e80b90cb6270c05382e1028e125409d857a8173120c33485bf05c226ec07189d7092a02e426840e385c226ec24180e281a3120c040802b0b7e1354267815b092a034417086e91376038e43b83b90d4e11a2068c48301021174228844d01c60af406889bb13ae341c68e8d0b0e9e04da068c48301a2160c50f8a7481a3099c12e802b02b216fc2de85bb04c6095c49d8857126e11840a389c910f2292a053c08104ce097401581590b76196c4e18aa5028e0b842c18856814b00dc06a848301a2029401b80d101aa0b844e840a5810229c42df8d071166342c4de82fd058e133c24a8ace806b00dc06a848301a200bc22e802b0b7a1144226844705ea0ae41178377014a2a4416e8035120e147c56688911b9d0296228844700560bd4226845d0572020407182dd04ee) (ReplayFast.packedGroup 6 0x3ac0768731013a1ce21cec7af01361ffa147c4990b99039e04d84011001022607480eb01da1cf404d8734808b112412d85570b3e03bc07480eb08a6099407680970b660f3c1dc87e50e4623d43ca874508361004022818102fa05dc4788819011213ac2378471099a23cc46888df075e0094192804901cd011607587950892096c2ab859f11ea100410b80e90fca106c11a80ed0e8a03bc39185b301be114c132839d049a194c38086db0b5e147420888f109d6117402288f308da234419283ad0ca1011607587950892096c2ab859f11ea10042ac80e90fca106c076874501de1c8c2d980df0a3e0ebc47385d30a920c9418e858311a2011446f828f1539104606f86530d8203b43a280ef0e46113c13083270646194422e83af0aa623ca1cec0e90fca106c11a80ed0e8a03bc39185b3089e098406f81cd038607440e48819112623cc43f840f11e20c9c20885530316147429888e30b5e239c1ce87788823117423984e111a21afc1d685d2881f114c132846f09d5034e03881c30c1a034a1e7c0e901d615a42ae8104877303a4075855b01fb03f43f543b381ca03841bd807a87570a744a143a7893e0b520c5c1dd0a261552036c18b00d90da61b3836900610ca617782d6836b12640da42cf89e6123c2bf42cd891e13bc2cc857c84d7124c135421f8936087a149c2cf059a0a4a0dac16d028503ce19484f701e613dc4b381b506990e6e1b0827c872f125c16c439182f2107c16b438f89de36a21bfc2ad08f10db62c184b286bf17d47074345842e164a1a1c0ef01da0434011803913110ce623b81dd0a16067a196c71500e21c12195c1d301ed0c8e0c0832709c10c7e0e883af011e36cc0324317873610ec1cb42f7878e0cf217ac49706220b52172c37b067508de0a6823682cf05040a18151029a059c01742df8232077407b423782a2046409c810b046e03dc0e9802e85970cb4266813f029a054c27542c787760edc13e423d893e08f411b8142858715e42bf84ef0b4109be24f81d901f203d40a0821904dd0aee24f82a585260b520c3c4cf09ae061c2754295883a00c41d983b104f90a4e13f82d704f60ed420f8403065600c2102c41d040905961e18164852335542c9428787860cf2135c141027e03d407c81d9043209aa13bc499027d09be24f81cf027e09ae11c8185005d09a620780c283b303e40ec80f484cf048c07a4263824603da12ec0f504af088407b422f823203d2102c3b30101080e533852f08b505560aa81f1028107ce21280dc839f127c0a040ab83fa02aa0dfc07f051a17bc33141b58762108c01840d9891234b2054c23b084202a406c417f8dae14bc6d2414983be1a2a05dc4011132360c3178595017607bc0a44133890a04ca0bcc2ef1571053e11484bf0b3d04ee265845a826f167c24a8de70b4104c6159847a82570f7416b40f3880a101c1a64027804e28a2060c027079d020e01381f28103009c320404d804e3732018c02708a900be013826a8057080c12782048053053c09f4027804e35bc17e843f005e126c439844d010209a42af8391006203cc277802b0b76013454f8a7f10522b141468d670cbe0ef469b8028809b02044fe8485010200c40178027093609a46838d0b0b7e13440ad8d6f05fa157c4fe85bb026e07842bc83bd009a29dc6b48a82809b00bc01385bb093616fc268815b010200c41348d071a1627f409b81e10af20f8c2af81e9009a291c1bc8a3e8063009c040802f093621cc4fe802b0b7e16ec55a8a7b090a341c68584d102b604dc0f081e90af20f8c52140298b7a16ec6938d5703260cec28080c0804f00bc04180f308b202042af8d6d05fa009c3a781310cb600a453984f514d6359c040813101e600a453984f514d61164017855f0cb616fc2688a9306ee0dec0188a20805300bc07984591ada0204098855f0cb6020c013874f05fa14740148a6b0d76359a014c0f308b200bc2af81310cb635b4040812b0106009c2b0874f05fa16f42dd84f114e20dfc2c1887707be00a4687896f0a3e0a32098c081005e03cc22c85bf09a22a4c2518027010607ac2b0802f01e6116404085bf09a22a4c0ad8d6d05fa157c53e8a7710ee341c6878d0b051204cc150814513922662095c083004e02040158ded14dd009e04181790902020412e825710ee341c6878d0b03fa020c0bc84810256009c01780f308b202042df84d11526056c6b6855f0b7623ec2ad88f1059a2364255813102fe128c09d86bc82ff00bc07984591ada0bf42af864282f303cc22c85bf09a2056c0408083005605e2095c0f308b202042df84d102b6020c015812b02f3210c537412b8256051401780f308b202042df84d11526041c07a412b810200ac2dd826704ba095c095815903fa2142095c12b0106120401780f308b202042df84d11526128c0ad8d6d0622157c228844d04ba095c2ad84a502760ae40fe8d0702f2342c34281310d7a23420bcc44d08a200bc0798459010216fc2688a930946157c15c85bd04ba095c0fe88cf09ba236a09dc02f01e6116404085bf09a22a4c251855f08a21134223813b04f609fc16b82bd0686045c07b850d06dd04ee01780f308b235b4188855f0102020c01585bb04ce097412b868502b207f437a412b810200ac133825d04ae00a4253815903fa214a084c3bd1b15041609a880081fb))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c26683f9012e1d543b4822d02ee07444dc413580ea011407780e901be03ac12d8449082204d43ac870f08d2084421081d1068a10ac193831d0fce1f7c2668137012e1f2c07e823302ee085c4dc434580ea10441088421075e037c07480eb026a1d641fb8469012e104c21b81d101de1c3c00e85fb0121084623480e9026a01d4075843104220d141d1c413012d0846074813501d61d6403a8411089e09841d483a3075a1f843f187db012e0fe4212845508ca154c2aa818b0a62143c3e787d301fa08440e482310d8511961fc842501d21f9c21880ef0e1e117423987bf0046019c2f286bf09c1115607480ef0e1e03ac3ac8453089201042b987dc87f3114c13283f8886303a4077870f08a6099419383250fce1f6c1fcc46d09d50d1603a80e901d604d43ac83f701de1c3c20880df08a609942e984370de218842fd83450fce13ac207846d0f7e1f6c0e68454868b01d407480eb026a1d641fb80ef0e1e1044022844f04c2096c229844909b206041a284fb0b42155407e845d0b82129425387dd00a20fe43f084310f9e072422a85730fb510c6229844905f603c413c847887f303a4077870f0a061f3c07887bf00460734088434581d203bc38780eb0eb2096c22483450fd6168428887cf0392119209ac0ef01d601d404e870907f21e5c193818101d2025c2d98135082a1044022844f04c2037c12d84490b5a1bf437f88a309c21174161859f01fa0fd42e983af084210c42aa42c384b6112424a82c2886313ec37c88990dfe037c07583f50b26174c10883a90efe144c3c943f981d203ac04b85b3026a03bc03a809d0e121054208804508a6099407684eb08ba11ac2d680fd0af21bec37f870107ea2b246e183f90842103c23684310edd0fe607780eb0e12037c0e883af0a92174c2c6831d0ca61e440bb84cd0ef50d7e00e8064826b03ac07484a880eb03a4075835f0fca12a4075835f0f2a03a43f283f911e211ac09a8217080203b43a2807511e60ebc0e8846901de1c8c02280df012e106c2d686ff0e02174c329831d02ee12b646f84cd10d9080620d820088d7096c224813687f303b41af874500ea23cc1d781d108d203ac3ca80ef0e4603a43f280df03020c9c25580cf041e084c05a887f109e370401180f11031033e06783270302194412680b70bca24e430780c70119033e0c080ce852306041d781d1042e0a44067c0cf0196093449c808c8523085c200832703020ebc0e88651019200ca03ac46906be03b43a280eb0f2a03bc39180e90fca0114227826101be096c224846b07f207340e4881910fe103c4788097064e106c14885a10aa2052409a851d11a210041d68074852303b43a280eb0f2a03a43f280df09f6144c28888e3026a0fec1d4829088d303a4075844d8b66025a1fcc35f095611ac1fc80ed0e8a03ac3ca80ef0e4603a43f28045089e098406f824d0c92383c49c88990c3a113440c80230d62238c234855508ba0442226c35f095611ac1fc80ef0e460114207844d064e23c2255c0e90fca03ac254c235012d11ae075835f0f2a03a43f2825b0892083c10b887f08d604d2226c0ed0e8a03ac3ca80ef0e4603a43f2844f01be093432489391132128c468814908d2238c1fd83a9089a1942251c939075a1152234c4fb0a1e04d4200859287f303bc391817d0302206420788f086bf011407780e901be03ac04483f90136082c38b835f085210cc21683a9075a0ebc3fc87ef0ffe106404b843f08a2194c0be81810f8611843fe4451889e03a40e681c90f861f442898148887f113c13080e90e021bcc2d5851d0aa213ec2878468883303a4075843e86bf03a41fc809b01d610643e180970112073407780e901361c5c10580df0b6608b41af441981d20fe404d80ef0e2e022402280df01d6096c2248451083209040e181d103921f5c3ff87d1081e1ff419380970646147429887fb082e16ac37f85d301ce11ae28885a0864703a404d80ef0e2e082c22782610bf2154c36b80e71002117427d85930dde228c191441981d203ac20c843f845a025a20cc3f90136114407780e90e2e011406f80eb04b6112421f817703021f343fe84cb08c213343f787f5012e0b0c19284190b3e16b4073877888d3164c400443f81be0fe404d84510416383c2fa8089087e0242232c01d01211186229826508e213aa22ac0250121114607485b90b6e1ff420787fe887f0fe4074809b011203bc00e871686bf008c0be835f01210fe607583f90f62112412d859f112e16821fcc0e901d61d9411580890b0208341fc87af03a20ebc2bc843e889b032c046443f8b6a03ac077870b01d21d9402280df08a609945648097083610fc22e84eb0f5a06044dc443f81d203ac3b2841b0b6a03bc38580df087e1eb40c083270ca6194436d858b0a9110fe07480eb0eca106c2da80ef0e16037c2d686fb0dfe1c046e186530a9205dc2c5877d0ba6133418e87a487f308342da858101d203ac3b2822b01de1c2c0448045089e098406f845304ca15e404b843f09d6154c2aa87ad0a3a13ec0c085a90df21c0444c86530b2607241fc8781088f144c3d4443f808a03ac077870b01d21d9421f89ad004a008c3cf84730ee110fe003800913d6031c51944318072008c4d6442581de03a438781810fcd108607480eb0fd202743cc40fd81d203ac07e441181d2) (ReplayFast.packedGroup 6 0x1fbc04680950ca2039c1ff83fb00ae02443fc84b9003609e421882bf08ba072a04ac0af00c6026c074820b008a128421384df0862025408280750b29025607780e9015e018c04d87170416011425080eb0976014401f814a811b03bc07480af00c6026c38b820b008a12840758321064e015c21884b9097a0414028803f0175018e057804504c203bc07480df01d6095407687e50e8a1c8c05a8095026e0e742db83af017a025c11a841b019e23c4246806311be133443685cd02ee011c32680d30c6a0db40b080fb0371018e06f80af01d21f94077872301da1d1409b839d0b6e0ebc04a80b501d6011404b8235019e23c420d808d09420c74024806302f6213c25d81050802174c378859680c7193432885d1016e018a05ec0ed0e8a04dc1ce83af0b6e025405a80ef0e4603a43f280af01be03ac05e88f10952033a0bfc4f31b4902f604680ef0e4602f40c5884f007e273a05ec0ed0e8a04dc1ce83af0b6e023405a80ef0e4603a43f280af008a128406f80eb02f6213c05e84bd020a235c04b84010b2e0c8420d8d54826f025404680b501de1c8c0768745015e0114250844f04c2037c25581371306155422e81cb11e20e8423688190072008c4d34137815e12ac04a808d016a03bc39180ed0e8a03a43f280450942037c07580970b6604dc4788181019e194c21683a90de6238c2cb850f11e904de2158044812b023405a80ef0e4603b43a280e90fca02bc02284a101be03ac12581d103920e7443f8097083602542888513020a238c20083a90b2e1754378803f0082174c4278057064e12f4478409581da1d140e8839d03860db40e6881904920114227826104b611241d0817f11e2167409b8104811b03b43a28045089e096c22484fb052223d42ce808d038607441b6817f073902360778723041e213c0bd80b5015e037c0468433085a02542e784ab04990236022825b089213ec14888f50b3a123c0778723041e213c0768745015e113c07480eb0d72234404683ff07f6015c47182791ad60daa046c0ef0e4603b43a2820f109e1ae4468803f02f613ec05a80e90fca02bc22780df012a237430285cf004617d440c808d029203241ce85b704990a461a1839d09fa238c076874503a20a440778723041e213c01f817b09f602d402284a1089e11241ba8279029623442518632868713ec0778723041e213c0bd813711e216d405a80ed0e8a02bc227826101be155425583a108da206446881cd09460932148c4fb01de1c8c107884f02f604dc478803f01da1d14227826111ae0a441ce8555074211b41a18818852303bc3918321041e213c01f817b09f6113c22484fd11c60dd41368676841f13ec0778723089e098405e8105031605f40c0881911e20e841ce84ff01e221fa0c5c0bd020a03bc39180e90fca011409b88f1097a235c1908041031617440318047009212b20c5c0ef0e46011405e8105026e23c425e88d7008203b43a286071c2d04de20085b501de1c8c076874501d21f9405780450942113c13080df01d60a44193839d0aaa12ac22e86d10d7e1b0445185e5081e20640a488d1012e0eb420d8694817b02d40778723008a12ec25f88f111ae01041ff81370c0e02f209bc0ef0e460c9c0c08045094204da05ac0af008a09141238213016a083c10b884f10fe23d425d88f108d203bc391832701da1d1402284a1089e019c6e085e507520ebc35f88e3073a138c22e818a88d303bc39180ed003a1d12232c597064235520e5c181064e072a230c0eb01de1c2c3ca80af008a05ec0c08777097610c21aec4b907710b9e19080410d2219cc173406181d203ac0578045059a1154034809d012e104c2d980ef0e1e0fdc20884fb01be143c28887e100c21f3a034c0af08aa104402282cd09f6128407780e901be03ac3848759082a025c2d980690a1e14443c9877f07e201861d481c914320f1c1ae86890d3226cc2fd869100c20242034c0e901d61d6411a841501fa0ee41fa80690b1d115602282cd015e03a407580970ad22862034c0690dcd066607480eb015e025c3b2822b011213ec06f81e5079e07b42888781039219246da8198886303a407587ad01361ff2215c89b07f1103e01181cd00ce02d432943f9889e09842a984e500890e76057839d11e5041605780e901d604121cec0e901d60e721b6c0af01d203ac44987d3013a1e0a161c4f507160d3a108c311072d04de45184de808b0114057c0e901d602bc4f8413587863472053c48106d901d603a85630aba200a03ac0a70fc90116227826101de03a406f80eb04b61124076804500ea04d4050809f0e5e1c1c09b87670b7206041938211012e0b0c116859f0b5a1dac37c86fd1b720fd410688991146193c2c984e1075e13ec22e85550ed10d1634985f50121084603a80e901d60e8a09bc07501d203ac1d18075026a028404f8211026e03a4075845304ca13ac235876b041a0fd42da845d01de1c1c076872f008a037c2e986930de218843328593068a1d6c01282a704da0fe43b4840f007215e44d643f989f603a4075844f089213f41ba8760868b03a4075845304ca13ac22e80ef0e0e03b439783f908c21da43a8802302fa00b2108c0e901da03ac39783ad075e1d6c1fc8768826f04d407480750142027c075846b0ed608342da80ef0e0e03b4397804501be10ac18e83250ebe)) (q (ReplayFast.packedGroup 6 0x37c07580ed009202741fb809f0e1e1ce43f4806300ba05242aa83a10fb6117402f87e7075a16e436886bf0746174a02ec047015e012404e80e9013e1fa41fb8045094203ac27d8061012e03f420983b9042e165c3738db900ba090c2d6405d89f601240578047013e027407487e900c203f410b83f7008a12842cb86ef11461b9c6dc80eb012e0ee4209806301de1c3c227826100ba09042d5851d0aa61174237805f09c61f9a02ec4fb009202bc023809f013a03a43f4806101fa085c1fb80450942165c378806301d203b439c80ef0e1e113c13084a30fb611cc02e4063808e02bc024809d01d2027c3f4804501d61efc03182cd00c2025c1dc8a1880c702bc0238049013e03b4074809d0e7203bc387802302fa1fa402284a1089e098407585510aaa017c0318067007e010402887dd097e12dc22d80fd0a5e14b427980750172022c519406381d203bc3878261089e155402f845d01da1ce4011817d089217842f285f50cca1afc35884e30fc21f9c23687db075a1e2a02fc327064a1f9c23687da8093011c057804500be01a40248089082203bc07587090ede008c0be81cd04c2113c2aa845d09421394031879681130984227804700d2155422e80af008a03a407580a10ea202242728766811303a407680eb015e011c050872f01de1c1c011817d039a011425080638da2188c3604049815e011c02f8261089e01a42aa845d008a12840248149011203bc07584110e121e5c031878c81130984227804700d2155422e80af008a128407780e901d603b405087070e5e1d9c3ad806383020c9c36883ad004a1afc2f2864500ce0014153405f81d203ac21080a10ed10126023844f04c203ac024879900d20e82024c047015e113c13080e901d602843b484550741011e0578045089e098407780eb00c61e54385804702fa06043b8843100920e741d0846f00bb226c2a9404980c6011c05780eb0f2a03bc3858181086201240be877102ee1df412480e90eca03b439a8255075e0174047806f00e207543c3405d80c6011c230810501d603bc385817b0eee01140578795030210c425e87a107fa091c25085f3113202d42ca4057818e0334485808e809303ac077870b02fa1dc40bb877d01da1cd413082650036009402f805d0f3e11c409481711361011e07480eb00c61d94076873501de1c2c3ca80af008e01240638089048a082410387770f0202541ce83af00ae023c01180f10ee1015e0758063009203a43b28795015e025c02b80cd045617c2044c0e901d602bc031804700921d9404b85b300ae03340638795045603b439a844f04c2037c04680b7073a02243238e0f1b7217d42d5808f0a3a0ea42a8850f0f5102de1d781d11c210236075806301de1c2c076801d0e69015e07580ef00c61c2c0748765009202bc06380470f2a08ac076873501be096c224855703ca167404b85b303320e741d781d11c1e17d400e808e8093011c02b80eb00c61e5405780e90eca08ac076873501de1c2c06f825b089201242ab81e50b3a025c2d98199073a074432685d106bd0126075806301da1cd4077870b003a011c02b80eb00c61e540748765045603bc3858045089e098406f80650bca0124046839d0aa202242fc82cd0f02261c103824c811b03ac07780630e16015c074876501da1cd41308255063e01bc03881bb0f0d012607580ef00c61c2c02b80650bba36e42f2879501d21d9411580ed0e6a02bc28e8049073a0c7c06585ab012d012602380eb00c61e5407487650456037c044808d049a081c024408d81d602bc074844c811303b407580630e6a0724024c0950f01011e02b80eb00c61e5405780e90eca08ac077870b0112109c05a8097008e023403285dd009236e4097408d81da03ac39a80ef003a1c2a024c0b501d6018c3ca8105041a16d40748765045603b439a80450942113c13080df0bbe179444c824d0b22074427d85510739011e03180eb01d21d94077870b00921e94023877d015e025c05a80570f2a011425084cd04021504218408981d6018c3ca810501d202bc044808c816b03a407580af020a018c0448794811b03ac0318795041a16d402b80e90eca08ac0768735015e0114250844f04c2037c2ca86e70de21bcc6dc865303a207241ce8781012e106c2d585d30a3a0ea4223855080af03ac031879501d21d9411580ed0e6a03bc38580af008a128422780df086a10bc190832700ae10c425e84b50972041410a808d0b2a1bcc32981cd038607443b88787073a11bc101408d815e03a407580898aba025a031c0af00c6023405a8419011102d607780e9015e018c04d8717008a16e42da8431100212e43f9804112f9023607780e9015e018c04d8717030210c402280eb02f6014425e87f3008212ec082857900ea2752044c0e9015e018c04d820b0112037c075825b08920234214842d07520ebc1d687f9073a1fbc22880970ca610fc2ab83cf0a1e1672046c0e9015e018c04d8089008a1284075808d038607440e487d7073a1f4404b8095020a039c1e785c10de21b9c6dc80b5082e1fec29883f9064610c205ac0ef01d202bc031809b0e2e037c2e983270b5610c428e83f8812b0114227825b089217e428882cf0b39023607780e9015e018c04d87170416022402284a1089e037c07584530c9a194c324824d0c62228c37989390946) (q (ReplayFast.packedGroup 6 0x1bf431a815e854f19ec3418cfd0c7e04043a68a22852314f4412420d86b60832099c1330a8d09e61be80cd147109ae2a5851884d30654132c15b03c20112122c67d048a1a0a126c49d028506c60d88100848f3534123424b800a2d62124c00500062b52123c1a914221d3408042459a1618fc4044243800a2d6a120c1af188108d6005898e84670c541858030845b35344a3422b87c60b5a113c485197d083e241820e843b00145a34217800a2d8210ac3c50c21084e09f81e1113d083e2428c24841b0df40d686cd0fe1082e06382098bfa0cf20a4c1e90291081e0ae866a83cb120c16e81e483af075c2aa420380fe02840ca4201853a037a0f2c3c50daa0342044c301011103461ad80d083ab00145b141d1890231aa0e6c1e10369072e0028b5c838700145b241b9828e36720ccc95b0065062e1ad82e48307037c4f082e48303121452440bf817e0874113814082fb0dec1ad88ab01bd05ee0028c2082e72d540028bea82e32da40b0c005189505565b7800518a1038e24080e2829f0634275414b8a7e0e040d6895c82930574351413787c60b62099c6670db104be24088ca809703c4063804a8257120422b404b9b26012a084c07b00fe070c04841058cc61a0c05a40fd9afe03c2079c63f0dc903c61bd828c81cf0d6c62d40df86f60a2a069c41f14c1033e16c82d5083a10141f440cd9a8e0cea05ec5c3032502ee29f8086817306b450840b7878a0b2205ac28d015f0bf447782d8813f0f7402e80f305b102766db807c812f0dcc221837080af06841bb8056812b0f0c2438d5a811f0bf4084408d83da0f1c6a4408b89162502044c483127d01d624186de80d30394362406785de0e42032c4910651018e0a9826a80c312740aa405f828e04ca02ec49b0255015e279853a80a3127c16b4049844e09a2023c40d029d011624f814280870de4455404182a603e201fc4e508ed00f61f7843907d900ce1c0828a804b060c0b9402381d203ac0578097009202bc0238023013e03a407680eb01421cbc0e883af01de1c1c2db80450942037c2b48413045a00943b583f5041a165437886f30ba6194c190832702f61d743b384bd00a10096011822d008e104c2b48049015e027c07480ed01d6028439781d101de1c1c2db804501be00941f9875d097212fc3b38051030208244dc4025808a02bc0238023013e0284012822d082615a402480e901da03ac39781d1075e03bc38385b704c2037c12a864f086e36e42fd85ab0a3a14843ab801d011e01bc0dd402581d603bc074870706420c9c3ae84b90ecd008e02380e901d602bc0228023059a009404e8097082603bc38783f7009210441d785b70942037c019804105ce0f244ea4033808e02bc012809d01d203ac0228097082603bc38783f7009210440e883af0b6e1f74019803d097a0144109803f11b900f607480ef0e1e037c3f38327068900ce07480ef003a1c3a012c0af008e104407780eb0e12007407480eb015e01140118097008e1d6420a80ef0e1213ec024841103a20ebc2db84a101be00940198797007a091c0bd8773097a12ec3c7846501f900f607580df082203bc38480e90eb210540198797046a0184190805f06ba1e3a019c181064e0182012c0af008a008c1668047077e2862011c049015e011c20881d1075e16dc02280ef01be03ac0198415013a1c24011879703020c9c0128773007a01841fa83f301fa12fc3c7403d81d6011c0578033013a03bc384801d0821009602380af006602742088057008a02bc02380250066027407583f30f1e0fc43c980ef0e12008c3cb83270302012420881d1075e128402180c7011e17dc2e8803d00cd015e07580ef003a1c22021c0ef01d61c241938181089e112403285e50d7e1b4422f837504f21e32012c0ef01d6011c0578033013a1c240118797064e060420a8049082207441d785b701be10dc2e3801d00ae0192011c0eb008e02bc019809d082a012420883af0b6e011425080e901be01a4011876f00ba10dc34a85d30b8e19d437880430ee600943c784b900c601d407e404380d203ac25084bb01fa1a3c078877e804b03bc0758709089e114c0bd804300ce0ba400d802504da1e3423882be80c701a425080eb097a12e410a859501f9017602380af0066027407580ef0e12012420881d10b6e011407483210f1e12f43b9817b012e08d402e805e804701140578047013a01a407780eb0e121054024841103a20ebc2db80e901be018c190878f097203f401180758ab6025a011c09d01d603bc38480df08221054034806306421e3c25c80fd097a0854011817d0942017c2ca80c90dda17d4047406981d60fd41f980fd09721e3a031c02302fa018602b84370b8e019202fc0ef01d61c2425080df085e0c843c784bd0972085407e86530de61652019c0e901de1c3c057804501d6017c212817b00a212f43ee83210065017e02380e901d61d641fb80ef0e1e0124057841103a216dc02284a101be025c02e803306420c9c18e87dd0fce1f7c25e84b9099a014407e87cb042616541198a50806702bc02380e901d6025c02e84130eb20fdc0248411075e16dc02284a1089e110413080df04b6112412a80ed0ba61bc42e080fd0b3a123c167857f09ee00cc03781bb072a02e202ec25b0892155c2ce83b88093011c05780450942113c13080ef01d2) (ReplayFast.packedGroup 6 0x349c0028203000606940088b4700970ecc1bd80c7009601ec08482ff00d217d423385b90d2500ae015800516cd013e048837b005a0a7410083ab030635940be865f08fe03841de85eb1a4e001410181a50352000c100865f0bd619746c686590d2e0d4c14e82d905fa012c56c80071695012e1bd80c70096013c03d817700d237041938466805b00b4048c2170032024410b8003000a00340098adb15b205245694091842e0064002809116b209b410a80a302e10246002809116c5028e0d480a182a6026607c830b01e9024610b8003000a00ac0068ad915c226240d48063006a2b8c2408ae90f122b941068dd515cd023616584d080fb058c0174079835200d2035c1a9182500f624f8213039d00d63db8d291a760994081402b8006001456a800b08ba00ac016c24b00060dec0d482e50c2e18f40818101032a06440ba81e3038e0444310861b127236d40cd818b02fa19ec14d8090805700ac00c8003016e00ae035806f037a00b403c807d01320df40d6808d007a028401584ef1bce11fc01a40a1983a026e24d8de6807b057c23f8de7035a0df4046803d03d230c201ec013035a0df40468003007a19ac0ae800d15e50266001800d161501f60028b6d000a000c1c7837d035a02340068ae880f331741be81ad011a1e2462f403d947218dc31e8db719fa1b1c34080c88057026419b8ca3005600f465a81e9078a224a016c06b08ba033c1ad809b000a000c05080a306fa06b413c833b03ce078c0f4867b0d0636dc67e86c70c7e01f403c8191039200b460540a386b6028c06886830c7e03cc0d48cb31942122c12240f3832a07a461740d181a2003459f40a3983606a461781e9032a18f4340839c81430d6c22e80a101460df40d682790676079c0f1867b0d0636dc67e86c70c7e01f403c81910392065c01680f7024e2b62016c52b0a521b7408085b302ea192c01640a397720344341863f01e6065c051819081e703dc0938ae68143004c0068ae706fa06b413c833b03c219ec0228db719fa056c03f80c70dba2bb204dc0cf06b601ac03781bd000a026c5d8827903d20a9c64c409b800a0cdc0378317013209b45d8837d035a09e419d88b103c219ec6db807f0142026c45a878508060dac21d83b507ce22740e782710cc22292067c325000600140068ae4814706a45c4406b81461e2403540b780162bfa035c06b0146033c001801902fe02dc0f2800b167102de0058b3680d7028c3c480030146033c05b80f309e601ac0d081e501a21a04104848b0ce108266d28c9c8343003458f40f38352000c279806b01e6079406886830c7e06440ca819703d236944f98b2881e7000c6d28215001a2d0a05bc005170206a400280a3019e2ebc06886830c7e06540f4806b1721028e0d080190342033c00180b7014603cc0068b0c81e70f1407940b7819e0014068867b0d0633f431f831d01ca2e2a051cc7f000a0f140f68487041209d405b866d0bfe349c6ab80a306460652104c209011a06a45c341a1819e0684001831d072906861e2820b18be03ce24381a106a203ca105c005064a0d6c06886830c7e082c0ca81ed1765082e0d4826b196103ce0f680f2819f375406740e7893636aa067c0e718d6125c2e68c5f001a0064067835b0415033e1868099092e033c1ce868305ee07a41c8439d861a0cf41de839685ef18fc0ca81a900062c8a105c0031689033e19b8d8b074e033c1de82db052e0cf414c897b0cf1039e0f683c701ce082c276839d0343152c27681ed05ee1a0c31f8195034214da1cec35101e611fc22d420b98a60064105835b001a000c59e420b83da0bdc341863f032a06a40068003162d039e24b85cd01ce0064006801304160d6c1d081a907390e860f683c7032a18f430080030146031c578420b83da0bdc10586830c7e06540d48bc881cf039c005801107420d6c0018b388743082c5e840e781ce09aa192c005175d09ae0f682f70d0618fc0ca81a91821082e0f683c7041503ce276826b064a065c2c0819301e615ba1cec003163d0e560058b3a84130f1c0f682f70d0618fc0ca807704110e460018b2a86eb139423a43739baa31021b8c8e10f4e026c3fb436d9baa31a21afc29d13b609ce32f86631a4e08ae69d89fa819b0de4066412d800a2db204ec1a9020604b40ca4091812202720d8c49b045504de24d813681c30dec0d6827305ca359406f863d0cbe28e42f580a100fd0336066833b0cf61a0c67e863f01c2288a072c1a912c903860cb818f036103361bc80cd1a61036e0708197032618dc31c8cfd1a16036c07f40e181ee03e408681450d0e03fa03cc0e101ca01e21aec29901bd0d161bc833a868700145b742e59afe1a0406f827305c9023e047833e8653125c2e6432589da152c28a432380ee243a18ec48706390c861bd88ed10ee343c13980de863f0c7c678848b199d0c7e244848719990c761e28d5b04ea347218ac4e508f10c2e0cb810d1a690a460d6837d10f900d601a81ad06fa0a42103c1e90356081a174c1e912490a9e1be833b03520a9a173c2e719a2121c66d42e78912122c67942d7859e184c67042cf8912122c67b42cd983a121c60942c989123232148ca11010e0d44148415f86fa06b46978d290bd6355c4aa80a1067d032e2d9893081930df44aa86dd035e243c29580c9018e032c08085ad02ea)))) (q (q (ReplayFast.packedGroup 6 0x9f408f827a838303d407b8145032e0702127c1ab00d505b60638b4e8277120441e4029805200ba08ec489090e2e4a082c489124902a61bc810480ff031c1bd807e80db04742a6847708b204ec0d9405984220bd418881b502da02a413b806d00b1084e1be8212849b0c3c018424586fa06b403f42438912122c67741d3879a00c2029c3e100a506ee0e981ba826b121c09a4091891a02420b2c48702c9079e27b81e6813b125404e418b8316090c657837b1971090e1be8381195908fe15882f104f508f61ed803084770e2c14b423985de37740ba423789ea0d3a11ac0390127076c04941f583ea00ba119c127056e00ea0f9c2ad08ea0edc06a4141828215e4206880a816713d42b5405383f20a140598053047e07ca118c19117d101ce03983d9063508a61758030813f027c1cd854e82f30f4c21e843912da0b4c24882fa816f0d9405b402d805a0524183817884470e141b1803083f707ec47e421984922c920b3c31302cd08561bc895d051a23542808a2c8427031c106c7f100fe17bc36740a3835a028a0e0c48903d607020d9c1150366042a0ccc53f070206b40cc420b95ea003c575420984922bf40008b5e837706ec127819e837f06fc07c420586021bdc13f4203889636f2100cd7f0cde0942014c493005107fe1dd855082bf0ab41c584f5052e03540af834e83fb25e40ff8a38830b14fc6a9402783a601140e7823d004d037607c81d9030a06fa026c04d05de0bd2056c0ad01ba02c2042c0850165029618080a483cf0f741a641e585c2029a0f1c413046214842d589490a8d066e0c8819b17c90726159827c81bb08ec06e406d866601b20e3c18d097a095c0ac41bf843208e401741939a4e355c3718193067a140c2b7404d82f201940268174836f0d8401841a587c607e42bc41a1820633fc6d0419b835a371a0c8c1a903562fe20c5cc8519120de46434167861200c20afc41f08060d840af8031009a252a069c34b01a60d3a027c4f106ca0072025c04b0c260b5c2418cd8803b0d2c00e804e80fb007403e40d1803a03420afc01d0465019e00e8066829300741b4413f803a059a031c01d00c503be00e829281db007411b40eb803a0a52074c01d04dd030600e82ba810700741524027803a009a040c01d018101de00e808280e70074040404d803a0132018c01d006100be00e802e80df0074039806f120501ce15482eb04f501be03782d8807703d413d84bd08f1008e1bc88ea803f0bbc24884c0803b007409f814901de03b415b8127007100760af844f088200744d98001131e00340398023003e0e62011c0730002263c0068a030322008c01d8381003e284a01dc001131e002c0af826104aa00ea039c001131e002c0068a030322057c227844104c20954504839306f6008c01dc1b701de03ac3c2803b0e39008e0c880ef01d203ac076807700e600ec196401f89ea363c22d8497004500760cd801d1366263c0d2814904fa09ec006800b000e007c50189f513b2062c0d08341037e0bf41808397140d06fe5018191037e06a44ff418b940606441bb83810506284c0c584f50d0a0d3a0d2c0ef01d203ac388803b0eb5062e07780e901d61d7c01d8712803f00340c8815f089e11041c981c90341007607480ed0316007400f873a833726cc0c8844f01de03a407584530002071c0d282bd001627fc0cd89f48393280c1bd8a08838f057c1308255046a06da0d2c00d131d068607780e901d61c5401d8762833706a43ab803b0e1905260a48005140105260a489be832b05a413b419182be27ba0c5c0ef01d203b438880210e05060e0a980f482fb120c364417790ca18da0bac2ef04f5058e27b8d9082bf002409fc15f131d0356156827c81570b840ae80d480ab0b840a380a68047375409f80550882096c224825503fa0f94011405581d203ac12d825500aa02aa09fc44108920fac09f415f800226ca0a4c005136504fe011825b04aa07f2094c1890251047e203836e82230b1c2a9410984fe0ae2080c6910d1a0f2a079c14d023e03d2072c18914a9030e11180c281c312742bf407d82d601f2068c49f02cd033e24f813e8193303c30c8c14818b044c0a680f4816f13c41a640a3832218dc6878032813f0eec2a7409d8626133a048c4e500f71314260822908121672037c40307621074018404f84fa09fc102834c807b185c31e80e4806b00f40018005035200d456f82e500f601ac56d4035807a00140d4804f006a01ec5bd800700dd01ee17283210c2e18f404e406f969e05744a3866b0c2e07840f585db17660f8c03d8136806b090c01e80050352013c037806b0146001c1728bad16f600d42408bb303f209341f1813702d602cc18780dc807b09b401e8013061a000c00281a9009e003456d8ad315ae057409b866b03d62ba203dc0b305fa031201ec30d035200f40358d8b074e054c34083bd080a0cfc17d8377065e0a5a035c6170c7a09a4081406989123422033c49b013d012e24282ce805b1244033402b81220dec027802d00560a74100818302fa359432c865d0cbe0d5c1a980e107820f1434b8d8d0bd6349c002820300060694025800b00222bba016c04f01220dec016829d04023594172865f078a18f42f5806b0405013e048837b009e00ac14e8201030605f46b286590cba197c1ab835301c20f0434b8d8d0bd6) (q (ReplayFast.packedGroup 6 0xc9618283250412013c0008b6116ca0cbe066832d9baa0b72192c3270412013c1048325065a0cbc242800106470c8c5b7433196a603345a8432f80022ef45d680cd06522f02196c04b00022dbc5b2809516c50c961828d2506490c9e0008b5a864b00045ad8b6f09120c8e0f581d701b60c2c190c00f168d0c76244848b18d50c4e2448312862b30c42438c248563125c46942438562090c66342c98592322a0d4c1a91a7909c6671848119bd00de18088b304e200da134c31503fe00fa0d7cb91000a3312054c1af015106e63db8941035e2f8203ac48b00bf1edc2e581b903c2017c0ad84951a0e1aac0a382e11a3a1cb403a84b1077a0bf42c084d904d215f2035c1a900d50c6e2418840856701f426b418989a2135c1988318829f127c03e814f019d023e4fb8bde80d701ac1bd808e81cb03e407b80e5031202c2143c1eb037109ae33786810d4a243414341d783d6075a02cc00700b101fe0d4807f0079083e009826a82cb367c107410186c60aca078c4990bb1037e2438164811f1a046bf808f051901fe1bd8d7f0bda1a0407880df00fe0cec080833e85270c3c6c5410980260422048c2ef012100be24e802e8463115c1c08292823b08c45d240ad823a02b4189c48b177507ce4208bda827704ec0f98cd685ab125c16a82eb030d0b966158481186105de1c08177147105961808164815f127c0574109847e042215dc2bb172e12045ce42bb891212145e142a39886122460f417d860205f2142c2a3184d087e1b183dd043d089e11384830575089e1138ce883a70b84052410982ea08e4177810903a60a12048c09104fd0ae65dc8dd517750aa617781b085170dec22b88ed1afe0d441ae827c82cf0ae40b38cbe815f0dec69785671aae02ba102c44508960dba0a0cddf04fd03860a084ef01c105960b28351040902d624f80b482f30f7c1a6834f07620e642118178846f0e3411b405d85de0172021c37905de010a05bc3df016d08361778976808705d413f829906a2010c145402980fa00a2063c0c7041908ae0bf8b0681b7057406d409983520262111c2e10269075e0d48312835f18fc11540a1835602820d0c31103562efa056c11d1739004e00980ac82cf122c2448cea8277122c2448cf8821f088c6694099813205140d040ad80de02b400b816717dd02b60b382e5133a02b463482e5133a02b402781d7001a059c154801900c60c6c6758ce7165e3294674810f035e04ea18dc99d02ce0aa400c8063001a0c6c12382fb0902319218dcb8300022c5a154c167186e26740068167055206b46948c6b03d6309217bc4f51b1d083e1078c6485cb059c0ea8167188d0aa6154848916820b0e0008bba85532c9c0008b928477002c1044167933a0b920afc24905ed034e1248250815b057c069838b09ea005c161834b07a20f5c1b080ad0552059c11d43138caa051404c42e5802e0b9217bc2f700022de2188c83d0e9a2842186c249181d087610e8bce85cb0034172830b95ea00045aa430983560262172c00d05c90c1e0e58c3285cb0b94182cd9715f50bfe12482fe86072c540008b7e85ff2cb40008b9e85cb003417282fb961a0bd60008b6e85cb0bd417242f79626001456b42f5890e091a172c00d00320b4216ecb0b05b300045b642d7964200045c442d3962200045bb42d196b2000457b42cf84923142165ccab000a2e2215fc003189d04a607b812901f1039607b80e501f10ac624584871995088e2438cdc83e7121c67241d783e603540eb84e70445075e0f984e70561034e0eb80d28577122c66042b98916121c66141e38c7a18ac0f586ea838b07140f1422386c2088a023c40d008d0ace176827e828312740a042b19206264418981b701a902b601883d10692102c0564261878a0982153c99d18c1040617f8303074a0402029c1f907c2014c51e4085845a2db2029c08500a502066ea8c72803b13dc11f8265003a0d8404042939afe2462106c381035e0832017c07d1b6200ba127c483052501660078058816b093c3408d7f06f202d2152c485028e1c9a151c48518dd024e0498344853b0f646c5428586c60a1214dc3810fb10a5e27284c284c309846ad409587860254130c3511a3609fa0ebc04f071613d41a5836103ad034e1c584f50586034c1a58a61001a098214ac135121a02520f9c37f1aa207cc1ea429385ba278a0ddc1bb01ed09ce0058248819b09cc0668093927a276a036c4f508b6046403680f704ba013c0cf403993e6257c04981270bce0adc119831b036e0ccc01c4241890634ba118c2a105462e8a0a7c14f09a104160f58104832306441208230845b06ac11641d78a6a075c29d4285892e0b44126c30504990a0e19a817480f7124403d4261887a098213cc43908760dba134c45909a506de20381b6808f011c134859e84ef0964110c22102b109d61b284f1068d09be07c81d9146d086e0c6847c8313062410d426b888a112c1b782a904f908a6176822884d3089407c410187e20402132c2f31329020627b803101020e241a7425b84922faa037c30d092e0b54006820900de0bbc186849704b60cc40c342618876107415f829684b70c3424b84ce84af09b40b941d387a6074a12acb65000a3122128cb8f00022c92037c2ad04fa125c186806e80cb044c08a802e805b0bbc11c806504fe375c016836e823f) (ReplayFast.packedGroup 6 0x13d462184870131037e00e805b007230ec24182f70133026400789f71799016e02d814b0412047418280cd003a037c0c98001033d06c663e8dd518f5067e0318b068327120c12389f701ff000410540df96da37545b780df090e0f0c5a38d2f039a064a02dc1b101f207640cf822501f6096407a89b7021a09bc00e8499036a04f40ad829700b630d462a830911a6317202dc0ff0c2e176c0eb8c65160e2da45eb830100b5075e43c8483054e07420d8c01d02a605140d88101031a007424c88d3133a075c0f281d1890607420f2cd2f1a4e21dc67e800113f62db20ebcb0115aa079458641b1986e30f461c8b5d03ca2674621414783620f8c0fc80e082530f4c149405f8412003403f4039801200e2021c00f000e0c2a00ec05f00960074094802d028e022c5ae8c35187237546208005008630ca0a3c01d025200b40488307007a0422094c02d187a12140488b5d028e1c9c0e14093936e097c12c8128811f07ac2458a44803b007402fc02d183d007600e802d186d007600e804b801a024200ec01d005a023c048401d805a30d4025808b00be0244016848b187e115c6bf8681003a30e40028c3301260dca00ec0b3013200740028c32813331040c8829b17d1023e04c8c3a80bf00b45ae404b805a307c01682270122012c61b808f00be30f2047c941000e2d32025c04b005a0c1a025c08b01220034025802d197e32f4003808e81570c0405541c3800e2f320dcc00116c506a60f98bd0820304045b4417b801205ea0c6c1e7160505ee003803282e7115c630820117a9052e57f800116c105060a0827a824313a40908338823f0f1c60040d5841e0ab406a8991023e101c163837505f1047607e8b628203000458340fd80022c02075c0db16d501565868055160d036e0008b0881630bd457440a9864e2be204fc11d15b9022e01680910546001c4a08bcc810b2dac0028c4c80ff2d840028c44805b0244006802d0122015c01e8c2300fe0214045817502120b92045cc27019a30bc0458481009a30aa042c02d010a0242045cdd518610216123800917cd01fe0168c230122015c01e807f01f60c540b28c25185208fc6ea8c2f03560334613801d1a4a09945f381bd185a027c1c0853f029622e416280eb117d01fe0168c230122015c612800713ee2f2a02bc17b16b5012613f827d056a08a201ec233024e1adc4f982b712be09dc1108513043500ce09386b713e60adc2f3895f0d3e08d2016c091001a015c03f803302ea00f42428049010a022c0668c0318de081c0168bd481172ffc62c8207005a2f42042c175055231640668284809300f4242809100ae01fc01981750102022c6ea8c7b05de23341bd800917f100f6048805700fe00cc0ba803d009206ac18481450caa07a45ff80cd18050126048805700fe00cc042803d82ea06c409b83e300120bf401e81ab06120514024865503c202c201ec08b0102039407e803c8117375462e403380fe015c0488033015212142458c6518a60db460081ab061203340f4808b03fa05dc0d4866b05fa0a64086815b04f6071c26a40a9806601fc5028085911a3754603403380fe015c048808508fe12142458c6518a60db418480cd011600f46bf8033053209ec25f8c6109ee0f842ba408b98c200745f74085848e024402b807f0152036c502800707c202140458c69046e2fba06dc0db019a08b40038bd481b737545fc8c69001e0402054c0a9048e2fb2054c00f1baa06e2042c009178901fe02b80a900fe1224242804d18f901fe03f8091010a3024174800717b902160f581d701b60212082c32116a902164468be3001e2f1a03fc0a900ae024402680b700fe12242428c7c80ff013400482c1010a04140038c75142e286c5fd807f17b904160f581d701b604140c08bf4820b001c5a440a980ae024418e80a9000e0412054c1eb01b6001c5a38bd303022f5c04a8bd50166350c5ed408598be07ac0eb80db17da003c5e84057812200340b9848b08fe021402b8211188e37546278067015231220b9c05702e600240484173848e2faa042cc4500af084410b800500ae122c04281d516ce37545b6835f00ce070a042c057090a0844048821d02e1015e0028217042202440c6849500ae234c042817280af070c5b3835f07560c4402b8b6c831b0244093825d13e61adc24a80991a4a08846f2818d09a108766928098842302440aa848903d6036c0b9c007043905760b9800f0439026609386b713e6097413b819f03ba00fa048c30501222be4108899d042202441048ad516060cbc57f809900de2c0204cc32f15fe122c10f8af50132056c0ae89b515d5087e0078aeb045a0a9411582dc842302441088af8816f013405b80c284230244586848903d6075c06d820a83c712240f141e780022d920bac04f02e9024618281e700de02420f3c32703ce00045b1808b168d079e0008b630916091c192409181220c120bac4f700ba087c0f3401f85de08e40ba827f06de11142cd82bd09ca007a080c08b17b50246048820900022d846ea82d9019a26745b240e59baa2fe2061c10107be039413b80c304de02c2082cbdd011631aa048c305064e0824191831300f600045b58b6f16d207ac0718105077a08445a3407b85de08e4048817504fe0af4141807a864b003c18543238f120c94182832700de0c4e00083130645))) (q (ReplayFast.packedGroup 6 0x3dc2b5803b007e0b7c28581fe8093178c06e80f4808f078c1e1826a8087003c5874041821e122467a403d803a00e61258c0e806b0bbc070402d8786047a00ec03500c600b460f801d011613bc6c48038806b00d40378038806b00f41368171008e010c01e8039009200d40298c54806b011c016804300720074063815101e601040178047003a010c0208039005a031c0a8803513e6049c0cb849f1b1201f428582b3008a11ec17e81e1053202f201ac047009200740218041007200b424f80c702a200f401a807d09ae0bf448d84810685012601c804300b2011c016803d04da0074278804902c604b40d5800516de04bc5ab4047839600f201ac03918da00d40048bf28087092401ec039003a016401e849f008630cc6228c4f016a1764624404380720074023803d80a2016401c801d005a307c61e8c3518663104242803d0086016a028c2090072024400e8047808e13bc0748151029a030417682eb005e06744d081df0a320d9c0a4824d0539011e074815101820bb4175804713520142023c0c1008e03a40a882ed05d60b54187824d02920b1c28d819d029d016600e83290071014624f82b3061e09340a481c8809700045d04049801205e2021c04109e225dc1b281750092011c1e9851504ea0e1c08840398086018c01c4043805a00e4031801d183e00e4692808a807300e45b18043001a03f2021c03918a6020401c8c37005a00e461b801d01e20a3c63080cd18d100e601c800d008601640804039807205c401c807f0086012c0168483003a0a3c50280a08097120c5af8089048e041201cc043003a00e462c802d01e231bc066828f18f500e6241804300722d841238bed0002002457f4039808600b4025803905c2014402f82e10906088c05280de80bf00b4241801d051e281463940518906029412380ff0209012e021802d01e20072021c3070096010c61a404b8096310461e801d00a203c418d8c3880a32d7461e8051183d016e4208c38809700741478c3d00b6012c61a405b983e2d74028c0ab0386024201cc01d051e00e2020c123134100e624181a1019a091c4fb8b75001e0cc200ec03900de00e4140805f00a200e4006801d01f6010408040518072003408e803900a2003402cc483048e005c18540518072010e00683048083054c006801301aa010404980f480730074021809900a2010c61a803900b2016c6228053806a014a02dc01d007201640638151028a12840218c3500a2316c07d80c102f60b6c35480a718ae317c0d28bff000e00246ea8bd117da066c1098c5c80b3010c0a540518086007404c801d0086315462d803900fe0304074817505b605140538c5e808700e402180850072014402c8043003a0c1c035805b0012095a02dc01d00860164183806b00122faa028c0390086007404a80390086007402d8307018e0514028801d0072010c0b1825480a3007406782db074e014417e83bd00f231441718b6e819f029c0aa40c781e6033c0e78267037d01e609584810b06038c6bf8d07118e21dc03c81e105120a3435589730d3a33f402281cf073e15b40ad8145082e040c43c84af0356068c0c78463070604cc283405b807201661048043803a010c61f805918e201ac5fb800901d501665b580c100b6036a021c01d009a010c02c8c3d00d62fd4004810080b3010c00e80c101d2051416d80a7018e0164066806b02520024072412980122fea02cc17b188630ec00e804d01820bb4074880b034a2ff40048dd500b22fa40c88c4104262f32063c01d01820b6c074814500860c1406680a7065a0bea021c01d0182013402180c700b631ba063c0430252031c0bd8c6c818f010c00e80c105b603a40a280a702520134176880b18ea069460180091baa2fc402c8c73018e2f52094c01d021b030402dc12900930bac0db804880870134080801d018203a40a282db014e06340ba82fa807300e4042803918b6319c00e804300c631e2021cc3f0906091c4fb804317b100e601c807f0102007402d809580c605c202dc48308ae19bc183824700b62d7c5f5817d001e2f3a02dc483006e057201cc05b0072314c00e80950133018c62c4095890630d4123805380122fb201cc03900b6014c04c809518c90266031801c812b30dc0668c691baa0744145809880a70074029810d019a007404a848700c606c2086c483012b27dc04a80df800e06a46ea8bdc80a7014c0318c3c80a7120c145800917d100e601c8b6118aa30d4629801d00a631640a98d5f09ea0c2462e405398aa30d42418d39048e0ef45f68237140a317201cc05b0072014c040c1d5188d014e183805304aa007424c88d3010205840a98309014300146274081803a2da40508b6c80a70c1c1208d270906115c33787b71a7600744fd82550932234c627824f01bd00e602d801d0102318461b803918ca054c059830918d100e600e8c610072318c24c88d318d230dc0d5831103a2014c600800717a6031c04cc00917dd020602d8099003a12640b98153030609bc086813d02b621e4243801d02a612641848193010231d20c9c8d3055e32020b9c173003a31bc01c8c770932234c63d81ab0622121c63e8053180a001c5eb80c700122fd20b9c2411a4e007424c84830f6e34ec4fb89fb01be234c003817281bf001c5ed409980b6007461c80391876037c61e8d5f055e) (q (ReplayFast.packedGroup 6 0xe601c803f800e014a01cc01d1826023c4ce8c1c803f0e0400f4035861600740058be4806704640e0402d809e08ea011c005003a2d62003c01d00662d64000803900c600fc01680351826305c0e98bc9000e008a03ccdd5183901ce0148b8880e30a5460e403f98220034168402d805a004c608402d806a304c01f8071005a303a01fc00705a100b60168bc904da001c186402d806a00b46094035807e01cc0868035007101ce01a82d0807f00fc01a8c14807f00d40378c11007e2f9400482d080bf000458d4035892e00d2019c4990065010e0058304806301cc005818c804b066c0974011803a009400580110411009601c8011855e0042011c01d163200bc0214011802200c403b801d004a0b6c1548c1300be37540398be51836003c0118bc880e7007460a405f803a00bc60a402580be00c400882a900c6123c13f827b076a01cc3c4814104f2102426384c109ca0af4003802480ef00746084025891e0c642bc81f7004a135a02fc44505e21e240a040318022003400dc01d05a1004600c817f00621e241028011091e0aa413c831902de006c1a88015032e002c182818d05ba0a44185403184fe0bcc178827d001605fc028805f022a044c03b8079057a01cc018809d097215e203cc05f04fe0aa4247843b05560044083818880bf09fc178827d001605fc02880630552004400c80f5038e0af41018cd480bb0e0402f403780ba00da039cdd7047901c65e48003800627da035c00301710196001826080c3000c0fd405f800602ea011c0030045016e00181848097000c446404980062842022c003010d01060018d06807f000c057403780b20834009807a805f000c145402d800600da015c003046100a60018840804f000c22b401f835a17a2001c061004e00bc024806f00c200a401380450006300400f831f02ce01ac020802b02ee04ec05982e71aca00b4161402b83d207b466c401f800600a4038805a803703dc07c815700c9000e022805b00c201cc001801f003600a4026817f08fe00fc03c401b804e00a4026801b02bd007e014804d00fd000e014804d035e00a402680270036057c0088029009a017c013801b04b6009c0258027005205fc0f480030056007c51c86371b6e00040b68244803f007c67640038052009c0018001175601745d1407980be009c00d800300020bfc12d82bf013e07a40bb407380c200a4013804d00e5010602d80610052009c14c829f0542090c0208119007501ae02f82c8808b01ac0308027008a016c014806b00e3009c23f8d25007e01c40008ba880e3155c61b802700be000415c8bb716e601e45da406b80520134030806b00e2009c039c003004e006c167848904a101c6014802700ce04dc04d82fd02fe01c40018c49004e017c00d800104b60afc5d381ad042901c60388c4480d7009c00d82fe80b7018400e805a803f00a402e801e80c3018c014405f804e006c00e801505a101260dc8026808b0004056401f8052009c00d806f0f12007a017c48b064d00a6017801500be0114017806b005205a4030402f803a009c00d830d00d6017c022847f01d2020c0a6815105da00bc024812501ee077423d813100e609346c5404981d205443c480830d520bac0c3808101de01242bc406b803a011402f847f006a01aa022c027000201142428b68808b0114029c01d1815011602984fb008a046407a827701ed014e022805f004e006c23f807d04e2173402980d280fb11fc22d80270f1213cc02980031991011602f804500de308a022c045004e000415d404580fa01145ca407f80e2308203ec07d002a009c150899d00be00742ab89f908fe327464d8de7193e039c64a8ca106f2276c29f86590cbe1a5c6ab86cb09b60cec19f87f10a4e0d641aa81a70826032a03ec02700fa00045ca407d97ce009c150847f00be379c0008b99171a039c0cc8b9a80f30a840cc405f80be0592038c003004d017e23f803300be00740228b8280bf01c403f40458002009e022801d004e0b3402f807188fe00ce0ca81690066050a030c115112a06cc0dd810a808b018400e8045004e01ae60b84811839011602f847f006b06540b48045006703b4040402780f2009a014c0c500d60342013c02900c2017c23f808902c6379c6ea81b5003a051c0e78151008a01f40b5806f017e2bdc131802703b6002406b818b062e01c406082eb006a00cc077818680e3025c064874911621fdc1b8807119050226014805f08fe0224037801d0aae37540b181bd03160c5c6f3845b15ee15c406380f3027201ac040826308ba05ec0ee81db012e03244a7874912a222c44a683af0389022600e800915ed020604684d680c3018c02f4029805201e402f80610102021600e8c128103048c0c1807e80c300a403c801d00be2c5c2418b1d02a60762014c07900be00a4030407f803a120c60b407980be11fc062807900d604fa03cc05f022a05a4195810a80d707c40fa4061803a305c2418c12805301840148253005d017e00e806b00be2be42428b0680bf002c02f406b80d6013402f800b04e62bf2035c05f00d6122c0058af8807f116c279803e80d7017c0058b00807f116c08c84ef007e0b7c134405f9816122c02dcc130496302c02d8485182d016e607847f05de020a02cc2ef0bce0422029cd89023208bc02880f704ba04840ac40518232) (ReplayFast.packedGroup 5 0x1801b00160014042801d000237540384003800600c2002c06f0036013400680070006006c002801d00160004004800f194e32dc0c081eb00f1003e007801b003a002c0178be4801b000c00d8005001e00740058b85005e00245b84005803a006c00582d080030004007806f00360004007800d003a002c0088303000e003c00c800b003a0012008c01b00160004007800d003a00444c8801300be2d62009c01d0016306413d829904fe0d44009801d0016003416b401380c21d3402d401180360004007801705b6005400c801d001e002c5f2800700160214032801d183200345ac82d3060601d4008801319750056001801d0016021460a81351839000600d8001003200a4005801d003200bc0048c888003006c001800b003a000400a8b1880030074005800100e60066001801d0016305200ac0291641002e00580150032003a00ac003003e0054185401f805e063200dc23b0079001e0038053001602a2009c0270d020df40d68045149e1404024400f829600740058c10800b01bc3c48c13008e3072001c0030036008a001c01b003a303c002801d0036003c6098bc90006006c031400f809e004c00380c3003600740ba8c1d001e007c010801b003a003c009804b1951008600d801d001e06045ac401f83d607bc648400f803600fa002c01d003e003c002401f981a006e00a80050085004e009801b003e009410482af00410096009800700ad008608b81c102a9007e00d8013003a303c00280090491006e18380138036002c009401b860a004c00a80048027007400d8c0d055e307402c8c13000e023c6054005804a002c0128013003e0014016803505ba03ac02e8868800b0094005899d0412013c002800701520084158811c8043008404780b08043000402a80da803f00940058037041100160598025002600d400385a7133a002c010801f000a00cc0158b6680672b8402e8ae48043009400582dc803f046407b81970016092400f80a30532008401d8b3500660862002c041032e03e40a280510002001401a80250026002c0d6800704322cc4034805d00722cca028c001006a0094009800b009e036c02e8b04808301ac01a4039809e26740aa4037800e0464036822f01ee014408d82208027009400580130295009600e8039000e01045be8025183a05d40334025800e01045be8067000e010401c8037016e32741588025191d019e0028c968097012c6494041807200d402080370562019c1578c1c80cf03640d682ca808300e424b8067183a234c01a804101b2342c0d68b89050e32ea031c01300ed))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24216 : (runProg 6 (evenMask 217) (s24216,get4 s24216 0) p24216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h57 h67 h70 h74 h82 h89 h114 h115 h119 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s24216 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z5305,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1516,(R (R Z6194 u10 10) u74 74),Z1516,Z1516⟩,⟨(R u48 Z2364 48),(R (R Z7194 u10 10) u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3447⟩,⟨⟨(R u67 Z543 67),Z5608,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1765,(R Z6524 u89 89),Z1765,Z1765⟩,⟨(R u49 Z2686 49),(R (R Z7292 u10 10) u74 74),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3704⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z5751 u127 127),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1990,(R (R Z6756 u10 10) u74 74),Z1990,Z1990⟩,Z2962,Z3886⟩,⟨⟨(R u32 Z1221 32),Z5922,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2209,(R Z6962 u70 70),Z2209,Z2209⟩,Z3158,Z5122⟩⟩,⟨⟨⟨(R u2 Z156 2),Z5374,(R u2 Z156 2),(R u2 Z156 2)⟩,⟨(R u96 Z1556 96),Z6248,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2431 112),(R (R Z7228 u10 10) u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3514⟩,⟨⟨Z634,Z5669,Z634,Z634⟩,⟨Z1828,Z6592,Z1828,Z1828⟩,⟨Z2734,Z7576,Z2734,Z2734⟩,Z3767⟩,⟨⟨(R u82 Z1028 82),Z5783,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u48 Z2045 48),Z6816,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3006,(R Z4848 u127 127)⟩,⟨⟨Z1360,Z6004,Z1360,Z1360⟩,⟨(R u48 Z2248 48),(R (R Z6983 u70 70) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3210,Z5160⟩⟩,⟨⟨⟨Z262,(R Z5416 u127 127),Z262,Z262⟩,⟨(R u32 Z1628 32),Z6320,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2476 112),(R (R (R Z7246 u10 10) u74 74) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3564⟩,⟨⟨(R Z721 u70 70),Z5700,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1871,Z6668,Z1871,Z1871⟩,⟨(R Z2781 u114 114),(R Z7638 u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3832⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5825,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z2110,Z6862,Z2110,Z2110⟩,Z3067,Z4960⟩,⟨⟨(R Z1412 u89 89),(R Z6064 u70 70),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2308,(R Z7029 u70 70),Z2308,Z2308⟩,Z3318,Z5202⟩⟩,⟨⟨⟨Z366,(R Z5498 u127 127),Z366,Z366⟩,⟨(R u96 Z1653 96),(R Z6450 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2646,(R (R Z7265 u10 10) u74 74),Z2646,Z2646⟩,Z3649⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5732,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1934,(R Z6725 u70 70),Z1934,Z1934⟩,⟨(R Z2865 u55 55),Z7681,(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3869⟩,⟨⟨(R Z1173 u55 55),Z5858,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2164,(R (R (R Z6908 u10 10) u70 70) u74 74),Z2164,Z2164⟩,Z3114,Z5066⟩,⟨⟨Z1466,(R Z6128 u89 89),Z1466,Z1466⟩,⟨Z2340,Z7143,Z2340,Z2340⟩,Z3394,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R Z5311 u127 127),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u32 Z1521 32),(R (R Z6206 u10 10) u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2386 112),(R (R Z7201 u10 10) u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3456⟩,⟨⟨(R u67 Z558 67),Z5645,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6540,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2699 49),Z7330,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3715⟩,⟨⟨(R u67 Z979 67),Z5759,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u119 Z2009 119),(R (R Z6761 u10 10) u74 74),(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R (R Z2970 u50 50) u57 57),Z4757⟩,⟨⟨(R u96 Z1238 96),(R Z5954 u70 70),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2228,(R Z6969 u70 70),Z2228,Z2228⟩,Z3168,Z5135⟩⟩,⟨⟨⟨(R u67 Z172 67),(R Z5389 u127 127),(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R u96 Z1560 96),Z6268,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2457 48),(R (R Z7232 u10 10) u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3522⟩,⟨⟨Z660,(R Z5679 u127 127),Z660,Z660⟩,⟨Z1845,Z6608,Z1845,Z1845⟩,⟨Z2750,(R Z7583 u89 89),Z2750,Z2750⟩,Z3774⟩,⟨⟨Z1040,(R Z5787 u127 127),Z1040,Z1040⟩,⟨(R u112 Z2058 112),Z6824,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3023 u51 51) u57 57),Z4899⟩,⟨⟨Z1374,Z6020,Z1374,Z1374⟩,⟨(R u48 Z2255 48),(R Z7001 u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3233 u55 55),Z5173⟩⟩,⟨⟨⟨Z309,(R Z5430 u127 127),Z309,Z309⟩,⟨(R u32 Z1636 32),Z6348,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2480 112),(R (R Z7250 u10 10) u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3615⟩,⟨⟨Z736,Z5705,Z736,Z736⟩,⟨(R (R Z1896 u5 5) u33 33),Z6686,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2786 u114 114),Z7649,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3854⟩,⟨⟨Z1119,(R Z5836 u127 127),Z1119,Z1119⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6885 u70 70),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3078,Z5036⟩,⟨⟨(R u32 Z1425 32),(R Z6076 u70 70),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2315,(R (R Z7040 u10 10) u74 74),Z2315,Z2315⟩,Z3326,Z5217⟩⟩,⟨⟨⟨(R Z403 u70 70),(R Z5505 u127 127),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1657 96),Z6464,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7270 u10 10) u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3663⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5739,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1950,(R Z6730 u70 70),Z1950,Z1950⟩,⟨(R u119 Z2873 119),(R Z7707 u89 89),(R u119 Z2873 119),(R u119 Z2873 119)⟩,Z3874⟩,⟨⟨(R u119 Z1187 119),Z5863,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z2179,(R (R (R Z6912 u10 10) u70 70) u74 74),Z2179,Z2179⟩,Z3121,Z5070⟩,⟨⟨Z1483,Z6164,Z1483,Z1483⟩,⟨Z2344,(R (R (R Z7177 u10 10) u74 74) u89 89),Z2344,Z2344⟩,Z3424,Z5265⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z5357,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1532 32),(R (R Z6224 u10 10) u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2403 48),(R (R Z7218 u10 10) u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3500⟩,⟨⟨(R Z591 u10 10),Z5657,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u67 Z1798 67),Z6560,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u113 Z2713 113),(R Z7412 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3758⟩,⟨⟨(R Z1015 u18 18),Z5768,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u119 Z2019 119),Z6780,(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z2985,Z4774⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z5964 u10 10) u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2236,(R Z6973 u70 70),Z2236,Z2236⟩,Z3180,Z5140⟩⟩,⟨⟨⟨(R u67 Z177 67),Z5400,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R u32 Z1579 32),Z6288,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2465 48),(R (R Z7237 u10 10) u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3531⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5687,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1857,Z6628,Z1857,Z1857⟩,⟨(R Z2757 u50 50),Z7604,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3813⟩,⟨⟨(R Z1064 u17 17),(R Z5806 u127 127),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R u112 Z2070 112),Z6842,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3035,Z4910⟩,⟨⟨Z1385,(R Z6030 u70 70),Z1385,Z1385⟩,⟨(R u112 Z2269 112),(R Z7007 u70 70),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3264,Z5185⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5462,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u96 Z1644 96),Z6416,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2484 112),(R (R Z7256 u10 10) u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3619⟩,⟨⟨Z747,Z5712,Z747,Z747⟩,⟨(R Z1918 u97 97),Z6712,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R u119 (R Z2835 u115 115) 119) u127 127),Z7660,(R (R u119 (R Z2835 u115 115) 119) u127 127),(R (R u119 (R Z2835 u115 115) 119) u127 127)⟩,Z3859⟩,⟨⟨(R u82 Z1126 82),(R Z5842 u127 127),(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z2136,(R Z6894 u70 70),Z2136,Z2136⟩,Z3101,Z5057⟩,⟨⟨(R u32 Z1432 32),(R Z6092 u70 70),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2328,(R (R Z7044 u10 10) u74 74),Z2328,Z2328⟩,Z3335,Z5242⟩⟩,⟨⟨⟨Z518,(R Z5541 u127 127),Z518,Z518⟩,⟨(R u2 Z1725 2),Z6484,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨Z2673,(R (R Z7275 u10 10) u74 74),Z2673,Z2673⟩,Z3670⟩,⟨⟨(R u82 Z920 82),Z5743,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1962,Z6745,Z1962,Z1962⟩,⟨(R u113 Z2927 113),Z7775,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3878⟩,⟨⟨(R u119 Z1193 119),(R Z5867 u127 127),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z2186 u74 74),(R Z6919 u70 70),(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3150,Z5083⟩,⟨⟨Z1501,(R (R Z6174 u10 10) u74 74),Z1501,Z1501⟩,⟨(R u48 Z2349 48),(R (R Z7181 u10 10) u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3432,Z5274⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z5368,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u96 Z1546 96),(R (R Z6230 u10 10) u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2409 48),(R (R Z7224 u10 10) u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3506⟩,⟨⟨Z618,(R Z5662 u127 127),Z618,Z618⟩,⟨Z1818,Z6576,Z1818,Z1818⟩,⟨(R u119 (R u113 Z2720 113) 119),Z7569,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z3762⟩,⟨⟨(R u82 Z1019 82),Z5775,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z2025,Z6811,Z2025,Z2025⟩,(R Z2996 u114 114),Z4793⟩,⟨⟨(R Z1330 u10 10),(R Z5988 u89 89),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2240,(R Z6979 u70 70),Z2240,Z2240⟩,Z3189,Z5145⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z5411 u127 127),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1600 96),Z6304,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2472 112),(R (R (R Z7241 u10 10) u74 74) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3557⟩,⟨⟨(R Z694 u10 10),Z5695,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1865,Z6648,Z1865,Z1865⟩,⟨Z2774,Z7616,Z2774,Z2774⟩,Z3828⟩,⟨⟨Z1070,(R Z5813 u127 127),Z1070,Z1070⟩,⟨(R (R Z2105 u9 9) u33 33),Z6853,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R (R Z3050 u115 115) u127 127),Z4926⟩,⟨⟨(R Z1408 u89 89),(R Z6052 u70 70),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2281 112),(R Z7014 u70 70),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u48 (R u32 Z3284 32) 48),(R Z5191 u127 127)⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z5480 u127 127),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1649 96),Z6432,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2515 113),(R (R Z7260 u10 10) u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3642⟩,⟨⟨Z773,Z5721,Z773,Z773⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6718 u70 70),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2840,Z7666,Z2840,Z2840⟩,Z3863⟩,⟨⟨(R Z1145 u70 70),Z5853,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z2142,(R (R (R Z6904 u10 10) u70 70) u74 74),Z2142,Z2142⟩,Z3107,Z5062⟩,⟨⟨(R u96 Z1450 96),(R (R Z6102 u10 10) u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2335,(R (R Z7050 u10 10) u74 74),Z2335,Z2335⟩,Z3385,Z5255⟩⟩,⟨⟨⟨(R (R Z533 u3 3) u9 9),(R Z5586 u127 127),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1749,(R Z6504 u89 89),Z1749,Z1749⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7284 u10 10) u74 74),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3697⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5747,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1974 u70 70),(R (R Z6752 u10 10) u74 74),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R Z2942 u89 89),Z7817,(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3882⟩,⟨⟨(R u32 Z1210 32),(R Z5871 u127 127),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2203,(R Z6936 u70 70),Z2203,Z2203⟩,(R Z3154 u127 127),Z5100⟩,⟨⟨Z1512,(R (R Z6185 u10 10) u74 74),Z1512,Z1512⟩,⟨(R u48 Z2360 48),(R (R Z7186 u10 10) u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3437,Z5293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R Z5306 u127 127),(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R Z1517 u89 89),(R (R Z6198 u10 10) u74 74),(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u112 Z2375 112),(R (R Z7195 u10 10) u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3452⟩,⟨⟨Z548,(R Z5624 u127 127),Z548,Z548⟩,⟨Z1770,(R Z6528 u89 89),Z1770,Z1770⟩,⟨(R u49 Z2687 49),Z7294,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3706⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z5752 u127 127),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1995,(R (R Z6757 u10 10) u74 74),Z1995,Z1995⟩,Z2965,Z4734⟩,⟨⟨(R u96 Z1229 96),Z5943,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2212,(R Z6963 u70 70),Z2212,Z2212⟩,Z3163,Z5127⟩⟩,⟨⟨⟨Z158,Z5375,Z158,Z158⟩,⟨(R u96 Z1557 96),(R Z6252 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2432 112),(R (R Z7229 u10 10) u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3515⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z5671 u127 127),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1834,Z6596,Z1834,Z1834⟩,⟨Z2736,Z7577,Z2736,Z2736⟩,Z3769⟩,⟨⟨(R u82 Z1029 82),Z5784,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u48 Z2047 48),Z6817,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3009,Z4854⟩,⟨⟨Z1362,Z6008,Z1362,Z1362⟩,⟨(R u48 Z2249 48),(R Z6992 u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3223,(R Z5164 u127 127)⟩⟩,⟨⟨⟨Z263,(R Z5417 u127 127),Z263,Z263⟩,⟨(R u32 Z1629 32),Z6324,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2477 112),(R (R (R Z7247 u10 10) u74 74) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3575⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5702,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1873,Z6672,Z1873,Z1873⟩,⟨(R Z2782 u114 114),(R Z7642 u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3842⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R Z5827 u127 127),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z2115,Z6875,Z2115,Z2115⟩,Z3074,(R Z5001 u127 127)⟩,⟨⟨(R u32 Z1419 32),(R Z6068 u70 70),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2312,(R Z7030 u70 70),Z2312,Z2312⟩,Z3320,Z5203⟩⟩,⟨⟨⟨Z377,Z5499,Z377,Z377⟩,⟨(R u96 Z1654 96),(R Z6452 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2647,(R (R Z7266 u10 10) u74 74),Z2647,Z2647⟩,Z3651⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5733,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1943,(R Z6726 u70 70),Z1943,Z1943⟩,⟨Z2866,Z7686,Z2866,Z2866⟩,Z3870⟩,⟨⟨(R u119 Z1178 119),(R Z5859 u127 127),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2167,(R (R (R Z6909 u10 10) u70 70) u74 74),Z2167,Z2167⟩,Z3115,Z5067⟩,⟨⟨Z1472,Z6136,Z1472,Z1472⟩,⟨Z2341,(R (R Z7173 u10 10) u74 74),Z2341,Z2341⟩,Z3395,Z5262⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R Z5312 u127 127),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u32 Z1522 32),(R (R Z6208 u10 10) u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2387 112),(R (R Z7215 u10 10) u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3460⟩,⟨⟨(R Z561 u73 73),(R Z5646 u127 127),(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6544,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2700 49),Z7335,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3722⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z5760 u127 127),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z2010,(R (R Z6762 u10 10) u74 74),Z2010,Z2010⟩,Z2976,Z4763⟩,⟨⟨(R u96 Z1241 96),(R Z5956 u70 70),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2229,(R Z6970 u70 70),Z2229,Z2229⟩,Z3175,(R Z5137 u127 127)⟩⟩,⟨⟨⟨(R u67 Z174 67),Z5391,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R u32 Z1575 32),Z6270,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2458 48),(R (R Z7233 u10 10) u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3524⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5681,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1846,Z6612,Z1846,Z1846⟩,⟨Z2754,Z7595,Z2754,Z2754⟩,Z3793⟩,⟨⟨Z1042,(R Z5788 u127 127),Z1042,Z1042⟩,⟨(R u112 Z2061 112),Z6828,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z3025 u51 51) u57 57),(R Z4900 u127 127)⟩,⟨⟨Z1375,Z6024,Z1375,Z1375⟩,⟨(R u48 Z2259 48),(R Z7002 u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3234,Z5179⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5448,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1638 32),Z6402,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2481 112),(R (R Z7252 u10 10) u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3616⟩,⟨⟨Z737,(R Z5706 u127 127),Z737,Z737⟩,⟨(R (R Z1897 u5 5) u33 33),Z6688,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u119 Z2817 119),Z7651,(R u119 Z2817 119),(R u119 Z2817 119)⟩,Z3855⟩,⟨⟨(R Z1121 u18 18),(R Z5837 u127 127),(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6888 u70 70),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3080,Z5052⟩,⟨⟨(R u32 Z1426 32),(R Z6080 u70 70),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2319,(R (R Z7041 u10 10) u74 74),Z2319,Z2319⟩,Z3328,Z5224⟩⟩,⟨⟨⟨Z404,(R Z5508 u127 127),Z404,Z404⟩,⟨(R u96 Z1658 96),Z6468,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7271 u10 10) u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3665⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5740,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1951,(R (R Z6731 u10 10) u74 74),Z1951,Z1951⟩,⟨Z2892,(R Z7711 u89 89),Z2892,Z2892⟩,Z3875⟩,⟨⟨(R u119 Z1189 119),Z5864,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z2183,(R (R (R Z6914 u10 10) u70 70) u74 74),Z2183,Z2183⟩,Z3125,Z5071⟩,⟨⟨Z1484,Z6166,Z1484,Z1484⟩,⟨Z2345,(R (R Z7178 u10 10) u74 74),Z2345,Z2345⟩,Z3427,Z5266⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z5359,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u32 Z1533 32),(R (R Z6226 u10 10) u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2404 48),(R (R Z7219 u10 10) u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3501⟩,⟨⟨(R Z614 u74 74),Z5658,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u67 Z1800 67),Z6564,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u113 Z2714 113),Z7418,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3759⟩,⟨⟨(R u82 Z1016 82),Z5770,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u119 Z2020 119),Z6783,(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z2988,Z4776⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5968,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2237,(R Z6974 u70 70),Z2237,Z2237⟩,Z3181,Z5141⟩⟩,⟨⟨⟨Z185,Z5404,Z185,Z185⟩,⟨(R u32 Z1581 32),Z6290,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2466 48),(R (R (R Z7238 u10 10) u74 74) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3533⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z5692 u127 127),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1858,Z6632,Z1858,Z1858⟩,⟨(R Z2759 u50 50),Z7610,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3823⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5807,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u112 Z2071 112),Z6845,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3041,Z4915⟩,⟨⟨Z1395,(R (R (R Z6034 u10 10) u70 70) u74 74),Z1395,Z1395⟩,⟨(R u112 Z2273 112),(R Z7008 u70 70),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u48 (R u32 Z3274 32) 48),(R Z5186 u127 127)⟩⟩,⟨⟨⟨(R u67 Z343 67),(R Z5463 u127 127),(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u96 Z1645 96),Z6420,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2485 112),(R (R Z7257 u10 10) u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3620⟩,⟨⟨Z749,Z5715,Z749,Z749⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6713 u70 70),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7661,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3860⟩,⟨⟨(R u82 Z1128 82),Z5847,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z2138,(R Z6899 u70 70),Z2138,Z2138⟩,Z3103,Z5058⟩,⟨⟨(R u96 Z1440 96),(R Z6096 u70 70),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2332,(R (R Z7045 u10 10) u74 74),Z2332,Z2332⟩,Z3337,Z5247⟩⟩,⟨⟨⟨Z519,(R Z5558 u127 127),Z519,Z519⟩,⟨(R u2 Z1727 2),Z6488,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨Z2674,(R (R Z7276 u10 10) u74 74),Z2674,Z2674⟩,Z3672⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5744,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1967,Z6747,Z1967,Z1967⟩,⟨(R u113 Z2930 113),Z7802,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3879⟩,⟨⟨Z1195,(R Z5868 u127 127),Z1195,Z1195⟩,⟨(R Z2187 u74 74),(R Z6924 u70 70),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3151,Z5091⟩,⟨⟨Z1502,(R (R Z6176 u10 10) u74 74),Z1502,Z1502⟩,⟨(R u48 Z2350 48),(R (R Z7182 u10 10) u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3433,Z5280⟩⟩⟩,⟨⟨⟨⟨Z141,Z5371,Z141,Z141⟩,⟨(R u96 Z1547 96),(R (R Z6231 u10 10) u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2411 48),(R (R Z7225 u10 10) u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3509⟩,⟨⟨Z621,Z5665,Z621,Z621⟩,⟨Z1820,Z6580,Z1820,Z1820⟩,⟨(R u113 Z2724 113),Z7571,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3763⟩,⟨⟨Z1022,Z5776,Z1022,Z1022⟩,⟨(R u48 Z2038 48),Z6812,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z2998 u114 114),Z4807⟩,⟨⟨(R (R Z1333 u10 10) u18 18),Z5992,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨Z2241,(R Z6980 u70 70),Z2241,Z2241⟩,Z3192,Z5146⟩⟩,⟨⟨⟨(R u2 Z258 2),Z5413,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u96 Z1601 96),(R Z6308 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z7242 u10 10) u74 74) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3559⟩,⟨⟨Z695,Z5696,Z695,Z695⟩,⟨Z1866,Z6652,Z1866,Z1866⟩,⟨Z2775,Z7625,Z2775,Z2775⟩,Z3829⟩,⟨⟨Z1077,Z5814,Z1077,Z1077⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6855,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R (R Z3051 u115 115) u127 127),Z4927⟩,⟨⟨(R Z1409 u89 89),(R Z6056 u70 70),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2285 112),(R Z7015 u70 70),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u112 (R u96 Z3306 96) 112),(R Z5192 u127 127)⟩⟩,⟨⟨⟨Z354,Z5495,Z354,Z354⟩,⟨(R u96 Z1650 96),Z6440,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R Z7262 u10 10) u74 74),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,Z3644⟩,⟨⟨Z774,Z5722,Z774,Z774⟩,⟨Z1924,(R Z6719 u70 70),Z1924,Z1924⟩,⟨Z2852,Z7672,Z2852,Z2852⟩,Z3864⟩,⟨⟨Z1148,Z5855,Z1148,Z1148⟩,⟨Z2144,(R (R (R Z6905 u10 10) u70 70) u74 74),Z2144,Z2144⟩,Z3108,Z5063⟩,⟨⟨(R u96 Z1451 96),(R (R Z6104 u10 10) u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2337,(R (R Z7051 u10 10) u74 74),Z2337,Z2337⟩,Z3388,Z5258⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),Z5595,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z6508 u89 89),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7285 u10 10) u74 74),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3699⟩,⟨⟨Z936,Z5748,Z936,Z936⟩,⟨(R Z1976 u70 70),(R (R (R Z6753 u10 10) u74 74) u89 89),(R Z1976 u70 70),(R Z1976 u70 70)⟩,Z2946,Z3883⟩,⟨⟨(R u32 Z1215 32),(R Z5872 u127 127),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2204,(R Z6937 u70 70),Z2204,Z2204⟩,(R Z3155 u127 127),Z5104⟩,⟨⟨(R Z1513 u89 89),(R (R Z6186 u10 10) u74 74),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u48 Z2361 48),(R (R Z7187 u10 10) u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3439,Z5298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z5308,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R Z1518 u89 89),(R (R Z6200 u10 10) u74 74),(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u112 Z2376 112),(R (R Z7197 u10 10) u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3454⟩,⟨⟨(R u67 Z556 67),Z5643,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6532 u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u49 Z2688 49),Z7323,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3708⟩,⟨⟨Z967,Z5757,Z967,Z967⟩,⟨(R u119 Z2006 119),(R (R Z6758 u10 10) u74 74),(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R (R Z2967 u50 50) u57 57),Z4745⟩,⟨⟨(R u96 Z1232 96),Z5950,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2226,(R Z6964 u70 70),Z2226,Z2226⟩,Z3166,Z5132⟩⟩,⟨⟨⟨Z159,Z5376,Z159,Z159⟩,⟨(R u96 Z1558 96),Z6260,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2434 112),(R (R Z7230 u10 10) u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3519⟩,⟨⟨Z647,Z5674,Z647,Z647⟩,⟨Z1837,Z6600,Z1837,Z1837⟩,⟨Z2748,(R Z7580 u89 89),Z2748,Z2748⟩,Z3771⟩,⟨⟨(R u82 Z1030 82),(R Z5785 u127 127),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u48 Z2048 48),Z6819,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3018,Z4865⟩,⟨⟨Z1363,Z6012,Z1363,Z1363⟩,⟨(R u48 Z2253 48),(R Z6995 u70 70),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3224,Z5167⟩⟩,⟨⟨⟨Z267,Z5427,Z267,Z267⟩,⟨(R u32 Z1632 32),Z6328,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2478 112),(R (R Z7248 u10 10) u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3613⟩,⟨⟨Z724,Z5703,Z724,Z724⟩,⟨Z1885,Z6680,Z1885,Z1885⟩,⟨(R Z2783 u114 114),Z7643,(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3847⟩,⟨⟨Z1095,Z5832,Z1095,Z1095⟩,⟨Z2121,Z6882,Z2121,Z2121⟩,Z3075,Z5007⟩,⟨⟨(R u32 Z1420 32),(R Z6072 u70 70),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2313,(R (R Z7037 u10 10) u74 74),Z2313,Z2313⟩,Z3322,Z5211⟩⟩,⟨⟨⟨Z378,Z5501,Z378,Z378⟩,⟨(R u96 Z1655 96),Z6456,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2648,(R (R Z7267 u10 10) u74 74),Z2648,Z2648⟩,Z3654⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5734,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1946,(R Z6728 u70 70),Z1946,Z1946⟩,⟨(R u119 Z2867 119),Z7687,(R u119 Z2867 119),(R u119 Z2867 119)⟩,Z3872⟩,⟨⟨(R u119 Z1181 119),Z5860,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2170,(R (R (R Z6910 u10 10) u70 70) u74 74),Z2170,Z2170⟩,Z3119,Z5068⟩,⟨⟨Z1476,Z6140,Z1476,Z1476⟩,⟨Z2342,(R (R Z7175 u10 10) u74 74),Z2342,Z2342⟩,Z3397,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z5353,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u32 Z1523 32),(R (R Z6212 u10 10) u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2388 112),(R (R (R Z7216 u10 10) u74 74) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3465⟩,⟨⟨(R Z588 u10 10),(R Z5649 u127 127),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6548,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7376,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3735⟩,⟨⟨Z989,Z5764,Z989,Z989⟩,⟨(R u119 Z2015 119),(R (R Z6763 u10 10) u74 74),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z2982,Z4772⟩,⟨⟨(R u96 Z1242 96),Z5960,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2231,(R (R Z6971 u70 70) u89 89),Z2231,Z2231⟩,Z3176,Z5138⟩⟩,⟨⟨⟨(R u67 Z175 67),Z5393,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R u32 Z1576 32),Z6272,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2461 48),(R (R Z7235 u10 10) u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3525⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5683,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1847,Z6620,Z1847,Z1847⟩,⟨(R Z2755 u50 50),Z7598,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3794⟩,⟨⟨Z1057,Z5803,Z1057,Z1057⟩,⟨(R u112 Z2064 112),(R Z6829 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3028,(R Z4903 u127 127)⟩,⟨⟨Z1376,Z6026,Z1376,Z1376⟩,⟨(R u48 Z2260 48),(R Z7004 u70 70),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3235 u55 55),Z5183⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z5453 u127 127),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1642 32),Z6404,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2482 112),(R (R Z7254 u10 10) u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3617⟩,⟨⟨Z739,(R Z5707 u127 127),Z739,Z739⟩,⟨Z1899,Z6704,Z1899,Z1899⟩,⟨(R u119 Z2823 119),Z7652,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3856⟩,⟨⟨(R u82 Z1122 82),Z5838,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z6890 u70 70) u89 89),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3087,(R Z5053 u127 127)⟩,⟨⟨(R u32 Z1430 32),(R Z6084 u70 70),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2326,(R (R (R Z7042 u10 10) u74 74) u89 89),Z2326,Z2326⟩,Z3331,Z5230⟩⟩,⟨⟨⟨(R Z405 u70 70),Z5537,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1712,Z6472,Z1712,Z1712⟩,⟨Z2671,(R (R Z7272 u10 10) u74 74),Z2671,Z2671⟩,Z3666⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5741,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1955,Z6735,Z1955,Z1955⟩,⟨(R u113 Z2921 113),Z7739,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3876⟩,⟨⟨(R u119 Z1190 119),(R Z5865 u127 127),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R Z2184 u74 74),(R (R (R Z6915 u10 10) u70 70) u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,(R Z3126 u57 57),(R Z5072 u127 127)⟩,⟨⟨Z1485,Z6168,Z1485,Z1485⟩,⟨Z2346,(R (R Z7179 u10 10) u74 74),Z2346,Z2346⟩,Z3428,(R Z5267 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5360,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u32 Z1534 32),(R (R Z6228 u10 10) u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2405 48),(R (R Z7220 u10 10) u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3503⟩,⟨⟨Z616,Z5660,Z616,Z616⟩,⟨(R u67 Z1809 67),Z6568,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7567 u89 89),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3760⟩,⟨⟨(R u82 Z1017 82),Z5771,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z2021,(R Z6807 u89 89),Z2021,Z2021⟩,(R Z2993 u114 114),Z4778⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5972,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2238,(R Z6976 u70 70),Z2238,Z2238⟩,Z3182,Z5143⟩⟩,⟨⟨⟨Z186,Z5405,Z186,Z186⟩,⟨(R u32 Z1582 32),Z6292,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2468 48),(R (R (R Z7239 u10 10) u74 74) u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3540⟩,⟨⟨Z679,Z5693,Z679,Z679⟩,⟨Z1859,Z6636,Z1859,Z1859⟩,⟨Z2763,Z7611,Z2763,Z2763⟩,Z3826⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5811,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u112 Z2073 112),Z6847,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3046 u115 115) u127 127),Z4916⟩,⟨⟨Z1406,(R (R (R Z6036 u10 10) u70 70) u74 74),Z1406,Z1406⟩,⟨(R u112 Z2279 112),(R Z7010 u70 70),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5188⟩⟩,⟨⟨⟨(R u67 Z344 67),Z5464,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u96 Z1646 96),Z6424,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2487 112),(R (R Z7258 u10 10) u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3632⟩,⟨⟨Z761,(R Z5716 u127 127),Z761,Z761⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R (R Z6714 u10 10) u70 70) u74 74),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R (R u119 (R Z2838 u115 115) 119) u127 127),Z7662,(R (R u119 (R Z2838 u115 115) 119) u127 127),(R (R u119 (R Z2838 u115 115) 119) u127 127)⟩,Z3861⟩,⟨⟨Z1130,(R Z5849 u127 127),Z1130,Z1130⟩,⟨Z2139,(R (R (R Z6901 u10 10) u70 70) u74 74),Z2139,Z2139⟩,Z3104,Z5059⟩,⟨⟨(R u96 Z1444 96),(R Z6098 u70 70),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2333,(R (R Z7046 u10 10) u74 74),Z2333,Z2333⟩,Z3339,Z5252⟩⟩,⟨⟨⟨Z522,Z5582,Z522,Z522⟩,⟨(R u2 Z1730 2),Z6492,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7277 u10 10) u74 74),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3675⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5745,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1971,(R (R Z6748 u10 10) u74 74),Z1971,Z1971⟩,⟨(R u113 Z2933 113),Z7807,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3880⟩,⟨⟨(R u32 Z1206 32),Z5869,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2188 u74 74),(R Z6930 u70 70),(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R Z3152 u127 127),Z5096⟩,⟨⟨Z1507,(R (R Z6182 u10 10) u74 74),Z1507,Z1507⟩,⟨(R u48 Z2351 48),(R (R Z7183 u10 10) u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3434,Z5287⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),(R Z5372 u127 127),(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u96 Z1548 96),(R (R Z6232 u10 10) u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2428 112),(R (R Z7226 u10 10) u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3510⟩,⟨⟨Z622,Z5666,Z622,Z622⟩,⟨Z1821,Z6582,Z1821,Z1821⟩,⟨(R u113 Z2725 113),Z7573,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3764⟩,⟨⟨Z1024,Z5781,Z1024,Z1024⟩,⟨(R u48 Z2039 48),Z6813,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2999,Z4843⟩,⟨⟨(R u82 Z1348 82),Z5996,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u48 Z2243 48),(R Z6981 u70 70),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3207,(R Z5147 u127 127)⟩⟩,⟨⟨⟨(R u2 Z259 2),(R Z5414 u127 127),(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R u96 Z1603 96),Z6312,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2474 112),(R (R (R Z7243 u10 10) u74 74) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3560⟩,⟨⟨(R Z697 u10 10),Z5698,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1869,Z6656,Z1869,Z1869⟩,⟨Z2776,(R Z7634 u89 89),Z2776,Z2776⟩,Z3830⟩,⟨⟨(R Z1090 u81 81),(R Z5815 u127 127),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6860,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3052,Z4932⟩,⟨⟨(R Z1410 u89 89),(R (R Z6060 u70 70) u89 89),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2295,(R Z7017 u70 70),Z2295,Z2295⟩,(R u112 (R u96 Z3309 96) 112),Z5196⟩⟩,⟨⟨⟨Z359,Z5496,Z359,Z359⟩,⟨(R u96 Z1651 96),Z6444,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2628,(R (R Z7263 u10 10) u74 74),Z2628,Z2628⟩,Z3645⟩,⟨⟨Z775,(R Z5724 u127 127),Z775,Z775⟩,⟨Z1930,(R Z6721 u70 70),Z1930,Z1930⟩,⟨(R Z2862 u55 55),Z7677,(R Z2862 u55 55),(R Z2862 u55 55)⟩,Z3866⟩,⟨⟨Z1160,(R Z5856 u127 127),Z1160,Z1160⟩,⟨(R Z2159 u10 10),(R (R (R (R Z6906 u10 10) u70 70) u74 74) u89 89),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3109,Z5064⟩,⟨⟨(R u96 Z1452 96),Z6108,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2338,(R (R Z7052 u10 10) u74 74),Z2338,Z2338⟩,Z3392,Z5259⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),(R Z5597 u127 127),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z6512 u89 89),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R Z2680 u114 114),(R (R Z7286 u10 10) u74 74),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3701⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z5749 u127 127),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1977,(R (R Z6754 u10 10) u74 74),Z1977,Z1977⟩,Z2958,Z3884⟩,⟨⟨(R u32 Z1218 32),(R Z5879 u70 70),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2205,(R Z6959 u70 70),Z2205,Z2205⟩,Z3156,Z5110⟩,⟨⟨(R Z1514 u89 89),(R (R Z6188 u10 10) u74 74),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2362 48),(R (R (R Z7191 u10 10) u74 74) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3445,Z5303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z5309 u127 127),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u32 Z1520 32),(R (R Z6202 u10 10) u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2385 112),(R (R Z7200 u10 10) u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3455⟩,⟨⟨Z557,Z5644,Z557,Z557⟩,⟨(R (R Z1787 u3 3) u33 33),Z6536,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u49 Z2698 49),Z7325,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3710⟩,⟨⟨(R u67 Z968 67),Z5758,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z2007,(R (R Z6759 u10 10) u74 74),Z2007,Z2007⟩,(R (R Z2968 u50 50) u57 57),Z4751⟩,⟨⟨(R u96 Z1236 96),Z5951,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2227,(R Z6968 u70 70),Z2227,Z2227⟩,Z3167,Z5133⟩⟩,⟨⟨⟨Z161,(R Z5381 u127 127),Z161,Z161⟩,⟨(R u96 Z1559 96),Z6264,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2456 48),(R (R Z7231 u10 10) u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3521⟩,⟨⟨Z654,Z5677,Z654,Z654⟩,⟨Z1844,Z6604,Z1844,Z1844⟩,⟨Z2749,(R Z7581 u89 89),Z2749,Z2749⟩,Z3773⟩,⟨⟨(R u82 Z1031 82),Z5786,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u48 Z2050 48),Z6821,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3020 u51 51) u57 57),(R Z4875 u127 127)⟩,⟨⟨Z1373,Z6018,Z1373,Z1373⟩,⟨(R u48 Z2254 48),(R Z6998 u70 70),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3232 u55 55),Z5172⟩⟩,⟨⟨⟨Z308,Z5429,Z308,Z308⟩,⟨(R u32 Z1633 32),Z6344,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2479 112),(R (R Z7249 u10 10) u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3614⟩,⟨⟨Z735,(R Z5704 u127 127),Z735,Z735⟩,⟨(R (R Z1894 u5 5) u33 33),Z6684,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2785 u114 114),Z7644,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3852⟩,⟨⟨Z1105,(R Z5834 u127 127),Z1105,Z1105⟩,⟨(R Z2130 u97 97),(R (R (R Z6884 u10 10) u70 70) u74 74),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3077,(R Z5028 u127 127)⟩,⟨⟨(R u32 Z1424 32),(R Z6074 u70 70),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2314,(R (R Z7038 u10 10) u74 74),Z2314,Z2314⟩,Z3324,Z5216⟩⟩,⟨⟨⟨Z379,Z5503,Z379,Z379⟩,⟨(R u96 Z1656 96),Z6460,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7269 u10 10) u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3658⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5738,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1948,(R Z6729 u70 70),Z1948,Z1948⟩,⟨(R u119 Z2872 119),(R Z7706 u89 89),(R u119 Z2872 119),(R u119 Z2872 119)⟩,Z3873⟩,⟨⟨Z1185,(R Z5862 u127 127),Z1185,Z1185⟩,⟨Z2176,(R (R (R Z6911 u10 10) u70 70) u74 74),Z2176,Z2176⟩,Z3120,Z5069⟩,⟨⟨Z1478,Z6148,Z1478,Z1478⟩,⟨Z2343,(R (R Z7176 u10 10) u74 74),Z2343,Z2343⟩,Z3399,Z5264⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z5355,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u32 Z1531 32),(R (R Z6216 u10 10) u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2389 112),(R (R Z7217 u10 10) u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3467⟩,⟨⟨Z590,(R Z5652 u127 127),Z590,Z590⟩,⟨Z1796,Z6552,Z1796,Z1796⟩,⟨(R u113 Z2712 113),Z7411,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3756⟩,⟨⟨Z999,Z5765,Z999,Z999⟩,⟨(R u119 Z2017 119),Z6766,(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z2984,Z4773⟩,⟨⟨Z1255,(R (R Z5962 u10 10) u74 74),Z1255,Z1255⟩,⟨Z2235,(R Z6972 u70 70),Z2235,Z2235⟩,Z3179,Z5139⟩⟩,⟨⟨⟨(R u67 Z176 67),Z5394,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R u32 Z1577 32),Z6276,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2462 48),(R (R Z7236 u10 10) u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3528⟩,⟨⟨(R Z668 u69 69),Z5684,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1848,Z6624,Z1848,Z1848⟩,⟨(R Z2756 u50 50),Z7603,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3810⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5805,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u112 Z2067 112),(R Z6831 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3029,Z4904⟩,⟨⟨Z1380,Z6028,Z1380,Z1380⟩,⟨(R u48 Z2261 48),(R Z7006 u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3236 u55 55),Z5184⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5459,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1643 96),(R Z6408 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2483 112),(R (R Z7255 u10 10) u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3618⟩,⟨⟨Z740,Z5708,Z740,Z740⟩,⟨Z1911,Z6708,Z1911,Z1911⟩,⟨(R (R u119 (R Z2834 u115 115) 119) u127 127),Z7659,(R (R u119 (R Z2834 u115 115) 119) u127 127),(R (R u119 (R Z2834 u115 115) 119) u127 127)⟩,Z3857⟩,⟨⟨Z1125,Z5840,Z1125,Z1125⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6892 u70 70),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3099,(R Z5056 u127 127)⟩,⟨⟨(R u32 Z1431 32),(R Z6090 u70 70),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2327,(R (R Z7043 u10 10) u74 74),Z2327,Z2327⟩,Z3333,Z5236⟩⟩,⟨⟨⟨Z512,Z5540,Z512,Z512⟩,⟨Z1723,Z6476,Z1723,Z1723⟩,⟨Z2672,(R (R Z7273 u10 10) u74 74),Z2672,Z2672⟩,Z3668⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5742 u127 127),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1956,Z6740,Z1956,Z1956⟩,⟨(R u113 Z2924 113),Z7747,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3877⟩,⟨⟨(R u119 Z1192 119),Z5866,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R Z2185 u74 74),(R (R (R Z6916 u10 10) u70 70) u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R Z3130 u57 57),Z5077⟩,⟨⟨Z1486,(R (R Z6170 u10 10) u74 74),Z1486,Z1486⟩,⟨Z2347,(R (R Z7180 u10 10) u74 74),Z2347,Z2347⟩,Z3430,Z5272⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R Z5362 u127 127),(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u32 Z1535 32),(R (R Z6229 u10 10) u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2407 48),(R (R Z7222 u10 10) u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3505⟩,⟨⟨(R Z617 u74 74),Z5661,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6572,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7568,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3761⟩,⟨⟨(R u82 Z1018 82),(R Z5773 u127 127),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u119 Z2022 119),Z6810,(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R Z2994 u114 114),Z4779⟩,⟨⟨Z1307,Z5980,Z1307,Z1307⟩,⟨Z2239,(R Z6977 u70 70),Z2239,Z2239⟩,Z3184,Z5144⟩⟩,⟨⟨⟨Z187,Z5410,Z187,Z187⟩,⟨(R u96 Z1599 96),Z6300,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2471 48),(R (R (R Z7240 u10 10) u74 74) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3555⟩,⟨⟨Z680,Z5694,Z680,Z680⟩,⟨Z1860,Z6644,Z1860,Z1860⟩,⟨Z2770,Z7613,Z2770,Z2770⟩,Z3827⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5812,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2083,Z6851,Z2083,Z2083⟩,(R (R Z3047 u115 115) u127 127),Z4921⟩,⟨⟨(R Z1407 u89 89),(R Z6040 u70 70),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2280 112),(R Z7013 u70 70),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u48 (R u32 Z3283 32) 48),(R Z5189 u127 127)⟩⟩,⟨⟨⟨(R u67 Z345 67),Z5479,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u96 Z1647 96),Z6428,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7259 u10 10) u74 74),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3639⟩,⟨⟨Z771,Z5720,Z771,Z771⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6716 u70 70),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R u119 (R Z2839 u115 115) 119) u127 127),Z7665,(R (R u119 (R Z2839 u115 115) 119) u127 127),(R (R u119 (R Z2839 u115 115) 119) u127 127)⟩,Z3862⟩,⟨⟨(R u82 Z1139 82),(R Z5852 u127 127),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2141,(R (R (R Z6902 u10 10) u70 70) u74 74),Z2141,Z2141⟩,Z3105,Z5061⟩,⟨⟨(R u96 Z1446 96),(R Z6100 u70 70),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2334,(R (R Z7048 u10 10) u74 74),Z2334,Z2334⟩,Z3341,Z5253⟩⟩,⟨⟨⟨Z531,(R Z5583 u127 127),Z531,Z531⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6500 u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7278 u10 10) u74 74),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3677⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R Z5746 u127 127),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1972 u70 70),(R (R Z6751 u10 10) u74 74),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R u113 Z2936 113),Z7811,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3881⟩,⟨⟨(R u32 Z1209 32),(R Z5870 u127 127),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2189,(R Z6933 u70 70),Z2189,Z2189⟩,(R Z3153 u127 127),Z5097⟩,⟨⟨Z1508,(R (R Z6184 u10 10) u74 74),Z1508,Z1508⟩,⟨(R u48 Z2352 48),(R (R Z7185 u10 10) u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3436,Z5292⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z5373,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R u96 Z1549 96),Z6244,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z7227 u10 10) u74 74) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3512⟩,⟨⟨Z628,Z5668,Z628,Z628⟩,⟨Z1822,Z6584,Z1822,Z1822⟩,⟨(R u113 Z2726 113),Z7575,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3765⟩,⟨⟨(R u82 Z1027 82),(R Z5782 u127 127),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u48 Z2041 48),Z6815,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3005,Z4846⟩,⟨⟨(R (R Z1356 u74 74) u89 89),Z6000,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2247 48),(R (R Z6982 u70 70) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3208,Z5152⟩⟩,⟨⟨⟨Z261,Z5415,Z261,Z261⟩,⟨(R u96 Z1606 96),Z6316,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2475 112),(R (R (R Z7245 u10 10) u74 74) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3561⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z5699,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1870,Z6664,Z1870,Z1870⟩,⟨Z2780,(R Z7635 u89 89),Z2780,Z2780⟩,Z3831⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z5816 u127 127),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6861,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3054,Z4940⟩,⟨⟨Z1411,(R Z6062 u70 70),Z1411,Z1411⟩,⟨Z2305,(R Z7020 u70 70),Z2305,Z2305⟩,(R u112 (R u96 Z3310 96) 112),Z5197⟩⟩,⟨⟨⟨Z365,Z5497,Z365,Z365⟩,⟨(R u96 Z1652 96),Z6448,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2645,(R (R Z7264 u10 10) u74 74),Z2645,Z2645⟩,Z3647⟩,⟨⟨Z777,Z5727,Z777,Z777⟩,⟨Z1931,(R Z6722 u70 70),Z1931,Z1931⟩,⟨(R Z2864 u55 55),Z7679,(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3868⟩,⟨⟨(R Z1172 u55 55),Z5857,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R Z2162 u10 10),(R (R (R Z6907 u10 10) u70 70) u74 74),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3113,Z5065⟩,⟨⟨(R u96 Z1457 96),Z6120,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2339,(R Z7107 u89 89),Z2339,Z2339⟩,Z3393,Z5260⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),Z5603,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z6516 u89 89),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨Z2681,(R (R Z7291 u10 10) u74 74),Z2681,Z2681⟩,Z3703⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5750,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1984,(R (R Z6755 u10 10) u74 74),Z1984,Z1984⟩,Z2959,Z3885⟩,⟨⟨(R u32 Z1219 32),Z5914,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2208,(R (R Z6960 u70 70) u89 89),Z2208,Z2208⟩,(R Z3157 u127 127),Z5116⟩,⟨⟨(R Z1515 u89 89),(R (R (R Z6190 u10 10) u74 74) u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2363 48),(R (R Z7193 u10 10) u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3446,Z5304⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24216 ok24216)
