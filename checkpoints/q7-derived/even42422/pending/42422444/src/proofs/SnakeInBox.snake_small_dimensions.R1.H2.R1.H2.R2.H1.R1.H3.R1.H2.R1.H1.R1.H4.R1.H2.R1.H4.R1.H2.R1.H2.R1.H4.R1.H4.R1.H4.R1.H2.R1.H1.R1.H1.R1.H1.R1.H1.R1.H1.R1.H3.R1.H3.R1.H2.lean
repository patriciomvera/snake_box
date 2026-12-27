import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s38004 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3490077) (lf 10067214358) (lf 286731)) (node (lf 1071961176731410574) (lf 8043483056850111528976) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 59929625469003) (lf 7822320306140008218676) (lf 59929625469003) (lf 59929625469003)) (node (lf 1080992018976014504) (lf 15972966510) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1187857) (lf 3195219) (lf 134151425392676) (lf 1187857)) (node (lf 1499191) (lf 6198817663272125448220) (lf 1499191) (lf 1499191)) (node (lf 120410953392339) (lf 9150512912042392404040) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 1126035157578367094) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 102265185861787) (lf 3219847) (lf 14093746258) (lf 102265185861787)) (node (lf 138001394393267) (lf 8043555122140730982430) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384981) (lf 1157509776025010188) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302812229816) (lf 8560027918612425900046) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 125356406571173) (lf 1116985074618007587) (lf 125356406571173) (lf 125356406571173)) (node (lf 1515697) (lf 7896134297435675148328) (lf 1515697) (lf 1515697)) (node (lf 8523604055) (lf 141297311383574) (lf 8523604055) (lf 8523604055)) (node (lf 2105473) (lf 801725399422943252) (lf 2105473) (lf 2105473)))) (node (node (node (lf 145140367032344) (lf 3375405) (lf 6125057707475405668378) (lf 145140367032344)) (node (lf 16174686383) (lf 7379481334988652527632) (lf 16174686383) (lf 16174686383)) (node (lf 61028197556295) (lf 9150422830154240180278) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 909835987185123398) (lf 1957999) (lf 1957999))) (node (node (lf 1243022086335823893) (lf 3473761) (lf 8560235096289913225252) (lf 1243022086335823893)) (node (lf 135802102669491) (lf 6862945485923151052828) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241820693) (lf 9298086866831360507980) (lf 6241820693) (lf 6241820693)) (node (lf 136905641074869) (lf 127552744914956) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 990895282853224602) (lf 3539327) (lf 137454926381166) (lf 990895282853224602)) (node (lf 8389107765) (lf 7896044219945569435678) (lf 8389107765) (lf 8389107765)) (node (lf 50033349713947) (lf 801729253887852558) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578857147) (lf 111060204470286) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 57727112241189) (lf 900818886352863267) (lf 57727112241189) (lf 57727112241189)) (node (lf 179225630408775) (lf 9297969755648862617644) (lf 179225630408775) (lf 179225630408775)) (node (lf 778329) (lf 1157552657918656538) (lf 778329) (lf 778329)) (node (lf 3285391) (lf 945847186716147732) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9887797112474236461066) (lf 3506487) (lf 130852219371546) (lf 9887797112474236461066)) (node (lf 102266796671155) (lf 5829873772398985314328) (lf 102266796671155) (lf 102266796671155)) (node (lf 131405532717199) (lf 9372080996614564446262) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773255855) (lf 111061479817290) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 118209782210711) (lf 3244397) (lf 7305712385186817523750) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 9371765730346996776988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 47834326425623) (lf 9298239990318203011150) (lf 47834326425623) (lf 47834326425623)) (node (lf 1684412239320891446) (lf 78072573493262) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 105014032031887) (lf 702645107102547992) (lf 8560199086184591867974) (lf 105014032031887)) (node (lf 4228341807) (lf 8855419026968287068190) (lf 4228341807) (lf 4228341807)) (node (lf 120410684874907) (lf 1125988427059118094) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366109) (lf 7453376396575170412558) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 828759099802173604) (lf 1080976068271767587) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 860233) (lf 6863008546213539004462) (lf 860233) (lf 860233)) (node (lf 1777825) (lf 17248337958) (lf 1777825) (lf 1777825)) (node (lf 3358987) (lf 1071954575231434772) (lf 3358987) (lf 3358987)))) (node (node (node (lf 43432789811215) (lf 3260741) (lf 9002956948562189631514) (lf 43432789811215)) (node (lf 93091568025198314593337380) (lf 7527046284777389129752) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448525) (lf 8043744288718243676218) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011731804336) (lf 1157560359734657128) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 32437673631771) (lf 3277173) (lf 111063962566726) (lf 32437673631771)) (node (lf 12416622761) (lf 7896161312436369653788) (lf 12416622761) (lf 12416622761)) (node (lf 135804116066455) (lf 9150666044325327929434) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393833) (lf 6051225688587089690638) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 319523) (lf 1143997876691820568) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 9150404808059149271080) (lf 17114325167) (lf 17114325167)) (node (lf 8389369885) (lf 127554154201108) (lf 8389369885) (lf 8389369885)) (node (lf 69826975227999) (lf 1071934784022609934) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 103365905588364) (lf 1117024657037197347) (lf 103365905588364) (lf 103365905588364)) (node (lf 1486237360156401674) (lf 9298086850338686091310) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 62129453998121) (lf 13288611910) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326229) (lf 9076491721079005593622) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1630351) (lf 3195173) (lf 137449020801046) (lf 1630351)) (node (lf 3288719405) (lf 7379409277394614468624) (lf 3288719405) (lf 3288719405)) (node (lf 7315628109) (lf 9371864822732938641460) (lf 7315628109) (lf 7315628109)) (node (lf 16846282987) (lf 16510099574) (lf 16846282987) (lf 16846282987))) (node (node (lf 82209907429036952849072140) (lf 3342675) (lf 7453286336677250744356) (lf 82209907429036952849072140)) (node (lf 34638307680295) (lf 6715326497336932417564) (lf 34638307680295) (lf 34638307680295)) (node (lf 133055269994707) (lf 9298113886230101524552) (lf 133055269994707) (lf 133055269994707)) (node (lf 1675407239156768852) (lf 8781289767206029213708) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 119859250970779) (lf 3342715) (lf 137453047332946) (lf 119859250970779)) (node (lf 855787295844221082) (lf 8043564129339985739806) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564368585) (lf 141296640294924) (lf 14564368585) (lf 14564368585)) (node (lf 69827377979483) (lf 9076536752677232869390) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1324083581899038754) (lf 927836086473162787) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 2105521) (lf 9298113868637915480104) (lf 2105521) (lf 2105521)) (node (lf 8523603999) (lf 1157559254720086038) (lf 8523603999) (lf 8523603999)) (node (lf 1056881) (lf 1098962979258581012) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1812062219) (lf 3359023) (lf 9002749782979330211866) (lf 1812062219)) (node (lf 11879653521) (lf 7896026197850478526480) (lf 11879653521) (lf 11879653521)) (node (lf 52232104501263) (lf 9371846809433940754486) (lf 52232104501263) (lf 52232104501263)) (node (lf 69826438094895) (lf 1044943976006484038) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1237015) (lf 3162467) (lf 9003083054849314373668) (lf 1237015)) (node (lf 135802505322675) (lf 7527046286976412385308) (lf 135802505322675) (lf 135802505322675)) (node (lf 134705007206611) (lf 8855419052257054507084) (lf 134705007206611) (lf 134705007206611)) (node (lf 134705544077493) (lf 135249326424076) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 34636696870935) (lf 774698303698001936) (lf 7453376416366379712562) (lf 34636696870935)) (node (lf 12685107381) (lf 9297996769550045495326) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357895706) (lf 945844441963970574) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 138004481663163) (lf 130851414065166) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 7046766631) (lf 963870381587218467) (lf 7046766631) (lf 7046766631)) (node (lf 13893181639) (lf 9371783753541599313964) (lf 13893181639) (lf 13893181639)) (node (lf 106390194915959185433296928) (lf 17248321572) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3350935) (lf 11945787412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112710479126669) (lf 3506491) (lf 7305712378589747757082) (lf 112710479126669)) (node (lf 133053390700723) (lf 6198817661073102192664) (lf 133053390700723) (lf 133053390700723)) (node (lf 8781587041621250719886) (lf 8855337977568157040698) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1144046262788145326) (lf 1157560357721391178) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 31337759301653) (lf 3285391) (lf 9002956955159259398182) (lf 31337759301653)) (node (lf 3825655833) (lf 7822257242551085383708) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215052822) (lf 9298122900026426048596) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204444672215) (lf 1125977980355641358) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8191210140627843104910) (lf 783709901133471768) (lf 1126008766681940038) (lf 8191210140627843104910)) (node (lf 4228309023) (lf 9298239963929923944478) (lf 4228309023) (lf 4228309023)) (node (lf 8191345281055680184474) (lf 91270269943828) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 9224263827654508593166) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1044936280432255142) (lf 1080977167783411747) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 118761216090310) (lf 8043618181331607306286) (lf 118761216090310) (lf 118761216090310)) (node (lf 2900002) (lf 141298385125414) (lf 2900002) (lf 2900002)) (node (lf 3244301) (lf 1071965570347876372) (lf 3244301) (lf 3244301)))) (node (node (node (lf 43433863667727) (lf 3211591) (lf 9224470999834437779482) (lf 43433863667727)) (node (lf 134702591025331) (lf 9371729699350954491928) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027432137) (lf 9150566947541339553850) (lf 14027432137) (lf 14027432137)) (node (lf 16577896691) (lf 141303216980076) (lf 16577896691) (lf 16577896691))) (node (node (lf 50031738724379) (lf 3252619) (lf 130855172161606) (lf 50031738724379)) (node (lf 16711622809) (lf 9150566931048665137180) (lf 16711622809) (lf 16711622809)) (node (lf 9076770979996205891734) (lf 9298276037806919712880) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 113643749955258445145505848) (lf 8559982882616152113166) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10773132750418941878306) (lf 900806791724818462) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 516145) (lf 8855274917277769089064) (lf 516145) (lf 516145)) (node (lf 14832853149) (lf 134151224066068) (lf 14832853149) (lf 14832853149)) (node (lf 115457138711704186097745982) (lf 9003083042754686468110) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 11142112670088899641358) (lf 1144050653250650147) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 129207314784459) (lf 9298140893534214635566) (lf 129207314784459) (lf 129207314784459)) (node (lf 1621357445551554600) (lf 13557047370) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3293463) (lf 7453223278585886048278) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 108862792450190) (lf 3326245) (lf 8560090973405255712790) (lf 108862792450190)) (node (lf 3288703017) (lf 6420223621556246741008) (lf 3288703017) (lf 3288703017)) (node (lf 120960239378634) (lf 9298122882434240004148) (lf 120960239378634) (lf 120960239378634)) (node (lf 68727060930637) (lf 17249026170) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 792721505079378060) (lf 3490135) (lf 9076599815166644076580) (lf 792721505079378060)) (node (lf 65424633258007) (lf 7600770212876601507868) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973385299) (lf 9298140907827865796680) (lf 5973385299) (lf 5973385299)) (node (lf 136905641320629) (lf 90169349013516) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 51129237069845) (lf 3506557) (lf 135255500439656) (lf 51129237069845)) (node (lf 1126003273486450842) (lf 7896017198347805163550) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14564270233) (lf 725164211931660302) (lf 14564270233) (lf 14564270233)) (node (lf 1702429936701104218) (lf 7453232281387094294542) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 11745435815) (lf 1116987273641295907) (lf 11745435815) (lf 11745435815)) (node (lf 178126521466952) (lf 9298239969427482083368) (lf 178126521466952) (lf 178126521466952)) (node (lf 14967070879) (lf 738678859909857306) (lf 14967070879) (lf 14967070879)) (node (lf 2105585) (lf 909817289648668692) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1155085) (lf 3195187) (lf 7748380193164053757978) (lf 1155085)) (node (lf 1466419) (lf 7527172381168909221904) (lf 1466419) (lf 1466419)) (node (lf 131405666967755) (lf 9150512902146787754038) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735787) (lf 1071965573770756166) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 47832447049751) (lf 3309923) (lf 111061815083046) (lf 47832447049751)) (node (lf 135802505322663) (lf 6862972507520915324956) (lf 135802505322663) (lf 135802505322663)) (node (lf 134154915848402) (lf 9372026965513663807564) (lf 134154915848402) (lf 134154915848402)) (node (lf 9150688575524852891828) (lf 738668406630416398) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 52231030431771) (lf 918813493921341456) (lf 8781560004074392862770) (lf 52231030431771)) (node (lf 12685058221) (lf 9150485867354883948574) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139083) (lf 88520216379406) (lf 138003542139083) (lf 138003542139083)) (node (lf 9372081034554964132026) (lf 7305712371992677990414) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 89464347826477860678582308) (lf 1135009369000722467) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1646665) (lf 9371864818334892130348) (lf 1646665) (lf 1646665)) (node (lf 2105567) (lf 1157552658589745188) (lf 2105567) (lf 2105567)) (node (lf 3514795) (lf 15570108436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112160656195725) (lf 3440961) (lf 8560181047596826542106) (lf 112160656195725)) (node (lf 33538661834773) (lf 7600770210677578252312) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436465229) (lf 8855355991966666555450) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946225) (lf 141301337915474) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 84628054252200188107210772) (lf 3408241) (lf 111062620389426) (lf 84628054252200188107210772)) (node (lf 8120639541) (lf 9150422815860589019164) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 9372081013107238862932) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805995245751) (lf 6567716508253387145230) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 270365) (lf 900803493189935128) (lf 1071967769371443274) (lf 270365)) (node (lf 12819325111) (lf 8855220874082240544808) (lf 12819325111) (lf 12819325111)) (node (lf 6241869901) (lf 1056788) (lf 6241869901) (lf 6241869901)) (node (lf 1153060609606975676) (lf 9224281842053018107918) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 59927477723173) (lf 1080980466318344227) (lf 59927477723173) (lf 59927477723173)) (node (lf 127557846040777) (lf 7600959373956556062766) (lf 127557846040777) (lf 127557846040777)) (node (lf 16242262244) (lf 1125991177113255974) (lf 16242262244) (lf 16242262244)) (node (lf 3440913) (lf 1107996566926999572) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10671497359) (lf 3342663) (lf 7748380198661611896868) (lf 10671497359)) (node (lf 134702591025317) (lf 9371765728147973521432) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027399313) (lf 9298239979323086733370) (lf 14027399313) (lf 14027399313)) (node (lf 16846348531) (lf 137449758998636) (lf 16846348531) (lf 16846348531))) (node (node (lf 50031738707979) (lf 3408249) (lf 115462277578826) (lf 50031738707979)) (node (lf 67624059232307) (lf 9372080982320913285148) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973401673) (lf 10805583892) (lf 5973401673) (lf 5973401673)) (node (lf 136905775554745) (lf 9076491716680959082510) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 99517413531813) (lf 1116979577059827742) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564857) (lf 7822320299542938452008) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 17248206870) (lf 16980353229) (lf 16980353229)) (node (lf 140204578824383) (lf 693636807732150292) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 97318524477583) (lf 7526956208386795044880) (lf 97318524477583) (lf 97318524477583)) (node (lf 128656686547147) (lf 9372062977818008420398) (lf 128656686547147) (lf 128656686547147)) (node (lf 136904835899561) (lf 14093918290) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490073) (lf 91269531746326) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 4899282969) (lf 3260711) (lf 9076743922658138800150) (lf 4899282969)) (node (lf 7583703057) (lf 8043537100045640073232) (lf 7583703057) (lf 7583703057)) (node (lf 1695823) (lf 9372080995515052818484) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868428) (lf 141299190431794) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 29139004497941) (lf 3318163) (lf 8560199067492894195748) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 8855148809891132719132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135158293) (lf 9298276015816687157320) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028053) (lf 97865930522636) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85837127663781805736230924) (lf 3408255) (lf 16509747308) (lf 85837127663781805736230924)) (node (lf 4094124061) (lf 8043600158137004769310) (lf 4094124061) (lf 4094124061)) (node (lf 52232909905947) (lf 10805690382) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204713140459) (lf 9076545759876487626766) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1384489) (lf 963865983540641827) (lf 1384489) (lf 1384489)) (node (lf 21743960140) (lf 7600842279266732589100) (lf 21743960140) (lf 21743960140)) (node (lf 17114587343) (lf 10335821850) (lf 17114587343) (lf 17114587343)) (node (lf 3219847) (lf 1107975676205760532) (lf 3219847) (lf 3219847)))) (node (node (node (lf 24740957921293) (lf 3391797) (lf 111061009776666) (lf 24740957921293)) (node (lf 1378133375436873762) (lf 9371864802941729341456) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 131405532717255) (lf 9150666024534118629430) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735727) (lf 1157560357452955718) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1252047979033116695) (lf 3309929) (lf 130853024677926) (lf 1252047979033116695)) (node (lf 9076653869361651925158) (lf 7822230220953321111580) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106587207) (lf 9150548944137946316878) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827109511255) (lf 891790796242714638) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 86441664369572614550798358) (lf 1080943082922598416) (lf 945853785531105330) (lf 86441664369572614550798358)) (node (lf 16980091053) (lf 8043708244528061857822) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066907) (lf 1157555955648282638) (lf 122610245066907) (lf 122610245066907)) (node (lf 68727732084845) (lf 801718806245687310) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 128104984289447) (lf 963880277192015907) (lf 128104984289447) (lf 128104984289447)) (node (lf 7047028807) (lf 9298113870836938735660) (lf 7047028807) (lf 7047028807)) (node (lf 2105565) (lf 1157562554194542628) (lf 2105565) (lf 2105565)) (node (lf 3211529) (lf 16509747220) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1171471) (lf 3547567) (lf 9076689881661633511450) (lf 1171471)) (node (lf 64325255864357) (lf 6715371531134182948888) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448841) (lf 9298086856935755857978) (lf 5436448841) (lf 5436448841)) (node (lf 132507192074449) (lf 141302814310504) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 972878685320454294) (lf 3506545) (lf 130853829984306) (lf 972878685320454294)) (node (lf 12416639157) (lf 8043681221830785957916) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631447) (lf 9298239994716249522262) (lf 122609976631447) (lf 122609976631447)) (node (lf 1117028513516011702) (lf 675618016679084046) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1319069) (lf 981868287690563608) (lf 9224480053213180903534) (lf 1319069)) (node (lf 12819292335) (lf 7600878305864728363048) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 141300532297748) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 9002956941965119864846) (lf 2089087) (lf 2089087))) (node (node (lf 90673421238059478307602444) (lf 1080981565829988387) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 50033081278475) (lf 8855355985369596788782) (lf 50033081278475) (lf 50033081278475)) (node (lf 134155989721252) (lf 11946434610) (lf 134155989721252) (lf 134155989721252)) (node (lf 3178773) (lf 1108019656671526932) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13892837519) (lf 3293515) (lf 115459727441956) (lf 13892837519)) (node (lf 1098981675520925874) (lf 7822347312344609701912) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1522266157846528083) (lf 9150503904843137646664) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16846315699) (lf 1157562559160598638) (lf 16846315699) (lf 16846315699))) (node (node (lf 102815008792731) (lf 3506553) (lf 134153975529546) (lf 102815008792731)) (node (lf 67624193450011) (lf 8043537107742221467678) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385241) (lf 137449759055994) (lf 5973385241) (lf 5973385241)) (node (lf 136905641238745) (lf 6567779558648170446862) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 98967590600869) (lf 783718697226534947) (lf 98967590600869) (lf 98967590600869)) (node (lf 1548473) (lf 9371846801737359360040) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 1157540563022135318) (lf 6376087631) (lf 6376087631)) (node (lf 9445881521099734106302) (lf 1044917583901540372) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 131404458745999) (lf 6420169578360718196752) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436448843) (lf 7822257255745224917044) (lf 5436448843) (lf 5436448843)) (node (lf 132506789159081) (lf 1319020) (lf 132506789159081) (lf 132506789159081)) (node (lf 3277083) (lf 108861718052886) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 17314365450) (lf 3359007) (lf 130851950936086) (lf 17314365450)) (node (lf 8781505959783715618958) (lf 6198817656675055681552) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928551710733) (lf 7822338320538517733428) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117020815994978472) (lf 17248927854) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1140973581) (lf 3227987) (lf 135250937036836) (lf 1140973581)) (node (lf 31339772796967) (lf 6346391615862070296604) (lf 31339772796967) (lf 31339772796967)) (node (lf 133605361377491) (lf 9371873840927309676616) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867061) (lf 1157562559697469558) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 119857371906203) (lf 3244411) (lf 130855977467986) (lf 119857371906203)) (node (lf 105015911276699) (lf 9371720695450234617886) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384969) (lf 10805673996) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302006923448) (lf 738668411462385678) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1368103) (lf 1134999473395925027) (lf 1368103) (lf 1368103)) (node (lf 1515681) (lf 8855364989270316662824) (lf 1515681) (lf 1515681)) (node (lf 6376054815) (lf 1071945232067444758) (lf 6376054815) (lf 6376054815)) (node (lf 1056895) (lf 891797393312530452) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1006739467) (lf 3391789) (lf 90170288537626) (lf 1006739467)) (node (lf 11879686313) (lf 7527055287578597376016) (lf 11879686313) (lf 11879686313)) (node (lf 43435743043599) (lf 9297996782744185028662) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574799) (lf 1157536168196784198) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1243039678521868309) (lf 3490145) (lf 9002956954059747770404) (lf 1243039678521868309)) (node (lf 135802102669479) (lf 8043537106642709839900) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852433429) (lf 8855392030659290234956) (lf 7852433429) (lf 7852433429)) (node (lf 139104664461525) (lf 9396125708) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 990895282853224588) (lf 684626310546522128) (lf 135256305746036) (lf 990895282853224588)) (node (lf 4094009373) (lf 8043618172535514284062) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694811) (lf 891801246435426318) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578791643) (lf 115458251046926) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 3288670247) (lf 954862082686615587) (lf 3288670247) (lf 3288670247)) (node (lf 179226167279687) (lf 9371765739143089799212) (lf 179226167279687) (lf 179226167279687)) (node (lf 761945) (lf 1157555956453589018) (lf 761945) (lf 761945)) (node (lf 3293443) (lf 1044926379994693652) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9887797121270329483274) (lf 3522871) (lf 134150754304026) (lf 9887797121270329483274)) (node (lf 1089973376620331187) (lf 6862891440528599253016) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 131406606491847) (lf 7527172404258653405242) (lf 131406606491847) (lf 131406606491847)) (node (lf 1144046262788374734) (lf 141300801044554) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 14429905047) (lf 3309933) (lf 7453286337776762372134) (lf 14429905047)) (node (lf 1515577) (lf 7379535384781250838556) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 9372026966613175435342) (lf 65426781003799) (lf 65426781003799)) (node (lf 1684415537855774774) (lf 1071934784021889038) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 7010483411371519295630) (lf 711652306357305368) (lf 8781560015069509140550) (lf 7010483411371519295630)) (node (lf 4228341791) (lf 9150566932148176764958) (lf 4228341791) (lf 4228341791)) (node (lf 138003407855771) (lf 1157562552718147598) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366077) (lf 8560181040999756775438) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8560118009301034123428) (lf 1117004865827602467) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035271) (lf 7896026214343152943150) (lf 128107132035271) (lf 128107132035271)) (node (lf 2105553) (lf 1157522971909570598) (lf 2105553) (lf 2105553)) (node (lf 3457291) (lf 1107983372787269652) (lf 3457291) (lf 3457291)))) (node (node (node (lf 43433863553039) (lf 3293509) (lf 9076743924857162055706) (lf 43433863553039)) (node (lf 93091568025198314593337364) (lf 7379481339386699038744) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027448521) (lf 9298122885732774887482) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011731607728) (lf 1126027460996972648) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 50029859676187) (lf 3309941) (lf 115462009143366) (lf 50029859676187)) (node (lf 12416622745) (lf 8043735265026314502172) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571270) (lf 9298239996915272777818) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440393817) (lf 84671925010446) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 417827) (lf 918820090991108124) (lf 417827) (lf 417827)) (node (lf 17114325151) (lf 9371765736944066543656) (lf 17114325151) (lf 17114325151)) (node (lf 14832853205) (lf 10805411860) (lf 14832853205) (lf 14832853205)) (node (lf 69826975227967) (lf 1098956382189486094) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1433647) (lf 1135039055815114787) (lf 1433647) (lf 1433647)) (node (lf 1486237360290619402) (lf 9298113871936450363438) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 66527500509225) (lf 17248600134) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162391) (lf 90170020102166) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1368215) (lf 3227941) (lf 7305712376390724501526) (lf 1368215)) (node (lf 3288719401) (lf 7526983229984559317008) (lf 3288719401) (lf 3288719401)) (node (lf 7315496973) (lf 9150539922645040398388) (lf 7315496973) (lf 7315496973)) (node (lf 16040943819) (lf 16509837430) (lf 16040943819) (lf 16040943819))) (node (node (lf 97316511015053) (lf 3391829) (lf 8560090981101837107236) (lf 97316511015053)) (node (lf 34638307680279) (lf 6862900449926877265948) (lf 34638307680279) (lf 34638307680279)) (node (lf 133055538430163) (lf 8855401035659521736776) (lf 133055538430163) (lf 133055538430163)) (node (lf 1675407239156768820) (lf 9395404812) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1286173) (lf 3391869) (lf 15570141288) (lf 1286173)) (node (lf 1126004373065261234) (lf 9297942726354516951070) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711885013) (lf 88520215658510) (lf 16711885013) (lf 16711885013)) (node (lf 69827377979451) (lf 9224110705267177717774) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1324087979945549858) (lf 954857684640038947) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 2105505) (lf 8855401018067335692328) (lf 2105505) (lf 2105505)) (node (lf 14967070935) (lf 1157560354231730198) (lf 14967070935) (lf 14967070935)) (node (lf 2105599) (lf 1125984577425457172) (lf 2105599) (lf 2105599)))) (node (node (node (lf 5033287691) (lf 3457327) (lf 9224110711864247484442) (lf 5033287691)) (node (lf 16174686377) (lf 9150404794865009737744) (lf 16174686377) (lf 16174686377)) (node (lf 61028197523471) (lf 9371864823832450269238) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648386740367253550) (lf 1157552660871446598) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 30238650343447) (lf 3195235) (lf 9076870031144286797860) (lf 30238650343447)) (node (lf 100617327796375) (lf 8043555121041219354652) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269854716114) (lf 9371927886321861476428) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9298276040563618513108) (lf 137448349712396) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 52228882915351) (lf 783705503086960656) (lf 7748524321546269409330) (lf 52228882915351)) (node (lf 12685107373) (lf 9371783745845017919518) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439179) (lf 1157540562485264398) (lf 121510733439179) (lf 121510733439179)) (node (lf 9372081034555501134042) (lf 134149948997646) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 7046766629) (lf 1116992771199516707) (lf 7046766629) (lf 7046766629)) (node (lf 14430052551) (lf 7527172396562072010796) (lf 14430052551) (lf 14430052551)) (node (lf 1827037) (lf 1157522971775352868) (lf 1827037) (lf 1827037)) (node (lf 3416479) (lf 13288128532) (lf 3416479) (lf 3416479)))) (node (node (node (lf 112711552868493) (lf 3350935) (lf 7748434236359582302234) (lf 112711552868493)) (node (lf 1482805) (lf 6420178589958019465240) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297806) (lf 9298059835337991585850) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144045712696787118) (lf 1157562556744679498) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 3825410071) (lf 3309935) (lf 9076743931454231822374) (lf 3825410071)) (node (lf 8120639543) (lf 7896044218846057807900) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748167) (lf 9298239993616737894484) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672183) (lf 6051207674188580175886) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8191210140627843072142) (lf 810731499300347928) (lf 9003083073541012045894) (lf 8191210140627843072142)) (node (lf 8523341879) (lf 9372026940224896368670) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029675162) (lf 141298384551956) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 909805197302775822) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1044936280432255140) (lf 1135020364117164067) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 127557309112518) (lf 8855274920576303972398) (lf 127557309112518) (lf 127557309112518)) (node (lf 1925349) (lf 1157555957258895398) (lf 1925349) (lf 1925349)) (node (lf 3211535) (lf 1098987168514752532) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9961593097067841052682) (lf 3227975) (lf 91270471270436) (lf 9961593097067841052682)) (node (lf 103915996995749) (lf 7379508360984463310872) (lf 103915996995749) (lf 103915996995749)) (node (lf 16174948557) (lf 9298140900131284402234) (lf 16174948557) (lf 16174948557)) (node (lf 16846332147) (lf 141303619682412) (lf 16846332147) (lf 16846332147))) (node (node (lf 32437673615371) (lf 3277175) (lf 134153707094086) (lf 32437673615371)) (node (lf 9150418326558640242840) (lf 9298140883638609985564) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9076798002144061472918) (lf 9372063014101892137072) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955257345633878072) (lf 693632415188598798) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1315075283132653602) (lf 927828389891694622) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1056831) (lf 9150422822457658785832) (lf 1056831) (lf 1056831)) (node (lf 14832804045) (lf 141303619682324) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711701987074490430) (lf 9076897040647423164430) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 11142328850567662002214) (lf 5829855753602429288464) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 129207314800843) (lf 9150666020136072118318) (lf 129207314800843) (lf 129207314800843)) (node (lf 1621361843598065704) (lf 17248632906) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3326231) (lf 738672809508896790) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 2751668241) (lf 3162407) (lf 8560181045397803286550) (lf 2751668241)) (node (lf 3288702993) (lf 7379454313390888255504) (lf 3288702993) (lf 3288702993)) (node (lf 990906280989769868) (lf 9150666023434607001652) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727060930605) (lf 1157540564901183538) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 936836693155233932) (lf 3539287) (lf 7453376408669798318116) (lf 936836693155233932)) (node (lf 34638307581975) (lf 7822131141761518780444) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241820755) (lf 9371927884122838220872) (lf 6241820755) (lf 6241820755)) (node (lf 139104664576213) (lf 7453223273088327909388) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 51129237069837) (lf 3539325) (lf 137454523727976) (lf 51129237069837)) (node (lf 1126004372998078618) (lf 8043591150937750011934) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711884953) (lf 738678859104550926) (lf 16711884953) (lf 16711884953)) (node (lf 1702429936701104186) (lf 7748380186566983991310) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 12282306727) (lf 1135001672419213347) (lf 12282306727) (lf 12282306727)) (node (lf 178126521466952) (lf 9372026945722454507560) (lf 178126521466952) (lf 178126521466952)) (node (lf 14967038159) (lf 747686059164614682) (lf 14967038159) (lf 14967038159)) (node (lf 3162371) (lf 945846087204503572) (lf 3162371) (lf 3162371)))) (node (node (node (lf 24740152582155) (lf 3277107) (lf 9076545766473557393434) (lf 24740152582155)) (node (lf 32439284441139) (lf 7600959357463881646096) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858300559) (lf 9371873831031705026614) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192090831) (lf 1157555959406379078) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1252030385236410391) (lf 3342691) (lf 115459861659686) (lf 1252030385236410391)) (node (lf 135802505322647) (lf 7600842270470639566876) (lf 135802505322647) (lf 135802505322647)) (node (lf 134155184283858) (lf 9298276018015710412876) (lf 134155184283858) (lf 134155184283858)) (node (lf 9298262528114529304756) (lf 747675606019375118) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 34636696838159) (lf 927820693310300176) (lf 9002920932959310135346) (lf 34636696838159)) (node (lf 12685058205) (lf 8043699237328807100446) (lf 12685058205) (lf 12685058205)) (node (lf 121510733373595) (lf 78073983500302) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 7453286324582622838798) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 97318121824421) (lf 918844280247222307) (lf 97318121824421) (lf 97318121824421)) (node (lf 5973286983) (lf 8855364991469339918380) (lf 5973286983) (lf 5973286983)) (node (lf 1826977) (lf 141298250907684) (lf 1826977) (lf 1826977)) (node (lf 3547567) (lf 884756) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112161729937549) (lf 3473729) (lf 891797395863027738) (lf 112161729937549)) (node (lf 29140480991253) (lf 7822131139562495524888) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465225) (lf 9371864826031473524794) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279995991998988336) (lf 1157559258746617938) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 101165808427158) (lf 3441009) (lf 115460666966066) (lf 101165808427158)) (node (lf 3825541145) (lf 9297996768450533867548) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415255) (lf 9298140915524447191126) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310192311) (lf 7453160223793056235534) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270361) (lf 927825091356811288) (lf 9003056058540317540434) (lf 270361)) (node (lf 12819325103) (lf 9150368779262130241576) (lf 12819325103) (lf 12819325103)) (node (lf 8389369947) (lf 2105364) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345000124) (lf 8560235084195285319694) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 59926403915789) (lf 1117009263874179107) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 8855337970971087274030) (lf 1663051) (lf 1663051)) (node (lf 16443580645) (lf 1157562554328760358) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 1108000964973576212) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11745239183) (lf 3162443) (lf 97867541135396) (lf 11745239183)) (node (lf 134702859460773) (lf 8043618169236979400728) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948497) (lf 9372026955618059157562) (lf 16174948497) (lf 16174948497)) (node (lf 16577880275) (lf 1157559260625666158) (lf 16577880275) (lf 16577880275))) (node (node (lf 10404368998033204142090) (lf 3424633) (lf 127556905664586) (lf 10404368998033204142090)) (node (lf 67624059232283) (lf 6715371534432717832222) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901719) (lf 1319041) (lf 8120901719) (lf 8120901719)) (node (lf 136905775456473) (lf 9224065669270903930894) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 125905692598437) (lf 1134993975837745182) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564849) (lf 7896107275837910876200) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 1157522970835828758) (lf 14832738461) (lf 14832738461)) (node (lf 140204310388959) (lf 738672804676943892) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 131403519221927) (lf 7600743184681767469072) (lf 131403519221927) (lf 131403519221927)) (node (lf 128657491853515) (lf 9372080992216517935150) (lf 128657491853515) (lf 128657491853515)) (node (lf 128108474212521) (lf 17248698450) (lf 128108474212521) (lf 128108474212521)) (node (lf 3522841) (lf 7453232285785140805654) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 145138219417616) (lf 3309863) (lf 8781695096670051434518) (lf 145138219417616)) (node (lf 11879702701) (lf 6420241635954756255760) (lf 11879702701) (lf 11879702701)) (node (lf 61028331806795) (lf 7896044233139708969014) (lf 61028331806795) (lf 61028331806795)) (node (lf 1639378441600868396) (lf 1157559256599134258) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 46731190542357) (lf 3375457) (lf 8781559996377811468324) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 9150296715071022415900) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852466261) (lf 9372062992111659581512) (lf 7852466261) (lf 7852466261)) (node (lf 139104933028021) (lf 108861046964236) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 103914386186381) (lf 3441023) (lf 16778215532) (lf 103914386186381)) (node (lf 8389107771) (lf 9150404802561591132190) (lf 8389107771) (lf 8389107771)) (node (lf 52232909840411) (lf 9530515470) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204713140443) (lf 9224119712466432475150) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 26940786663461) (lf 1080959575597105187) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630279) (lf 8855220876281263800364) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 17248239642) (lf 14966972575) (lf 14966972575)) (node (lf 3227907) (lf 11140382740) (lf 3227907) (lf 3227907)))) (node (node (node (lf 42333143965709) (lf 3424565) (lf 115459056353306) (lf 42333143965709)) (node (lf 102816619602099) (lf 8043708236831480463376) (lf 102816619602099) (lf 102816619602099)) (node (lf 113813078204559) (lf 9372026953419035902006) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507191861423) (lf 1157562556476244038) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10671562903) (lf 3342697) (lf 134151559610406) (lf 10671562903)) (node (lf 9076653869361651925142) (lf 8043591149838238384156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106488855) (lf 9371909873022863589454) (lf 48934106488855) (lf 48934106488855)) (node (lf 69827109511223) (lf 909805195020632078) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 86441664369572614550798350) (lf 1116971880478433296) (lf 8781596032871411892274) (lf 86441664369572614550798350)) (node (lf 16980091037) (lf 7896161313535881281566) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356811) (lf 1098966829294845966) (lf 138003676356811) (lf 138003676356811)) (node (lf 68727732084797) (lf 8781451897892126474254) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 128105521160359) (lf 1080973869248479267) (lf 128105521160359) (lf 128105521160359)) (node (lf 7047094345) (lf 9371927868729675431980) (lf 7047094345) (lf 7047094345)) (node (lf 1810593) (lf 11140382753) (lf 1810593) (lf 1810593)) (node (lf 3260681) (lf 16778215444) (lf 3260681) (lf 3260681)))) (node (node (node (lf 25839664226315) (lf 3178821) (lf 909811794372542490) (lf 25839664226315)) (node (lf 64325524299797) (lf 7379454317788934766616) (lf 64325524299797) (lf 64325524299797)) (node (lf 7583965257) (lf 9371873833230728282170) (lf 7583965257) (lf 7583965257)) (node (lf 132507192074417) (lf 1157555961688080488) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118759605141657) (lf 3539313) (lf 134152364916786) (lf 118759605141657)) (node (lf 12416639145) (lf 8043699236229295472668) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164807) (lf 9372026971011221946454) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050661371592886) (lf 9002686725987477143566) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1319065) (lf 1080947480969109528) (lf 1319065) (lf 1319065)) (node (lf 12819292319) (lf 7822239234749645635624) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 111061479538708) (lf 6241820701) (lf 6241820701)) (node (lf 69827243729007) (lf 9076743918260092289038) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 97318390243469) (lf 1117010363385823267) (lf 97318390243469) (lf 97318390243469)) (node (lf 1486237360290627659) (lf 9298077843139431333934) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1908841) (lf 17248436274) (lf 1908841) (lf 1908841)) (node (lf 3195157) (lf 6125012669280108625942) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13892968591) (lf 3342667) (lf 127554355527716) (lf 13892968591)) (node (lf 1098979476296319140) (lf 9298113859841822457880) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 185823237144659) (lf 9298077857433082495048) (lf 185823237144659) (lf 185823237144659)) (node (lf 16309182643) (lf 1157560360539963508) (lf 16309182643) (lf 16309182643))) (node (node (lf 120407194837147) (lf 3539321) (lf 135253487173706) (lf 120407194837147)) (node (lf 67623924949019) (lf 6420241643651337650206) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901705) (lf 725157614727577612) (lf 8120901705) (lf 8120901705)) (node (lf 136905641238713) (lf 7305649321597894688782) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1026919682631073957) (lf 900812289282998307) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1548465) (lf 8855355982071061905448) (lf 1548465) (lf 1548465)) (node (lf 8523604059) (lf 1044923634303172630) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099733975230) (lf 1098960780235292692) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 855780697969049742) (lf 6862891436130552741904) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 59928820162635) (lf 8043618184630142189620) (lf 59928820162635) (lf 59928820162635)) (node (lf 136904835670185) (lf 2105452) (lf 136904835670185) (lf 136904835670185)) (node (lf 3375389) (lf 111060741341206) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 1237135) (lf 3490079) (lf 134150485868566) (lf 1237135)) (node (lf 1071961176664227982) (lf 6346391609265000529936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7315529805) (lf 8855355988668131672116) (lf 7315529805) (lf 7315529805)) (node (lf 1117024664621220008) (lf 16375881844) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 5435957261) (lf 3277139) (lf 137449960325156) (lf 5435957261)) (node (lf 31339772796951) (lf 6420178592157042720796) (lf 31339772796951) (lf 31339772796951)) (node (lf 1089990970954121427) (lf 8855392028460266979400) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 66528305913909) (lf 78074720927756) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 981886983952629915) (lf 3277179) (lf 134154512400466) (lf 981886983952629915)) (node (lf 138001528610995) (lf 6862972508620426952734) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711885015) (lf 17248124940) (lf 16711885015) (lf 16711885015)) (node (lf 9445854496202495295672) (lf 8781388847497343172622) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10846928735012546469922) (lf 900814488306286627) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 2105529) (lf 9150512894450206359592) (lf 2105529) (lf 2105529)) (node (lf 8523604047) (lf 1157555956185153558) (lf 8523604047) (lf 8523604047)) (node (lf 1056893) (lf 945840589646282772) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1812045835) (lf 3440941) (lf 7453223280784909303834) (lf 1812045835)) (node (lf 11879686289) (lf 8043564121643404345360) (lf 11879686289) (lf 11879686289)) (node (lf 61028197556239) (lf 8855337975369133785142) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574767) (lf 945864784204152902) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1243039680132481045) (lf 3514795) (lf 9224317882944665042980) (lf 1243039680132481045)) (node (lf 105015642841255) (lf 6862963500321660567580) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632852) (lf 8855401037858544992332) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461493) (lf 130851279847436) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1302559) (lf 711647908310794256) (lf 137455329034356) (lf 1302559)) (node (lf 8389107757) (lf 8855274911780210950174) (lf 8389107757) (lf 8389107757)) (node (lf 67626072629275) (lf 909805195020738574) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578791611) (lf 127552879132686) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 57727649128487) (lf 1116991671687872547) (lf 57727649128487) (lf 57727649128487)) (node (lf 179226167328839) (lf 8043618180232095678508) (lf 179226167328839) (lf 179226167328839)) (node (lf 1056857) (lf 1157562553523453978) (lf 1056857) (lf 1056857)) (node (lf 3318163) (lf 1071947978161569812) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9887797121271134789642) (lf 3359035) (lf 135250265948186) (lf 9887797121271134789642)) (node (lf 133053122248883) (lf 7526974227183351070744) (lf 133053122248883) (lf 133053122248883)) (node (lf 8781650092566125297862) (lf 7600959380553625829434) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144046262788374702) (lf 1157555959674814538) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 963870386419859607) (lf 3211631) (lf 8560090982201348735014) (lf 963870386419859607)) (node (lf 3825655861) (lf 7527109337371195686940) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 9372062995410194464846) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775538391) (lf 1098956382188765198) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8191075032088930599054) (lf 756688302966595608) (lf 9076707920249398837318) (lf 8191075032088930599054)) (node (lf 8523341883) (lf 9298140884738121613342) (lf 8523341883) (lf 8523341883)) (node (lf 138003407790235) (lf 141297579147284) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329235005) (lf 891790798793261070) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1044931881915957412) (lf 1135019264605519907) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107668906183) (lf 9150404811357684154414) (lf 128107668906183) (lf 128107668906183)) (node (lf 1712289) (lf 1157540564095877158) (lf 1712289) (lf 1712289)) (node (lf 3522827) (lf 1044943972181000212) (lf 3522827) (lf 3522827)))) (node (node (node (lf 25840603750411) (lf 3342661) (lf 9003056027753991962650) (lf 25840603750411)) (node (lf 93091568025198314593222676) (lf 7600842268271616311320) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948559) (lf 9371909862027747311674) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464106941382832) (lf 1157562558757945448) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 32437539397643) (lf 3342709) (lf 127556637229126) (lf 32437539397643)) (node (lf 16711622837) (lf 8043744272225569259548) (lf 16711622837) (lf 16711622837)) (node (lf 8191327264458147414166) (lf 9372026973210245202010) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440393785) (lf 7305604285601620901902) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1351717) (lf 1116978477548199964) (lf 1351717) (lf 1351717)) (node (lf 9371806279240076607646) (lf 7379535391378320605224) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832853197) (lf 17247862804) (lf 14832853197) (lf 14832853197)) (node (lf 115457138711704186634747966) (lf 1107963581578444814) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 34637770711055) (lf 1144046255204073507) (lf 34637770711055) (lf 34637770711055)) (node (lf 120410416455883) (lf 9150548926545760272430) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361844068098120) (lf 13556596769) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3211543) (lf 6567779563046216957974) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1630359) (lf 3260709) (lf 7453286328980669349910) (lf 1630359)) (node (lf 3288719377) (lf 8043492064049366286352) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082829) (lf 9298113875234985246772) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846250187) (lf 17248993398) (lf 16846250187) (lf 16846250187))) (node (node (lf 114908697059469) (lf 3359063) (lf 801730900873592868) (lf 114908697059469)) (node (lf 30239992635415) (lf 7379409283991684235292) (lf 30239992635415) (lf 30239992635415)) (node (lf 133055538446547) (lf 9150548940839411433544) (lf 133055538446547) (lf 133055538446547)) (node (lf 1675405039931916340) (lf 82472767504396) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 15944730714125) (lf 3416479) (lf 130857453863016) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 9371729702649489375262) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368537) (lf 141296773791758) (lf 14564368537) (lf 14564368537)) (node (lf 68727731871803) (lf 91268994875406) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1324087980348203042) (lf 963864884028997667) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 9445588753034933305504) (lf 9150548923247225389096) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070927) (lf 1125988427595989014) (lf 14967070927) (lf 14967070927)) (node (lf 2105597) (lf 747687700647411732) (lf 2105597) (lf 2105597)))) (node (node (node (lf 5033385995) (lf 3506479) (lf 91269800181786) (lf 5033385995)) (node (lf 16174686353) (lf 9371765723749927010320) (lf 16174686353) (lf 16174686353)) (node (lf 100949364644900102929432590) (lf 7896134305132256542774) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648379043718479918) (lf 108862456561734) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 47830836387863) (lf 3228003) (lf 97867675353126) (lf 47830836387863)) (node (lf 135801968418983) (lf 9297933718055750565916) (lf 135801968418983) (lf 135801968418983)) (node (lf 120960776315090) (lf 9150666036628746534988) (lf 120960776315090) (lf 120960776315090)) (node (lf 9298276040563618513076) (lf 675618010907705358) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 34636696870927) (lf 819734300642795536) (lf 8560181060790966075442) (lf 34636696870927)) (node (lf 12685107357) (lf 7600959365160463040542) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139091) (lf 1044923633766301710) (lf 138003542139091) (lf 138003542139091)) (node (lf 9372081034555501134010) (lf 135249460641806) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 7046832169) (lf 1144014369366392867) (lf 7046832169) (lf 7046832169)) (node (lf 14430101703) (lf 7600977387255553949740) (lf 14430101703) (lf 14430101703)) (node (lf 1827033) (lf 1157536165915082788) (lf 1827033) (lf 1827033)) (node (lf 3449251) (lf 13556596756) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112711552966797) (lf 3375425) (lf 801725403315453978) (lf 112711552966797)) (node (lf 31339638579237) (lf 6641539518842936737816) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092566125265038) (lf 9371846811632964010042) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 1044950573076250706) (lf 1974385) (lf 1974385))) (node (node (lf 3825410069) (lf 3342703) (lf 1107976775717978150) (lf 3825410069)) (node (lf 3825639465) (lf 8043618171436002656284) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415315) (lf 9372026969911710318676) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775308983) (lf 6124994650483552600078) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1318945) (lf 819738698689306648) (lf 9224471024023693590598) (lf 1318945)) (node (lf 4228243487) (lf 9372080983420424912926) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029609626) (lf 270356) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 9002920913168100835342) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1417261) (lf 1144027563506122787) (lf 1417261) (lf 1417261)) (node (lf 127557845983430) (lf 9297996778346138517550) (lf 127557845983430) (lf 127557845983430)) (node (lf 1990885) (lf 1157559255793827878) (lf 1990885) (lf 1990885)) (node (lf 3244303) (lf 1126008766681628692) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9961593105863934074890) (lf 3260743) (lf 6567788577942053109796) (lf 9961593105863934074890)) (node (lf 134702859460787) (lf 7822230218754297856024) (lf 134702859460787) (lf 134702859460787)) (node (lf 14027432081) (lf 9371927876426256826426) (lf 14027432081) (lf 14027432081)) (node (lf 16443662547) (lf 135250735710316) (lf 16443662547) (lf 16443662547))) (node (node (lf 50029859659787) (lf 3309943) (lf 135253218738246) (lf 50029859659787)) (node (lf 1531963) (lf 9371927859933582409756) (lf 1531963) (lf 1531963)) (node (lf 9076798001593970114710) (lf 9372081028500401651824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554793) (lf 8781343811501069385742) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1315079681179164706) (lf 954849988058570782) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 96718788214909369626001440) (lf 7527172394363048755240) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 1157516373765963798) (lf 16980353237) (lf 16980353237)) (node (lf 140204578889967) (lf 9224470993237368012814) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 11142328850567662002190) (lf 6198790635077291409424) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1053962173398221003) (lf 9298239972726016966702) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 132506789388489) (lf 14093533217) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408153) (lf 8781388851895389683734) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 4899151889) (lf 3211559) (lf 8560235088593331830806) (lf 4899151889)) (node (lf 7583703085) (lf 7600815242275805528080) (lf 7583703085) (lf 7583703085)) (node (lf 990906280989769868) (lf 9298239976024551850036) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129722466349) (lf 1044932978742722610) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 936845490254913678) (lf 3391835) (lf 9224263839749136498724) (lf 936845490254913678)) (node (lf 65424633159703) (lf 7895918118056491204636) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852433491) (lf 9298239987019668127816) (lf 7852433491) (lf 7852433491)) (node (lf 139104664576181) (lf 91268860657676) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 85837127663781805736280084) (lf 3359103) (lf 15972810860) (lf 85837127663781805736280084)) (node (lf 4094124085) (lf 6863008537417445982238) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 747686058359308302) (lf 1794139) (lf 1794139)) (node (lf 1702428837122097210) (lf 747675610717143054) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 12282355879) (lf 900815587817930787) (lf 12282355879) (lf 12282355879)) (node (lf 21743894600) (lf 9372062974519473537064) (lf 21743894600) (lf 21743894600)) (node (lf 17114587351) (lf 1157516374034399258) (lf 17114587351) (lf 17114587351)) (node (lf 3187075) (lf 1044925280483049492) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42332338626571) (lf 3309875) (lf 97866870046746) (lf 42332338626571)) (node (lf 1378131176279400482) (lf 9150485859658302554128) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 131405666967751) (lf 9371900852629469298742) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192090799) (lf 1098987171535028294) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1252047977422454807) (lf 3178857) (lf 127554489745446) (lf 1252047977422454807)) (node (lf 135801968320663) (lf 8043564128240474112028) (lf 135801968320663) (lf 135801968320663)) (node (lf 134155184308437) (lf 9372062994310682837068) (lf 134155184308437) (lf 134155184308437)) (node (lf 9298276040562678857908) (lf 9529622542) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 52228882882575) (lf 954842291477176336) (lf 9076707909254282559538) (lf 52228882882575)) (node (lf 16980091061) (lf 9298077834343338311710) (lf 16980091061) (lf 16980091061)) (node (lf 122610245066955) (lf 141296774512654) (lf 122610245066955) (lf 122610245066955)) (node (lf 9372076526007534436538) (lf 7748434229762512535566) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 101716168335525) (lf 927851479636181027) (lf 101716168335525) (lf 101716168335525)) (node (lf 7047028807) (lf 9298086849239174463532) (lf 7047028807) (lf 7047028807)) (node (lf 1810649) (lf 1157559255659610148) (lf 1810649) (lf 1810649)) (node (lf 3383707) (lf 15972810772) (lf 3383707) (lf 3383707)))) (node (node (node (lf 112161730035853) (lf 3506497) (lf 8781541976481743814682) (lf 112161730035853)) (node (lf 64324987412517) (lf 8043492068447412797464) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965263) (lf 8043708259921224646714) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991730552880) (lf 1157560358258262098) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 118757994471574) (lf 3457393) (lf 127555295051826) (lf 118757994471574)) (node (lf 8120639529) (lf 9371783744745506291740) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631495) (lf 9371927891819419615318) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050661371822294) (lf 7748308128972945932302) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 270353) (lf 954846689523687448) (lf 1071984262045859944) (lf 270353)) (node (lf 12819325087) (lf 7822230227550390878248) (lf 12819325087) (lf 12819325087)) (node (lf 6241869853) (lf 97867339808788) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606779068) (lf 945833994321805326) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 59927477723149) (lf 1135023662652096547) (lf 59927477723149) (lf 59927477723149)) (node (lf 43435877294091) (lf 9150485876150976970798) (lf 43435877294091) (lf 43435877294091)) (node (lf 15638241445) (lf 11945787425) (lf 15638241445) (lf 15638241445)) (node (lf 3490065) (lf 1071984262045827092) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13892722831) (lf 3195211) (lf 108862657576996) (lf 13892722831)) (node (lf 846777897163571364) (lf 9298077831044803428376) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1728595) (lf 9298276008120105762874) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 1157560360137310318) (lf 16577880243) (lf 16577880243))) (node (node (lf 10404369013426366930954) (lf 3449251) (lf 13556875338) (lf 10404369013426366930954)) (node (lf 34638576115739) (lf 7379454321087469649950) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973401625) (lf 17247862817) (lf 5973401625) (lf 5973401625)) (node (lf 136905775456441) (lf 6125057700878335901710) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 125906229469349) (lf 1144001175226703902) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564833) (lf 8855337967672552390696) (lf 1564833) (lf 1564833)) (node (lf 16980353181) (lf 891801246972297238) (lf 16980353181) (lf 16980353181)) (node (lf 140204310388927) (lf 10066509844) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 131403519221903) (lf 5829873768000938803216) (lf 131403519221903) (lf 131403519221903)) (node (lf 128657491869899) (lf 7822239241346715402292) (lf 128657491869899) (lf 128657491869899)) (node (lf 136905372803273) (lf 15570575464) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195163) (lf 9076545764274534137878) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 145140366901264) (lf 3326247) (lf 9076843001849941131286) (lf 145140366901264)) (node (lf 11879702697) (lf 7379472327789397770256) (lf 11879702697) (lf 11879702697)) (node (lf 61028331806791) (lf 8043618185729653817398) (lf 61028331806791) (lf 61028331806791)) (node (lf 1639371844329504812) (lf 1157560356110778418) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 46732801155093) (lf 3408225) (lf 9002920925262728740900) (lf 46732801155093)) (node (lf 101717107957927) (lf 9297870667660967264284) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385237) (lf 9372081006510169096264) (lf 5973385237) (lf 5973385237)) (node (lf 136905641205973) (lf 111060070252556) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 121506572230797) (lf 3473791) (lf 134156391448686) (lf 121506572230797)) (node (lf 4094074925) (lf 9371765731446508404766) (lf 4094074925) (lf 4094074925)) (node (lf 67626341195803) (lf 17248141326) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067032763) (lf 97866064740366) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 31338833174565) (lf 1116988373152940067) (lf 31338833174565) (lf 31338833174565)) (node (lf 1468220762757857351) (lf 9297942734051098345516) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587295) (lf 891801247240732698) (lf 17114587295) (lf 17114587295)) (node (lf 3252619) (lf 801731996492808212) (lf 3252619) (lf 3252619)))) (node (node (node (lf 42334217707533) (lf 3522869) (lf 127553684439066) (lf 42334217707533)) (node (lf 133602945179827) (lf 9372026932528314974224) (lf 133602945179827) (lf 133602945179827)) (node (lf 131406606491851) (lf 9298276005921082507318) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203773485263) (lf 945866983227408458) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 118209782161559) (lf 3178861) (lf 135251071254566) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 6863008536317934354460) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641470487) (lf 8855419053356566134862) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528440148023) (lf 945833992576466958) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 86441664369572614550765582) (lf 1134986279256350736) (lf 1044932977333436466) (lf 86441664369572614550765582)) (node (lf 1564735) (lf 8043735266125826129950) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 1107974028549603342) (lf 122610245001371) (lf 122610245001371)) (node (lf 68727732019293) (lf 9002812826777043746830) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 128104984289445) (lf 1117002666804314147) (lf 128104984289445) (lf 128104984289445)) (node (lf 663625) (lf 9372026947921477763116) (lf 663625) (lf 663625)) (node (lf 1777873) (lf 11141390374) (lf 1777873) (lf 1777873)) (node (lf 3293449) (lf 891810587452260372) (lf 3293449) (lf 3293449)))) (node (node (node (lf 43431850270731) (lf 3195205) (lf 8560235090792355086362) (lf 43431850270731)) (node (lf 64324987297813) (lf 7600815246673852039192) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436416017) (lf 7896161328929044070458) (lf 5436416017) (lf 5436416017)) (node (lf 132507191877809) (lf 1157559260223012968) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 3178869) (lf 135251876560946) (lf 1269787)) (node (lf 12416639129) (lf 9371864809538799108124) (lf 12416639129) (lf 12416639129)) (node (lf 118211661586583) (lf 9298276023513268551766) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050111280234678) (lf 9076473702282449567758) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1319057) (lf 1116976278524944408) (lf 1319057) (lf 1319057)) (node (lf 17114325175) (lf 7896026211044618059816) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 141300800765972) (lf 8389369933) (lf 8389369933)) (node (lf 69827243663455) (lf 8781695092272004923406) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 103915460010125) (lf 1135024762163740707) (lf 103915460010125) (lf 103915460010125)) (node (lf 12175256455500821782538) (lf 9371864819434403758126) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 66528037642313) (lf 13288128545) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277077) (lf 84672461881366) (lf 3277077) (lf 3277077)))) (node (node (node (lf 113811198828687) (lf 3359055) (lf 11006738468) (lf 113811198828687)) (node (lf 1098981675319574692) (lf 9372026936926361485336) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 185823505580115) (lf 9371864833728054919240) (lf 185823505580115) (lf 185823505580115)) (node (lf 9224480056519836713138) (lf 1126034058066739316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 120409073885339) (lf 3187075) (lf 137452510462026) (lf 120409073885339)) (node (lf 11585104751533025091610) (lf 6862963501421172195358) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973286937) (lf 141296639574028) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812360920) (lf 7453223274187839537166) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 125355869667493) (lf 954855485616750627) (lf 125355869667493) (lf 125355869667493)) (node (lf 1548449) (lf 9298077839840896450600) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 1157552657650221078) (lf 6376087583) (lf 6376087583)) (node (lf 9445881521099197104318) (lf 738675003700232212) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1071961176731410598) (lf 7379400270195359711248) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7315497035) (lf 8855274923874838855732) (lf 7315497035) (lf 7315497035)) (node (lf 1117024664621449416) (lf 15972810785) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3391773) (lf 115458787917846) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 1368207) (lf 3178789) (lf 135249997512726) (lf 1368207)) (node (lf 1450033) (lf 6862900443329807499280) (lf 1450033) (lf 1450033)) (node (lf 5436448781) (lf 9298077846437966217268) (lf 5436448781) (lf 5436448781)) (node (lf 9150666052578913616040) (lf 17248977012) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5436219409) (lf 3293523) (lf 7305712384087305895972) (lf 5436219409)) (node (lf 31339772698647) (lf 6641539521041959993372) (lf 31339772698647) (lf 31339772698647)) (node (lf 119861130461395) (lf 9150539933640156676168) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727329169461) (lf 7305550241306580729868) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119859250954395) (lf 3309947) (lf 135254024044626) (lf 119859250954395)) (node (lf 138001260109979) (lf 7379481342685233922078) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564384921) (lf 891801246301208588) (lf 14564384921) (lf 14564384921)) (node (lf 2056315) (lf 9002749776382260445198) (lf 2056315) (lf 2056315))) (node (node (lf 10846928735012546469922) (lf 918828887084204067) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1450145) (lf 9150539916047970631720) (lf 1450145) (lf 1450145)) (node (lf 6375989279) (lf 1098966829831716886) (lf 6375989279) (lf 6375989279)) (node (lf 1056889) (lf 1044919782924828692) (lf 1056889) (lf 1056889)))) (node (node (node (lf 5033271307) (lf 3457325) (lf 7748371185964799000602) (lf 5033271307)) (node (lf 16174686381) (lf 7822230214356251344912) (lf 16174686381) (lf 16174686381)) (node (lf 61029271330887) (lf 9150485880549023481910) (lf 61029271330887) (lf 61029271330887)) (node (lf 62129856700463) (lf 1157540566243360838) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1243039680132513813) (lf 3539297) (lf 1107975676206350372) (lf 1243039680132513813)) (node (lf 105015642841239) (lf 7379472334386467536924) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704738771155) (lf 9298122895628379537484) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664330421) (lf 134149814779916) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 17044242358287) (lf 756683904920084496) (lf 137455463252086) (lf 17044242358287)) (node (lf 8389107741) (lf 9150422816960100646942) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357961290) (lf 909805198712061966) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204578660539) (lf 9530343438) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 57728185999399) (lf 954863182198259747) (lf 57728185999399) (lf 57728185999399)) (node (lf 118211393167559) (lf 8855274919476792344620) (lf 118211393167559) (lf 118211393167559)) (node (lf 729121) (lf 11007172644) (lf 729121) (lf 729121)) (node (lf 3326211) (lf 1098969576328445972) (lf 3326211) (lf 3326211)))) (node (node (node (lf 95118293082253) (lf 3391803) (lf 137449289236506) (lf 95118293082253)) (node (lf 133053390684339) (lf 8043483061248158040088) (lf 133053390684339) (lf 133053390684339)) (node (lf 8191291231262545068174) (lf 8043681238323460374586) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080995317913600174) (lf 1157559258209747018) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1677910037) (lf 3244399) (lf 9002902911963730853926) (lf 1677910037)) (node (lf 3825655849) (lf 7600896313666168111132) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151126) (lf 9372081009808703979598) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775538359) (lf 1107963581577723918) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8191210140627843104918) (lf 774702701744513048) (lf 1071965570348187718) (lf 8191210140627843104918)) (node (lf 4228309039) (lf 9371927861033094037534) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029675210) (lf 90170758299668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419772) (lf 9002902898769591320590) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1044936279962468516) (lf 963883575726948387) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1044953874766045382) (lf 7600896323561772761134) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9445732885817342951584) (lf 1157552658723962918) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3178765) (lf 108858899480596) (lf 3178765) (lf 3178765)))) (node (node (node (lf 43432789794827) (lf 3162439) (lf 9076843004048964386842) (lf 43432789794827)) (node (lf 101716973740197) (lf 7822203197156533583896) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448465) (lf 8855419042361449857082) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011328954544) (lf 130852689133676) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 50029725442059) (lf 3211639) (lf 13288439878) (lf 50029725442059)) (node (lf 16711622825) (lf 8855419025868775440412) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571222) (lf 9298276025712291807322) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950812216) (lf 7453178238191565750286) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29140078370853) (lf 783713199668355102) (lf 29140078370853) (lf 29140078370853)) (node (lf 516153) (lf 8043618178033072422952) (lf 516153) (lf 516153)) (node (lf 16980353243) (lf 130852689133588) (lf 16980353243) (lf 16980353243)) (node (lf 115457138711704186634616894) (lf 1125977980356362254) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 61026049777679) (lf 1135043453861691427) (lf 61026049777679) (lf 61026049777679)) (node (lf 129206509478091) (lf 9371909855430677545006) (lf 129206509478091) (lf 129206509478091)) (node (lf 1621361844068098088) (lf 13557309514) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3277079) (lf 7305649325995941199894) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1630375) (lf 3309861) (lf 7748434234160559046678) (lf 1630375)) (node (lf 7583703087) (lf 6346436645261274316816) (lf 7583703087) (lf 7583703087)) (node (lf 121509793849485) (lf 9371900851529957670964) (lf 121509793849485) (lf 121509793849485)) (node (lf 137454927306954) (lf 16778535034) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 114910844559501) (lf 3424599) (lf 8781451909986754379812) (lf 114910844559501)) (node (lf 65424633258023) (lf 7526983236581629083676) (lf 65424633258023) (lf 65424633258023)) (node (lf 1744981) (lf 8855419050058031251528) (lf 1744981) (lf 1744981)) (node (lf 1675407238955171892) (lf 84671790792716) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 33537051025429) (lf 3473789) (lf 134155988795496) (lf 33537051025429)) (node (lf 1126004373065261210) (lf 7822230222052832739358) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885001) (lf 1157507577135939598) (lf 16711885001) (lf 16711885001)) (node (lf 69827243499579) (lf 7305658328797149446158) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 100617059377319) (lf 1080958476085461027) (lf 100617059377319) (lf 100617059377319)) (node (lf 5704884297) (lf 8855419032465845207080) (lf 5704884297) (lf 5704884297)) (node (lf 17114587355) (lf 1157562553255018518) (lf 17114587355) (lf 17114587355)) (node (lf 2105593) (lf 11006148628) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9814001127880497659915) (lf 3162419) (lf 6567788572444494970906) (lf 9814001127880497659915)) (node (lf 8855234388183685070992) (lf 8043618164838932889616) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 114912858300615) (lf 8855364996966898057270) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648386740299874350) (lf 141300532609094) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 47832447000599) (lf 3260771) (lf 108862791794726) (lf 47832447000599)) (node (lf 135801968418967) (lf 6715398554930970476572) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269854716114) (lf 9298239989218691383372) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9298276040563618382004) (lf 693632409685622798) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 52228882915343) (lf 900799095143424016) (lf 8560199075189475590194) (lf 52228882915343)) (node (lf 16980091067) (lf 8043681222930297585694) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439131) (lf 1157552657113350158) (lf 121510733439131) (lf 121510733439131)) (node (lf 9372081034555501002938) (lf 137448483930126) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 7046897705) (lf 1116994970222805027) (lf 7046897705) (lf 7046897705)) (node (lf 117661570236615) (lf 9150503889449974857772) (lf 117661570236615) (lf 117661570236615)) (node (lf 1827025) (lf 1157540563961659428) (lf 1827025) (lf 1827025)) (node (lf 3482023) (lf 14093533204) (lf 3482023) (lf 3482023)))) (node (node (node (lf 94568470151309) (lf 3408193) (lf 9002812833374113513498) (lf 94568470151309)) (node (lf 33538661834789) (lf 6862900447727854010392) (lf 33538661834789) (lf 33538661834789)) (node (lf 8781650092016033906830) (lf 8043699252721969889338) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 1157552661676752978) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5972893717) (lf 3375473) (lf 108863597101106) (lf 5972893717)) (node (lf 3825639449) (lf 8855274910680699322396) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748119) (lf 9298276022413756923988) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310421719) (lf 82472901722126) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 270367) (lf 837753097467224088) (lf 9003056054142271029322) (lf 270367)) (node (lf 8523341855) (lf 7379481348182792060968) (lf 8523341855) (lf 8523341855)) (node (lf 6241869909) (lf 1318932) (lf 6241869909) (lf 6241869909)) (node (lf 1153060609606975708) (lf 9076707889463073259534) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 59926672416805) (lf 963886874261880867) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874766045382) (lf 9371783754641110941742) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1990891) (lf 1157560355305472038) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 1098989367538040852) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9961593105864873598986) (lf 3293511) (lf 7453232293481722200100) (lf 9961593105864873598986)) (node (lf 134702322573477) (lf 7896017195049270280216) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174948553) (lf 9150666026733141884986) (lf 16174948553) (lf 16174948553)) (node (lf 16443662515) (lf 141303753916524) (lf 16443662515) (lf 16443662515))) (node (node (lf 50031738740763) (lf 3375481) (lf 137452242026566) (lf 50031738740763)) (node (lf 33539064487963) (lf 9372026939125384740892) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973401685) (lf 9372081032898448162936) (lf 5973401685) (lf 5973401685)) (node (lf 136905775554777) (lf 9002704740385986658318) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1315079681447600162) (lf 963857187447529502) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1564861) (lf 7600959370658021179432) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 10805755926) (lf 14832803997) (lf 14832803997)) (node (lf 140204578889919) (lf 9224480000436622770190) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 91277957943850287122137102) (lf 6420151563962208682000) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119860593524939) (lf 9372026949020989390894) (lf 119860593524939) (lf 119860593524939)) (node (lf 136904835899593) (lf 14094180434) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424537) (lf 9076536757075279380502) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 4899282961) (lf 3227943) (lf 9002956946363166375958) (lf 4899282961)) (node (lf 3288670225) (lf 7895963147455695224848) (lf 3288670225) (lf 3288670225)) (node (lf 120960239378572) (lf 9372026952319524274228) (lf 120960239378572) (lf 120960239378572)) (node (lf 68726792233005) (lf 1157552659529269298) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 936845490254913676) (lf 3490139) (lf 7748542328248197529636) (lf 936845490254913676)) (node (lf 93696104730989123407855654) (lf 8043492070646436053020) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5704933397) (lf 9372026963314640552008) (lf 5704933397) (lf 5704933397)) (node (lf 139104933028069) (lf 7453232280287582666764) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85837127663781805736280076) (lf 3383707) (lf 16375513196) (lf 85837127663781805736280076)) (node (lf 4094124077) (lf 7896026205547059920926) (lf 4094124077) (lf 4094124077)) (node (lf 67626206978075) (lf 1157516373229092878) (lf 67626206978075) (lf 67626206978075)) (node (lf 1702429936633724986) (lf 9002758783581515202574) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 100067236446375) (lf 927837185984806947) (lf 100067236446375) (lf 100067236446375)) (node (lf 21743960136) (lf 9372080988917983051816) (lf 21743960136) (lf 21743960136)) (node (lf 14967038111) (lf 10805788698) (lf 14967038111) (lf 14967038111)) (node (lf 3195139) (lf 1098968476816801812) (lf 3195139) (lf 3195139)))) (node (node (node (lf 42334217674763) (lf 3326259) (lf 108861986488346) (lf 42334217674763)) (node (lf 1378133375302656034) (lf 7600977371862391160848) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 122609439695047) (lf 9371909859828724056118) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203907735759) (lf 1107994370789785670) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1252047979033067543) (lf 3211625) (lf 11140956198) (lf 1252047979033067543)) (node (lf 7010591510958326464662) (lf 6862999529118679597084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 9372081008709192351820) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 801718802353127438) (lf 2023543) (lf 2023543))) (node (node (lf 86441664234464075638292494) (lf 963849490866135056) (lf 8560235103986494619698) (lf 86441664234464075638292494)) (node (lf 12684992669) (lf 9371864810638310735902) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356819) (lf 1071945231530573838) (lf 138003676356819) (lf 138003676356819)) (node (lf 2072701) (lf 8560090969007209201678) (lf 2072701) (lf 2072701))) (node (node (lf 128104447402149) (lf 954873077803057187) (lf 128104447402149) (lf 128104447402149)) (node (lf 598087) (lf 9371873825534146887724) (lf 598087) (lf 598087)) (node (lf 1810641) (lf 1157560355171254308) (lf 1810641) (lf 1810641)) (node (lf 3178761) (lf 16375513108) (lf 3178761) (lf 3178761)))) (node (node (node (lf 918828892453732493) (lf 3522881) (lf 9002902905366661087258) (lf 918828892453732493)) (node (lf 64324987412501) (lf 6420223625954293252120) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436465169) (lf 8855364999165921312826) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279994892218925104) (lf 1157562557281550418) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 972878685320454294) (lf 3482023) (lf 11946262578) (lf 972878685320454294)) (node (lf 8120639513) (lf 7527172387765978988572) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068499) (lf 9150666042126304673878) (lf 135804653068499) (lf 135804653068499)) (node (lf 1144050661371822262) (lf 8559964868217642598414) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1319071) (lf 963853888912646168) (lf 1099009158747635820) (lf 1319071)) (node (lf 17114325179) (lf 7379517376979811090472) (lf 17114325179) (lf 17114325179)) (node (lf 6241820749) (lf 108862456250388) (lf 6241820749) (lf 6241820749)) (node (lf 1153060609204125884) (lf 8781596013080202592270) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 11068532865974057410572) (lf 1144030862041055267) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 50032947060747) (lf 7600977388355065577518) (lf 50032947060747) (lf 50032947060747)) (node (lf 16443547813) (lf 11946696754) (lf 16443547813) (lf 16443547813)) (node (lf 3522833) (lf 1108013059601661972) (lf 3522833) (lf 3522833)))) (node (node (node (lf 113811198713999) (lf 3244363) (lf 111061680865316) (lf 113811198713999)) (node (lf 9002857885867424759972) (lf 9371864807339775852568) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 50033618231379) (lf 8855355999663247949896) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 1126030759531855982) (lf 16846315731) (lf 16846315731))) (node (node (lf 10404369013426501148682) (lf 3473785) (lf 130855440597066) (lf 10404369013426501148682)) (node (lf 67624193450035) (lf 7895963155152276619294) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901717) (lf 141303619682337) (lf 8120901717) (lf 8120901717)) (node (lf 136905775325369) (lf 90169483231246) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 125906229502117) (lf 774711497837576227) (lf 125906229502117) (lf 125906229502117)) (node (lf 2105535) (lf 9298059825442386935848) (lf 2105535) (lf 2105535)) (node (lf 6376087639) (lf 1157533965952270358) (lf 6376087639) (lf 6376087639)) (node (lf 9445881521099734106334) (lf 945838390622994452) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 131404458746023) (lf 6198808649475800924176) (lf 131404458746023) (lf 131404458746023)) (node (lf 1679437) (lf 9371765743541136310324) (lf 1679437) (lf 1679437)) (node (lf 136905372803241) (lf 17248878696) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244315) (lf 97866601611286) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 145140367032336) (lf 3375401) (lf 9224480004834669281302) (lf 145140367032336)) (node (lf 11879702673) (lf 7600833256674315042832) (lf 11879702673) (lf 11879702673)) (node (lf 44535523106831) (lf 8855274924974350483510) (lf 44535523106831) (lf 44535523106831)) (node (lf 1639378441399271468) (lf 1157562555134066738) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 46732801187861) (lf 3440993) (lf 9224281854147646013476) (lf 46732801187861)) (node (lf 101717107957911) (lf 9371657643955939688476) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852499029) (lf 8855365009061525962828) (lf 7852499029) (lf 7852499029)) (node (lf 136905641205941) (lf 115458116829196) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 121508719730829) (lf 3506559) (lf 135255903092846) (lf 121508719730829)) (node (lf 4094074909) (lf 7600896314765679738910) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694859) (lf 801718802353233934) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578857179) (lf 108861181181966) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 2751782949) (lf 1144009971319816227) (lf 2751782949) (lf 2751782949)) (node (lf 1468220762757857351) (lf 9371729710346070769708) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778333) (lf 1044923634571608090) (lf 778333) (lf 778333)) (node (lf 3260675) (lf 891803990382395412) (lf 3260675) (lf 3260675)))) (node (node (node (lf 42334217805837) (lf 3359031) (lf 10335649818) (lf 42334217805837)) (node (lf 133603213615283) (lf 9372080975723843518480) (lf 133603213615283) (lf 133603213615283)) (node (lf 122609439694991) (lf 9372062982216054931510) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773485231) (lf 1157552661139882058) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12282224791) (lf 3195245) (lf 137450094542886) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 8043600157037493141532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003847) (lf 9150666037728258162766) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975031351) (lf 1044913185855012878) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 87421577519247) (lf 1143993478645309456) (lf 8781695112063214223410) (lf 87421577519247)) (node (lf 4228341815) (lf 8043744273325080887326) (lf 4228341815) (lf 4228341815)) (node (lf 138003407855819) (lf 1157560353694859278) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732019261) (lf 9224173755661961019406) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 128105521160357) (lf 1135017065582231587) (lf 128105521160357) (lf 128105521160357)) (node (lf 729161) (lf 9372080991117006307372) (lf 729161) (lf 729161)) (node (lf 2105561) (lf 11141128230) (lf 2105561) (lf 2105561)) (node (lf 3326217) (lf 909824986230177812) (lf 3326217) (lf 3326217)))) (node (node (node (lf 25840603766799) (lf 3227973) (lf 945840591391571994) (lf 25840603766799)) (node (lf 93089501971846011145191444) (lf 7895963151853741735960) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7583965201) (lf 8043735281518988918842) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731804368) (lf 1108013062487457896) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 17044376608779) (lf 3228021) (lf 137450899849266) (lf 17044376608779)) (node (lf 16711622839) (lf 8043708243428550230044) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164759) (lf 9372081014206750490710) (lf 135804116164759) (lf 135804116164759)) (node (lf 2039929) (lf 9224047654872394416142) (lf 2039929) (lf 2039929))) (node (node (lf 303139) (lf 1134990677302861848) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 8855256902879259574312) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 141301337702420) (lf 6241755165) (lf 6241755165)) (node (lf 69827243663423) (lf 9076842997451894620174) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 103365905588388) (lf 1144031961552699427) (lf 103365905588388) (lf 103365905588388)) (node (lf 1486230763086635018) (lf 8043708253324154880046) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 66528037642281) (lf 13288874054) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293461) (lf 7748326147769501958166) (lf 3293461) (lf 3293461)))) (node (node (node (lf 927837191354318991) (lf 3162451) (lf 130852890460196) (lf 927837191354318991)) (node (lf 1098981675520925860) (lf 9372080980121890029592) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 185823505596499) (lf 8855365006862502707272) (lf 185823505596499) (lf 185823505596499)) (node (lf 2007157) (lf 1157562559563251828) (lf 2007157) (lf 2007157))) (node (node (lf 120409073901723) (lf 3195259) (lf 127557442535506) (lf 120409073901723)) (node (lf 103916399648923) (lf 7527046288075924013086) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901657) (lf 1157507577001721868) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812360888) (lf 7748371179367729233934) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 125356406538405) (lf 1080956277062172707) (lf 125356406538405) (lf 125356406538405)) (node (lf 2105533) (lf 9371864816135868874792) (lf 2105533) (lf 2105533)) (node (lf 6376054863) (lf 88520753250326) (lf 6376054863) (lf 6376054863)) (node (lf 9445881518900173848766) (lf 10334978068) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1071953480082833550) (lf 7600761199080276983824) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5167996941) (lf 7527172400960118521908) (lf 5167996941) (lf 5167996941)) (node (lf 1117024664621449384) (lf 15973228654) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3440925) (lf 127553416003606) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p38004 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30cc0318184a4ef1e2c3c78c3f0f1a31042df85b90cfe1a0425a8c34a4a31e2c3c88c3b0f1a31042e185bf0b72184c9428ba324ea28b420b83d1006201342ed8ac124a230d493b927f022d49de3c5878f187e16fc1c5838509fe49da08bc78d0f16310419385610f2230ec22f821902aa1e3c61f87810716045a928c78d0f16310419385610f2230ec22f821902aa1e3c61f878107161a0427b81178dd623c447987ab0f5a1ff43e8889f022e02242d480dd025e01649288b1ca513170c2df8389070a48a2943c00f03914a163c5878f187e16fc1c5838525070b5c93b5281a31e219a93fc67f096949f6478927b921a242a93cd275145a004c93bc0db14e149d62e1838b0712012c04b439187222194408816ea4e7203c431c89910c549c62fe8e5ca4df19b42e847f38f661fca936c39524d7172442d926991fa22a2933c5bf07160e1406d52658cf20c1c12452638b9a0922930c02b07bd46762eb866f2339221623f879f80062214464879ea4bf0c1c08051ed90261ede47e87b6831b473c0c6481d903a47b41d1525d87120ddc007800903f5496e1c48377001600140fd525984ba05ba92bc78b0b32171a556c22302e20702552caa506360c5c5564aa5954a0c945695255a4622142929c469079148e62d8878b247149461bb85b10291493e33a82b6a49b0564090524b8b521d9c48a889aa493056419683510719292e03180611495491e10d81e08ccf1e442378666a48b06440e052438ce20aea920c7910ccd29961f2844694a3294402f8a64a47f213c1b6523d8c9e18b2596c487091219dc2a64b07965a018c0308b06965b2cb402f8bd0a14b42941b6523b8db61b5c33983ab09c948e6223844d0c16191291bc675048d48d633886d4a4671ecc45352318f5a23ca917c90d104548b60c881fa9117243444548a38f62228c2d4522b87520042852c84d122b245c48a47f58fea1f9648087e4a13f4294290909ea453072400783cea44f03dc44187f791d21fda912c305054a19e412452238bf61c12910c60d0821487e0ad92130b7e0e323ffc11904ca1ffc41dc8f51075487633885d09a9705c4198827681a7056c069414382ae050a6a4cd491a960e3290dcddb1bae0e3290ccdbd1b820e328c3d1870fc9354e6a78d530719485e33c85d0a42b056c28880d8a427056c06c521182ae0d540a14815a30e2052907c8771105483640b87cd91d21f32905c76d0db9211648b8844a41318242e8476b8f061daa903c7890caa0db446a88d710a548163c287890c35480e48688d0a403220c8ffc8e9120547f62eb85d0a3f719d42e8488d922e223243ec91710f922f647e88bca3f31e5445e8618a3ef473c0c448ab915617228fac8190fcf23243f351f38f221e343c58cc70c4a33025b5c78d173a2f6a5b4c1e71a392d963c8878f16d62d942ee8b68a37719cc8dd486f913221ba8f8d1ab1025335e3c8878f19ad1ea63d4881ca3df20741d291ed8f5221c28f5c12701ee01bc3fa87cb92021f2a419c1610f221e3c2fe85ff076206641d0818910de226440d47a190661e848f4c79f000530e63c8878f0bc2178c61c4cd78bc2178c66b51e78f221e2c32151e5874a478e23f91e190d2461e480888090ef23a443b48af8f1a1e2c1bf8377230e22bc398872b0cf20c228d8c02523330e648b1c85b0f2a1e4e3c98002987b05848d848afa33222bc61e48118f522042457cdf322c614540b085c9115e1e84442847d23bf125470351638b9a14540b085d30bae36a48b191dd8f1e1e342e488a9115e1e543d08807110a05b423e824b091e1aba61ecc3d230e174433c8ddaa3b7463c43f517f800645fc0b747d991fa1f628ecc025021a03d28e1c1612385475e44c8886a3ab1a148e851cda39a17228e9c68723a3172423e91cd915e472e4648884987b46648e5866b0ce237cc70391cd030608c41bb83850572058428a8c3d0f4246ba61ec78f0f1a20cc4428235187a11f28e7c5c9102a240445551cd851e38328e5c231230e1e343c5837f06ee4726184872ca38f11fc11c91c5910e226441a51c383ce06328e0c4951cf5466629f9198a37f06840c551bd82c20a3c8d0c5c9234208e28ddc78f0f160e141bb86d50dae137c15b4c3d8d0a1a1c61e51b9821a029a8dbd167106146d611a88310f3220540c551b3851a362a8d8c28f047146be45785c8a35b20bc8d5c8fd100d46a68d391a10b91469e12a82368f8f23f43e351a5a2d621da8d1c2570b9208dc8d0c8af233f23244194bf18d7e2fc2662c6bd198946763c7878d04de1ab28c5d19507c52e763c8878d23162e7243cc89910f1466628a81612331466e1fe83e0a333366c6f58dfb005a465e1fe879d87c221dc3ce879b8f36000a8cad17510ed464e8bb8874a32321cc8c7c8fd10b546363c7878b09b61b528c5c7910f1a185430b8beca31306348bdd17b10292e765ce86111735461e3068deb230a366a3d2c5c911621e8e3d287a300054616016918382c246062e488b10f4a1e8c0b08002a2ff201c47e8792808b0434022517d874a21a48bdc7990f2f1e5c0015179915645de4808868a2d345a46f151758f3a45ce45685c8a2e31b5415784e4a2df173c8b6c4dd091945ae47488aca2d310846f55167920220528b2c1611b81458e6fb81a11b5145860b0818ca2bf058c11a515d8b8616fc8adc3a7078d) (ReplayFast.packedGroup 6 0x48b25bcc7910f161e3c2d8838b07120e141bb800d0012003c0a581c903822d2c2ea8b790bfa336c1d480ad198601846874bbd8f161e4451e926714fa004c5c947458b8616fc1c4838503920f3c3a24bb18f221e2c2df85b1070a0ddc27582bf16ff336c057811696f31e443c585c307160e241d580951087325c00a8a3c8f6723ec14d87b3108520fe48b883e966f0e2c1c285bf01ad1fc645287f0909f0c9c08c48238f221e2c41185dd109d208e3c8878b1046325a450c5a901121ebc45047ef95ba226a3e9c7ef11ea227a3d7c7af0fa502ee2df838501752b7648b8802817702ec90948e79202239a53bc2fb234128e60af81631b5508d60b1878f0f1a1e2c33486d50dae1ab425b8281049611ec8e28234945b175c35648d58f1e1e2c1c28377056e0ae433484e10da91f5e0b091b48e9b0f043a646578f221e343c586570fae33b2468c0971479213e2f18b929073175c0bf482787fa3922411c5df16f120863c6878b0b8616fc1e8801519391ffe27286d48fdb1e3c3c6878b19de1af466f47d78c2a2efa3e7cbf30c4e331a32bc7910f16195a3d6c389070a0dfc1bb800b243d1d361db8e2a8e8b1e443c58a7d1726006464b46b59c3a46cc6e746578c22185c5de41338f221e3c2e185bf079217f207cc0f90f161e44658878d196e04cc30986b51761167e2e1838b07120e1446881c0826f0ad436d4135873249cc0b64133826a002c0038132826b03e46d9878b07120e142cf4133826e176c3c8878b1962170c1c4838b012a28e410c878108be195c46a87af1142214c46987ad11e634d467a878f196a1e3465b85b1070a0dfc1bb8d81243e052c53b8b3709fe0b5c09a81330dd616a43a2836c8b3f07046e4819f16fd0e763d987d6826f03e435a80f90f161e3c65a878d196e1e446588389070a2ec43098e590bbe072c5bf40f98f161e3c65a878d196e1e4465880f916fe177c09b8bb102fa184c2ea8e5884c30e7410ad1790b9104de3c7878b196a1e4465880f916fe177c09b8df683b319e413c41378f1e04dc0bb879101f217fa09bc78f0f1632d43c88cb101f22dfc2ef878d196e30240bf86830bae175472e40f997ee00c40b2878b0f1e32d43c68cb70f2232c43c080f918fa116c2ee8137176205c40b98c090d0649c43c7878d0b7e16e435686af0cda12b209bc2150c260c940ec86572406208a07ccbf70f161e3c65a878d196e1e4465885c30b7e0e2c1c4838501f21a0c60481711762184c06d8d6514ee031c0298d81000a025207ccbf7006205943c7878b196a1e3465b85bf07160e1407c8a39026e2b7402a8561064e05c460482d104c20264516426182a21ffa09bc5c307120e2c04a805917ee00c40b2878b0f1a32dc3c88cb10f0216fc2dc838506fe011c5d882150c260c9467a81d91042209c3da87af1006243c06d8d6502421d3453b80c701ba167c6c08137027e2cda07ccbf7010203e40b8805281f31e2c2df838b070a3024516878f0f1632d4168878d196e0c843c88cb1043205540b287810b720e2c1bf84ff0f9e026456e8121109e1eac41c890b04c203e41b688510f5a23cc3f640f984621e2c3c68cb70f022f7459b80f901f6314c65582f70aa61d225eec78b070a0ddc1a6834917ba045c0c8925b056d213e3c7878b196a0b443c088f10fdb1bac2ed92888f9f1e3c3c58cb509fe0b443c68cb706421e44658845f043205545fb803102ca1e042d8838b06ee099441c87ab0f9e1fb4427808901a20db402c80a90266052c59b4bf787120dfc0f0878b0f2232c46148a390f1a32dc2dc838b06fe2ec43098d0900722fda614c5c307160e2404b4bf782462b725d1c5d50f221e3c0db85fe96c70ae41478116963b49ac1cc48a991521722560c5c9234a0f7a538c7af11a928b606d8a7691a3001c04a46b587120dfc0ef46af8d6a173435747998cea1b5a0c2c00909d5045e08b80310f16499c53881851852170c1c58389002a025c51641178f161e4461d81851852116c3c78c3f0bba1e3462087991746184c3c082150cae23443d58823022e39ac3418bf7064a0e141bf81d902ca09fa3ccc78b022e1e4461d878f187e061461485dd0f1a31041c2837f15821a0c5fb87991856184472c827f0c0f1e443c7817702e2181a560c78b022e1e4461d878d188239ac3088c2b0f331e2c9338a71030a30a400a92751459045e3c8878f030a1e6408b485b82e2077a08bc78b0f2230ec3c68c410f1e30fc0c28c290bba39643088c2b0c262e8c33f84fb0b7e0e2c1c2885b0062012c0268a2d15824a0c08b485b8f161e4461d878f187e061461485dd0f1a310472c861317460e241bf81e08f33174c2fe41858b7e170c1e4878b0f2230ec3c68c41030a30ac30885b107160e241c2837f06ee002400683ab0296487c6c08c37163a02b453841858f221e3c2e185bf0b7206143cc83d10bfe174c25a47998f161e4461d818516c61e3462085bf07160e143cc861324f22e8a3ccc78d0f1631043c78c3f186a1a043c88c3b030a2d8c2ef83f71cb239ac2e98798830b170c2df8389070a06142ed9228830b494493b8e6b07ee39642f981850f330ec43c589ad0f1e1e3435a86ab049619bc70c8235105e1e563ca885b07290616928819907ee0ec42df848f24a60e4c42d885d0f2a1e6440987b907621e2c4d68009001e0ea400f8d351b92)) (q (ReplayFast.packedGroup 6 0x234e339918c90431e2c3c6838b070a16fc06d88208caf1e2c3c68cb70f9e021430a8e6b1aca1f3c3c6878b0b7e16e425186568fab1f3c3c6878b0f1e33bc2df85b9070a0dfc13f84b518321a146684657896a334206cc78d0f16195c64e838b0b8616fc1c48385012a28fc3ea800d01b2208600a8a7e8fab234c3c5878d0b860e241c58095147e195c3c8878f0b620ddc30287d5089a20840c8820290431e343c58cc7010a2fcc313882091a71e2c3c686570e9a32723eac7910f1e30ac30246578cae0ea460446578f161e3461a8a3f198e195c3ea925b10431e343c58cc70f222fcc32480631a711f563c6878b198e195c61a8a3f0f220e2c2df85b1070a0ddc06c814b14fe2d340308d39002619245ee8b968f5b22943ea46578f1a1e2c042878f0b7e16c41c483770c42189c5f982030f5a0654005800f14fe310491d86568f9f1e343c5878f19de02143c0867f1042176c9338a7f05ae13fc37588f311ea234c3e78c35147e086422f86550c4200540098c9d172e23c46638bdd121523c62e185b10fa30ea422647cf8f9e00c43c6878b0f1e33bc33f926714fe0b5c41085db0f0213fc37588f311ea234c3e88153010a01640448a3f00e601d45f98cc7041e115431386548113086422f80888f9f1e343c5878f19de19fc9338a7f05ae20842ed878109fe1bac47988f50fa2054c042838b0b7e16e41bf812315e230a451f821908be1f3c02c8009011200ec00a8cb724a632723e7c0850f161e346148a3f04321e043c78cef0cfe499c53f82d71042176c27f86eb11e623d4469845f0caa18842e185b107120ddc478800d0016113410187ce9217189c5f948f191e2020c68680c71a1d23c667e80c719fd195e275865691a338ac6be84c11c9d20863c5878d24ce208453f484f8f1a1e2c410c38b0b8616fc1c483d11042327451f874d00120252421c1cd00a9200633487fd8ba617423f6c7910f1e170c2d88447075217f205dc0bb01f1195e3c6878b0fda195c66f47b1914a20023d5c6690ba1195e0578d8a824304845768ad501de2a7a090c1211656038c63644079b46193c6d0439182be0e420c2cd9b1c220bec6ed412181d203845a340858f221e2c2dc838b06fe0484042812315dd0216090878b0f22170c1c58389070a0dfc1bb8bbd0152025c90f8a3d14fa021407c803b018e33f205dc6571a1102162e18121010a16e420a4085977a06143c8878b080e037405d878f19d60e241bb837f070a2ef4054921f14fa0b5c27f85c30716048404b8a3d010a33942a085450f1a33b4193856102a21e042df85b1018e004c08a8b930ffa1eac47892890bb61bac374867f0d061adc60b867d09ce08f45bf40bb8f161e441c4837706fe0e145de80a9243e29f42e1838b0242025c51e8407010a33942a085bf0b62004c5c98b7909ca02ec66d80ad169506163c5879107120ddc1bf83850152487c53e85c30716048404b8842810b2ef4054878b0f2216c41c58377010a15e42be8cc3169601e40a540858a2a101c08581070a2a101c06e8bbd0152042c3c8878b0b7e16c41c5838506ee1ec442781030296035c0428a7d0132305c11d823f022e02bc66d878f0f1616fc2d886d7030902ee2d880a906ee0e2c0a587910f1e1e2c2df80bb0012001c53e84e50daa2ec2427c37f06ee0c2a042cbbd015204843c8878b0b7e0e2c1c280d719fa021453e47b18a2a101c5de80a90f1a1e2c3c885bf0b620e2c1c28377060e183439586710cee0aec273811719b602bc4274407977a02a409087910f1a1e2c2d8838b070a0ddc0a38b4b080e3394071857d1a022cdc53e80ab022e021404c8c170f62369430687310e5608ec92147b18f1a1e2c3c88ced06fe0ddc383870d18e608ec18640858f161e3c3c88ceb09fe1e3467683270ac2054409087810b860e2c1c481150ffa1eac44e85a9010a2342203cbbd01521e2c3c885bf07160e14427878b0f22101c3d88ccd01363512203c78b0f220ddc2d88bbd01520e2c0a38b4b06fe04ac0708c731216333459b8a7d0136101c383830e966f2ef40548b3692171e2c3c88bbd01520e2c2df83850f62213e06b8a7c8f631e2c3c883770b622ef4054838b028e2d2c3c68ced0f1e33ac3c085bf0b7213fc16b80ad19b61204273854b0d6e1c1c3d8867f09551ec619385610e9249f437344078f1a1e2c3c88ced064e15840a881210f1e33ac3c085c307160e2434084f70e92242c48887ab0f62227440085a9109e101c5fb83e51986115c4684bef890212b25decbbd0f161e4464b878b0f22170c1c4838b0242025c51e85bf070a005406d8a7c977b1e2c3c885c307120e2c0908097147a16fc2dc83c9177a00ec20b8bf6977b003467f48518f1e1e2c1568798900712b435747b590a20db23a2d25506d904865de8c35000a35c43c58791177a499c53e8c3500e22d2c03a8cc30b0e01cc5f7834d0012001c3a285db000a01643c78ceb05ae13fc0a980310f1a33b43c085b907160e141bf8377176202ac35b81170dd20adc47788f10f6a1eac40187fd027603740908aef0ac203844278c73013208ec60b4c358b860e2c1c4809498671e443c585c3247219225dec78b0f2228f49338a7d177a005464b4c2b8f221e3c3c58389070a17f42e585d5248a19125dec78b0f22499c53e8a3d177a2de4604c5bf0b860f225eec38906ee) (q (ReplayFast.packedGroup 6 0x211e4868846805f245c01748b1919223823fcc8c90ff11f7646487dc914f23a446047c991d21f2244fc901116d1ee648087b8913b23f446e489b91fa22d22e4c8b10b9116a645385a890ab227c2d44853913a16a23e2c89b0b510db642a836c8f83214c1b6402f8f8200ba3e1c7c3005d1e9e3e2802e80071e9c0014bbd8f0a15ec3848553177904e60a781388277053c09d4c6582c6469a11bc163046d062e0b0818a830f05840c3418982c2062209ec14f0279309e3068c26909f16344274a3f8f1628fa479c78d11e5035e0ad80d698b70cac923408982aa022262bc15f24b12ab61708aac98a70b846a54c41946e47ca04bc15d012d024e0ae809281230574048409582ba02520a5c1570295051e0ab81468ccb1e4433246638f22198a330c7910cc1197e3c8865e81b7056c06d40d582b603523abc78d0ead1c163c787048eff1e2c3bf47038f1e1c0a380c78f0e011bfe3c786fe8dfb1e3c37e414582ae05120a4c15702911df63c5877c8ef71e2c3bd47798f161de23bbc78b0eed1d563c687548ea71e343a947518f1a1d423a7c78d0e9d0f360ae83cc817b056c05e485786da16a49198856909b21341b648c786da216442b413f827e0422227c161237d11262e4916b118d081622785af089107fe0ff8373040930fe58d8a37121530ee0f688cf1053245c4144c37a2ee2022616c16110391ffe36b82b50ffd30260b191c6910f058c3c7878b0dae0a044434b938f1e1e2c2df85b118112c6e58d878f0f162e4a443c5c91162468444c8af1110d06360b08c2d031a0e92616c1610429240e3ad8902831b28dc0c648f18f1a1e2c4784c2b8e723972614c75b0109309e3c6878b0a8a19c43954c25a2ee20c2610c78f0f1616fc2d8838506ee0adc27286da98371a1c66e4bad8f1e1e2c36b86d5050212dc5d64bc582be2f12354c6a9096930662ea827e982f13141d24c098cea45c436b4be597ca208a58bc377070a0ae43c785bf0b621ad4275811718361ae46104a29962e01845144b1b8f1e1e2c58d8cc5022d2c6e35c86bf186128ae58d806114552cc637086c0946b2cc40308a3496ff1e445bf8c090bc6177c63f4c098f221e3c65f85e119012f965f28b4a97ef15041fa4bf38f1a1e2c29f872a97e30e94360886d11d72324475416f82be05ba482c8c912092f9635f8b56915f15144574b93972632ea5e8c6251ce92d463c78b5096ff1e443c78b7e96e72dcc7064b8d8a8a1caa5afce3b16be3a0a5a9cbe517a238ca5a8cb51171a2d4c2ee8b4e97d737040f38e0296e737cc25f8de296971e3c5a58b7297cf1ce405d4be5884a10ac7114bd59452017c58b4b5f897e395a5a5c78f16be335c5a54bd18846391211cc163047121a6480886907412dce5af8c8d0bbe2dca5e2c16f100f17249348806826b057c09a4bc38f221e340428ce30e16319a5dfcb9b10d52ef62938767112e229448f4bb18e7222b62e4871523fe22b25d6d1ef22c12d1e3c6878b168e2bc4632870918c52e6e47488c69733459c42e4b978c2203e25cac3b1033218125a3c78d0f162d1c63049038e2e45d44814b9182c646825c7c7910f1e323c67085e3171d2d463c8878f16a12e2e0b0818c94ef058c53b4b7996f22e4471c4b7996f22e2a5c9cc2d0d7632e25c8ce27098635da5bcc4bf098a35e25afc79116f11ad65af8d6d0d6a0a446e14b6590461e443c78b370e162d9463785e318912cde3c8878f0f1a2cda5c5ce550982362a5bccb8b19ae322a411c78f0f1602144118b790bc2326a5c6c5df0bc22f525a8cbeb16a2178c5e94b85946e1e443c58c570c4a316a5b0d1cd08fd2d5e3c8878f16ae30e461285df184d221e443847e96bf1ad414782951ae52d5e3c8878f16be2d842ee8b569707473c0c54b639c1a0e241bb838506fe48645b1921a96ff2e0c5c285dd16dd2de63c7878b10462e525a6c75b0c5d242e3c7878b12162d3435d86b917852d363c5878f1216045c35e8be6918b24044624b4b8bba2e325a3ccd30e163352459c8b30b912cde6748b910bc63252578c70f0e1a02ea577ce69084238ba576cb9b0c462e6251bc6290c4e0212511ca23146e01a45054ad582c247da512cad5141a01a45124ad580c2018c5844a9f81f21e443c68c9f0c462eb43098ca094ff2f44641862518fd29f663d8bab0c2631da532cb0714651a4e34986a30ba128fe2c7877e947b1654271490b978a2fc45f243cd88e608b404a43cb879616f41e648f386761d52427c46114c9208623485650b8d19563c486548fdf1e34172869b0e01048e0ac81228fab031417180da8fa719d424647cf864e1d2a05ec0bd05ba035a32bc5030b26118c2e346078b521fbc09e438b82aa00ec2af811881b30b5c27f85a90fa6034206bc50701ad02ee05d878d0f161f3c2df85b9096a334406c838b0b860e1406d8a7f0c0e2bc404d8009079235641db8c9c8c0f1f3c1c2878b0f1a16fc2dc84b519a21e3c67788f30d0a30641c580db14fe1f5406c85c30012213c1e48c9d0c0e20845df8a3f0092195a479c78b0f1a0e2c1c285bf01b629fc3e780d91ad6031c0028d8891e319c439640bb8f1a1e2c1c585c307120dfc04b8a3f11e207843c5878d196e2efc01e80ba91e3170c2dc8416903b20740c547d58f9e1e343c5838b0b7e16e41c2837f04fe036c3ea84b5183229fc6b5809d19a1) (ReplayFast.packedGroup 6 0xf1c1fe8c7718f22eac2ef81df16da05c4356866d168d4c462ed85c30b7e0f1c9885315972608d25a3c5bf0b7216c41bf83770cd219ac33784e316e638442a3830b168d4c466f583c126214c4e44f88aaa623170c2dc841107fa4c3e3c8878d18ee184c63d530d90b62db2985c48f072d098635c82608f331e3c3c58798a613176c9438b7e98e70a4463953079bf636a40e98d049c970ff47255305801e13aa981c67506154a1e1c48385250d4c06722861ea5ff06840c4407b80f6111a643c25d02d932163c8878f190e2dc42ef8c84a5fb063c36b4ddb90a2486a11ac78f0f1a19a4355848f1be608d46ed52afa55e08da8f8d1f103114bee3d488baa5f3130c59852f7800e080297ac2810496091290fc199243d4ad61d08de299274ad47014c918f1a1e2c6238c930e163242979c15f25994bc68c78396a5df337c1d24c278f221e2c1c4837703fa07ec220864291e30dfc1bb88f1184e0c225f9c67717e54bb6093806ea5d712d424452e9a4e605ba973c7910f164b9621c8642a5c721bc1d052e184024b7e00381fca5bb0e241bb8009001e080a96dc3f70729371670988511b894b66407816aa5af125467252d5920a1c5a969c1e703114b4601487a2a59f125423c52cda4d60e5a5f4c78d178618945f48bc8a59749ec42952c9801a139a963c5fd1bed2fa63128be8a58b1ea48b052c38a3e11fa960c62317d94afe0b0917297d31c2c5f44bcb9c9e125472e4bc797962f1a95ec4951be52f2e3c8878b17962f3a95dc28d17214ae643183949903008c64052b79caa1d6c72b4b6987120e141bf837716d2486295ace110eb638325e5c62317954ace732875b1cc14ac600781c096c738346fb875b17462d8a957d1c508f94ab60b58e3b9012459c0c54beb9156227c2f54b53a2f6062a419cb5310652ede434887490672fac4194aed8f221e2c5764b9f9c760ed47324aed976e2bb45cf4bb7946e1e443c58bb30c4a2eda955cb51146e2dfa954c4c119054a9e1da92a2a54b4a041d052a387421e5443352a1876a49b294fce5b0352372a94ec19f0356371a94dc389070a072a94cc6410efd4a5e2b1854ca52b0cdc0f052938442198a948c00f03fd4a3e2848501075d4a363278e450c394a2e33b854309154a1637085e6a507475c23f527f897e0e926bec2d9057535ee6be8d7b071949f62618cdca4f31d2493d923ea4ef130c23d517187fa45c293ac48f0a2a122a938c28f031549a614a818aa4cf12dc92cc48f091149562a18e38a4a702540294ced839a33b2928c37b070209e2923c29104714916198821b071945e639a872d0ace45e2921c66b0d4e1cca91dc4950d1d48ce147915ea45b11ac9204fa7892a3e9a669c67904d6334a914c50d2425488e1138662a43f092c0bf520f851e38660c581991c31480e47588189c3338640bf51fd8c9a17a28fbc7430aa6215a398c4c30e6147ce25f83a2a14b42943b451ef878223228f0c87707c1477617081c8a39b09bc12251c7844e05f28dfc1bf236b09c441c51b3894624028d3c4b70749469600780091e25468e4318398a3431ccc396835d147d463639a872b065e1d5a8bcc3350ead0b0616f8700857b0b041b882bca2eb0ed41ca517187c21454245848f073145ae14a8f978352062a724c7330eae0dbc3bf4e45917a22a271cc6770919389e045804e9c47458c1ca4e1d90de0e9270cc24b22bd373e08d81069b9311943314dc384961aba6e0c86f074536ce32785e89b57040c0ac811d0b8d368e24c847a9b4319ac3fe4d89852233f2398c29501711cbe39885cf0e5d36060cf816a9af310841d24d7788420e7a6b9c29522c135663f280b89a97472c23f4d45900a0db269ad19307c523d647a88ec9a1b48c448d4849900a2122684c21507453406282870099ff145423f4847908e48fa67ec25522bd33d60cf8ad499df0ee41d14ced833205f2675c6e10d19339647a85c899c7108c1ef9193074933861d18cdfa3c211ea66ec0c7016e1f9c8f44cdb8f46335e41a915e99ab12541cc4cd38602091a668c271036a20e2666d15f013a11ea663c25722bd331623680949987463c1c94cbf913a20ba65dc35b0295010e04180429973108c8be4cb7818e028265ac24b0d6132c61db83a29957125c7cb4c9d87fa125c1cc4c9b835605aa647c28124c905a60cc8168991b126412b847b238a457a645c1e30c9a191a641c49711c13206041879b0f92010a63ec85f114e187a639c8ab18db239c3604c2186560782528c49508f5292e451891e922f1cdc3268618921b20ac3e0490187fa0e6247ec679060e091a47ad1d708f523a690783e091c311ec46ed1db0731235e33591fc91930ff41ca48c18a4211fa45bc423074922d60af91dc914b058c8d140d982a6036244cca4b14a1225e8dd8c208f9f1e143e748598f1e488a375c7870dd51ba63c386e8822b054408a411982a204623b3c7830ecd1da63c187688ecb1e0c3b246e78f0e1b9a3a3c7850e8d05ae0af816a82db057c0b6416982be05a2068c15301a11d263c287488e971e143a546538f12194a3d3c8590f4d20f642c883c9123229444b484b914a2242402c8a51009000e4258002906f212c41b47eb90961faa3f0c84b0fc11efe42587be8fd322643f447df91321f7a3dec8990f791f0e46b87c29057235c415488f91ea223a44ac90d1129)))) (q (q (ReplayFast.packedGroup 6 0x264c5b048038d5237ec203870711e22c5c95b875b0f1a16fc2dc838906fe200c73d873916561754255849503be2ee2595c7910f1a3984327861b13c63912401c78f0f1a16fc2dc85d71b6e2f141258802962f021430880ba91e31e443c788f10eb602ec39c88b50ba617546da815f115246ac8c7816b172a0e5245ac0850c9e1e3c3c688b50bae36c40af88a92356463c0b783990496123c35748f19caa23c473d85d71b6e057c3fa48f18e72187c461886319a922d604280bb0c9e30aa3fac8a9251a22f4730861f0ba61ce473d46a98b9a1e2c3c685cb0d521cac70846a98fea1aa470847f591e21fd428a8dfb080e17342e5878d0f1616e42d8854b0e5a37cc2e68e0d162e174c2eb8df71b5206ac45a4b17962e1e443c7878d1c0e37dc32786e1010a278467488ab235e474c44f91cb18264a142f2847f04761afc61c4b178baa381c6d4849502be4742478c4070b9a172c3c6878b0b7216c41bf837711e247242a548f18fea145420386a91cae3a0c70f8163235e472c23f8b5f098600346c747f58a2a101c2e6878f0f161b5425b86b51cae1fd470f88af82c62d823fac4070f1e1e2c2e686d7050221445c98dd302c200244d88d428d6b1e3c3c585cd0dae0a0436a84b70a2a101c2e5878d0b7e16c439688af0d520bb435a84e511e221446ca8d6d0fea002468b47f5824e00a407b87f501711ad62e685cb0d6a23c2581c1611363473c8e146b58f1e1e2c15786d68d5317342e5878d0f162e32203cdfb16562c5c35a85cb17e617343c7878b0b7e16e42d8837f06ee101c09286a90c9e26c42a0810918921234245830b087612dc27588510dae459414084b50ba6175c3a68db11c56371c0cf881c93632cac35484070b962fcc1bf8377061e2c0c7088d9b0c9e26c491c8e0693630dfc3c685b90e7226c45d880e3249a2b4a585c5d51bed2c0e2e58bf306ee0dfc1878b2b0c42307a57dd1ab02dd1aa620381251656188458b85cb17e60dfc1bb8afb061e1aa41f28c1f010a1e443c7878d0b8616fc1c4837f18e231bc6288617174e077c0b985d70baa05dc5fe86831cfe39743ad8b651cf6234c1e346a9824a2bec042834f0d52172c5f98dcb01091aa62e6848b091a172c5f9837706fe0c3c35a847507a616fc2dc85b109d61adc58181850d52091a581c0850f221e346388bbd18cd2bee58b86b50b962fcc2e687910b8616fc2dc85b107120e141bf83770a820424624848d09160c2c21d84eb10a212d42e985d7079207043a68da9253a2dd2203cb170d6a16c41bb91eb080e2bec58185cb17e61e443c68b49161615045a087091c212c2e3c8878d16920dfc1bb830f1b4a1c2c5924afba3d6366c2038b2b0c4a498c58b86b50b962fcc2e6878d0b8616fc2dc85b106fe0ddc2a08d0502060424624848d061610ec2758851082e309c0268b0b0c262bea931cb170d6a16c41bb8b02a473174c6fb4407a3d62cac3108b170d6a16c41bb80850176184407c83e5080e2c0e03c814a880f021405d861101f2184c3c5838906fe2c0c0ef81e1009a17540818406a3d7172c5f9837706fe037418786b50b62051c59586210f2247ac60f8b24a3d70ddc06e85b1028e18843278e1106ee0dfc187878d183e37dc59485d31c671ce47034dcb965618844698c929893172c6248d0496572c5c6e585150b962cac68284190d6a2fcc1bf837725c201641878e03087230cc0f18c271c6606140ca92629c6735c46cd802923d5372e2e58b2b07e534162a083f296572c5c35a85cb17e617343c7878b0b7e16c41fb83e51656123424584b7091e312402c843b0882341427586d70502372c09283991ab221726e5c78f0f16173436b82811c6616e42df837f06ee042418584b510a2174c94f8dcb0e9a30b2624c5c30b9a2c5c1f2848d0d6a172c3c8878f0f1616fc2d883ad09d648e436b8195184d2cae58b83e50d6a172c5f9878d0f1616c41bf8377028e0c3c624930d25c238446cd8d71024e2caa986c7910f1606144288c270c8a380a970ce03162e110468e4c4998921ad42d88b1707ca17342df84eb091934166c284411a1d2c565908b15015e293a624c5cb25ce380a622d18f07312cae5918b290e122caa58bc5cb17e60dfc1bb8bf7061e172c5fb91e717e62c5c60fc5cd0f1e1e2c1c4838506fe0ddc701818524c60a045f388d30daa21446f184b7031a48625f3cdfb1c06324c5e3808517a3174c5c2c64f1bed2c5e58b8b8506ee172c8f3838925c12f065e08c48978f38446498be71c0d2c5e2e591e71c051ad62e58bf307120dfc1bb86b523ce2fdc1878b17030a00141008e03170b2e145e34bc1988a188c6264b17962e1ad65e084df0d692f062e6878f0f161b5435ac5cb0f22170c00686b50016309c91c4b178b962fcc1bb837f17ee0c3c93185cd048e16fc2dc80c30d52122235ac5cb17e617343c8878b0b7e16c41c2837f06ee001c0028c27057e13ac322848d0a820c3c93186b5030a2c5c08b8c1f17a22f0263fc5c30b72104263dc5c30b720e241bf81e1082a34142018a9f1c0531e63a18856976f108c5db926097ff12dc1cf4b6d8c9e108463f4b47878237ec2e185b9082216fc2ed83c7168e37ac70383fd0f221e3c3c6838906fe31dc63d8c79261e1a0c2ef8bab261a2ffa5a3cdfb1bd60f042ed87910f1e1e342e185bf0b720e241bf93110822) (q (ReplayFast.packedGroup 6 0x1e445bc870916ef392c6568b7b16ee178c1ca4b798f2232f41d38b8e966f00b41f14a37a32a0f6a4ecce03080e1e443c685c30b7210444ec80f9146e188c65749d993b20ff46fd4a379c0637ec2e184070b72104459b8a37131a1e4496e8bd896ef27049354b5fa46221524ecce03146e10644c689d925ba23c25a4d2dd255527666fd8e03080e170c2dc841113b22cde3118b9693b3101c1928dad02be37ec3c8878f13b2391c2ec8605076249b430b8aef82be22cc4548811231e05bc343839693b3101c1928dad0b8616e4208815f1bf61e443c785d31c7e276430b8b7b195a178c93649d9880e0c946d684070ba62d2471f498d880e380c8b4832506fe0e240ef84070b8616c42228dfb0f221e342dc898d176a330430a841119412636192837f0712077c20385c30b6211146fd8e030b72276430b898c93b30c941bf838903be101c2e185b1088a37ec70187910b722ecc308898d88222a7a443c15f1b5111262248b4c910712541cb4803a35e1d8e8cf915e864b175c1928e6b0ec6128c6b247638bae16fc2dc84b50ec51ffe4c08bea8ec7175c19285d51cb2101c3b187ff10061e3c4e98b870b9217844318396900739ac2e6878f0f1616fc2dc85df0dc239bc36a88d3096e12ac728849512fa33923ffc3250bae39ac20385d50ec639642e687910f1e1e2c2df85b90ffe1b8473786d511a612dc2558e51092a274467247ff864a175472c87910f1e2784454889b078217923b1ce591c86170c2df85b1088a0f1c5778b7e864b0c9420dc4071bd50c967018b0b07fa193c04285c3080e16e420885d50bae17343c8878f0f161e043ff8cad16f6270416a85e318ee220c67b8803194613dc2ac83251cf61b9c36a88f922ba327c2c2841b11450c9616a875b0ec64a34192821124f1200e247880291071e444e0878f195a1a04401ccc311511ffe3c8878f0f1a32bc5be85df19651ad69878baa8d530e241c292b0880f263440186a9080e172c2df85b907120dfc0ef85d70baa05cc25587ff13b21ad470187910f16170c2df85b125ce19141e384e31bee2d2c92d8b788fff172c3548803131a0dfc1c481df0bae17540b985b90b7e101c2558b370b9a1e443c585c30b62220c443851525ce190c32283c70832309c3ff84e324b62de45a591e51c552cde2e185bf1cd239ac72c92e7092a0f1c71783b5190927662e185bf1cf239fc73292e7092a0f1c5cf8c84910f1e443c7878d1ce6396c24a87391996333c2ef8b88910726341c4837f0b960fd420c878b0f1a173439585b903be16fc20385d70956175440186a90f22170c7018dfb1c0e477c6fb8e1125ce191439c8de3078e1d34613888313aa221a4c6c4070b9a172c3c8878d0f1616fc2d88b3725ce190c3228de30832309c6fd87ff09c62dcc1d29177115627744c6861313b12cde3548e028d6b17342e5878d0f161ad439548b58bc205aa3ffc78f0f1616fc2d887fe910f02ec2e6878f0f1a1e2c64c8c8904c2177c8e092fd16ed220e2ed87910f1a170c2df83c70e9a3252401c4071be51aa62038df30b9637ec35488b510061e44327878d13c645cc453861907ee173459b878b0f1e1b5425b888707120e141bf837707e61454441921a966f1aa4383862117cd2cae28a8714916b1aa46fd88030e0e18845f3864f010a1c242e6878f0f161b5425b88831a962caa441c78f0f16173436a84b710a245945b048038d52200c6fd85cd0f1e1e2c6fb85d31106184c39c8617010a1d6c73d86d5096e2cda441c6a901761d6c2dc8df70ba616fc20384ab0baa200c6fd87910f1a220c73d8db7092a057c66588a90c2a3112441c6a9080e17343c7878b07120e141bf83770daa12dc44388831726486a441c6a90b9a1e2c3c786d5096e221c36b82811bee17542e988b51b6a386c0af885111662d7c44192c4916b17343c5878f0daa12dc2ea88b514724b5a45ac5cb10a2220c45a8c2711e302ec3c8878d25822f8245ac8830b72174c2df8407095618843c6838906ee10ec10192bd17c5220e620843b16d1200e3548dfb11062c5c45a86a9080e37ec44180850c9e02ec39c88f1162e17343c5878f10061b5425b85d3166f320c6b548f19c9e174c7294883880e37ec3548883100623c459b8e4f0c9e186c39c8e530bae36bc5a4c15f115246ac64d4b37880e220c2e985d51ca636bc0af88a92356315c6af48f1880e22fc8b388a70f1e1e2c2e686d7050223c47098dc51726470c0048d2a91e3058c8b9488390061aa46fd88f111061c2430f88a70b9a1e2c3c786d5096e0e241c2837f06ee221c8b98ddb22c9220e3c7878b0b9a1b5425b888316922cda5b2c8a70c392cde3c7878b0b9a1b5425b8b370c3a187c327873916bd220e428888296bf371c2e98dcc969305845b04b37a506230a441c5cd0f161e3c36a84b708fe220c8e588a70c3e2cae3c7878b0b9a1b5c14086d5096e1ce43858c091c36175c51c91ae91e3172c1fb86a9080e0fcc1f885cd0f161e3c40186d51bf60e241bf88f103be175c2ea817322ba2cac5c285b90b7e12ac3c8878d19962cdc5e54b2b8a2a1e3c3c585cd0dae0a0436a84b70e721c2c6048e1b075a2e4a478c5cb07ee1aa4383840707e2200c6fd879106fe0ddc47886110e162e9c18588511726309c21d8b69173923c62e583f707e614542e6878b0f1e200c36a84b70f1a) (ReplayFast.packedGroup 6 0x8d631080bb192601ec3c8878f0f1a0e241bb823503fa04cc5f684190c9e1ad496342358c4202ec11a8c928d6b1e2c3c786d50c420e241c2837f06ee07f490c8133175a0e9c6f142359c2203e4578807b0f221e3c3c6878b06fe0ddc36b885105020c2c5e68c71031e193c2ff8b911c2d04ce62088f081f301ec08b81330ba218843c5838906fe1ad45e38c93233a021405d80f903be184c11a46b582661e3c3c58389070a0dfc1bb86d50dae214425b828122ca48640c68de311a62d846f941338c4238443c7878b07120e141bf8377061604cc39c80bb1926486c36a86d702c62ec40c284b702c6384408b88b30b921ea443791d70d6a2f0c2a0847f1be51ad614084b7017601ec3c8878f07120e141bf83770c9e18943118df70bfe17f40cc83b1030e0e7c90c8de3031e0e9c47841338f1e1e2c09986d50c42384408b807b0f160e241bf8c931c1a021405d80f90d6a184c5b185d103be08d61f48bba82670dfc708807b0f1e1e341c281331c0e1ab470686b516c609d2099ce070f1e1e2c36b807b026646ec46a931482671e3c03d878d0d561e2c36b837f06ee0c2c70882b50266234c11a413380f6170c2df85b109ca120409983c70e9a32424ecc1170c16380a4dfc397134349cc0b6498d8bd233b430e490b8cf6123244bc589069e492a439c7e7016520ce24a88e08f331e641cc48279156227c6d9482395b62ccc0708c4e903b150c08147ff95062c040748afc8feb0f5c3d247ed8192215a07ccb1701f11e660af926a8f2b05845c146b58c9e30a2354c1a9031117ce30b8714826f1e3c3c58136822f37ac03d87910f1e0e241c2837f06ee045c2f98b471bc637ec90c8df7000e17fc5d187ed186a34740c881df084630cc63d8c7f00a517ce08b8389070a0dfc1bb83ab801e486208bcdeb00f61e443c7878b0b8616e40c186a90bfe17f435a800d00120ea41d58c3517ba10442f98649022e34fc7378e75104e079c2128bd6822f0e141bb81830be60afc3c8878b0c9216c40a58b1b121630fc6c28d39052a045c5ea46b580f61e443c786a90bfa0ec42ff8199030605846f186b5000a35c43c08e0d112e17cc3cc84b7050220723c0c161098a0a5440e46b59bc61e3c3c8807b0d5217fc0c18bdd1a3a30cc41946a980f61aa45a38df68d53060c2e185bf0b620e241c28377001a0024909814b012a072435483b107520eac2f982bf0d6a1e046878d3f03520a545798b5d015a29623c0c1830be61e040d48af71702018450b4781870a0ddc0c182bf0b7e484c3c787810f2a362c0d486bd0ffd1e5605880af035229223c0c7910f1e045c6178b590bbe30c208bc1170f1e2a7c51546b5870a0ddc0c185f3057e16c40a5878f07120dfc6978d7b1cc22c6c14a811714521ae451546a99bee060c00686a90be60eb41c480090f221e2c1bb83c10d6a07ec32446b5a6120e241c281c9001216c41bb800d02964b745a48b51253e34e40348af48d530e241c281830392170c0048095001a0ddc15f86a9075a37dc1e0930910462d5c70685b106ee052c3c782950d7628d468746a987120e140c181c9001216c41bb800d029637dc1c2837703060afc1e08b4b17ca2d5c6c580b103522bd2328c28d22bd17ce3c7878b070a0ddc36d924f0da9101e63580e115d50b5601492ec80db1f2c036407b8b961e443c582d50c8a190c20385c30b62497403d459f9742185460a441b8e7237ea16ac41b05aa17cc944441b880e37ac16a84070b8616e42d8838906fe0ddc20d85d50822077c701859f0d52014c222930715da06440fe44f3a35605b220dc4f30bae106a279c41b16160b5420d81750b86101c2dc841102e6381c3288e6907fa13cc3c085dd0d691e063c7878d1966184c5d746519c0e0b5420d8175033219443c085cd0f1e1e343c587950dc239bc36a84b70fea17244378d771c5e234c96b8e508feb268434189be8f2b17ac4de93128f030ed49438e2e8ca3381c16a841b02ea170c20385b90822193c1fe84f38f221e3c3c68caf195a1a0c602441ba5360b52192c52108f90b566fd82d507fa37ec3ca82d50c2a380c3278325080e36b471f815f0ba6391c459881118ae357216ace03083602ec3ca86251bf6193c32889d9131a0c9420385cd0f1e1e343c587810b8616c44398a3719422f6c5be8cb3138a112c1d3807d05aa1b546538b350d7213cc2c0814f069e36dc37488ef11f62454463876703a21fd251bc40718fd21ce3c8878f0c0a380c6fd8b850f2b170c20385b10f1a1e4420d89d91982112c004898c883727644c68dfb064a380c20385cd0f221e3c2e185b90822106c51b85d90c0a1e54042887307fa32b464f83a7194a2a7e35c8e0c90e71e443c7878b0daa0e9c1fe8c9e8f2b0ec42e184070b7210442e6878f0f160e241bf86110f2a1b541d381df153d1e5630986110b86101c2dc841101f22dec3ca8e7f15de36e23cac5cd0b961e343c5872b0a2a0f6c3ca8872946f380c6fd8bd116ee1e2c3c685cd0b961cac28a841b0b86101c2dc841113b237ec1fe8791138228da5bbc0850ba6106c2e184070b7210444ec898d1bf60c9470187910f1e2de49598b7716f7101c3ad87091b6e209c0af8a3696f302142e985c3080e16e420887910b62234c2a38b791cca0ff43848ca896f316e420385b111a6151c2e6878b0f1e1b5404285c30822))) (q (ReplayFast.packedGroup 6 0x2a9e1c3816106ea0e0c1be92191aa605740ad8007001634646b78a9f818e020c4914a35946a0e62498c039126124d64c5803d126928e6444847a946f0fdc1cc4a35a3b611f2515c4c123c928a61858100943b19ec2444a1788de197a4fec5970289276605c83a511e31fac43848d18a02221e2c980f890b31db436a48418cf2091a410c3550b2203fc0a347d18cf209123c8c161051a2d4a3c7c0510f1b0cdc926478b8d9a0b023afc5050e051d363048da08b4f168c2d285a70e160d1493c46d189be19cc244469585ce216232bd22f03ad18d616886830dcd171e2ca835d0da61dea289c51305d2036a2e1c5c3007600fc50e45c3954e00f44fe4097845a025a2dfc1a90bd64bec0c545b98a26484a20dc41b0ba216c631a8662883717b492043aba482198c1c6c7550c120e266d08756870b144c382437f8baa05ea1bbc695066a17443048754862714fc1f943118b6e16d42d58007001e13ac272867304fa09ec2b4856f091509f62b2856b091509ee02a8051044a02520c2c60b081e0fc203dc07b248905a603d8daa826f01ec410413380f6195a08bc07b249103e603d85c6817701ec1c6408586220dbc189407d84fa0de413d407b80f601f43c6878b07120e141bf8377010a383490d80f90a2a1cbc17680bb1bc646f41d540bb822e01f430680f90a2a01ec1bf83770f1a1e2c39783f508320bb405d866b1c0e0e141c4921b17e637cc0428e0d0b7e16c41cd84bf09c604cc43683a482671e3c3c6919f239608dc23d8685183503e603e80bb0cd6381c08b860d17e637cc1bb837f070a0e2403d86d10b92475c23e84991aa502ee03d811700fa18343c6878b06fe0ddc395872d0a8a0c2203dc11700fa183403d9216810b045c03e860d00f6487203ec1171c2203e42e7807d25ce479c20c808515e2378c05d8e0d0ce637cc8f280f9017638343398df30b9e045c03e92e71bc61e443c58645184e12dc26081371ae102ee08b807d01f2173c8f392e71bc638440428af108321adc05d8df316e6479205dc0f90b9e045c03e92e71bc6479c6fd8e11010a2bc420c878f0f1a19b433d8e070da2061439c88ab0a8202ec8bb8ce70d720e92042c1331bf6106c04281690da1021620d81331bf60dfc1bb88ab22ee021418581698b6216fc07c85cf022e01f4973867509c608c470887910f1a05a45b9873919b102167088dfb0266021408b80f90b9e1e443c5807d0c8a309c8f392e70f1a0e241bf8c710e12319c1f28c510c2e2e9c0ef85b917461d3220dcdfb026603e470887910f1a0dfc1bb866d0cf60c2c7198c70826704cc443807b0f221e3c20d85fd076222ac8bb85b9822e01f407c85cf23ce106497392b4883704cc08b807d01f2173c8f3841925ce36a46f1815f115645dc3a683a0826737ec09985bf0b86045c07c85cf0f221e2c03e8645184e2e8c97383c700f61e341bf83770e9a312c185823f032205fa099c1331c22045c07c85cf0f221e2c03e8645184e2e8c8f3844125ce170c2df837f06ee1c243088739078e381c337830b0836213c3a68c4688370dfc1bb80f90cde0c2c2df85c3022e173c3c8878b00fa19146138ba325ce0f1c3a68c428267384408b80f90b9e1e443c5807d0c8a309c5d180bb0e7204cc0b4c0f907120e141bf8377243619bc70341338b7e170c07c85cf022e01f497383c70f160dfc1bb823106161d34626407d9c0603e4099866f0da222cc2e4881123ae37ec099807d017602143c7878d0c9e184c20d848f0d5e092c07c866f0cd2384403d87910f1e2d8c6fb8da902d217fa20dc07d010a02ec309864f06fe0ddc07c81330cde0c2c33488f11c221e2c1c48b6303be11f45d485150b7104ce7038e1100fa106c05d407d9bf603e464986750da223c4708875f00fa04cc578859f8b3e17223afc0f9192619a47198e108da30e241c2837f06ee058c90d459f896e4a0a14dc3f704ef10641f8413381f2324c33a807d0cd2381c7088af11c0623c43c8878f0f1a1e2c1c4838506fe0ddc36d8281026637dc32789e319d222cc2e4883723ae486c8af868508f904ce649878b0f1e1b6c07c86751c060ddc03d87910b8616c41c483850bfa09dc0fe82b7026600143e842778f1e1e4403d85ff19261e2c36d80f90cd219d403e8e071c222bc4701837f06ee0c2c47881170f1a0e241c28ba3031e077c51c827702662fa41f28b6b0b3e18948ea8ce880fb3844701875f0eba0dfc1bb80f9192619d418588f108ea045c03d87910f1e1e341c48c710c4a188c3278bcd18b207f4100818300b210ec03e8b2905361b440c782b518c617fc468429b8f1a1e3c63a86b70f1616fc2d886db1846139416580a9053604f4402884091e323c407c8df30ce6324a478c0f91c2202ec47886690ce6394c39c8e5091e337cc6fd80f90cda2f1a2cfc7910f1a167c60348d5880e2d12469c0e315a5214601187a281f303e46fd46b5979a2f3c3848bc88b731e2c578870b17750e4643188e2846b1a3c23e818da3ae238a07cc0f913b201ec2e840f99c2203e40c687390e12021458b864f0c2601ec3c8878f0f1a16fc2dc8e071bee1aac35685fd091e092c1d883911b5246745b18ba3237612b20c6ce1101f22bc431081170f221e3c3c6878b07120e141bf83770176324c36a86d7096e0a0411a8625188231c4185885124322da421d818d1bc5) (q (ReplayFast.packedGroup 6 0x1952274c4ed0b5a13a2497c05f069a04f2496c2db043a063c0e4492785ae1b9a41ec59d02951dce45588e70d851bf633d8773049248441aa814909b21bf23b9c67b06b603040a486fd8b22123224fc52308f910a60ed81dd0175010e4e6800f0085107e24a847b056b476c1cb425f86ba1654369877e8267218c45c409188760fc2021c9cd000e010a025c60d2439011e305844107e1010e0b190cf1bb237545ac815f1e3a011c02585cd0bae175486d90d721aa0ed402183cb130a04cc42e886122ee227c45883a10852107c04885eb0bca06bc30986890d16128c24d849f063a097c41e85a88123058c36f86e101224372099c98502c60e5420586151d3226ec1e6892c812327340b18f1d22ee1ee41d083a3096e1b5436c87750ee60ad47fb814b12d20184056801c8087058c5ac804b0baa435486783b521ae3c7400081cd01223a64205839510be1f24021409180962d640b985d5139a011c0b190cf03ba076c1e58091243607dc00581971fee0ac4099409182c62d642ea90d5076a05cc4bd85d721b617344e6809100163fdc09986fd05d226f436b85df137618e40cb46fd82c627340058ff713962542099c16316b2175486a83b50bae436c86e84c50dc226e44de85050df902464e6816305460b7c4b590dc80972d64048804702c6433c4e6804b02fa06dc1e5804b139a2d640be81b302c606dc86a83b90266249c1d08867231e24b696d8052924f27345ac81b302c606dc86a83b9026624bc78e806303222652099c163079a0254238846d137626cc4c2861521ad012e0b18f1d139a2d640ed8133131a012c04a90d508e2119c1dc89b50846434430583f082672d640ed81dd02c627344e4921b03ee002c7fb8133032e06640db90d50772249c3db896710ce24b449783a3242a02bc491492782c627340058ff717420082099c163139a002c7fb8aa70502064c1ad82b112f2249486e892708321314580893700320c44099892e92cf1ef43db88b910ce17a41d0864d0832259c1b186489743058c4e54b9f898211ea4bcc9cd02c6065c005828106b60ac47fb896721ba131458089d90026017c4bc49c996b227340b181b519a205fc7d490db04962724171800b1fee031c4a28017142f128c1cb80a512671f84432409182c63a645ac89cd01223c7404190cf173e24cc0bf89c900163fdc90a89cb124527264e6816305c63ea449180c7174124ce0b190cf1e3a3a645ac89cd01222e7c0db83ca812302440d9865f844a05f2023c1631e3a433c86c842b0cbe24cc02389c9012611c423389b4939327345ac816307620ee486a81b7079a1802023c9cd16b2058c4c690d507722d644e6898d02c63c7486c842b0742219c44d88bd008d26360db817d079a076c300866188e20252023c16321ae2d6486c90d50c9e36cc4c6819907ee05f40ed80470cc226ec238827a9267197c0b18f1d219e43642158b590b96175486b90d5076a4a8c1fb83fd21a20fc41f984670b1a113232fcb591266058c78e90cf21b210ac4e680010cbe078c1db83a110ce21ac00581910fb21f345cd8ff700de18b40938125139240d40be817f03b6092c10083530202042c65b8fa893932d640b185d521ae193c86a465f9266058c78e90cf174643541dc8163219e3c744998ba321b210ac32f89b502c6435486c90d7142e272232fc163219e3c744998ba321aa436486b864f079626ec232865e97472d640b190d9085627342ea81b702fe05f44e2819700160b640ed82811fee486c1ad82b1124a43746e484c50bfe1b7c5f8493382c63c7486790d9085627340008e99173e0ec41d0886710d61edc3e68083003a24cc0358463089a164c49b80ad1743002c7fb4b01898a2c025cfc9cd16b2058c041892f077243542ea81b715b6144c4954b9d8ea21d5c2d585670efe1cd25cbc83f103d2e561b1859d02912e4e2b387549393193c4e44afd86ba1df24bfc3b7254524e649c8afd12fd265e1dc896b8dc226f2495c083124624bc00c8926924b24ac4b58967124924ae4cb892b00d224ca4cbc05f12ce265a4f2c1b70baa0b940bf49cd82c60584856499b892a28d24bac975139a266c31489c8939b18943118996933f163c393877a92eb27344f28627133d24fe4e6897500c224fa5c7c72f0e6a19ac3ab4b8d86ba1dea5c4c3570ef52e1e3218b858c9608849204b8387fe0e524b3c06300c2259a5c0c7390d1d2dfe965874896fb147c23e4b7b8ae6048a5bcc56f02452dde0c082e102f92dce1e0839496d71404275493d8e721c4a494c929127a184c49c4b69801e433a5b1c3b722592d8637089aa93c70e5c2518fa89397031c7d449c582fa0cc40bf49c1836e05f24c4c9891392184c4e5498f931e27044c386131389264e1998180931f263c30a86111325263e4c7861713c52d660af816320e52d5e36b86dd16a314143824b4b8b321df25a4c7bf10c92d1e1db839493d3166494c49ab9356276c35f89e8966b119c04a4b338dc2031c4ae4b1b818e008258bc5fb03952c2e29f8e3896030e9447880b695fb004c4ad4af5865a03f607e924c95e30b6c57740c186b603042cb814a95df088c19580ba95db128c1cb4adb836e180a553c15d02b22a9c6818051070e05841ba838306fa48646a9815d02ae05640ad80070016003c68c8d6f018e248c4a1812700c2365c4a9884f0205) (ReplayFast.packedGroup 6 0x2b3a329c15d02ae281c10c8b2485e716ec1be87070eaa1ad41b485b306ea1df4310877b0d6e194c179473d82ae056459380e315a11ad60ab815911a5194e0ae815906d6038c1a689fb1562117c31c8ace86d705740ab8a0708be115c5928637163d0da60ab815902b6290c0718a4e85e70da41b3836b0a3a145c0ab814d02b217141c384ff0e1e228c2ed88f911b2490437387390ca62c940718ace85331c1c2d9837504c21df4310877b0d6e16ec1be875502ba055c0a685c5070e056c14c924111b60bcc5918a2f18d629cc6348c670f0a0c9c16b84ff0432117c35a839d0fe6231c096812905f3022408680d085e705740ab814d05e60be452a80e116862d14506873d1681236e0ae814d02b2056c5668aeb15d228045238ae705e60be439ec78505ae13fc10c845f118e1ad647d88db0dce1ce432942998e0e16cc1ba82610ef61adc3be85bb06fa1d540ab81590bb61ad417d82f305f21cf414c8ae901c22d0a14cca550d6e05740a681590f0e0b5c27f86e911de23dc47d883f14e2231c62c870f18c603842c385830256280456f8ae50532083432086d3155d318e310815d02ae2834276820d168218e45844c598c4205740ab8c5901c228342768457168218dc59c4c598c4205740ac8a0109da115c573863715bd1cf62dd837d0e0e1d540ab8159189e2bac39e8df8989f03842b08b4494ab055c0ac815b14aa0384523470f8f0e0b5c27f8b5f0dd11ad6310815d02ae05340ac815b164628bc6358acd14e631a43c2856105ae13fc37488f711f229c42768c670c6e31542c38457114509862dd837d0e0e1d540ae815702b217141c3815b02421c3c6278a2f14e61ad41308219042e319c5b392410bf20054623426182b22b342dd837d0e0e1d546358561064e055c5918589069e056c539815d145e1e0c0a685c5070e31641b688c7124223ec3b586b718c6319c92085db04c231a42fa8c4708ba13f442b426182b22b342dd837d0e0e1d54635856102ae2c8c2c4815b14e605745178783154e053435c84ff18c2228c375845d08ae1ce4623826118aa0e9c7164c63829a231c46d815b14e6057451785c10706117c27688570bb613fc3818c6898b3055c5918589069e056c539815d145e1e0c2e08383029a0b4c16482d7059e2d9c60e8c6917f63144633845f18b21c0c61186b70d9a317c3b58c6109de292a62cc5db0bf6195462388d909fa228a628c5c5070e17dc92046b58b760df4383875502ae0564090870f189e2b346358327164616241a7815d145e1e0c2e283870c42198c633862504321ad40ad8a7302ba28bc0ab8b23029a0e1c1ba81fd0402016409e8c1d031e23560098b668f5f1ebc3e0413d81560b246a2813c8e1f055c0ac870f0e162352627c15702b21c24469c8d3165131361be838703bd306634e8704932b0ab433a82450cea0ab4304876d132a1b5c90582e50a0a174434f8c190e09312e33a8248932b0c044ca83350485312633c824910820d74622c2d9057d310e25f8da29883306c43883a097870e1c1be8bc2987f15a4926496992d23dca61cc495195530d62b4878c8f3f1e7c23e4c3385fe091a618c7f701e530be1da8d0898570b8c28680da89ef13dc34086e698531dec3a6877e984f01345bd4c2385ca1a843824c1f8052000a60dc161000530160158c04936b26d41cf4985930a148c9134c1587e611841fa4c1386f60dcc07f830e980f227c4044c05884a462a5fec497072e21848e58be897e716743bd4bf197ee15045f7c5cf09192fb612382d904912fae306918c95e30d440c08af110712346230867704fa19dc71c88d109152fa624b847c97cf19cc29a84db01f24a3c2444be58c160fd25e3c7dd10192f1623e92010e292ed68b98b9b247921261a182fd109204ea5d1c5150b7616cc5d18475178e15242a38bb502b2055c92f8dd702b200146b7815702020bb400380091b7a2f146ef4be1836e18025edc5c50b7610445ee4bb5978e2ed25e5c1d302d52f1e5e583e517ba2f1c0028bdb179610645d1851523ca13046b74bdd82ba05640284bdb97b62f1c0048dde97b705740ac8bcb07ca01425ecc76d0c852f5e137883897972f5c1f883f7179600046fa88a9231e2dca5ebc15d02b20fa43058bd500a22f1a5eac15d02ae0e1c1ba92df00fd2f2e5e585b3174611d42e985bb1b4217442a5866f14512f4633785d0979f031400684e2978f2f1c6814bcb87e20fdc5e54bcd8382198c3024bcb974614544cd8e049453055c0ac837d06ea28a25e3c0231a312f16260828d18112eee1d881990c052ee639c84a304ba1a3a5d1cbb91a322e8c5dd8dee9787077c5dec15d02b2013a5ddc5411b2e0094681815d02b2000402883f700121fec9364bb9974600a46cb85411bdd2ed66f3802b1a312e8e5d1815d02b201445d44bb384a608da5d7c6ed0d592eb633985d09753340c5d3c0271bcd2e8e2e285bb08212e8639c93008ff70edc6ef4115822a04e456e87fa96b316241a7813a939b174c3768602939702ac6b749c98cde09123d0c7a1047126ee8c791ab072e02740b649b5a5e2219a4d9c5c10b762fba4cac67906021cb24c6c4a307821b841cb81330bd52616291847e92f702ec17f82ba92f304042b4812292d717fc300850f05ca1a4634887010cea09e24b4ceb1024e3df24b3c42b076a0e82276c21908be))))) (q (q (q (ReplayFast.packedGroup 6 0xb3c58c8b43162631445a0845f08ba048428b86b70d9a2cfc2c08767123e228c627851d8d361d5a28bc15702b2038422e812102ba283422f83190b820e0c0a687ef0e060b046278b450e5e176c33f8e810e92243c4888a7111461d84276445d8b8216cc1c183750d961c0c61482c0823304f40708157010e056408c8341067e0d145848b190242063c1c983ab0c7e117427bc5b307060dd43bd82b90cf21cca22ec76d1c1d0eae1c3837503f90e4e0c7838306fa16ec1c387550eae1c64130851685e717141c386390cc5046609e80e103b205740ab8a0d010e05340ac837d0b8a16ec1c38119041a08645848b410b62198c13286210c7618e45978b3902422e3c22e85850eaa1da46278a4a823304f407081d902ba055c506831914aa021c2e0814d118e244c00a8b2f02322c4c1798b430d2a19fc34d8c4f07171d245a242f3827a03840ab8119162629540ae8a0d029a076418c836d002a2cbc1328b410f62231c48980e5154e0df42dd82f30eae1a9c59e809b0716388a179c13d06320384043815702b20df41c38c4f168a1f3c3a486830c262c4c42d87fe84cb17141c385f9248107660ab87890f0e2d046288b428233055c09e80e106fa17142dd838702321e243c28b4107562d1208cc13d02ae03845538a5502ba2834072800310ca005404c8319029a05641b687b10716208c1c985c50b76156c08c8031082d04f652a838302ba055c0a6815906fa16ec1c38a9714020d0c0ec8aeb0eae19fc09e869b0d322aec5718315059e027467880131546314457382190f6a20ec132801502ca2c5c56c413d8b760df40ac81d915d61d543ab8157152e0d0c0ae8a0114aa17141c38ae905ae13fc179924115ce13dc38c813d062e0c545558abb0a3a004c551451d86fa0e1c42d413d82b20574500821909fe0b5c3c3867f02ae2a5c2d9814d06ea231c42688fb10521bac49385dd0bbe1adc56c8aa30efe156409e805f00c22ad44f48ade827b18840ab8159152e053409e81ed157e147455a455982b2055c54b85c10b8a161c2c18adf22b62b9228ec383070e063c28bc8d7038513de0ac83870b8a07645758a5515d20b5c27f82f324822b9c2dd837d0eaa1d5c33587350c120dae6ff8df50c9e37e2179c15915d21e1c2dd837d0eaa1d5c33f8157152e0d0c0ae8a01029a17141c385db0e9a174c375866311f62b9c10c88c7062e0c545558abb10b617fa130c5b306ea1c644008c2883b3055c0ac8a97068605745008a550b8a1cdc18d826115d20b5c27f82f30e5e0dac2ed81d90426083410c8aab156a2b9c31c922283b31cdc39784ff05ae1e140ac85b3070605341be8375118e23ec37486eb0d6e19fc341877f157618240ec873286d71cdc16b84ff05e61cbc3c2815902ba28042d9814d0b8a0e1c1ba924115ce086422f88c706da23ec3d687f106d61ba490386b70c421dfa1b5c91302b2171439b872f010e055c2dd836b0e8e1d2c370855d1cda208c33892210e650dae0ac83870b8a490457385dd15b2244c47d815d1402117c27f82d70f0a055c54b8087154e0534308882306d61d242d486810d0604bc09588b3011203443f091b886d713fc2e085b30b8a16ec1ba8741124e1adc3bf8411078e10e45f242f38f0a05640ae8a0102ae2a5c04385b3029a17141c383751ce20bcc3bd81210b120dac2ed924115ce086432790a486d7055c0ac8a970b121e140ae8a01029a0dac573821908be231c42b88fb0e821baa1b5c15702b22a5c2c4878502ba28040a685c5070e198c31087691236247c4909231118e1bac1068741156a228c31d845715bd0bce3c2815902ba28040438157029a171435b82f30bb61ba447788fb122a231c109820d04322aac55a8ae7244618e4310876502410bce35b80871ce21e140ac815d140217040ab814d0b8a16ec1c392411cc62b9c32782190bbe184c4638aa31556248447d87650dce13dc31a81210cfe2b8c55d8c5309560a6633a82490da61f4a130c31b0f0a1cdc0ab8159152e0d0c0ae8a0114aa021c2e08383029a17141c382610e5e0484738829924821c0c3828e6315ce1adc33f864f04321d9448c892124f6231c3a482cf0ab22aec3508ae2853305640ae8a01002a004c56c85fb1545098639b85c10b660e0c1ba82610efe1dec38086090cd61cca130c15702b22a5c52a815b0d961b2455f80c51395021e2d9815702b20dd40ad870704c21dec14c86cb0d92031404382f314aa0dac0708ae5157e02c46b7436b82ae056c0628b19167e02bc6b742f382ae056c06285bb06fa1c1c3aa815d029a05642e28387164628bc6358acd14e6318460e87850ac20c9c05884f50b060b241a48d7f0e72361c376924118ce086422f8856810f1c1c2d983750ef61adc3be85bb06fa1d540ab814d02b6145c291851d05e60da435a8785010e038c1b58b15164213d4329c855111e131a043c78502ae056c062815d029a056454589fb157a2b2c05582c9069213d42638d7f111a1cfc42680870f890bce0ab81590ca50a6613085bb06fa1c1c3aa815702b20a64179865381de03a43868a9c85e71c1c2d983750ef61adc3be815d02b21cf4179865306d6038c4fd845f08ae2b3c31b8ac68ca70da427f82d70b760df438387550d6a1e1428e851702ba05340ac85c5070e1c3c45185db11f24904373873b10ae194c07189fb0432) (ReplayFast.packedGroup 6 0x3bc074815702b215ec09085791522190454283410c42056c5208577152a145c54d82d702ba27d40898a9908be08642e0814d0b8a481c2ed85dd22b62a32089c09b01b203bc074815702b205744fa815b1482044c00a8a8c8227055c0ac815d13ea056c520826501cf004c54040d982ae036404d81591516039c55387a4822316cc2e2844509b638f206cc09b06d205740ab814d02b20df42dd80e30afa27ec08981210f060444567845f01b21d543ab8b8f0cfe183408c873d0d321a6c5648ab70a9e13e404e88531ab6222c29084a48233056404d80e302222b3c2be8157022604843c185bb06fa03643ab867f0eaa2e3c306836905ae13fc097811906d504be0ae815913f62b3c22f814d0b8a16ec2ed86eb11f2228c2a884111589036608c815d02b2026c07189fb02222b3c22f821902ae044c090878301b215f41b48087029a1ad439785531ce239dc3278e63025e1cf416b84ff10ae228c3a188f90dd504be0ae815913f600540098ac30bf62a8208cc15d02b2026c07189fb02222b3c22f821902ae044c090878301b215f41b480870b820e0c0a6837d0b7618843b4891d123e29c432a85db025a1d5435a8553114613fc39e81190e0904b61be85bb0c122e3a08cc67f123249ec48f814d02b2154c3a488a3064213e455b86a1159104460ab8159022604843c180d902ba026c07189fb0afa0da404385c5070e198c92086210bb604443b486b50e5e246c48f89210aa639c491881190e7a31440098aa0823305740ac89fb029a0b5c27f86eb11461d0c22b88c7158e083431d8ab0822703640ae81590136038c4fd857d010e17041c18157029a17141c38113159e198c92082f30c6e18c40888ab1158e01fc08c86b5041a017c22b8d311a821e143b6874d1a7a1c0469d873d0dc61b9463c411381b2056404d80e306d2021c2e085b30706055c1ba815b022604b4097873d08ba145c55e80c5015636343b68366825f18840ae815901c627ec558805f08be08643c480ed0afa0da4553814d09fe04bc45187c5105a236456e81ef0caa24bc2ef80ab16a504be0ac837d0b76154c56981310ea904b604d80e302b203642d983750259044e06c809b01c616cc0ac8375022604b63bf877d0d6e04b439e812f0aa62b4c098c719023104be04d836909fe0b5c0ae815901c627ec22f82190f1203642be814d06fa16ec1c3870f10ae228c2ef88f915421b9c33f87570d6a2a94190885b156d04b62d983750efe05740ac80e313f6117c10c87890afa0da41c18157029a0df42dd838702b6117428b8abd018a2b2c05582c91afe13d46c1864f1af61bb43ab8d8723ee1ad2089c15d02b2038c4fd845f0f1215f41b4814d0c4218fc3208ac700c20464089873d08ba145c55e8acb015613d4303411389fe044a08cc15906fa16ec2a9854f15a62b243498756822705740ac89fb08be08643c485c1029a171445187c511b221f432a842d0bb617741cd83cf158503660ae81590136038c4fd80ed06d2021c5538157069e0d341a4812115622af400987a31542206c1c9818f030e0eac6e8863f0eda13da04dc15702b2046459180d918ce026c1a7834d02420bcc5e4409b82b204645668157164617141c380d918ce198c9208111080e0c9c2b0862102b629cc04d8c6909fe0b5c09e815d145e021c0a68113024216243b4891f1242228c4638457041a315431d8bc8822717141c3866302ba28bc0ab8b23029a0bcc31b8bc918aa08342c3845710ad04461be85bb071903660ad811914e6026c63484ff05ae04f40ac8acd02ba28bc0ab8b23029a0df42dd838701b2101c3aa87570226044418f832317f62e94009885b16cd044e0ad8a7302ba28bc0ab8b2302b20d3c1a6834902422f2460e8261002624b45b34111825a117c10c885706da044408987ad0fe2022409380d0825b086409640d9843213fc16b832701b204b6098812f02560db43d687f105f10366193856108be086427f82d710ae16a40968129073a022408680d8813704f408c815b14e60564566815d145e055c59180870b820e0c0a6837d0b76076404d82d305920b3c5b38c1d17f6314422e8c670242117c2c482170eae1c0434a84070d6e311c2b084fd112d085e0ad8a7302b22b340ab8b23029a19fc350869b18be101c2ad84f916fd04f608c81571646021c0ac837d0b8a16ec1c387890f061e1467c8c670242101c38c83892481026e08c815b14e6057451788d50232085c0ec813d02ba28bc0438c510136117c633421782ae2c8c0ac834f0692048422e8c1c83b3056408c8acd02ae2c8c1be85bb063e0c9c5fd851d080d026e0ad8a7302b22b340ae8a2f02ae2c8c2e0814d06da48fc3f8927b002a311c34a81d918be156c27c809b10ae04ac06841d98cfe1a6420385610e9104f60ae8a2f042e08645b38c5118cd0466043815d02ae05340ac8a55027a038418c8a0d023216842d285a309f213d427e84ff167a2cfc5978b4303b2145c090838b0ab2231c10b821915f209945a045598b82055c16982cf15f22c4c3508694871717041c181571242244c3b386b70e0219fc34c838a8a2f17042d9838306ea1b241b3c70318521c020ecc15702b20cfc1a28b1908ba048208cc157027a03840ae8a0d14aa04640098af88233055c09e80e102ba283452a8087029a05641be85bb03b204641b382c905ae)) (q (ReplayFast.packedGroup 6 0x5b41d283a10dbe066425b83b10daa18dc30246c580863cf479f8f39235e22c45dc8eb68d6b128c75846a389463aca34dc76d0b491a662c1855b008615e477b45a38b9a172c2d183f28d2f0edc0cf89be8d2b0bec2918c08881f103c07c46938a96021a0c6c18d0d19154e26085528bbb0bec29192ae8b07160c2ee8f0c8b730c3c2d885b88c233bec689857b1dfd17762e685dd091e48dc30386108c6b128c75e461185da05842e691af120a3cbc7958f231e4e122c39c8b2a8bbb1734122923705523bdc2ee86078eda169479145dd8b9616c41f985b9061e150479145b986f60cac19685a68b630fdc3cc45a78b960fc459a80568b4b14fc18985a3881e2faa2c1c55b0b05168628383ae8b073c340b085a10af2172c2c145a1842e156c2a984c11d9d15e62e585788aa7172c2a9458587e20fd41fb85151469160e77d8f07087214761f8851d07e9127e444849e8af7172c21c84db075e0fc40c283f508d22f9a2bcd1d10f32158628a83f707e51576251825d235e22cc3cc87dd10220fdc0538c570216210a2adc495092e3b122acc4950aa711ec440887f22ee463c293c39905360e9228ec51507ee266a28dc163100514660b18c728a2f058c44244fd86a225ea27cc02b197113de0af91a88837088420d44f582a61c3a276c163183d12962eb8af088bf057c8d7445d82be1e8a222c02b19c5070e10781c282630cac09843118c1248720e3c00b062104be27f812e838b071c1c081c4885b18245ec4415843616c2203c5d513810eae2ea8ada86271834189439d8ce2482a1c9c67110b1061e1ab8186871b0cdc613438b8a16308a1c4c36317e50e161b1883c86ef143c34a42e985d20e121b6c5050f15025e239809686d70ba42dc436986ae267a1b3c67b04910d1633d8246864f15d4479432187ee0fc218fc495063747cc25f8cde86331d6c123824505da0a04481877305f3145425b848c85e70f041cb42d787320fdc1f989011df90b4e19c856d0ea90b3e194827e85930dcc1c082b684cb13141d1426183ce470c31782199736205a10bc675055e0912106c66f0d6107be2b3875283b3086c0fd41c38c4e19520c3c727027b163c3be41318e520c2a097c2d70dd104b633b85d082432274347411982ba055c59c8a3b00be2f7a089c67309b61232088c44117c903a63ad86c281cf174c37685fc81b3174c37685fe81370e0c1be8278810f055c0ac81051b2e17041c1815d02ae05340ac837d0b76056c043809b01b203bc0748a4113ea044c54c87890432117c08880e70c420464090812d068a1d543b48a9d1232247448a8553063649ec53887c50e92195427f867f0bb61c1454d411981ce1884088815901360364077815d02ae03a44fa81131532117c3c4814d06fa16ec098811909da236445185530a9e2a7454987550eae1c6434941198136036407780e90262039c088815902ba055c4fa81131532117c10c878902b6290404385c1070605341be85bb070e176c08c86b70eda1d547388a9d0aa60c6c309885310aa228c3ff927b24621d2433f870515360b5c2ef863506da2a04543833f02e2314c54482ad038504662ed815902ae17041c187031536177454685c10b8a0f42073c11102b2026c06c80ef02ba055c07489f502262a6422f82190f12056c52080870b820e0c1be85c50b7604643ab8a9d0aa60c6c07381210e5e0d147388e770c22188c3278a8f1522398c09784f509fa13fc54a8a8d15361c042f786c508220f9c2e8412f82ae056c0ac8a410b8205343e28857122a0b2416b876715122a6c35b82c081cf056404d80d901de055c074812f150e16ec1be8757153a0c6c2a9811102ba27d40898a9908be1e240ad8a41010e05341c3813110a649ec3a586130ffe077c0b880e6825f03640ab809b01de03a40ac85bb06fa1d5c54e831b0aa604440ae89f502262a6422f82190f12056c52085b3029a0dd4167812f0efe1adc098885510ae48c419f86351512117454d413182b2055c0ad8a4109ea13fc54a8517153504be04d80d901de055c0ad815901d2290416785bb06fa1d5c54e831b0aa604440ae89f502262a6422f82190f1203c40438aa7029a048439783451ce239dc73e836d10ae18443118687112213d46728ac10a4d0466088815901360364077815d02ae03a44fa81131532117c10c878902b62904043814d0cfe046454e855306361d2448888a309f213d427f8a93152a2a6c3508517150e048416785a6823319fc088815901360364077815d02ae03a44fa81131532117c3c4815b1482053408c869b0d4e2a6c54982d709fe153c42a92310dd6176c1b541198b760df43aa811102b2026c06c80ef02ba055c07489f502262a6410c878902b62904043814d0b8a0e1c1ba8a87062a0b3c08c8121171e0d14306836d118e1eb449087690c4a2a141008059011200c420a81e1151e00f43ff411982b2055c54385bb06fa1d54335815d13ea117c0ad8a410b6605341ba877f0e321adc2e886930d2e2a4c54d854f013a358c387864f1acd044604d80d901de05640ab80e902b629042d9837d0b760dd42bb857b0a3614642bc8a9502422a4408c877f0efa1b4c3678111151218342e887330eae1a8c3528a93150e090c04e82331aa904660ac809b01b203a4077815706fa16ec08c831b062a2a7454387570d4a0dda08cc0d90136) (q (ReplayFast.packedGroup 6 0x3be2442c5cd00160964442889693f7087c04a491192223b141298f3c93d3287448589cb8ac612d24e0c4cd01f1267e3f080a48c23173436c8611038e0fdc2088135033224b2308c00b0b9a1b6430884cd01a9184600585cd0db21b5c26681c7070a12d46018a6d161e2fd4055861092f70f34302492f82da1d8e3b1880c925b196423486048acf159c3a7492782021532490c54d0b5a162c97548979216122c28084b50b5613aa34dc4470b1a164c48542d79e0e1734758825705ae3bf4480886510c220dc458915f0d1e1a3414087390dbe225c78542d79d623c1c12b85cd0b961a6c78587390d1e238c4728863106e0b5c11b854105f63b82362c185001e1b12488c25504ba3ada362cf231dee2444362491d9e661cf479c491b9da61cf476c4919a356463c44e816d12270e5c2f1868c92233c7c0c2855311f3002c76748f3997e1a3a469d18f05e5225e3b686d690fb172c1fb83f30a2a11f411a887f0c2e2bea3e9c47b230e02da351d26b1939168e155824486331db42d14259855a09120c2c5cd030a096424783190ab618d40af86a31e2e3da47a691af0b9222cc475886f10f21f4c7a38489096e136c26e8f6b1db60a5445180e91dde4a2c7b647d3891e10846bc83a1096e0e3c46984848d471a8c3e984a302be123c2e68ec3235e22cc8cf88eb091212dc26d84dd10fa057c75d8ead052a362445180e91d6e3abc47e8ec88fa7128c0af848f0b9a3b0c2e4886f091212dc75c8d791d750c6631a87690ab60c640af848f0b9a1f4c7b491af11d6122425b84db09ba3dac76d82950d8603a43ac85a51ed91f4e0af848f0b9a128c76191af11d6122425b84db09ba3b1c75682950d8603a43ac85a51d910c6618c87688ebb119c029431982be123c2e683190b9221bc2448f470d6b12dc6584319891e1734244815f091e225c25185c910de17342e58319091614ac29a875d01f2103435a83f08ebb133c75646b5896e10641d288908633057c2518ec30b9221bc8d7919f1222172c3288319096e10642c9844d074a30547a2851511e50c6625188970b9a172c1fa83f10a5614d420680f9099a3b2443e83191d6d18d635a8f068af318d4788425984b21b1437544fb9e821cf47a242598af2061477b88f902be172c8d787990fba0fdc1f8842f04b2003413d8edb02163b1406380a284b33c3447c8913257e47fc2e5879907ee0fcc28a831302be46bc8cf85cd0bb2176c12c8d311ece1f4c0068f651db20c646c48f3884b31e640af85c910c60e5c22c91af11621cec204825504ba09647648bb10e720bb43888689068a1e0c3ad875d09f61ba468f8b5e9227057c7b488b31022067c6438ec2922317342e585a50a7e243e1fa8c151207166422648f98b961e641fb83f307e234142958535089a1e3e233878f00a523ce7a48f3117620bb41a247d389b617342e583f307e20c4c2958535085e03e437987618daa2bf436c45799e1a15e447987610fa63d623b0c7611e4123de3b08ce509823d02479c1611dfe3bf41ebc5c91166218c8e8839907ae000a46dc80f02d915e67868ef70af23c8a3e9c7d30e763d522bcc1610af11f4e12e8ebc8af7158c2b583f2830b3cac77b81850b9a15ec3e9887d0ed222442ad848f0946236c24484dd1d59236e14a88d982be235646a88b29183228c44488c0830b3bdc0c286c491ab1ea43f748d38a2a0f6a451c02d00051d4e0068ece8c6b1cf478a41858fa617342e584310ea6123c4488439030a0fd42ec88970bda0ebc2c586350ab517b62e585ec912f34ec2518d0a8c6b03e426584888ab718d42ad8f588c6b125431a48919e8e128c75c47538fa63bdc2bd87528bdb0f142f680f91117163c32147539116172c3a98f47087216c41f847538b96057c459879910220fdc1f88439033e1d4a447c8dd08f1222e2e584311e3234547878439030a0fd41f885d907ee0e6400688611d9a472c44584b709860ebc78983c50a6a03e2445c5151e2a3c5c68a84791e2614d429f80f91e361d3c265928f0e7233223e9cef70e921f4a442c58b09d510c6218840d07e121f67b584a31d8d216e43791d710b30e9442ac419108733fc1fa483d876a208e9528396902b057c8af8831106a45dc43187a3074a0f541cc4803876e1ffe1cb87f5a5020e8a3f8ced50a7e3b7a3f7c19f03151f4e0af85c910c61f3e1db83968f631cf479047ad9e9e1cf47b2478b8a7e0c4c46883f48ee71724293c5cb10de218c29347698d463c5a3b2c50b09111d860af87990fea47423a9cc871d711d2e40a847a8af715ec77b86c50e933ad42518f2a8e8f3d3439e8f628dcb1b948af47438fca02da328c2550ca112ce0cf84f3105d12c625985b509611d060d0825502d91cfe5cc83968e7b0ff43cc473b82be46bc459879911622044347861702dd1c3643189008d8b057c79086c51e4d1bae77a8efd1e060584362c3fd16391a660f192fe8c233b4c1fe8ed88c0f0ff44cd45838a3e47422bdc5830d32181c36286eb0c221c3412a85cb1e3e10e41f883f70e1e128c685857b1e451c3e0cf81348e1b3d1c69d857b1eb11bae6908f350af63cc2362cd151e1e15ec78946078d32160c2e686070d8a3caa371c1a1076a26fa362cef70086176436282550dc6128c75a46e38b9616c437183f08dcb0a0436c46e3883217348d788b30b9222c4408886f0d1a) (ReplayFast.packedGroup 6 0x1cee12e873a95d715141fa4ae9851a3e5a573c25302d92b96129828d15c7067c56fce3b02d92b7601487a48c3f1cdc30f427787ee09dc1d04adb876a21c443283a1053645d2551c53f07ee2a8a56ccac31f012b460d0816c90b712fc147818b10b6206a561c1a115852b3e3ac862e959b35644184acb8a2a4aba564c73924752b1e3b68644958b06649384ac3851a062a55fc24b02d92af6438888910b12aee42a839e956f134c1c94ab58982478c3b44ab1892a095439d4aafa11606a4836461d8b9245cc4548863114e46ac30e83949557220460487e5154b03ac05c4aa387ea10649534aa1892e094c09a4a9984ba126454c4a9d84ae0292484c83712112a6e0d588db88ba236a54cc0a5178e321a30acc9b0c2a0e5254bc3b715d92a5624b8396918313044604a93876e12544034a8d876e125c4034a8b876e0e82544c4950f3f1484016879e950f24cc1cc4a8596ca217a540c3b710450866316821925fd22d61db819f018e22d45a34a738a464742538c4971f5529be24b81ab14db031c1e082f3116b2d24010461d916a187252ac2ad0db129362e985cb0eda2e142164a4b8772291e0d58b1a948713041d24a41892a125c7e54a3b892a125c7db4a2f8832208a506d16305e51a6634c864a94032e748d049cba3c2217a4dfc49712430ed4403c39725021da23b9c3b52356463c44d816b22ea185630a85e88ed313041d14747892e3ad2387c5010959039602780530ae6493205ec0e5001e02f22bcc09500ad15760168ee2817b039405e85790b9a15742478489096e136c26e870f0e8e057c12587730ed11d760cf816c8e8f3bd47818efd1e123b2c0b083fd052a22a48d788b3231e1f9c3d483950316006405b470f8b9a122426584d50916172c29586eb06fa0e0c13f46eb881e03e421783f08abb092c38786eb0aba1d1a2bcc55b0eba092c375815f0af21dce0cf88068ebb156c387cef70496172c38783f707e20cc43ae838112411d760ef875d0ee51c3e3878f0c92430cc413f4915844e08b402948f787ea0fc42c585650a95224678b84951e251d2621b840e8c6b013c662805481cb02f4072874889f70b9438240e589f61734072848f091212dc31a889102be17244378cb091df0f040d589be81cb039448a47478e8e3c1a3f8c1f3032d1dae194836686630ccc198876b0fe117ce1c88bb881cb3bdc27d815f0496172c4778d3b1ec63b143c58f6d0f3222a48d787a507ee1f648d589051a0a0fcc053816f1dde145407285f291df092c47747f186f60ccc1988095009d154e28084b489f7156c2a984fb0aa6002c3f888f71e45246e156819691ef002c0af88f712351fc677f8efd1e063ac476583fd2551154e795824b0aa63bec39d8f448aa73bdc125800b0e763d542a98ed8856b2e7c1db82b48e931d243f8491d8e721c5230fc16f0c3e229c40544fb89f63bea48acef704961d1c477c73b1e4d157639d815f0aba3b0244bc3b52599201e403816c910f0abc9324885a46620568e2847a8fe302f41258ef71e3e1a5c78647b1876e26fa3d6d2e9073102f63a480bc8f1b21c41d1477383be494a3b5c05508da013a362c3510175103e206840e830b1e3402940bd830a003c05e4611865a49322dcc3f5182a221a05ec185017a1b122d3d15f015e02922c4c5ab0b5a12d2293c5b70b7a12d227ec76d0e5505164328396825f16440a240c19dce3bb42108ee4817b176405e80c1025e3bda16bc2dd242504be005852705ae24442e685a70912123428685890b5a16d423a8b0b0a821d3c0a284fd025e02c40578a4c89fb2c4453784fd1821169e48885a70b71149e48885cd05ae1bcc36c82810a4d16e628d8f388b4f244428d873b1e79149e28d8f1c85af173407ec48913961232060c0bd0bb217341a2800b048a0a7412c8897143a27a41a885630b7a1704284850b01f902f605e85010a0e0b5c26684cf1dee244453685cd01822fd424585270b131eb448d82911239149e23a853f0a82159c4fe8c0d161e13f60558edb1db21ce43f840c1817a140416b84b7099a133c77b89110b6a0a0406084fb123a1ec429340c18b9a122c48880c1161e14fc2a085c70ace303c60684fd05760de4186924d17f22ae438580e11de513f61b7837303be49342d885a685af02f428284cf0a0613342e085bd0b6a17642e68345048a0a7444b835101fb3bdc16b841109fa0dec0dc86050cb6488c11680fd00ad13f61a880bb09fa0c0449042d78a7e15042dc40bd817a002c16b4527902a3d2a16bc5cd09d616ac2c584b5091502f644284b70bb2176c16b8611122202f429381c70969149e26f84d70a4e04bc5fa8b0f0156035453645278b9a052c1c2835f0dae17c40cb412f9db61cec76c40bd9222135c35b84b70b9a172c14080c1017a0db4369812f0b6e09f422683f1140104be02185cd096a122c5878a6d1816303c0978589069e23bc48a8add0ece04ec38380dd0b92146c49085271e6118460218efb1e0a17244378d790ee63bf216bc88509ae137c2ec85db0b9a172c31082d712221dac0e380d5096a122c53686110a7e10c42b380f9181a34ec69887391a8118465fa891b0c2202ac2f88b0f032e0d7c0a5476b9222172c14080c1017a1dac25a857b1403146c48e476b8da62c3c5368c0f0b121adc1b686d31816303c097834f1a1a1daa16bcf0305ae)))) (q (q (ReplayFast.packedGroup 6 0x2904539489185f64aec291889114e522b668684971f7622b4686471592121c52456c8af001e22bc17d8523092a123c0b18007182222b47a348af85f64aec291848f015208c445784b7112219a43768cbf0db21b5416c8ca49123125423a90c7001222440148d12915f148c4574d0d94e6058c87780091a1a22ca690c16323a234845c84a7382c629ca3b0c6ed01ce180c115800f0cc616bc2de84e50ec12ebe3348bae9b1b12fc6c68d2e84ef21bc13b4c5da47a2efc1d04b3b945e34ba570cc5d15c2038459d4d8f8f3e43ea6c6c41925dd362e1fa871f0c85361e4448865092a3022627c60d189d2bae3068aea90930a340b184c1235e17243d28b910a361f9c43783150172290c2c38067109136163f380ef01712c8e1da8b22959b13041488519155603c40768acd248d2aae2608aab08fd360e0d09074908b211417e4d7f8dbe180a6b8c28d1c3105460a88153014535b628086d89ad705fc0c081b50851244e870882f804e3a6a0a7c14f02a602ca2d3c2571226331a2afc49704ae32342d38cc7097a20d441787df10c6227405380a5072e1a342af845909e935962358d648f071e0c3c2871299b71fac3d48cda9acf180c6b2c22b0cc5358e01685210a2d357e30587aa9a17342c7cd48ad915a357633486ed0d55222e1f2888b0a95356e30586629ab3206c9694d558986333a6a5d1ab157d2cde2908b369a87470c77140df81be028a5acc5950eed1f4e24b80c70fa51f5e8c3847a868705847f84251849606643eb40c9851a058c261847b110222243f2916711ce20dc0018731016e35cc0c586c32466491c0a7834301920194105878316b209446a2451989860a440b191e90a2e1f9c8cf80b901de491a1ddc4c30522058c28c41a782c61e443d091991c46145c0d281a705ea0bbc1dd8d41897a3362697c49707e20fd41fb85151a5d34fe79788d71e5534f614791c29a7745ec8e14d3980463a3269ac60d11ad34be46e8be899bf0a3466f4d2b818e02da690c0f10f49347e2a4808681ef049c07b4d1d82c61e7a3d0c1630f41326683b8c992161345e17d911a9a27058c3cd91e90a2e30763fb919f1839343e367864291ab058c14688d49a1b13b4797488d911a1322685c253092e1772684c49523a11a4e2b784ac861b0dd42dd837d061a1a4a3a2c86305e51b9e3a286e699ff16543be4cf99fe20a4485e4c9185223242096c609025933de146829121951d8e3b18ae699e300a40938cd523d132d6890866b22391466605851b0a32123c65a4ced85020312456c737115933a629182fb182300a40938c1123d12fae5f586d48c3f092c30f4ce78dda039c301822b1b911d2e6b984c30e95338e261829102c646bc5c887e723961cc4077847e8d631b7c3584cdf910222248b388370316487c9194cdb8e6235cc032800299b3124c2488856996b1b7c65a4cd58fce02e2667d1af11d603a2665c56b0ade09ea664c60d07e920562618815248d234e46988a8998b00ac78645a7892e169a660c669197f1bb43584cbd818e32e612580a496930f040d482f316922c6a65bc6ed0da9169e12b85a6996719e49044caf8dda0604169c6b105a61ab2656c3c30cc532ae3069216995305fc4e28278994f095c5c04ca586ba0ada651c1631933473c64c4ca186ae1dfa2b8c571082d327e0158f2299330a3428d921f031532560b08adc992700b43d24c919fc20a348194c8985f64212642c60d0259320e1469188826704cc6d94a0d892e283262bc15f0342315a30ec40b03a61872640c2ed047131fe0b0919898f70a3466d4c7983ce01ba489c831106a20bc8b38863113a244c0c547a1851a1e8263bc3c11c4531d613c817898e70ec49854c7184ae146a543c4a307fe2a1a629cc5320b531be06380a498d300b48684c6787822c6a631c02d21f1318601690f4948f0f045234c5f83562b9a62cc3bb080a0e5262bd17b25a531560af8adc98a700b481f49cb93960e62628c15f0f49313e2a283f28d4b1a943964c478816008c8cc4c298e9214ec29886ea984f057c7c74c238052388a60ec0f7016208e2608c7f901ed169e641839910ca1f8441b85a691eb23d4598474987ea1d241f94c0f86b207ea605c4c319c930261cc8c038ac211f25fdc28d23852fe617d90ee97eb42d42e990ba97e743ac2e990e497d71b641ae8b4a97cf102c5efc1d319012f66016852123352f2624c847c864b0ff41924bc785be1c125d8c4231a6a22da10cc64f04310f6626083d8974b43542e990da87b3172443791d7148611fc1ec87a4973b2b3411c4b6796ce17542eb914e971f15fc3294b85876a1da25bfd10b0ba6445a474d07b0ba64202192c02d0a4223a424a8324950f2a1c8dc4b65892a2d925b3d09d0ba642625b2c4a31f5d2d7e1298fac96a717542eb910e95f3049c57c4b45a0f2175c8824b439686428c2ea91529687175c2e990a09233128c48c4b418832469a59fcac30342204c8d58ae6959f2b3c36e4b3d892a2e7a59cc40b23612cbe01280029657074c62b4b278fb220ba592c4971872174c7ca4b238ed22ad44338515231e4b6c1f94b21844e490258ec5610a2d2c668d68236962f0ed454a4b15881645d2589c25504a63eda588c0250f451f2e8db8ac280d71f2c0354b09898a0a444ec4afd9c762b9a57dc1c902f12be626280b8956f1bcc55b4af18946) (q (ReplayFast.packedGroup 6 0x206a229c0ed08a6032475a4453851a157c75a43bb849a12540b08f290776130c66d8a3887770a342af8fb4849b08e41468161049a26c47928f2b100234fc6aa8f2c849b05848868f29223a200488f8cdb1165032624b80c884730a3407681610b3e130411c85cb0b9e4b5c126907b21020eec28d8ce52106092c2478cc0849b130414681611166146c4558849172233943f587a9049e0934129917705ee124c24880b9029e45840c583a50746082c22985871aa2215a11cc59f17b2130414680ed157a1fac41b80b9047204941769023021214541db8ab4973b1ea45ce4bd989820a345e2c3b7033e30b25d8c15f17bd28360b08a0c975f00ac5d8496b8b9a25aa20dc46f08352d9e6308c528f1718343c545a58cee1692555c5d3175d23062e98d5c8abb19cc12c4455805615720e1c455038510c630584308b3f23540b190750b3e182c45987498f5200245ce459f84a2058c3a4843907ea0fc428a90231b4e41ec29e86eb0b3e0eba3a4c00902c6473c5ce45338a6614f43a448ad90c6475c1ca88ad08fd168628885a0915b12dc1d883ae90fb008c7954807851a067c1fc892e8f3f43b440090ea8dd70f1409b46958a2a0422299c7490a661baa1fcc2531f55094607880ed04a203b4078869502c623048794251876a26fc55a85211f5903b607884c102c630bc07641a780523c92076c0ed01e2130434a8163000e3c9455583b70052183440340ed81da03c20d2c18104a205f2078c0f1034a003c0d3802d0dc9069e858869521e60a340d3907707f243e42eb8be687f312542d38fac834f2cfc7d641a5834a13b443d81a717b2439a0d2c8150349069e07890e0834b03c434a816321c200b4290887d05ea0bbc85790e51bc237744568791034e1e7c6b182cd034a0fe46a04add82c6320a43ec521005a058c6b1879b183a47a23e5cf9717320bca25ec41707dd03c6078800f097a1b9428cc0291e3d12f600380f181e212f43e58009163a146485e47cba15e12f6078869519c643b488880091e5a00a456e40f182c603c43e584bd10fa172c004906b0bae3c3401484ed111242ec24a8c03233121f625e87cb00960024786887d217d12f63e580f10d2a058c25e85cb00122d9c38386e500523c9477b8d3f092a234a5cecef717f641fa5b3c28d15562b740148a771e5d2b760d48790897b012c07887cb15ba00a400484bd1e5d2b763d088ad0f22487c6444aab9e4a21f488947cba15e1f2c078828d20ea175c87584951a411f2e85780f1194641d225ec28d14ed03c60788009097a3c3401486e582c61e9225ec0090d2a058c25e8651a39e2b0a25ecadd1e4903c68578aab0b961a5414686510f962fcc6f08ddd21ce0bd41778ac30342206c40988190f224ab43f4886323ae46ac8cf80f1039e1b9462c847d02da12f46614aab80962aaa58ec0291e192b3659f8faa95571a545558acd217e1a546858acd959a444c0d08791005200247974acd851a0bec43e8239106200248b38ac31e492aae34a90ef05f642bc3e5c28d04721f2c872476188de488a34ac7610d2a2b345468fb88ec31a540b188c10ec22a965468fac8ec31a543b085d315262a347db4807963a308a3b0caa50d2a0e6c054847500962aac33488010c161d841d88807091e357465f83350eaa16d42db83c8964b2a4c8404aab95260edc892852315692a9634a80ed81da2a347cd489188de140c1e440ed89820a344488aab01e203b45ce4891851a13040b191e90a2e36143d046e5954a08e234ac695001e1b9243ec16319d11b960b186e509860a446788695102b001c78f46e58dca43b234ac8150dca21f444884c319c61a546b190b08d2b2a2467184c305221a5485f489182c6224487d88a310f62f6488c48919122449c544c60d1b4122460b1852305f630440048f2c90fb1b948768ce3215d20565928891092a21f437285db1a3a20545e284c3052232347d64815892a058c3068b6709860a4440a847b11c233c444083f70fca02445448f0c978b058c6c74b67a17a0a342af8fb88ca312543284b259122125437290ed0986205423d8881215e1f94544c73101d61462448c6e521d6448c0b184c3052233c40048f2a90fb21f424a86e502c62244605912691231254372852305f62f1440a92bb0e72433243ec6e52246130c148869522491b9654488910ce221f437685d3005a058c3724a8990fa058c5448163114621ec5ec91168dcb34742478cbf04961e8c6b184b7106a1b92456c16318f521f6448887d115a003c59285db185217545b3906f051a1adc2af8f9098532c945f3c16319312c9600788d5216122b644890e110fb21f4007887d009617542ed80a9046230a45f38009164a18340b188ad181130a633885bd09a20f1437986d90daa0e4c164876f1a192f9e43e804b0ba618342ed8163001222b46048497092a35a46148b7f1e562f9c7534cd999b20ada686c2b70cc6336616d8604915b307c3068d1918522cbc742487d8c1a36842ed804b0baa22b443e4cc3849a336243eccc317e641d4003825502c6439c78f802910fa4662661c60d1985302644488651811330e8758495215e41d4328c651106a329643191d7181129ce21c847d121314545f248af998621fa456c49517e5224644888ad0ba617540b188af00122b7479748afa29a42545589148912322b42e98891001e) (ReplayFast.packedGroup 6 0x5844ae89af133a27844c880cb0682193c18b890d03d52766842812724ca408a4b8c00f079524fe3708970907f003c83a434d8ea22e4c1a687548eff1314021815f08560e944ec886d024e23ac81180e911fa42122f1c77f147e165448542c3898a0ee41d188670f6e2c6c61341df8a22010c33d829d183a077c005804304ce309c0af82e105ca3f8c161834982be41ec0079075018e0ee44ae894512a2177c1e7846f12b50b0e0af804304ce3f8c83d8c2704d2420417082e5053a031c0af895d128a178c37089512106140c36c41df80860a7460e8267184e0b8417282c306f20e041b885110cf6057c0b085db00163f8c0638007001e25744a6894520ea077c4a382110362207c41f893f069216f4281809512a2005c491493f82be255c36c84c521050d260b18161127e1adc26b829702960d244a1493f82be3bdc27590830b5e164c2cb85950d76025449f45118086144414e8cdf85c630724dbc5070a1a12222d1c6e113b5144600580d2813b010c0af9079013a3ebc135826f04ce05848598aa70a223ff406980c70b4606cc0db80bb136e0a9433a8b4518770d5c1244b458cea1b5c62c8ab58a0a13ea2d1c04302c242cc55a82ad001e168a55ac04302be41e404e82670a22034c135816121662a9c0cb800f0b4619d4124835300f602ec2038221043e07cc87f89392206193c88045a3a1c6010c0af9079013a3ebc2888ffd018e099c069910709d213144ab409d82be41e40b090b300862d140da8c3b0b4619bc02181612166057c83c8b45036a30ec10b9107036e43fc04e86ff156a44125a2c15f20f205848598043168a0a7466ec17f0b9a091261dcffd1f5e027406980c712952d160af9079013a05848598043107205fc88285cd0baa091487f82ad220e1bfc55ac6e11349027655a824b02be41e40b090b300863ebc04e81b7036a14447fe80d3018e26dc12cc67504b126de87f9105220e1bfc370895c8a23058400590b286d72bbc0c0409d956a02740b090b3096225f40058ffd1f5e057c83c81612166031c4aa836b01aa274c28883ab136e178c87f4ab582be41e444ac0430d0b2a9c5ce4575808619bc5538ab4813b05848598faf0aea002c04e457582be41e40218aa7173a441204ec09d013e2d142ba836b0cfe1a1c19d895e8aeb123c12588950cfe1a1434389e7067715d419d8756912b010c0af8894968b123c021815f049625041b589650d0a22565a2820d2209070e31381c3041e30ea359c17102e61aca0a4c147000a0522162c23b1af9098e162823304c5214e18088408a53214c44a852899b70d4415f44a58cde09bc2524cc384464a525bcc33316f112a62b4856f12c50d362548a72842b057c1da8215074104ee1a6813a8d8b0b643624cbf836e20e2633cf97035247b46334cbd8cde091a4c6c1a91319329660e834502fe060414f82a715dd326633d8cdd23d20a043ee8cbd048932362b1858f01f1320e0cf91f102d931ee0f981b9032d03de01480f6936326c481590270a3e40924d8d09f0a4a148c84b49878cf612342a989638cf6122a31dc57b13611196232863b252524c64c3893112c5318613382a1183926b613785d702f526ae36884df055e085c4cccc2b01891ae64d586b90d7a26b249bc96f1332017c49b4c598cea0ab436e4c4586ce31141a24c538d0e1a044d24c4998923e9c7d04c498946125c8644c2986b609225efc31517bd307633d8244980719d433c877897cf15bc9264bdf859a21325ecc37b24992f464ab89a9015625ba5cec66f04de2ad612284a5894a091a4ddc7b7033e26ec0104a738cda122a31cc6ed0cd2001c0ca81910dae036431c83610442080251cd15f106245dc13246d3836e1b3e2ea817e882b06dc2038415032d1386028846700ea09ea078c4b70baa0e6c2ca8a390d9e1b4c27085d11fe2031c0788ab50efa182c5394ab5809629ce85b8c9d216103c61b18357049242b423d80f110fe40b43ec80a30216040251cc5950eb212dc85e8a7308f622044738a390efe1b0c1ab800d189233e48564a398b2a175423a8a3894e716542ea84750eee28e696485030a0a17f43188637216e32742c290b0912f057c44b49b18a0216e227ec60909f926862b184810e1d22b601383ff07c121261fe90b69087147c388479f85b20b7c35646518ca242ea3a4d26b119119462518f9a8b4f26841ca459f82c2008c69d449383ce4362126c0231e3908e62e98bd081db17542e840c982c208e406485cb116617243d4886f15862e14651860b0e9241d2064c239164608e4126859f092603b414680c921d612542d38faa8193175c3d580c921d9167e11c828d1f2e1ea460484970abf05847da81a90782209c7d9409187823e5c048881b07ee4ae2126c239049a124c5669074892708e4146843907ea0fc428a83f7115a206c7cb43bb887641d2126c23902c209343289074849b08e40b0800911661ea45618b9c847308e4126816109824b5c45987a9106e0eea229c3b719c10eee5a98d70849b093411c85cb19450c8603c8108849b03b4126832108a603b412683bb064310e4190823916a610e424984c319be210a249c43909250c8624a8a7310fe463c1908398892734bc7db87ab1f710936076824d0776114e064828d0abe3eaa1ddd0e50f3e03260648faa849b0024146824d092a0eec22991c3194a))) (q (ReplayFast.packedGroup 6 0x5840378f9b018e057c0b089451292253410582c7036207a4414881e81270584037804302be41ac04e8c1d1f3609ac63085db0cf62a9c0de817101760cf41ab830306aa0d4c06386d7205a251c4a48961128617ec2fb8209024e25444ad81e908b6189441488cf0ca901be021809d154e057c28881df012601bc0db81b900163f8c04f80bb054a0d9c1818355000e408c77b81271286031c613409f82be01bc0db800f20ea06e40058fe303be144402182ff210613140e581eb068a307408b8c27018e255c4a0894b0a02027c4aa41eb8086057c19a826d184e4204063895712be1414280895d0d0225520e5c15f00de06dc007907500163f8c02182ff21061314288867b184e031c4ab84eb0b1616544ac896103960ca40c982488397010c0af834510a60cbc842870912bd01be00781cb02be010c55381eb03be01bc05d82ff2106002c7f19075045a41fc11280071dee10ac161819705021dfa161c0430cf60ca461382490502031c580422d82be072c83a8043154e07ac0ef806f01760bfc0058fe3000e3bdc11682c285ff0ab43b5855c8587057c84190851dee010c83e90750152131416190770c1608e4840873905fe159c2a090230286049c4b942ff8c16010c553890b0c76258a161c04302be11145d784030a2a1494748902305fe373a116c0430cf6057c42983010c12265400583350e66420c7f185150a7e13145d79076844b010c0f592f700df072c288815f06f608940f1821b03e607c4110821f20fe3bdc1169291001641d47f1806f210618e484082c302be421483e834d0e72260c49442c382be3bdc83f90750856010c553878b20fa265c102898880df10ac021815f0002305c43587cd173601bc5a689d8845b0654112c1cb0086057c005891b032e3f8c8418007001e0a0477b9075098a010c0af907d076e32c4433886d231e1f9c1cb88c915f2123c83b90230a82258a0e5c04303d6077c55385d5173a05f44e2817f017601ec113891b032e18040e585fe83d70a9438183668397143c1604093813a072c02182c30366024c10d891b044a0dcc55381df085207ac2888007173a25c411647658b1e242a116c22d1275024e16181b3012605f2254c90b12c614042c984ea87d740147538f2b153e3eda116c8230c261b84792892b1d41032e4ed89a90d76277a049c043058606cc4d6837b06e6077c0f58511132e024c0658221045a002c0cb82ad000e003c4b883eb058a16f42d6814b12ea242c2548053104624ec3b289770dc2279c4c88617138525de87284c51ffd25d616181b301960884003804300160dcc4d68093058a16b40a585bd12e2003c0cb82ad045a0dec0ef81eb0a2212dc28089630952014c411876512773cb44958ea88ecb1d9420c89251e4a1b8430948239d4e24ac79547658c261b847d890e509460edc4da461392ba24ec00989808953010c4d6867b0eca10442a080e4858b19ec07e84b5135e162c4b140cb8126010c161837b036626b44cb899d0b96081c1b981df03d6144433d8aa70952002c0cb822f055a0b14003800f07d6263c23684110f16032c2d685350b7203f2065c5cb0ef6191422689751c0237f488f910d2006447437080ca8953024c02182c306f606cc4d6899703e607c410f84a90b7a16b4309898f2216445c7d991151e4e128c00790e7077210ac41146138b96105c20880e5001e11345fb44a98126010c161837b036626b44cb81df03d6144425a84a91252262c49c89830c2626444bb86810bbe2d4a4c1c95f0026260a4c5c98b13a2184c4ea44a9a216445c7d984a313a625f42ef89d08127010c161837b036626b44cb867b0b5616d413e80fd135e08844c784a9012526be0058197055a4c12049c2c30366010c33d827d0b6e16d4288805507a2001c751809312563c9a4cbc7510eae14b44cb499d858606cc0bc49978ada258a3b2c27d082e16bc2de800f0ebf13ac07e43eba2164464800911716663eca161c2c3008630741a28aa703be0d4405d832b079f064c0bc42c383be010c33d8aa7049609bc13580bb054a48941b3830306aa0d4c00583cf0b6a16f42d682c30a02258c2a683eb000e02544928ecf1e4a3cac75a83c1018e285a161c3cf0b5a16f42da8aa703be010c13580bb054a0d9c1a9835506060d5c912826f03d60b0c33d890b0a9a1d7c1f5c3eb032e05d42e8475f800e02544928f251e5a2d8479543cf808609bc33d80fd00862a9c0ef826b01760a941b3835500160d4c007826f03d60b0c27585af0b26001c1e78095124a3c947968f2b132e3c7a161c1df008619ec55382ad0aba1b5c1b3826b06ae02ea0f5c67b09f615741c5826f16a228720e5c09d03be010c33d8aa703d613ec156855d05860d9c19480bb03961c0e1a9819689f71c0c3af876485870dec1b9804302be0ab42ae83670716001c0078963143a3bdc83a8515096e14145d784fb20ee1a7c0258541061d07ae0af907b013a077c021867b154e07ac156855d0dae1b641b38759096e137c26684db06520d5c83a80bb000e3bdc1c283b90746219c43587b717360b0c0cb81e303e641fc1a4c42b0c5d0b0e0af80071dee2a9c0cc821d044608a400f892501063a440e3805308c2495a0f5c15f013a420c83d85110016003c7f19075058613140cc8c2702be003c83a907b0772002c7f180c70692254428189568197) (q (ReplayFast.packedGroup 6 0x58403780db091e000485a807301ae42f40e1cceb0e8a238a06bc09d00860abc26f80d706cd01c6039816100de000485a8043013a307410b8281217a1b840e180730086085c04e834512160da40b0806f000242d41e0806f02c2057c8358aa700e602740218ca5216e172c1a280db091e01c400090b5072e217444f85eb0bca0664326864f02f242e42148c5b0c89070e0b0806f000242d404e84b709ba2cc485788ed02770ed46e040db80e605840378001216a057c8358043013a19ec50e86d1096e137427d90af076a0e8c433918f072e06e4328407382c2057c037906b0086027433d834301b630741b3824b04de42ec7cd81170946070c4b18a1d134e2554410813b015601ca0e1c06f02c242ec7cd84a3000242d4021809d0cf6070c1d88509072e03f4430813b116233ac85e41c380de0d0c0b08001035e42d206dc06f00e2010c04e82bf01b6242c4b1848f0275036e0b0806f00e20afc7cd815f20d6027402180db0d9a120409d84a3217606e613785d70419036e021809d0cf612240b0806f01b63e6c1a18001216a057c8358aa7094a03f428481af818e0f044a8414986f60cac57d413b82c201bc00090b5013a12dc26d90af021f0ed43ff40db8086027433d811680e30274021867b00e226dc06d40718086027403a837302c201bc00090b502be41ac33d8aa700e20d0c4d58b9d001a001485e84fb039242ec85786e10c260ee404a8471137901c60b0806f00e23e6a03ac67b06aa30a2039c16100de000485a8043013a19ec85e84fb127d01c61b9836f02c201bc00090b502be41ac021809d0cf6031c0e4894500e2248c00b895117ae42dc4cb86672176257c49c87390c9e42fc85c83050ee22104304917880e305840378001216a06b40d78373067a052402c808102c201bc00090b51b76057c8358dbf00862a9c5ce90bb00e200240398075128642bc4a489530b0e0ee40f4801d105a20a43dd8805109a1f7409d810f04b602820a4c3cd012a256c23885e112a100060b0815f00de41ac021809d0cf60004123824904ce09ac7cd81b9215e00340048343022e3c34063814906e60d641ad8949128601a402f8953166a248a0a4c16102be41ac2ea8aa7243206f40a4817d124610a40418e94837301bc0b0804302be41ac04e80011f3619ec123826b04ce092c12485d50bb62a9c1cd81b9243206f40a4817d085201ec1138e95039612dc244848f185624e40e18005017e3c34492892b08c614241e441c387360d0c00880c718de01644a78949124625143ed83410386005c43441cb80de0584021815f20d6027433d8001048e099c13592190baa06f40be8227154e01ec0a48f9b04de09240ef81170395077e0b08005017e030c49b8f0c839705840af906b0baa0d0c063895706da17fa0dcc06f02c2010c0af906b013a19ec000824704de42ec7cd82490502092c15382a9068642f406384c5016e1f8c25187d918dd05262ea81bd0cbd045e4db9212812723c41d1400182c201bc021815f20d602740498c1d1f3609bc85d80010686045c26e90af096e32c49408a96812701bc0b080010686027408b84dd215e12dc04990bd02be41ac2ea80430cf60a0411d83b719623e6c433886d231e23ac1cb8a970d82123c35890ba822f01bc000834302c2057c83585d5008602745538ca501af010c04e867b0912242c553823b01ae164407f83550291035e3ea850d0189024e0378001068605840af906b0baa010c04e867b18c2085c4d584df0ba209ac1aa890b0e52304c90c400185da05840af806f20d61754021809d0cf6000425b890b0912145424780930ba21ca485f80d70daa1d640c387170c16241c85b870d2161035e04986ed0de6010c04e8001096e27a2049c043013a19ec00084b70912242c0b0815f00de41ac85e83690126099c137823b022e1ae2000c16102be01bc8358043013a19ec00086b70126099c137823b01ae242c24483690196045e285870081af0584037804302be41ac0498f9b047609bc13386b70152175404e8d0101ae045c06381b1929a257435d8960822f010c1ab85e30b2a32cc3bd40938d6e02a40b0815f00de41ac2ea8043013a30741a882bf05b605fa000c16102be01bc835809d008642f4630809305020aa411d800109b61b3485781b1074621b43f38117016d06c60b0815f20d6175455383b106d6180a0b1c0c712a90006037816102be41ac02190bd013a19ec63080a900021b54379921312ae045e0638f9a800302a4021809d121620844b7806f02c2057c83585d50cf642f42e88729217e1454049828105da176c00087590d96061c38b89db0c1618f447f8907216e42c44e387e510f20f841fd8587016e100427a409382c2057c037906b0baa0274021867b0ba23074137826b2176024c485872903de42fc4ee809f8e7242da049c04302c2057c037906b013a307413585d50cf642f42e88c610152176c06b84d70126027c90c81170dae17fc392865b0ef9045e0378161008602740af906b217a318460e85db0152035c049809f1f3609bc85d824b0dbe1b2408b882112c6123c34688e30fbe31ba08bc06f02c2010c04e815f20d642f46308c1d04d648641038f9b0bb6058c063894512c2250c4a682c703620d3c08b409f82c201bc0218f9b067a0c0c1aa8353205a027c09380c71285045e5cb8296813f) (ReplayFast.packedGroup 6 0x2d1a0b0c5c50b6611342e083c902ba055c7188d37076e03c658380f102bf28840348a0881e305740ab8a6481df17142d9844d0b820f246988e2d1cce0edc2158a7e81af16cc1be83750c8e19142e8884f010e1c8418591fb0ef5032e2e085b302ae0df42e28375010e05a41844099810e01c60b4830e80df1ecc3744043a4d600060b08043000201c403780990502032c14f82a1068642f426187d28197035c038800108ea125c10384b10362003406540d7813205840af806f20d601c4000847500860abc24b80ef0bae035a077c043013203bc91b82a902c2057c037906b154e0604577817e81df01bc0218099055e0d0c140816102be41ac0388001049609bc11d90bb0932034c63780c70fb61f644a787e510fe02cc23e81250a2a03bc084902c81af12c4065c06f068601c406981628133058403780710002035c36f8099215e081c85d8499019603c44718863152d032e04c8043039606c204cc0710002125c04c409d8446072204cc16102be01bc8358043154e2e74065809901ae1b7c0378071000211d402184b1134e273c122824b01e2238c3ef80a5015e0272065c099000211d4021866f0cea12c40378161217a000406589ce8133035c36f816102be01bc8358001008612dc23d887f113a03c404c85cd0cde19d468082e702fd03c60b0815f00de41ac021824b04de1a3485d40d782c2057c037906b00e2000402180d70cea08b485d849904b61b6436b84b708f621fc8c780f1072e0f0485a425b80de0584857800100e201bc0b0822d2176126402180d70cea1b6425b847b10fe463c54b422d8086035c33a816102be01bc8e6906a844b1b5c392820d86ae0c3a06bc16102be01bc835804301ae07ae33791cc81af035c038800102c201bc24b90bd02be41ac23a84b103d6269c4e990b50d761af44eb847b139e21fc283918f01e228f206bc06f0362035c04e420782c2057c037889520d507ae038800102c201bc24b8475217612c437089d2836301c4000816100de125c85e90af035f12fc22940d782c201bc0388001092e42f4261847b10fe463c1cb83b102be41ac0d780c7216a255c07881b08197130c04ec00d06850266122804280df010c553806f173a003c0af9075013201c454680008133057c039c00b1fc501be038800102be01bc840849900163f8c039800f018e41d426089cf12ae143406a40738016000423a809d096e057c037800b1fc600040389081093211ec039887f0fb231bc12581cb008501be04c80710002010c03981df01ae01bc24b800b008601cc0ef80d312aa07ac021807303be034c4aa89d3134e000423a80cb154e010c135807303be02ec0d9897d13a6269c33a86d7000e246c1c2807b044225b420389d10156177c7ff41eb93a601cc02181eb0cea30ec36b41eb80e6269c0008475019707ac35e80ca83d701c4063900680df010c03981df01ae000423a8aa719ba06dc0f585cd0cea0904103800b001e060406984e900de2bba103c071092e00020f5c04300e609120efc1b504ce337206bc0730086035c66e80d700e6010c0db86ff039719d412240d780e6010c553826b01ae06dc0d986ff168a02ec33a8c3a81af01cc55380d70dfe1c042ea84070b7a143c0cb807b0c0207dc94940d7808609ac04c807300e2000455386751236002c003800f0492144c1a980bb00f6088410f81f3080e05f43828b450b9616d42de85ad030e1d5c226877d07ea0c1c208861101ca263c1f58ea3093224d44984099800211d4258406f8002035c0378363039640147fc80991ffd072e00084c317a1035e000900721da248488840738002010c14082ab055a072c80380d700e640147ff81eb097e06e60078ff881af010c15682ab0396401c0ef80d7000211d4337826f037228b42b684ad0e1e14241d5800f1ffe3fe41da84bf1371072e02182ad0002072c26184c103df003c87641cb80860ab4155829d00e2072c000407383be035c0db85d500e617fa0f5c0710002126447a41df80860a74156815f210600041558fe3098601c40e5c47501a6031c04e895681af010c15682ab050201c4000815f0dbe035c8418fe309861b0406dc8ed0fd234aa06bcaa700862e7402182ad053a1bfc38081b70baa143c300807382fe010c152829d154e09ac0394071984e05847cd804300e209bc7db80010016003c7ba8a931f55026625f85a280e7471c05d407180e2035c7db40718132010c0398fb9000205847cd82ab1eea130c1528071184e2a9c2eb81b91ad6123c74588e108163eca06bc0731f7200040b08f9b008602641558f75098611d433f84950962032e4e7809d801e13a204cc07300e23ee40008475008609143e882410cde3eec1768fb7096228ec4e989a3134e1a0c35e86bb08f64804389407382c23e6c12c804280e301c40b08f9b184e15d436986fe80e305847cd8c2700860a740da8cdc80df1ae4065400182c201bc7cd8043013a05840af806f20d601c4133834500e642ec60e82df18c242f400090b50dc2035c4f390b70e7242fc1838c5313a60b744ae89a5013225942b7861081af01c404e804302c2057c037906b04ce307416f82dd18c242f400090b500e642ec370895d134a0cec4b280991f3501ce0b0806f02be41ac021807104ce027460e82db236901c60b0806f02be41ac02180710d0a42ea038c0710496)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdf41ba808701c20c22077c3b70dfd03860ab81590205026e129876280c3108c45b919307b9017e6f780ef0e420e6c11885c10706055c0ac837d0b760e1c1ba86250016026c257827900be0bb40438101174601840708d491a8e0954186c19f11b504c624a87b081c30e1c1c181c10932095c0708b551b26067c6c840618b8217142ea8131078e081c24c82571801017e04d8005001618940778721073608c42e0838302ba055c1be85bb095e09e4186849904ae1c3c0708a27046e2c3c6c98d111062018402f8690861b0e0c1be838706ea35240988d4704aa12cc632413186ea0df41c383831a9217042e285d5078e081c0e48d61092a06a45b8409b8c4a0c34077823102ae05641ba86650202040c1768ba301361c3c3848d47030204c490e87028e131c24632470f84ae1c3a04dc2310135199611887488a2f145c0b18515106a3204043462581de3812186c721073608c42e085b302ae056c2718745018903be11885c10b66055c0ad8625061a1c841cd85b302ae05642e2838706ea19a400580050202040c33287270e5215140fd8801088e17441cd85c5149a03ba332c2310e05189e0cf8188861b08c42e085b302ae056c18686258e8a2f3a186c231061a1c841cd85c10b660e0c2e2838706ea1d5c1e3800b000a081c0e4862506221994226820301ae345469b8d2d03522dd45a7862716dd1896118830d073616cc2e285bb070e0dd42e585d7248218945e181fb082e0fc4563844c8eaf08c42e98749861a012c312474587060dd400582b88e4300346ef470f82ae056424c810102060bb4565470d80062222070c15702b22ae458780e301c24aba384c16310691c0e514830d8b660c3237fc0030f191b2e1fe861c8d8f18c42fe46c182ba055c341808314451a0e0ae81570d061b04363803f140a01a450d46c782ba055c0ac89f900d227d2360c15702b200f4030803b15051a0e360803b0d051b060ae8159143e00fc4ff46bd876e341a35dc0d702ba056467d8d310b8629f235cc1b7032d1ac622386468b7f1b842df46a391d60a5a348c15702b645dc8b383a522c212dc67646858032005c4f7468382ae0564559805f15211a061d0800310e1197e2d9837d0b760dd432f46678a2a0db2312c5b306fa16ec1ba86248cbf0c3c2a680868cab002468c465186fa0e1c5ed81e08c5316cc0ab815906fa16ec1ba830b124e021a08cc15d02ae289408c46258612347a30ec4a302c1000600088508c27000464c46118002465a2fdc0010e9117de00092d687af00041eb45e580022cba2f0c001199d177e0008b108b0700042c145c98002324a2e3c00118ed168e00088d28b0f0004605457580023422292c00119e114460008b388a0f000462344fd8002308a27cc0010c390f6600083d889eb000495044e9800245fa26ec00125a112960008c1e88c70004451445b80021a8a229c001185d11260008ba0888b0004980440180021e921fdc00109f10fae0008c0487d300048e843e180022ed21b6c00123150dae0008ac0869f000441343438002339219ec00108910cee000879c85cf00043cb42dd80021e4a162c0010f350b0e00091e8853f00044594297800246ba12dc001115108fe0009172847b00042e4422d800222aa001c00100050806000917c836310ac1d24173800230420b4c3b7019503c633884fc81af05740ab80f08197000471140998202152a038cc4d01962f6c04c83f70b82055c0ac837d0b760dd406b816907ea021c0388677103a0c244b1890b096a175c13783ad048a487406184a880e3021c2e085b302ae0df42e2837500e105a60008ba307060df41c38375230248620b1c0010f450586000919881af035c00085c10b660e0c0ab837d0b8a0e1c1ba8d191bde354c24b9199174600a40b48d9681af00240028def07060df41c383751bbe35bc5468d528197001c0008c4d17b602641fb80d702c605cc0078207019617340bb819502c1032e5ed838706ea08042e2809902e6003c92085b302ae05641be85bb0ba206440bf80cb109e190c6c5888b0ef64c0c08040cb810e08fc06541738b8217140b9800f079105ce0db85d502fe17442e0838306fa1a441d54163989a2f6c04c85c1070617140b1800f0baa0f242e88bad075619b438041638002035c6268bdb032a0e1c1ba820107ee1714920800f040e058c2e6817702c309140b080ca82c702642d983750ba232145d6867b0ef6032c427864281af003c0008c4d17b602641fb80d70b9a17542eb8173040e058c176808702c32e8c71140ef82c2081c1c385c5248217041e480ef036229fc696842b1c51058e10385c10b7612d40058197070e171492083c917b602641fb837d06ea058c2458489058a213c2a0853f0c8e0c242e38bc102c1058e0008207072a21941408163055a000c5d180ca840f0f041db8e2882c700045ed85c10b66055c2e2839510ba21940018ba307ea05a420c816322ee239c1d08e371c6a35d497c8e2482c700041c1837d070e0dd46968d611af6397c7268d9f005249f204cc5c10b66055c1be85c506ea0fa4306809881af17142e08c4d079207341c1838706ea035c92081b7075617440bf819700161b1c11e82ba81af0fdc06b816302c106c62e285c107920f043278a7f17a618a464b41638b8a17041e48be102c60004716928d1c51058e00088a9231e) (ReplayFast.packedGroup 6 0x241430c87110c9a1d643ad92e520fd04ae0ab90790b9a04e411e886f10c60e64247812a82af15d4474414d8a2a23a429f899b20f104e620c907d11d2172c39c825b052e22f448286190e2219343ac86230c8641fa095d1a70911043633984db091a145426d86730912123c2b1800f001a00248358fe31dee04ac08684a7251e26dc285908108323e3c36c86d5018e0a043ac907d04c241fc21c839320ee1044842874f07fa1ce453a412b80123bdc2e5812b075e10bc21a907707d641fa095c0091dee0ea423483c307e241ec179907710ca04a60158002821b005c2b180f9191a163436e86d5075e0b7c2f78c1881eb005c33983f5182a123421e89c081c30abc62540c580860e6204cc42324c1021e0b18835248d01c626d92548083081c521403d8c16174200bc0c5002d00ee06382c30fba028201cc3f702c1005e09c837d070e01c4018803d002e049c0f0803a802f005c01c8c4f1b2d00f600b8039189e365c0388025002e00e4306831307e2106401e8d290012389401fc00310e22a2a01ec655027200f42608dde807b00e400b860d07e614540388025028900e60438ba700720ffc2058e408073010400b81390ca200e401d80ad0156365c0ab8159103a497c6f785171bad00ee01e803a807305640ad8a4502ba056c530803913e100f60ae815702b200f45478039141500f60ae815702b200fc01e89f48083021c3288139004a0b743e385e510f6055c0a6815902b633cc6f38d4f1bf20ffc086851115522a3c0208a45093a12841ef821303aa04ac09484570fd9005e00b807180e2340a043c15d02b212bc6814017864600c400b80871bce0ffc5d480990a2a005c6f383ff00622ea419d409992c6123c0b040879bce2ea47078def0a3e026200bc15702b2005c0818ba30801005e04380471b2e021c5ea8419004a0b143fb85e510e2021c0708031002e002428a80f509661fec1d040879b2e005c09c837d06ea0c3c68c80870a2a05ca079c4c3028900ee0ae815702b22bfc541803b140903861be8375010e03841874099878e340a00bc15902ba0144176832302ae056408080f31b7a365c176809906ce0ab4043834504962e8c28a813907060df41c383751aa6340c086801700123464241c12718620b1200bc0170b8216cc2758a1d091e120a079cbdd05da021c0ab8159013204042d985bb0a9a0d9c14082ed010e2e8c16287f701e6151c0048bd50832377c3fd8c408a8f340c68c859f1bfd03ce17680871746145409c838306fa0e1c1ba860b07e211046cb8d531a063464086812701e5026604385b302ae05642dd809889031c345f44413891e272a191c37d06ea0c2c0ab815902020c8a1e3cde707fe0cea191c37d06ea0c2c6eb80871746145409c838306fa0e1c1ba8e0f1b2e0bec0b987a11a32001c90c4309876a31020f2c811053d04e600b8d6e823319c436c4115a356321a06bc48f143903360148c1a802f005c1e38651177a340a00bc0051a32035c1e38651002e02a41c1815d02ae05340ac837d070e0dd40ad800b03f6070467992191b4e067c0418a1913ee27b45018a11141e155419180e30afa08240f28115027203346a240d780160f1c32880170b8216cc0ab81590b8a16ec1c38375020604641cd83c9000a2ef40fd84470826035c18486bc81af120406b8cfa839305e42ea81c882330f1c3288383070e046457d83c70ca217540c043098d82346208cc37d002e021c1ba8309078e197c33c85c10b6617142dd838704de003425a8005088e38846918d9d091607ec08c85211c4912ce6ab810d1a0d0f1e00b808702ae05641be837502060c3c30683f3018b17142dd8071082d030e014861c80bf2d3c508801514ad005e00b805f06fa0dd4062867b001a150429f830f0492377c25980c3078d12ce0058dbc878f15041ba837d0a7e0c3c1e38344890746e43ec82dc878f2874247824b0cf6170434b8da704de03f215cc163103503160ad815700be0ae425b800d018a0abc6f78e09097e377a15ccdef174614540a2401780be16cc0ab81590b76005c2a4925f0a8d01868e58296802f379c006865100be002c5d18515070605740ab837d0b8a0e1c1ba815b1bbe4864002869b03f6346421182b907ba018443a84b722ee459c06283a10502062c00b801913e50ae60ae815907ee1a0c02b8d02840f45dc116405f80be375a038c15d02b22ef40388050828b1c3423f40efa3b21fdc162405f801a377c1c1805f001a03bc0058207078e2e8c118815706ea056c24184b7018a0ae4368848f00060512241c00d01de081c1e38ba30dfd12060ae81590b862b5c51880391755080e0b18cd681df001402f800d078e03bc005815b02ae12cc06284b709be120424185c50b820f2411885b307060df42dd838706ea1894101844d0cc6174431486010bfa0704380834d0d662ef420b83b70d7518a62e283871ab618a2331c5c1070617141c385d30baa1c045e646258b660dd43bd8ba304620e1c3128201083218c60fd864a8c4b182c31444b3801603bc02f800d0b8a17041e482310b660e0c1ba80c3057219cc07e88010dda039c36a86310ef903be02f85bb078e150c2d9853f001a17142e083c909662cb425b8ba301dd12ce1e382310b820e0c0ab85c50b760e1c1ba815b136612d4062800b0e9a0ae433180e6895f194402b43c78462)) (q (ReplayFast.packedGroup 6 0xed4576469b83422b7a115c6ed0b96039c301822b038112f629a85af0b5612f2320c5350b5e16ac4858593097918ae36c86d706ae33fa077c02501dd184e0288c3500a517be30583af01620fc22ddc2ad24c915f611e842b1c39110e1da870319dd10d62db8cca87c719cc36c8a1d071609120a9c15302aa0edc00e87bd04790e7e1db839f07c612dc28a8397091e121a201c44308690f8626187d70e6101de233807682a335340a887e1053d0e2612589c8816b0b9c3f280b482a3125c0a8436b8eea0ac45ab4361876a16ea192c2911471090e0da82a3032d08861fe836a843b10ac62e41fd876a47ca0f8cc610299063e05d814d037a05f20bdc2bf036602ea082c2bb06de09e2060c0c1020a0d840ef81f301760cac2f7819102f1030612183611806077c060877d19fe1de42d682ad14aa101c0f58704818304140c3836103fa1c940f880c1001e243a060c24306c204140fe821d135a1c9460180ed03e2087c1808307030e1d64060800f02f2092c072817b1e8e3ae47438ee5150e3d020bdc00f135a05ec8a390552296450c7e480290d9505ee4d681e3001e05ec24789630f6505ee0bd885f05e643920bdcb9b0c4a18aa060c10506c207f411082430e4a08744d68c0301da07c41838b95043e0c040c381e30eb203042f1890b091626ac25b848f12e203940bd818f085618bc5df83a4831f063c01482052036184c7ea4205876a1bfa0bdc39b040a05ec7b08f5d0d363a220bdc17b021e3afc76b81a70c2505ee1cd87451dd63b9c5b68ee881830e6c0bd818f1dd63ba477680c107c1063e820842b0c5e232c4378967207905ee0bd818f22060c948ab915522a21254211883c864b43dc192911c831f10ac31788cb10de259c88590ff221e0c94879417b9e4205ec7b08f57064a3da20bdc4210c5e232c43c8b371e4504161b081df020a300c121824704d609bc05d821d04920ab43bc87b102f904161b081df03e602ec669836103be07cc05d826b048e0d840ef81f3017609ac31f86410b9a19bc33a83890ef616ac2d785ad0b2a163c082818f048104160ef81f30176002c007826b03aa0d140bd81cd066e105c255810507da1ecc201857d1fba2a4c8214403a2123a7c8809105080643c22beca3b15c212fc2be47b3a1ce43848719037064a43aa121c36103be086c05d8339029a316c03d8c0304860ab40c78a3f0ef227142e5873283fb0c0405d81fd03bf0a740ef47b18b9628023d2c02b02c501ae011808300d60b9a3d1c67309b603f2191c32906451e7628787008f37180c65685fe874f1bb42e9866917d60e9c67346ad8dda19a4660856d0d5904de1a8818102fe0b6c09b47978a1635b23c9c50b07251e36386847a85af457c5938c6e822f045c28682d719bd1e2e1b7837b03f51dfe14b890512391dae60b8c25248d166e339848b091214ac26680f88b2f00a409384c113090cb62cb859b17e1040e0848103065a2dea3b3c40b168d01de03b89fa8ec708740e0837103f51a4634881888eaf0a8c158814c8e930a3c7cb465d8eda18242168b870cba48b23a2c3b707824142394ccb125022d1a2dfc3c10b7d15ae081856b020d1c8632386630c851c3e1e081ab02da301c2f545bf851e16fa381c4b724b20e5a209c4890a2a104a2d3c3b7033e169a375c3fd09e91b161fe8bb68d8310842dd46bf878206ac2d346bd90de218c35dc3a105360e52352c5cd0a821a94246436b88460daa359c68d113a096a352c5cd0b9615041c1848a8d370ed43fa8b148d23018c00f46838a7e122a332c5cd0b9608ec352444992160e0c4b140f58c160fcc339827d01e9100e20184488cc3087c33040af8b0202ba28bc60d0a2d16362c6844a8cc70d843bd465f833e19561478afc8ca3009c0b0463b8efa357c3bd462988ee15dc329456b86aa052a058c56b08d203e2057c6bf0ecd02ae05780ab14be02c452c40ab815602b45ae40af95ee29240578af28c4b4394873864f21d1188e33984d7091917be1948353017517b610391f28b8b4b5414b45c3955e067c0d590c484c70c5413145c187822d8a2ddc207074116e6116917723060f541d045b3876e26ea2bec4c1200d15562528f2c886b10d407c45498a2a041a2a3c2571f1d14ce61c90a309463e4a28bc53107e512ce7e78253226512be8118e8f03a640fa22bc009079903fe4d584df01c203fc48544298b22165c485440f9062220466643df8b7a16bc004800509c9055e218853101f104360ab907520fa172c08683fd20ee0fdc1f8841911d20f7c83c849515010f7e0ab907520fa17342e5810d07fa41dc1fb83f108321454474853f0a8242148118739047a096c14b886f113a241448e82ed191241cc123824b0d1e123c1c78bff0911055e83e810d07fa41dc0048ef702ae41e42a083c7a0460e1e014840082af14540ab4017802e2e721c1c0170c750df600b85b886eb005c6464323802e1b12130c0170dd5078600b853283ab005c6b5415d802e1e2a0adc017081d056600b85ec829b005c2144139802e234209bc01715dd01ee00b807a8257005c09b40f9802e03e205dc017017504360959077021a421428a88e9027200b44cd90230a8641e209cc61120f904ae086814d2109043628a810d20ee04e411e887907b50436474907d0e7214540ab9079025641d4086908320fa172c12d8297117a) (q (ReplayFast.packedGroup 6 0xfc44ba80f90b420fdc5758009025e34bc1e6800f219246940619030879b031c14a8d2b11c61f8c0f1918f0c8e0e6422b88270ab507ee14a81fb1ae5086e14a926903f7480c36141d988723324298853b001a057430583f112ea03e41fb851505b6003c575800903b207ec1d784b709a214141e6874d0cd6086c2e843cd879a0f842878f7b11ba3dda287c50f1f423af4330c2950a49143e44780f30052156a1f0cf8511ba3e221e6cfd311ba3f6210dc165170e1f5c2ec871b0d5e092c0b686bf10462024407916710c649a41ca83c11f4507ee0b283f7076209842878395170e1f5c432871f0e3620442e8816d1b8617620ecc439199214c430583f1001a057429d8975082e003c575800903f609840ec8661079a191a0eccb870ee2086c32381d90f1603920fdc439199214c430583f1001a057429d8975082e2bac0fd84570436368421c8aeb0c160fc4006815d199214ec4ba8531082e0ebc0fd8457043603e426884b707ee1454007800907c21754655888b12de3eba10dd22d16420dec07241fb8872182c0078aeb0012191c32187710f16086c0fd43e19ee625a47cc8f931f1a14cc1f049758b7a11ac234842d09ce0eba4b9c04307290516014814492df237489180f32009237624a88dd259d222e4458029163a3c7479180c91d9d222e81a8fdd2076032481645e9a00a436c06490ba8af706a42f444ab9d0a222c77b42db88724a3c305800d02ba33241f8857b0a7612ac16d84e70e9a19724b6d0d50d5242b24b3c4390b1e2f924b2c1b3036a02ea4b0c1b3036a175c0ea895f84e602ea4aec10b00ad187e459861f118119962e58679060a0d9c1a2835d0cca45e24adc57b0a1203e24acc2270c89255e2e6852505f205ca0c6c495031a29424aac50b1439254e42e886522ce20442e681a1089e254697a816c929f096c14f91ab0f5225360b6818b04960a0460e494b892a130c3c64949913230dc67749478b9a21bc43187030745035e1cb84b701ad214e01584230d011cbe48083fd18f91b1e2e586c684bf19e412487330e5e182412f4335932e0cd4429494592c60d145bc8106928712fc55e42d583ce2fec90682d492830edc44142cb8d1a01be19f82cb00dd126e24d83b3072d1e163c287870d1111de015803f884600fa1eec47707b91b362e584fb892e302216fc67b0912307435782df0d9a13ea49ac5cd042e0abc49a4877858a000c43b893f90ca45c2272c7270419106e28184e4848706ec2e586f50bfe173c121841b075524ee2478a369213106448449398bae49ba49bc5cd0b96463249ac76d073a0c4434f86d68ed710fc07c4485894e1334242440f85da1daa05bc40f016d02d60938029018e02d2109c02908b900ce0198213114104a6094829e9263009448b492ba4621ba2491c1a1124524a626182910171249e1298b1915cd248e4918ae6918b0794573462d918a18b2492c4990685248e22e880e92430a04567491d851e2b8a48bc1d309d1243e16187dd18dd241e08e841091ff147c03048f58c0635942fe468583524b4a02fcd670bf9004e02f86851442004c53148f38a5603e2476c3fd12020e5424783b1104104f637686ad0db20d7409e48eb84aa2262474c4d1075d0dd6284837491cb3a3c74c82fb1d5515a62b48af48437086c10f80e491c702dc8fa916091c3091c09b81ca91a71bb42e980d90c0611bc1e44899835605b234fc69f1569153e277854e890700a424145ef9132307216dc4390bdd0b66015822082f70b6c0bd410585b2041208bc67b022d23461568b44919f174c67348cb81523242271c5af09c5055e29d8156916f2d4c47446ad8cd232da341c5d30d590d2e33b8682815f0d2c05748b38ba6330238ec32f0e3902c628480b0915705446f648a982a637720acc3c302b1228e37686690ba61aac19a8cc08c7318e40cb45958db2165436b4899800a287437e8998912b1304229488d83a63602030c06108fd222e0e98f268efb1db45ab44e38b7a1df415984e2909b095c426487583a64452314c497035d153e2a78628909b094c85445e79136179a422c845109921ae2618ff890d300ac868485184a63eba3e2c88d0f89213e5b78a15002a2972420c59519411cb6399858f0e5920f61a9807a905b15942c580f8904f22644f989eb00d227ba35fcf730d7e3de2411cfd70d7e3e623ebc7d71f1d2086460891701cd207e26d83ae903b23cc11b48059b8208f20c3c2af01c2137c0c387ff8cf61b72353c76d0419178e2c584eb0b6a15321f5c52107d509b6134826d01750a662a1928b11fa0c1c93286a724861cbc1ae86090532178a1f6c60d0a7e0fb2217c437085e03e4285859a8ff7096c32791f88fef19cc24642e385c648a213bc3b509ea09dc11e47f590ca204442e91670713062c0b6828107111fb61da8db28f5f2a5c9398c8685770aec05d822701b10a4e2a08d0507de173c21b842f091612342b585010ade03e2143c50f079102260d483b909821da4616886705260a1c3db91ab1136007c64d816d0bd2084c044831d0f5d1f6e189860d15451f5e0cf81ab1f451f563ea8f7b092e405a3eac49509463dda3e9c1f70c951f1e10382648f77079c76747b384aa096c44e868a8f632d9451d91048e3b1c745c9477d8b5e16f42724779a2ea4a0467747318fc22392392c02708011c1630683ec8d97) (ReplayFast.packedGroup 6 0x3a681c80e9204626244b3498f891e14544b1496f9a864102442d04512de40b481c8885131d2606371903c910b260481c902313362624442499ba0461f4481c824b133612fc3f1499ba0a6264622d8f82910b40dc25f9043206a125412a8884930340e44c0898fa07e40f437590368e83414482b87412091262e4a3880e930340e48118981131240d4821828f12d325a414b49898e9a261681b903f2082260e1fe842112fd260681d897d833e253a4bcc2950f2925de0d0879492eb0ffc0b0496f81d241124b4d19f19f9259e81f904315e23dfa4a9c19f051e1e52074d023205a03a446c493f84962b8a074d02d001a0a547ee40db81b603a2497c29f25e62044247816d049622ca496c4bf196123de1368cbc91e7079444648f18bae328a474c28f0406058c125881b158a20e2471c6df0ff9237620580c4863f0edc18f48c5833e0e26116825b22ce46ac1c448af80862a5a448c4c504ca23c4695488f833e2312418c8010e461ab23a1c255052213146c48325125e20c400c8742908306dc469483d836e17fc44883aa905b228c13a88b290471ae441e84068ffb45dc8b383a31776062a3f1ccb1186e1d723ebc0cb044a0d9a3c5c2b923851e1e1798b990d511dee2c492968ee3307409b8344843b079c10e476b894e166a087c4b7091e043a16dc41905b519f63b683930a1619f22b8c3f3182a15c239fc18b076a1cfa2c7c58f0db90c2e1b9837b06151d8e194830a8e430a34803471f92f20422373c78704aa093c373471b85f63b8a364c3b125e51afe339848b07061fda1f0c67307c11a7e86b8d17207d17c62f8869e8d5f3fe40048ece81ab26dc06a467d8daa2f1c36e466f8ce61b541ba87f68b3719cc2cd85350915198e5f78d048cab0bec11b443388661daa321d0b303ce3c8a149c5411a0a0fbc8b782928a0714242818a1c8c77204444c46318ce6122a282c0f90a0a142c596461980fe001403a81468bf33d543278f528b433f1c7e687391f9515962b290ce8b3b167431d442f8ce610bc5f5458b8cda1ff22b2cbf9206d088e1118c20852710ec149454ba5f615ea298c2e51a01143e8c688411c9113f644e868889cf0574871446b816a11aa268c26121c512b6063882688f3068432a446b89b6210221cc837248d104e43d893e87c3136c2098112857b08f421592e2846b126412b823484c300340ec421ba10a3aac797911b08162ec20f0c8af08f9076605a84390c1607646978f7483b302d421c860b001e07646978f9a83b302d421c860b07e20fdc5f2851508ea03240f081d90f6228d20f0c0b50872182c6978fa883b310e430583f107ee02d411c80170cde17446978f8f1f62254c5b940b5887202d45f240cb84920ca412240b5819610e430583f10aca02d40e0d28f095905160e98e9e816b10e430583f107ee032c05a83e103c209840ec821b0c9a08e40a283b1072a440442f88a708d218620a2c60b0472076432d8439001a003c05a8009075e162c47b84e70a0a05141b78371060609fc0e082470b9a180a130c4390c160fc42b2800f01960024268853d08f2098420b83af08d6191c32187630d9224b210dc1e107c210e4305800d001e032c05a800903b2196c10d83af0b16139c282814506e2070415e85db0c06174c7fe90b30f6204348698cf7033e2d6a234d1090e72441210dc4390c160fc41fb83b112e5078605a80cb07c210e430583f107ee17542e884fd03b2193488081e111ee0ebc1d885f902fa073422b41e1816a032c3058439001e003423483f10aca0f842ea85d109fa076423584170cfa14f40f082610df20ebc30184b70332143c0f1864b0eb23ff4859821b220d143e56a90b289fb10e430583f10aca032c268853d08f2098420b83af08d6343a268c4390c160fc42b2800f016a002447b854b075e163c32586430cb617d460786da88f310e4305853d03c2098447444698c160f84065843907e20fdc11c87b10189115e542839487c3032c87f860b08720fc41fb83c116e621748b3889f05b6032c1e6c00f21650b6e3548c8b0af5076605a84390c16191c32189670cc505163bd863081c72ca456980e318d5037e29a88f2819710e430583f1016a10e430580cb075e11a45f2853504c202c42cd80c381862e1a065c0b50872182c26d84d509962f94416846b0e41030e331877b0c8e0dcc91640b588723324298853b001a057430583f112ea03e41fb8aeb0012003c0ec80cb016a12dc1d783b104c2030c69780df1fbe13f476a40df828a13f478980df1ea50516818905d01bf0a5463340c38186418c27e8f5a8187030c06f84fd1e32125c5a48f5e81bf40cc24b8b4920cd030e7fa8edd1fc240740148a0c816b10e430583f1199214c429d800d02ba25d407c80cb03b2168428a8aeb001204bc16d800f01860f3405a8edd028a3f8205acaeb018e02d478c8ef1092e294c23c887f11121f6406f8c1a816b031c05a9033092e11e45298a791112019c60d43cda0c63d6c05a9018819719743b684d10de648d2061c1d90872182c1f883f702ba00345758009018634bc7ef8ed50052032c0b083c10faa1d3480a40c383b210e4664853b001a057430583f112ea030c33f874d0cd62e1c2e8875902ba10e4575860b1a5e003c1e691a5016a40c21e6c2950436319c0cf8b428187076421c8cc90a6214ec006815d0c16)))) (q (q (ReplayFast.packedGroup 6 0x13ec306921d100201140ab90050603361c25280bc82af183490e8801008a0c042698319156e055a269c60d1e3a00a44da43018ce2183410b80e1055e0c0413f82e50b2a1b5c36c872709a6056c1f944fb922e18341a385550c1a13ea48bc60d068e054c4c8488d828a3f0a1a3c9430696054e2528eb480430d1c0a98fa91f620a0c01047d1a1aa442c12989168cbb011c220865c8f933ec44468fb2808b01143e4815d1d3d1f2602287c904261cee74c8e8b0c1a125c129834b0dc63aa439d8ea08f93011410986790c1a3a2c24b834b1d521cec750873f83421b8c97a873e8e77125c4008ea70e763a8a1a5c4971b19011610987c9004a0d2c02247c99356084c012860d1836250c6c387c9004a0b0c3ee8c1b10ca0b743e88497072e46e41da825321a91f467d881a10ee63eca3e4c5db004a0b0c3ee8911092e14448dc8b7f04a6487486e41458c1a067c1db86bd101e206c3e8875c808b009416287c91f5e4404012840b028a01124d5c02507d926466c389119f7220047db488d83422f2a445c88d1e71200e5d890d68d2312dc24788028ab7067c54583b70d210fb60cf899086972c2c1a584b7091e08040b0841907ee0fb228cc4751222156c4d5816c8427084c28c819f001209841c38f291e4a0f0443ac34f1e4d084e109851910ea0024306800d1b42098423a818301ba26d4014888b017a32aa4dac0031b0e26e243ac2130a3200244d9800304c218346c389b91b4226dc0cf8875136926e679582b9223926de79282b9221921d60d088bf02c63a9443a92d8936b26cc0b1880f095605aa4d9c02500523a124d4cfb11f6a22fc75a498b892e24fe0018c088a3326cc10985190c1a24fc4c54519936614644d490cf21ca248c7d549b38c1a368410989b321d6433c55890e6936719e44d649b18006361a386c70d08f926ae4088c089353146487289a7834226460b188db10361f46125818b05021f424c5d0e9088234bc7d5493f833e439c87288eb87820d3a272c4e50c9122fe0148c56917b254c883472b80521e2a330c02902c1139e147859e8427139c0ae90e300123c8c109819f1ab111ae1a58b0b0cee14fc306811309aa11aa15cc19f05724b4a287d0e304c2440a235c50f0ada1ccc235872a89cf139c13091030012098429f800d1616044c25b8f29223e1984801444f889e0a0455f87d0908b0c5c422469b84960a0434d489f876e2a2c4dd8866840f081c5454899805603ca160c70105820b9412247418522146a074d03901d21d04200484385222e4241dc4c507f52096015842306d9204e24b82f28e83001c22a4737a2ee2a2a360c6ed04fd1a761038d788d3319b443b445d88ba20d227fcc6d04590f860158876872324041c8868e872719cc45f40e981d240b21c4c4890d3a0e4a107d16722ee1db4304818b03120a040f1839d1682192a010c1a107722264010857b0bd613fc10786e683cb0794475431d85021e5215bc281127d098e1dc86c083af19d4315824881d30adc1f08737071203a481c884303ae204c12d829f0e82463c60d869906c1075e4c588bc81d303a41f082b707121cdc81c89a7208e147c4c5825b052e46ac8e58be9207a0684568889f02d64b0c25b831d034208f443c88ad045a459c334867f25fe1e54104828103ae1b7441287591076098c2e2498b8a3e08b414b916723962fa40068f8715b23dc21c4c0e907c20adc1c48989108711d44d8857520510e2639b83e1056e0e244d34737856e0f8407490390e6e22f481c851f13551cde4d4823d047e475c8ff85832586123c25b88c10d5a1cdc3ac8842917b266c83443e181d222f41f0902720ba06844c4904b04b646ac5738f84931319d44d648bda07203a41f0902720be08f412d8863117a23b44c443e181d240e41f0903704b6463c81f83fd168d0f861f09038930b0384157862a842b108410a48bf89b604f4089489f8dd6264215bc2b7204640e444f84971efd227e39e903e910b092c10b481393364192397c04312010ade15b903a8d330f548ba442d876a45d4953885d0832227c8fe842c856f40e407482b720461cbc45f88850eda172c81e81a1130a0ff481b8773254e204c20c8698930b414c1da894704791d060f28740917f04b4442d03f07fa40f481b904108424a9a15bd03b056e03a481c90230e5e22144c29037208640d412a88be930b19c44d648bf876e262c3ae4885825a2612397d03901d20f8681f83fd110a0f8215bc2b720751c8e42e88bf11d9187e1fe861f091e1cbc3d6873704962aaa15bd03901d2174c09682b713091c6603f8010856f174c90e86ed0ce2003426d86ad0db21c8c3b787190f3e242c15b49af833235fa4d6c29f1022067c4a888d893533e2c194c49707ad03a607489a906510e2681e81a1071126a681c89a9208d26ae2ba90429353147c14b91cb17d23dfa4d3c4751362269a47fc4bf11fd269e14b91cb17d23df2194c329208926961da85b98b7213d204cc3fd0131268e1db85fa865303a419489a320591b2636483ae93470a0446c902286530ca4816499d81962692194c99d20760a7c41b8329206a0a3c4d14329983a0d9c19489a5861e0dc413f49a3a08640d46638f7e933b408c46c828f118a40d2442c00908a903a60748885204640b4140822d22ce113c81e499b892a0f5a074c0e9208926268308af11f09) (q (ReplayFast.packedGroup 6 0x1aa21eec86323ae0e641cb847b07ba11f2354d15f046e0a244224695824a1a521eec5770aa213c422c8528871f108c01583d70006214c1fd887b071e0f72333c00d1d1917a62128666866b0cd42f48f1c8ca3434c945848f0e7917a609485e8866b00841848299817e03a212fd2550a860a64183833504bd17a6010830901d202fc86845c78cee16361db80030dfe21942c2c4b724b21f3a29dc02d07d914960108f208a3b00b44d3415982b2207a28cd0dd24d23fda10cc21921a1142e438887b10ca0e7a27dc67709b61e8c3c98488895f136c08987a3091216f42c6928e889f142c36a42d5884a0b521ddcd3d200d0ea6129820286970684407881b089d0c2601083870b923c8215cc00d1ff508664d390f2828b0ffc24b8650816b0a34292402182ba0082022c60d016a368423540218042011483c413987720512024c1e715b9008615c854515d6313c09c83f7004210ec20c8045061100860ae8045004240ec0248c4f07ee2bac20c860d04320c264bf90e2843344040c180b52206190c10c8c83117a43fc12a880122090126024903a85730084022815d2075076600690e2809313948694045808a01e4024804515d60764081843b000a421c0648fe683b3012402284e503b241cc126c0c91fc50766024800d20e90126022804900f3313c1fb8aeb083225fa024c04500920014575843b02060c22024c1d9008a139462783f70a8a2bac03c860d03060c24130843703fe15ac02483a9033e0ae46d0824d038a0f042e38b4f1426016c43a8f288573067c0c185e91b0e20443d4875d0a32321c96982551f81076602284e5189e0fdc00690cf033e2a847d5414583520d3a022c045204601140a281d90a3a12ba0ecc4fb069505160ec804507763b8c1908145206a14ec1cd860d05721d142aac6bd047914ee558903e85730ae482044aba06e098482043bba06e098477190410643079c67a407986420eec03c84ab15d6106400280411fc50eee03c832109560eec57544ab808a01e4811432180f23bdc74882b780461002126d0d501923ffa081c54515d60c1c19040bf91fa0adc9324079849a313c05f8aeb0a8a01e408143099ff20324867424d808a3a3c255824d008a0c24257cf7f092e40d41298980861312ac12680450c1a0c2490e88011efe1b34408853b04a612bc0b7453ba09e2cac82644ab849a0114255851d8cf23dfc81e84970e7d12ae02284ab09f718344008966895701141a5c60d06133dfc1a59044849b02fc0ecc0450c1a40dc21d8d2f1efd02fe12684e5017e1cec0ec424d808a3a3c05fc24d189e0fdc5758545017e076418480231d6a125c12984ab0f590c2620c8163101e08c427d83090fa21f2227dc419040212fc230839b0c1a105c2b885ab089a1d34078912315624462126c04504990ae63a69042849b3b8c0118c50817f076415c84e5049a02fa272c54515d6183427d40bf95d610642a2860d02c6080440784c109ca313c1fb80bf1006222a27dc0bf0a39139628e8ff68573076402290351dc619e401180010006203c40d886509ca12bc81f849502de2c54821824b207a1d34122828112dd076615c84fb03b1147633c83070a3a166439a451da4ca0c1c65d810889f7313c57584610a8a13ec2b58573082d13ee23085ab082d076615c8045206e3a3c02281d91dc6183401180031b0e1834820904318ae368481e42b989f6313c1fb800d0c1a3c7c74d802313620ae42e390eb21d21d3487244fb808a13ea28bc00d219d02fe2a29265060e02fc08444fb801a40da272d03f1dc6141c7474045804218340228f8f092e0edc59d41898b0a0edc517404588ea01140c444d3801241d2109c3690c890626109802103123bda109c2130042119c01084d3051a1cac77b44d3804210fa233d07504c241fa21fd075086700347f142138042084c8394311847a475c43784bf10b1084e1888212868f0edc35e4311868e0c4401080dd086619e4306907b076a06a435e881b11721aa47cb857b03c60a043268249019610fc83f844109ca044221fc7ed20f910ce1a380210bb618341db84332106487440088b70a6628bc28e4433876e12fc670839d892e3e3a1a3c311008b002402241898c1a00a40c4431180420e1c77b4301926a0c42109c02120f1011683a802182ba011401082130c1a067c1db86bd101e0a6e5738fae83130edc0b4829b1881054e306815307e20fd429d815a82a710fc219815b0a2d01160108213028a057486940218c1a084c02281530602067c11883b70d7a203c40d88b915ce06240c58fb100421efc56d4301833e216a157c27b17b202520a9c60d033e0edc42d86bd101e2b9c0b6825512210116109804502a62a340a281a7800a3fda0abc19f0f5d054e10981451f510116109860d02ae01140a984c1092e26fc0d38201053605820a9c60d0982054c55e404582ae18341098045068e0c04306849709a6119c2aa83110c1a00a425284fb05ce361c25b820f073a06847ff82af1749119e23385559d9e3c9478e88850dc5119e1cd860d01ba19841fb83f307e214ec22684670c25134e2aa8c088603055c3068213068e22344d483111f5224d47ba41578c1a084c022834702ae130418084d3243a200424b80bd09f700a4330829b0401134e260855515790c06109860d008a0d1c7dc921d10020c0448841578426) (ReplayFast.packedGroup 6 0x7b40558393001a08640f681290156053c1c9851d02ce0b2210cc2191d95059e0d0800d053e059c4088ae71d590ba643b8fea83db07b40948f1c83db04a477b851d001a059c4a98edc82cf235428e414f82523bdc094800d0c42147411f822d114e1f948b38ecf051a053c0c591611722146c0cd834103da059c4148bdf240a34ca164c00d0a3a3b5c10cc28d06b902ae055800d02523b3a055c51d0432136c33982c901560ba41ba82810db21b7c0948f371e763ce477c825b0342193c2f343758a3a04a479b89771df10ba605582c90a3a0a34174835d8a3a0a7c3ca87a9033e3e5c78042e9851a00ac3d2878b1036080c4268f971fa902ae16482190ce6136c054851d030617642e8835d05020a3436c86dd05d20e1431e881f06ee170c055435d859214741ae90d50f2a0684839435d82521782164c21905920f4c33984ae85931474054818302b319cc0ac85d109b6044c2448563059248ac20186330de617f2164c1130ce6136c244881f07860dd433786dd0bea0b24607864882b3136c33981130912158c0ac922b08061bcc3cb86d506ba18dc66c4159822619cc26d84890ac6056210cc51d0d220a3410c46918252178478e467d804e00ac74246638cf6287494780fc8cb7287463983ae8b3319ec1ff4215a516085424789751d45085694582150aa5112e2cc863d0895178628d8f2b04aa3bda2cec00d2011145e339851709110f1633980ed09b6005c3d184af0de60f1436386d48a3b003c28e4521801a3fc228eccc5080108962e78224885f098421743a98cd20ea2131c5ab04c5146633a89848a2f19c433e44e5801e2102242c25d1231120633a88e086c70d8c2ce404588ea011223cc5410cc510b6339848487db17545f0410382061392044c16501110ea62ea8cae86d70dc41b543918e720e421a5c2910751098e297826312c50a6614885e084c715bc2b542158b560474297856a82a3008483b40b790da45dc3f380b6826b41e4044c08902a204d41848fb1033e2bf4002828d1ffd083e25b82811859022618480050112083c7ba4089861202240028151026a008439340898112054423c8253041e0c240108923005a03a492a84b7000a401c03889491ff1022618480890d2e083e0a88135004202a43938151158620648cf881b0fd221bc14681a10f222cfc0448021005a03a47d7854324aa12dc05c812502120bb49238cef0d99069e063801a82a3054410781a7026a008486890d503420ed410a878121b2437421683fd21ad05460d38021041e05441a5851d0f7a292c7d6415182a2022409a802121e2147487f4219852a4372107c73b219e008418485210a3a1cfa0a8c02104be03a409a85c921e502fe0068ff6811302240a880bf04320f6418481a1000a3dd4131825315ce400c390820f1011086605f8151026a0c241ec865a82a30544044830900b200140048acd0d5d0546044813506120014004901315ca3f1205fc089026a008428b80a90e4d02260d381350612008405f805902a2376486a90d1034200248678219004e022210cc4c10152058c1738201103610842408518817f008405f83ed005a0a6205fc151034e04d41848059004243cc6f48219017e03a401280890e7d148609a8309001243920d3c5170a42069a32dc0051ffd1486290851d8042147432d4521826a14847ff465b81d223f434d9264834f069c1844651800a3fe229dcc8f01d1145e18480210cb50cd628b8ff6833b24340f640d9939a1d8406c4135826a0cd40ce92550d224a2a1ffc02707fd04d61848335033a097c29d86512516123c00481348e43067c48e872115bd04d60cf8fab04a604d41fe90e68ca311d432890d68d6b3ebc0cf8afd051a1a5e0028ffc8b8f009c74643dd9c4e02ea0cec19d07ba00840cf90f11f5e094c573891d101e202c43188a7220e440448088ed0f610f760ce8335017e434a0cec33507ba067419485a793463eca240c20f21b10f761ee830900120ca47d543dd866a067601080dd0e0e22ac6f48fad033a125c47e83dd0496203c3ae419d915643448788de9033a3eb219ac02101d20cd401687350cee16342404039891e00e219ac73509020cd401080e90d6a0e6c2e38c69115237a43a28b671f5a067c44f825315fa169c34b87e3051a10142ab849d171d1d165af891c8d6b1cd4240802101d20fb40cf86b518c61ebc7d646b5876e067c33b87f51f5a1f3c4dd848f10ce1ad42444735804203a419a85c921e1120601080e90b9214ea1ffc00310f60ffc456927502c10cd601080e9230a14ec2408021066a43e412a819f02610cd62e9819f076e0cd449790fa8cb700147fd453b80421cfc184422f83ea196c1174481804203a439a853b09023ea229dc0210a7603a239ac0211f5a1cd4868473f8012438239ac021092e1cec39a90e08e7700241844521800a0c22240c521005a120239ac19f0f9e1ebc3fa90f88e4f43cc7d68b3f1ff51b8e01590f08d53008c74e452589820fea19ac4bf051e08b447184fe86131494354833500420c2407486e30e4e3c8c945848f1d6a094c34b47279e3e3ad4791807104a6247479646e386523ad2292c5250d53008418480e9066a04a43548fac8d9b3ebc7dc80711f551aa612987071bca37a40ce90f124aa12dc3f1891d21c201c487d419d84a6125c1ee880f106a2b9c0b7819d0336))) (q (ReplayFast.packedGroup 6 0x3eb43f587a902c6031c05980651ae5053e022802f0136012486885d51945026e02482b9029e0114017804902b219ec04d84db143a005c24787a30f2e0a042124159829e011402490fb09b619cc0ac912f09120b247df4159851a112a0a7c02f009207b40a7801704b6227487e90f321f243d47d686e10e72128c344414f8092059c0ac804902ce07b412f9039025a011414a81830d6e0034332814f188907b602482b90092011401781ed0bae328c86841eda1e643442df90f882cf0114024800d1ff60dd487b404580920e12017c0451dee00bc4be8045022f003c7864045882601140b381170a82044c8414117805e104c022811702ce420c08980210a56420c81184db085e129410c4167873600bc209826100ea011408b81670866008435b8517015a119a0b3c0450826045c010908480eb19ec37e8075065a15048b6814a815b0a5405481830cf6079c3ad91c303f6205c25b91ff1216287428a871705da091c17181ff14d202b45864117805e104c022800f047a218c1c390210a820a4c49d8962808b00bc33d89ad008902c6823872b224101160178413022e059c022800d04c219ec2a082930d4a003c4b1890b099613542b580b102b623d45bc894505821bec1228303057d011602284db02262874295842f103e4a3c2014167801e31548164117805e104c184800f095e14740b381170a82044c0f6411784c207fc37e80a904c2148426d8113143a14ac247842f103e4a3c08b835d07a211c42564521a23e444445f90448a3b12bc0078309082600bc28e8541022642f228ed0bd205a136c08984a50a562194217865a895f00bc209800f095e059e007852102ce00347ff416782ce00ba28bcb590eca1dda257c261095e0dd40b3910c89f7150422444af853e129481685410526258c1fb848f0189104e0249077001e0124017867b135a42c204dc04921f500be024802f01360984868439380923c8204dc09b005e01240acc2610571026e0178261009241dc054802f04c201241c98183051a104c04d81590897136c3398489091e10963e590f281370a34130819f01363f42209c2610e890e4e017804904c20e1600790b08643079c56a402f870a43641c28f1d070a41cc1c2800f005e0c841c944038786037a1c9c387072640ba1c2c00f005e0e6c1c284671dee41ac1a88432878b0a3c581408780520bec0434385801e00bc18483851e52448485c8393078a0f860069002878b0e6c25583bb80520bec3d043ad84a619521c4c71b25750e160078385001a3c34116916707110e4e2a0829307ee1e64247848b090e173c1d68bf687133b3c14687ee870b003c0178309070a0e24006839306423fc21c9c29307ee15040898351217a08b43cc875b0522239c24786c3096e121a1c4c00d07120c8462a8fda87130e2426d867302261224295848f085e1b221c4cc510052232c581902c870b003c01783090b3a0e142a08113224e254c85f4385a17e411c146872a86ef1e742ff402f801e01240178377213642247498efd20de008c0f38add001a3fa21bbc00f00920ddc0248f21070a012400790f7009200341908ff2870b0124017800f070a23547884385809243dc024829f08021ea40118bfb1d2d00be0249077001e01240178377a18644c479981e7009233d48614375852a2c0a017c02f05ef012415c402f8062003c184804906ea3c446938d251ea20a3428d8b9108021e5417d82f7005e066c5ef4375801e012485890f706a30a34581434180523c82184c04902ba003c83b830921610c564ce824485d3242c3bd8a1c85ab0a3c166c795243e146a024c12900921d4a162c67b03d609bc2eb834506a20afc1bc834d0f3d01260948049058a005c11e88631e4e3ad48d98f2a858b04a4024851d04b6463c16282cd051a1e540d48f24859b3ce48f78f36858b17546518f1c813b05fc04e8180842b0f1400b84db143a19ec8fd84810a4e198c1c5844b0da9082e1dd9002816b010c1cb40aba51e1e8a038c17f19860602024c51d0156022477b8049015614740448432809314741e980ab0092097c074812700560b143e68215016a022483f40498056147405a80ab011219dc1e9804909b601c400680e904163f947f684ed084a079c3c588cd1241082e1e9807101d200ac0448127058a1f3410a820b211d0856015842518f1082e1e9807101d2022416a907e8093147405a80ab011200ac33b804904163fbc85585e922d9082e044907300560a3c10540498a3a02d405580890056012414a820b8f1641fa024d091009242aa05ac0ab0a3a02d40448ef6833b082c1a08315059a067205ac0ab001a147404480b51fc6085404487a51036420c8b5907a842b04b433b84db0712145a05ac0ab001a04b428e80b5042a18246d084fa842b0f4c12f80e90cca022433b8183188a0bb47f1802b094a255c2098295214d02d6055802b0a3a0034044867705d21474055800d07a618246d0802b011219dc1ba84b7016a03a41f08214816b00ac25280b5082642321bac02b011219dc1e9925501d21294209907c86bb3ed47d881e70f0d0866432865a815704a477b851d12fa02aa0f6d11102cf06844a7414f85da255a055c51d030602ac33681ed001a053c0b382191da23cdc75b84db09120b262478b48843319b4015887721ad059e00681590725053e094814f0a3a) (q (ReplayFast.packedGroup 6 0x8dc014845c8a33003c1a58fab04a6438c87784970bba40dc14f82530fc220dc0538bb302160bb42a483e8846b0d2c0078519046a43bc87590370a82095428e82ed020e439c7d5810b09462ee439880a68a3b14742518faa846b0d2c007851921de43ac81b800f06960954871807d0962125428e82ed21ce3eac39c8235181a145419381068a3b0954632881d106a16843ef8863124e2bb400c80a48a330d2c0078bf900521c2487545178e2a319215bc00f056e3a6a01ac3c10f7a218c00f803516e5119e0d583c1047a0a7c12d88631022226c30a434b96d20d2c41f40f381e6119a1a5c517001e3c7c7d590e104a600ac00580031ff221ec432834b121e43b424b867121ce45c487145178c1a003c7d58253001605747fc90e3018e125c4cf8c0889ff012c87044db8dd63ec226ac4211699134e0218b72899747bc7d844c98116039225ec6a30d8512be4a490f2840b081488644ad804e3a62255c92d223d127e5b990e481671fa4059447f818e21cc161425d84ba31ba235c1ab11d50fae81e903518be3dfa1d7c62d04590dde26082970082472c42a4093812634aa1b6c3770c010d465f3896281e703cc0178621084903ce83c862106a203cc235847f075e41ac77b907700560fac29d878a81e718841b640ab898602ac34a80f288ff18841d7802120d611ae310842e8867129424f43afa0f20d441b6842f084a3e3c77b906b03ce125c58180b505020ec42198343210612dc33a86dd075e09241ab8b4a8867125c3a584328897125c2c3443f804241aa21bc02f20e90d461b6842f20e6020c8358ef706a210fa217c083107d1096041907486db020c26942f980560fec17c836c881f150435f4309881e0c22209c4971d61100e24a88dc87a30edc24b8ce08787250c3f58928870b0a4457c4135826a41c2036c02300d90c2651586951611020e041907e85330ed41c240838612020c33b839281070c240418299077719ec1c942998532421207bc2fb01ed0a668398299073b19cc1c9c3b707090e267c78c7121010e1611691770746499c05a42999fc6420c2628298870723d41f7437d92c62dac48543758a82122c246850109d6164c25e435d876e1552199c38309190c6e247851514e50c56311815a861b09b44e4420188560802184d07f20f2020c7f1839d05690bde21082068107081c215808285c70edc15e42db876e061a167c4df0fed020e0028ef680db020c03682e681b70a4406d42c9827a0fba05bc28d0ed2130405b42c58932329a160c31504910ae6376862a842f146410b80e10dea1bb416742a1a0460a4e2ef823c84d310ac93f41fb892e0c6a0a0c14103f6424c310846683f705040fd9076843308f48eb84c10082242423f40a18542028210ac60b08621afc3b580de83f741ec835860b077208f412d829f10de226c3d482db074107b621580290d01061e24b80b482cf152c7cb414f876e02d20a0d075028241aa0a1c1a90641050683d907f03520ee41a7907c81af0b7437f918f01ad045e33d84df030e1232058c7e118dd006e058839b022e00240068953033e022400d8f6f203e00ac3c840d18f4a3c9a00dc3d709220ca40cf851f04b6236411e829715aa1edc8d58289051a0a0c8eb89050eba3604961824f046608242e287830b02132444987f3118e03440aa801a8257147c44c4117801e02c41948f9a822700b40b140b1805e41e401780b1216600bc08986b5193d044e428830c8163060c01783cc815b125c2c1402f801200ba038c3b100e102ae66a82c2814309a4122409b8216028203ac1a915a901c614f87a9052a49a44d784fe80c7050408440458e5e435a017c00d005e02ac022839b00e212aa017c0ab00e23b8c007807101563f7404d8063005e02ac022826100ea411c28b80ad205901c603180450a8201c448540ad815a4112055c00d005e011413080b1070e3ca2017c09b008a018c01784db0226287400b852b085e02aa058c3871d9e00bc04d8063001e0e1c79782c51e1a3cb475a8f2708023cac95f822d0eb60a54063873923fe1f9405980eb0e25018e00680631e3a018c08b816701623b3c022814f1e5e0e247864117822e018c0b38ee2822f045c0318f1c822f018c058811705f604ac76e91bd1d9904ae17d80dd10860e2478c411780c6026c79740b180c6060c08b40638256018c00680b08257003c031800d192a3fc2058c1671fb9018e04d80450152059c05880630ce6136c08984890a56123c217881f251e037c1e185a32079018e05481670162136c3398143008a098404d800f03fe02140938113091214ac29a848f085e207c947812b01be11c4031869f0a22184c4724063960a2c7c0318a0682872e540a1835b0db902c605481670162411404d800f01624374014804504c2058c40d90bd07762fec8ac40b1808a098400780a902ce02c48168375208102c600780a902ce026c02282610052058c40d80b1215a124c6b940b18522021c05890be82cf0114017854105261a940388bf1091a10dc336856b071a2ddc0c0833304f101c602286a50526150401784cb09aa056c2b5857306fa173c2458b7900e105660118e8e829f136c585409b81360114130847508d5026e022860d11ae00ba032c67b01a90116022839280933eb412b90f8808b0bdc022802f01361754024814f042a43ec14a829f047a) (ReplayFast.packedGroup 6 0xfc839406788260ad2001c03f1dee00fc043806701b6000c83b408781b600fc041860b00ce07b406d803f00ce03c40439023010619cc01e84dd106a322427682f9046e151c45b408781e200fc005808680cf00fc03380db05ea41e2033c0db007e03c4177907900e6020c305806710022c92033c0830c160b2c84182c906120f0c14882ed00ce02aa177c0db007e41e4177803f00e50bbe041860b164641ea165c0a905950b2621c894281e3036c01f80f105de19dc164416d8eda19dc0b6848a85f32194438844285df0574078c0db007e0bbc078825188ee41da078d0791512020c1288c4f01e20fdc84184bf10664202128d02304a201ca078c5450c12487418c857101e10bbe01f907b01b600fc17783b510a641da17ac38f20ed0bbe06d803f05de2bac627841907ee4a9c83d42ef807e036c81184ed10e201cc83c8b8520f50b2e842907920463f8c17d8596810f42148419023010e3f8a164c26920ed0b1e39c87fa846b00a481a41e5a0862a2481e4169a1f205a487d40dd93663b8a01fc03f1e3a036c23b803f21a203740f280da81bb00fc06d8041840e10ac86c403f807e010406d809b93463c9a01fc09b046a010406d803f1e420794794403f808200fc06e80db073622a47918d1b04b60edc11e8401231e0e54979886f0aae12447938a8b0ece101421387a70b5109a621182f88083026c020823583d2036a108c6ed0cda1aac451834c83d319b41c940f58d4a00f2020c0db08ee036c02080f521e201f6552807c81eb026c06d80f503cb182c1ae41aba20e200487f40f5880203d407bc2e3220503d607b80f50cd208f44378863035610641db8b4707460fdc25b82c883571bb42e98669074a0e8425b83b1027a2fac1c140f5847a21bc3de80f50696443207bc23d10de03dc1a5911e81ef09a4255406b80163ff2020c0db013601ac8788401047a21bc3de80f521e601043a690f6808310ac020807c81eb06ac1dc805d803e01741d0409b81ee03d401f80db01363caa0b6c0f10ada24da04dcf2104aa03741cd825b09ee146c3ec91ab067e0a040b7816d039a084418b82c7046a07a40f284011e523c9433e8c7b00163ad431a8ecf018e026a0f4c2550a36096c8d5816d058e13dc0b7831704220cfc1169177047e2e6c1cd8183084222a468d8f2f118e1f040f288fb10561a741d081e909e218bc26a86e90e161eca11ac70705fa22a468d884681ef036c11a80f70007108c01580030a1508d607a80db046a0b0e4578fac855f17cc54b423581ea43e207bc0f71e4603dc47c80f701b603d41ec8f2081ef036c07a812921f243c40c180f681eb00fc06d80f5043607b61db8bf71a0a10641fb92a281eb036c07a81831e4603dc79540f581ea01ac06d818301ee44048848131826221844588bb91f5d04c654b8fae81ef0edc12a813112821254549831f083e06ac4328861097220dc4588c65059633f207ad10501b60edc15e911d0c1603d451d87ce81eb2174430917723962aec260807980164012035c03f00f2036a01fc06b206a01ac78e806b01b603d4014803f21a103d606d806b01ea07b407b90d283db0edc33f8029094a0b740f6887121b224b430590dd0f56435c5d281ab0ee503d603580f501b5086e2e78392830b0edc43888650d7503d686d83b7094a21944f14077855e061413d406b80d63b8c03580db00ee3c8422a82dd231e0edc4648f2680ef01ac06d80f500ee086c797829f106e0eb475a421b95121f6c792407780d601da07ac0db00d601dc1cd8f2b04aa03d47978655106a218c54b8eb481eb03d474289311e4d03d629f860d017a169460a83f5025a240a03bcf2304a223e2035c0db00d603a403b80f501ef00a407b4169916643ca07ac0db00d603a4276886501ea0e3c1db88c9220103d607490f104a201f60058ffa80ef036c03580e900ee13b4432887b10e200a403e80f508460e7a07aca971f5901f601490f90846142a03bc0db00d603a426e883509da2194014839b115201dc12a8c6519fa13a446d82f505de0844163894121e237c41db923f1706232432b4077807e43e2035c07700d6036c03e821b076e19b4305858b0ba2251c40783ea80fb01dc03580db076e410c12a821b0c16002c7ee8743208a03d429a816902b210c42cd80df12b614347bf807d018e29aa0b4c74304aa36641cd88a91536080c27482c305ba05a481f8285051607440e786171162463c3da868b093624aa10dc3b7057a410203bc0db005201ac03b80f78cda163203bc4ed005205a41fb831310e20d2c16187f90fce137441a880f001603dc12a8cfd02da05bc32a828103320734890860b0436065c1f8807700a503de0ae9005224a44741c280f7046a448a035c06b207601ac06d82b700163f7215bca8d1efd01ae06d800b056e00a47fe83b702d2049c0f683f72206182c1f983f10a2a1064241806b0216138474f42b7801613b443287cf092e0ada1a5c42b15150ade1288f7484eb3ffc5449008846b145407a40db907e003c867800f1e3e003c06d81bb8252438206dc00f1f56003c1a582b7046a1464877845d0a821474305866d14e6123424784b70a4206ec06d90e8837729cc25382cf0c46234c2b581bb064e046c13a8aaa81b743b406d853b80163fe2290c25311de439228ec45d0a820cce336833314e511761298565206e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec40a7437d8a8204421a5d0d10683268c86b433f8c162eb218fc29f0f5200bc18e90e515d23fe218ec5cd07250c6626f86d107161b6a18bc317062603da18bd0390627086c1ae43118ce603b2184c0dd08010c1e0c2840085ff11bc2ff42479e460c842874137848a04dc12342fd810e007217ac577092a1e14441839908b213c42a883b70f890bbe802800d21d50b9e16a90fa85a3439c1fe849e859743446518ffa859300347fe42b78012061213acd391d9d082e1058ece84bb05340be4251a2223cb4342911e8483448c65a84e71e55088e338877c840b438c0648ff884033a6c87590e70806438a0fec1e521c107be88c89a321f506ee0dd90f083cb04a478f41bb934644020dcc2d521d906ae6518ff8831b3a940f38e848313091466d8246830b19f43548f2082b3088c18e824082ab060c249896c82a3434413090d8827b175441e413b8cd204f206ec13101b904d6017837c8037059400d40a18cd20282098c02902b103de016834081e7001c00140f185a21b9a019c1550065021e0aa88a080d701ac77b4073983622245e4406b80d603c4200406b81e601ac83c812900e641dc041860b0622420a039c07301060e6c00181410ba6357c83b407380d6000c043813500e60e3c0a8808780d641e404380f701e21b9207bc06b0106182c299818881e300ac83b408780d6021c83c9073047a0a5c8eb88b12102421483e8b3d0e723f8c442923a810f01ac83c9083097e17dc840406b805e41d4001806b087e0942035c25100d619cc041860b0ba21a941e3406b877601ac0394071898a01c43e3406ba0e64214841828f00d619b41c4406b810601ac83b860b14ee408c35285d080e7000c83540678c1613ea01fc23d098a04ea001c03f1dee019c01f9079000600fc21b4003807e01cc01f8083010e000c078867b030a03dc83b860b02ba420c8118029094a0b9c43887e5026103de0c283d3005603da0c2c67b010603d4841883b20ed04c660b8af908320a0412480cb041a1f4c18740f781d2108c252850a81e300fc0339078810f00fc77b808700ce00fc21b9078810f000c01f808300ce41e4043825080d70b6483e4067807e000c005806b1d96003c0338efa80d710bc039883f0a4a41dc3058b25164608e483d403f800600fc03580bd8cf60e4c05e40db8f7e291a05ec02f1e3d00fe001806b0cf60e4c01f4087855a0d9c4ca82ff0aba19ec07a803d061e1a9c0fb8c590dae17c448d403f807e021c03540ab866230ca043c02f07a606ea01fc00300d6021c33d802f007e03d4870403f807e01aa043c12900d602ac043800300d600bc05e80db228a157417f82ad03ae092c36f82e50e1e1b048a040db817a02a4043806b005e000c06d854121da242c4b1850104c6157415681d70d4212d206dc02f21da40dc2ae82ff055a00a4125836711b60c3c0cc8353123502f6001806b005e438401786b7015200fc2a089630952123c2d883ee810f021c03540ab805e14ea01fc02f007d021e017807d82ba4382035c07d1e4601ac06d807d80fa02ac1ec808680fb01f447c40ab80fa0b22043c07d00d63c8203ec08700fa149400582d9200101f6035800b1ff601ac03e8087017a000c156867504920bb40e5824b098203c40558597095e03a45498c7b06060c3487c40f1898215f487b40bd80fa01ac87d40aba1fa265487d407d815612fc1fd806b00fa02ae03580ab017a0bd2055c00b0372000c035800f01e24994183828121c200ac05540f180161adc007818c817b02a435b800f01e1021e043806b800602f407b84d10c1601ac0c29109220e0ab40e5824b03ca06ac88081312209079631d8ada830b2654883406b817a01ac05e80f709a20edc3e34103898a32c207bc0bd1e4602f407b80bd001e438a05ec103017a061400181e503fa125410081ef0016401c15681cb04961f3c43088b10d1e1ce48004201897e182c2ac41fd8c1601e411c800b2002119c7ff41ef801640220f2c10304320612081c18504c214ec00182610c16040c87584951b0e1f8412e8faa820708e4873846721c902f60c2860b00062654659800b03de079400181031dc63cb47678b231e4a2a2479580bd1366252a0f2c9950c16002c081870703ca3f7480384a5097e21c444481fd14a209d480241e5820613041008b230ab20792100c4a5059621c44448b85167a4444544912283df098478f826102062654005818da1da40dc7fc8029098629c43c64185830a063400181ef0402002c15681cb03ae092c7678a9305de1bb479542019e5a1d1c0d741ef831a002c1719003151a3ed20c2c18d000607bc15681cb0496002c0c282ef1d9e2a245498f2a830b002c306810304023f7425281848403183408184c1056e12940148d8704020814544911c83df06340f788f90c1a0dda0f7c00302060b8c88f82cb2081063600181ef05920ab4007800b05fa075c7fc86df001e43bc0c690eb0dda3eac53790e4831b003c156867504920bb40e5824b092a063434684b711be31648ff8759127a439a17ec2ad0396092c00781030c1a012c81b8029094a2a6c6c38bf283df003c29d81ef001e112c7d542f5801e14ea177cf251d9e13044a4420584020812165c60d094a250a164c00f1e3d04ae2c8814a81e343bc87690e102563fe206dc6e30801021e00781ba807f0e1c81b40038006) (ReplayFast.packedGroup 6 0x60008eb482b3013c0eb814f0f62056475588dd2235056611e804f0f6208040ac88dd1d4d080675190e7000200247934159809e1ec405982030496013c3d881590b9a0914100828100122c0c46e8e848407237475241d980a2013c0eb9103220a44240c1910108d212c43d880b304960e0c8718009048e07fc32185a303322f8c87f837f06721d420ebc1d700a2013c3d8860b0345075e028804f0c420e0c28741bf829e080a0d1c0c5031f15841f44159830205fc0cc815881ff06643674087818e21bc3de87df10c62a2c6588b1b003a31bc5a38451084e12ec0d184a1010d014600b80ff009e12c48788fad092e43f40c790e100123c842199039001a3fec0638b4921e6014406990f921fa43d439c8a7b0ea20c9c2b3832f020d063e07f82c321f103fe00b80ff02b7013c0a4c7b107ad04863e790e681ff013c1c190e3001203ee64f840080a3175413381bf02fd013e028804f005e0eec07d854112c6123c1d28e9a81f700bc1dd90e1009e166474d40eba1f243f405990f481c3009c46e898f0c21037e1358c3281af43bc87380b38e72048412d40ab91721fb202bc5d51965014600b804f005e0eec74d8fab21d640dc87384a30a21013e028825f00a2005c33d8183009e03fc00280ab03b2063c017820c809f014400b802f009e04d42a0823d10c60eec8708fab21d646cc873404f802e060c028802f002231841a8814d01f609d42a0852f04a20fdc2088281011a013c08d8057031e078c8b0881b10c62d1c24f4051802e00bc070818301be02cc002805104060f4c1db831701ad014600280170baa1dc413582e9031e0dcc15386350bde2ab426c84cf0a62056c13d805108e225ea059c02f0306038406f801702ba04d428a83bb1f5643ac81b8ff921de439c87680c708021dfc11e829501d602ca070c02f01c2052466980170cf6075c112818f0419089633d82a7060a09220ebc01701c2052433d81350a5a14dc0f885bd0a0614142088cd305d200bc00b867b030601540eb820d8726080e7d590eb21ca263487641d78baa32cc3b89223155a18120a4c017005e038433d82b7000a0e4c0fe41178bfe180c32c83c881c3038433d802f047a0e4c43182d121c1038600b867b0baa03b43b8824b04d6063c15487d70dbe00bc070821b206d03862008c63005a1acc2518fac81bf057400b802f18c2037c08b8149068a0384135820500210526187826b0291045e33d836f0552080c1748c1d04920f8c2668ab502b6089427083f081bf057433d802f0baa1dc419f826b022e0ba40c78011055209240eb820d0de61ffc26b815b09c201441f7808d01bd0d4633d8145855205120c7c5d50ee2099c0c742e9987e0d4215bc135005e178c174413592c6162409a427580aa014c08d808b0175094633d8249019615a41ee42419342113c25a41f1805e1d7a07dc005002e19ec4b189870b1209f42b7813503e2015202bc11d00a6015c208896308c201fe07d807e840b053426480ba80af149c02b804f120e014a02bc67b05d22f9c2a9827d00ad0766017830303b20042101c2a909ae0f8a0ecc2a706cd0516181824881230014048413f90fa3a9a048c5c71ff501ce0048f1c80db182c49c4025804a17542eb806d005e1ec403985a31d4101ce46e85a3221501b601285d50b9a01b403983931d3501ce2e6839321ce439420584d280db175c0a78200804b0e2401280911f523a64867802f21a6125c09f806d0b464352036c2610c1a00bc86980091b423c7486d8023092601b430e807308320e7a09fc02f028a434a048c025071204fc0178203070e012c306802f03b20244102802307f6098424b8d2f181210ec3d48f250e920942102c1631036262c7d887491f7102460179107048243fc147809083b3012c306802f0012368410287b10482032449f802304ea0fac796828f03b10906287910709ce3c8a102c04b04c2183438380090ba236841204203856e100209fce9b1f561c94870860d080643b4147815d21c6081424b87cb21ca0764875874d21d2167c78f8c09106e179461e903705da151409f41d984ae331c10181d91069100e39284fe878f137c09d40258712009474d8eab1d323a2c0178e9f092e0f1c2c18e9c878f00bc1c3ce9f0192199a012c02507121004013873f030900961c48387005e433c7d58401005e008c0128f1f206e00142a08ff9051a31c48758a73091e0e9646e90e6870f0e1c86983a51f510e1e2008387078d0fee75a83f5800a0f621f9cfab04c23ed20ecc02303b20fae7d580091d690f1e011829f047a1ea41e3820507d6002479143eb84c20324004820a87b33ebc0648f74878f07640068faa870f0f1c11e83d903b20e1c1cacfff019243fa1c3c23f114e08f443183c7070e0e641ca848f092e1ec41d8882122010e1e205838722010f660d4803483b3218c1ec8399092e07621ecc40b001a439a1e3cfab07873ebc064800d1ee90e261e383c307b20e2209dc66d027612321ecc401047a0e4c01388630cda3eb454b90f8878f0e2474588af03d23a9a1e1c31307110eb60029004828b3ea474c814521a10e7e28a83f70e090e261cf8388874b125c46e90d6873f0b6c74580431f650e3e74c804321ad0e2e1db832487133a7c880804380861d9a1c3c0c920023dd4746849711b90e1645790da87073ebc4579104829f)) (q (ReplayFast.packedGroup 6 0x34624b81a28157438c8809103068e02aa053c53f0859021e04380a721ca0edc0c390fe814f011402880870bae357c0d485a304b6125c44d90e322021fb48814087808a175c0438005014e328c7ff40a7830601140128051013a029c8ee85d71abe09c406983cb03520f0452d80c7200623ac8004087810e013c02880450bae357c2e0818701a1021e02880451a6a014402285d7004a021c0c1809d04e609c407dc0a70176004436884df05660c641b18998814f09c413985d706e6076c12e822901ca014c2a0842d0629021e02880451a6a00940288087008a175c6af8183013a092c11e87df01a2125c1f480a7018a145408583f709c20fba068c04f01a244e2043c059004a01440228005010e14fc2168152810f060c022802500a2027412585d71abe013c018823d01f63854896913f2022170404340fb809e08f43de83c103522c6c7fb40eba19e09dc86a40d78cd21bbc25386aa80a301447d680511f6603ec07580510272002402285d7047e08f465188a710c623b402280d711d23ee209cc05113463eaa07dc05101f604e400481291d8104e611e8863099503ee0288fb300a2136c7d540eb80a2013c7d440e7851e011405bc5d705990146028804f016e01142eb800d0595035e0158752816f100401580b700a200341cd86af11e2011205bc051009e1004015807280a303ac02880b7008a175c17340b780a243840228025016e04cc06b80d90332039c09d80450dda19a42eb876f027203ec36b83b109c6017a09dc04f00a2035c02280b701b2039c86886690dda175c1d48171034a0a0436c84b707a243c2073c0d7016e0094188860f008a03640cc81330dda19a42eb81830ede04e407d86d709be0ec41ad835901ce017c46784730e3104663348323057103ee37686690ede04e410786d681d7014402790d0816f014405b90e081af014487080450bae009433480b702661bb43ba86d70daa0a0425b87fd045902de35b805121e60ed402890f51bd2013c86888a9008a175c651845306c213d405a857f08a2102424b8118813b19a42eb818101d60272028c0450bae02dc0288ca30ca207f2028c02500a2011406b80fb026604ec05b80450bae0b540f7413b808a19ac376876f02721b5c25b828101b206640c5881b22ce21bc658872321cd03662eb80d902f904e63b786ac826746fc2eb814d04ba06040de895e81f7014406b874d0089035e06b809ba1ce0ff404d40d781ae0ca40dd40d781ae269488589832219035e02280510bae04b205bc0d7009e0d02028c0b700a2079205bc13300a2001402285d70355026e26990e480a3026c02880b708ee3cba05bc0fb092e04e2028c13301360edc0dd8497016e014409cc3b70a3e2df40f0870d11020f5439b409b8266009409c813b076e214c04d413b800a268c80083b7008a46fc2eb828d034a224404981ef029a12dc09d87750d5904e61db89a30b72442a099c0d7009e0d2a090c33b0636031208cc49d0ca5044e02790d481d71bc416940d7809e433a068d13b225604e489b405d877221bc3de805c808b013c02280d1005e035c1e18fa881af035c068802f07360114075910501920bba075c0d701a200bc455823d04b631c443191d7113a0a3414782c91b460bd45e440d7809e0344017804504c20f4c0c190db02a2434c24c823d053e218c3d4800909623c740ff8a9509264b4c0d181550762066400c85cb0c06144c53340d181a23eac0a780d102263eaa068c04501a2183406b87b101d6183445781a321c5035e022815d01a3034408c87b101ae02d41db90ea8233034406b90eb02270c4c02240eb8346441206bc4a304ae22bc06b40d1809e433c027838480931ce412b84a3103901160228fad009e434402480d101d643c2068c04521f23eb40178158808b01143d880d107ae3eba068c113008a1ec412d823d231e24040684113808a096c8c78113222e3274882411384b6463c3d880090225011601780450b4e3eaa022c045023204a47954119847a218c8d980d0808b011408c85d5000a0c7a08cc04519460eb411e8863005e128c089d1b30241011602790db1f52128c02240f798d240d2075d0f9093203ac63889250d660a0414784b70dbe046487d4051800a4022012c025009f014407b8d35009d015e30681a2809f03dc028860d00ae19e4076804f0f62044c3d881a2822743fc880910303520f0409982f280af014407b804f04c2015c0df805100ae03dc13081830602197400840f7802e01440898149009e1ec4455870701ee08f48eb886302b643ec7d690f9188643820adc901024105260278faf21e24414880825b231e46ca089c051009e22ac38381130f62052407bc15b21ea37a420080c507d202d41a18009080a10241df857701ee14a20a4c113009e05247d690f902b322bc870411380a2013c7d790f1220a44043d88113236623f44438865049602c47fe41378baa06f40be822706d9044e880903b07fa00b463f40ff847a044c7bf4051802e013c3d881d7053e1ea410080511f6e3eec7d98fb51d6a02cc2d192d3049603fc7d84051809e0a7c3f087b102b2076402883e90a2a068c06285cb0b9e0fdc1f784e10216029c12581368403013c14b88b1047a1ec40ec8051000a002410090e721d643bc7fc81a31592161c2e5824b090243b2100d1d710c62e7c7ba8a972009) (q (ReplayFast.packedGroup 6 0x438402290768403460c85b41478852051a0fec255170107c6336829880830a7c408804083df193430d41d38b66096a0a4c7d5029105be12d91ab03a6102c46e816f0d0e1112078c28f01e10796152824883c30eac3b085fe83b7188c26b858e83b316bc2de81f0807f40348979135007e44a2097c9fd025e12320a9c1d90baa06dc1b6876102a6488a0ecc5d502e227943b083aa83af22bc7df4171836a05c20e8c3cf01e5073e00890b0838322a401788aa837f22948754183a0b2060c82b41bd8cda42ea0ddc007193d045608a825a837313cc12d41ab8022014483b41a9802242ba02fc23d00be058a0d2c2530a35068e147851a833b403c017900a80c31304291806082bf2c1c0af8a328297004483941238016001c38f8101029616ac091418f87da0a1c2ff4185852225a20c1c29118e105f6417840082e327942ff416d805e433a0adc4ad21a1056642483da82ab42bc8568ff1071642f20a8d0b305b63e6a062c4950189051617681070212042c092803b046611fa07dc54301f5036e01790ae819f12643ee8a9c814b036c17c406f8946225c12a8a9710ca21843f08837116231bc052823722be1a34067806e828319d40a2412b89460502080c10702560402060c26b04de19d40a888d1018209220a9c5bd0e020eaa0a8c1df055a19d40e588230491040e7a18ed702063d7a0a7c66915561a0c61988fd0ea905260c78798828700bc09d8f1e8283095c059413b8626268c790402d805a21da09ccd0112aa1c0208cc0170005024e26282910125044e15581ea818303041ab89651235043658e840081f718240b68bac81d70044044806a81cf001c0c2406380c642ba06ec0051e19036600380dc81a7059407940c38bae33444b0825c817f1504682838d0ad500860088020816f057485f40ab81e641aa053c22d22ce2e4428d819d22c10276004806a811b0bc4127823680eb10f429e8be480c7004483a808921dd00ce019800d00663fc485c90b7005e42cc23590b51b7e36ec0b28f9b00c6094c16b8c6f050a0a2c3ee87d9101a218443f816f152a0e6423e847b039e07441de83bf081215dc42b4033806642bc05486b7217236ec6df90b7047a0edc103886f25e625cc1d1841d084e1024277854f0ca62ff47cd4033a15e42e47f88dbf1f36031c1db823d053e094c1038401057a4bcc3de881102de1074213849d094200cc00e4073805642c2036c4950345018e017848f189222cc41686ed0ba60b841c0879a80bf0d841ea84f480970d1c025404f931219d4008818300be013c0a0405f802241d4028c011076e17ec83e404f8bb601ac83b803d021a0442025c81b101e067c4a64025842a0092022c19f076e1fd41cb848f143a12dc5e28cb10502219c6a58c1c808306844a88976804b19b430581110882011c00f84310a6a030a00fc5d30079004602285d700960b54008802500a2012c0068045003e010401791070192401a025c04f008a0144012801f002201040178fa921a6437424b8587017d0106130802f02660dcc2eb80d900960e9c1d48171001218d419388c10ade0702008c0450bae010402f81b9008a01042eb82d50022017c7dc82db220d017e020804500a20094008805f0bae007c09983730cd2357c40080d90c1a0ea40b88635034a0c9c140807311810106027804500a2004402f85d71f52433c8698f1d092e06bc86e8d5f0081004602f8183008a014400f801100c601b403a90ed21d20f1478f407580be018c073805f03060114028801f002201b488f82e31e590046036801080c70114028806d009e433c78e90d9092610ac03190dd067a057486f4063808a014400f806d0306004202fc07501ce018c03a805f000a023202fc04500a2175c00f86691abe200437680d90c1a0ea40b881a50502165402f86d880eb018c02790d3219e0b6c7d44063808a009400f8051000a018c03a80450bae0b54046c0450bae328c8034075809e3ea48678ff7076e437414a889080c701b409983730bae03640ae83a9023205c40314011900218341e3801080bf00141ef841b00bd018e400860d0dda357c1b7806301ca023402f83c90b6a1d5406b40638a82018a039c7970d25007e0228073009e435400f9111051e02da039c051003e01142eb807500e60984004822d194600348b3820a80e701d400f80450bae01cc11e886305aa0272039c29f106e08b48b3807508ea01cc02285d7241d01ce00f80450bae01d465188a9223243b47058072813b3ee48768b17220d01d6028801f009e437404e8f1d014e098403a40a7809e014400f90dd013a3c7486b90cf076a087486c860b01d502760278009219e0ed400287c71fed021e2eb803c80e70ed4229836109ea02d42bf84ef08a21024329401f80a201142eb8d5f003e157c7d8401f80a2007c0178073022600341ca4073808a007c017807311e2168c00684971ff901ce02280510bae357c027807300eb050c86c401f80a2007c30680d3008a01442eb8d5f003e057430680aa803f021c02880450bae357c00f90e5221a016e1718f24803f027402880450bae357c04381a900ea100411e825b0f7a226c1e085a3003e15ec24b805b0bf23d5a04ec04503060094028809d04e209cc2eb80fb010f0144043860d014e034e1ae90e4814f01140288087004a054c053860d0bae357c055c1a90156) (ReplayFast.packedGroup 6 0xdc41bc830f17d9041e33d829881f3001c08c40f1805e013a077d0eb022a3eaa073c30303c9038e156855d018203ca06ec02f0cbe3eaa06cc3f90371030e02690ce817f075c89940b9838206844bb8ad5053e096c144881111360ed444b845315a205ac2f584ef041203c2053c02f1f56029c87540af9f52436c053c19f022902960178912811f01340b6408584fe062203ec21f011e1ac203bd0bb1f3a22bc86040758052001403a80110106460c03b8f2900560c4c87b407785ee070401480a908ea01dc0f3842b047a0a7c11f8b8b15aa0ebc437883717360a3c144828303361e240d883a106920ecc2c084c71126212c463891f011a02ba03bc3131e4101d602690b900520b8c06e406f800a00a2028cb2d0a9a12343368527096a141428483aa809b002c0144049842a0072014c049073a00a201cc673086203d42cd803900ed00a60528051009203cc02680290522131403e8741049607540bf819303220a7c25e8b910fd61d6417680b9024a0d92014c07d00a203cc03781b7080e05fc0148677018500a602880f300fa01bc2038007010a173c336815301b23cb401480a7208a01d405f40d981e606dc203817f039a27140b188c322464464893873903de25aa061c1b7005e04b40a981e10d421be424584890a6e13aa053c02b21f501be0288049000e029c7af806f00be0ed411e85cf0d7a3d3a053c049010a173c1db8129047a1af487d40858726012203ec31d009101be14c8f5e809b1004024802f009a0e7403783750b9e07b2037c0d900a101360738050809300bc03e8e9b00de03bc0288007014a00bc04285410092341423c83ef0b9e182c2c9848b089a123c29384a7018613ac27282b1014e04241af804c814f014401780ef010a012423c854107de164c682860b00de001c22685cf0916149c25384eb01860ac4272848f014a0d4c026c197033200bc7d58a6d21c90126077808500a201bc003812f04620574052802f081a439c78f90ef1f56031c02682ed06160254053804921d5029e33680c3127203541a9835507ce209a026c40d0a821a940838109009a046c1968b77030203e413c84a714e5021601780ef00a208c400380a502ba1594053812b0109029e2068116810b03bc0288007025e01dc1fb8085091e00bc78f8661206d0216077815d04620214017856500a201bc003812f014a122c539859b090e17343a789fd024e029c07181bf0b4104be29581c7086a121a08bc23102ba00bc2b2811707de04ae28a802f1e3e05cc81b4127a49a0cdc4c941178b6e1e3a077c0510802034e01790e1000e00ac78f406f80de10da053c1831f0501f60538401005e009c03e40a7814e00c4017817d21c1029e0178051014e008c40a40a7805e02940b18835014e150406990ed248e05147d540d38a8200bc31890e7091e102c0b040a7805e058c41a80a5046240dc2b2924721da19cc8738511091e122c28a80ef1f5501be0698051814a029c1468051022e00bc0374117802210da028c31300a1035e09590ba816f09dc2e78298814f014418980da80a3014401790af005e004483a8807014901be0d28faa80a3029405b806f003a19b4053828d00a2067c0c5881b10de218c2c28cb0814f42e41db84211516219c8c788c9216d01be052806f00220edc3e3839d217901be10580a7217606140378f9a814f0a3405340b7814a073c858828d041a02dc84e8c711f2102de118896909662b8a053c8d9035502960538ffb06260292058c0b72161029e05283b7040e10041ea8972814b00bc7fc409b8cda007a038c01d0016073c00880051e1a00ac34c90b6808b005c079866d00e200bc022907480e303cc101866d00e2001400e407184d202f200ec0d70136083433f802f014e007483590751fc6013c841805f116e01c483d401d81ae029c093820d0cda00bc00e8045935a42ba00ec66d008a3fc47cd801d014a42d200ec66d216e0ff443b8cc5076e2d1c06387c710ba42f43dc8141029e187c58d801d04da07340cc8081045d029e10680d70136082c093802f022e029c85788071ff1029e08b86210cda029c7cd825301621d3492a90b5216e12dc1fe877881633fc433f802f00be42d45fa90b707fa05545a3821110ca123c05840a7814e0a344478f74814f07040d28d510f2a09a405341179fee3ea485690d7021f00bc86783fd1169035e079809b8bae00441068127005e026c7fc8ff1025a04bc80086eb1ffd026e2eb8011041a049c017809b1f563e6c096812f00be3ec204dc5d7041a049c017809b01ae04b409790ef00be444a06bc011005e42bc85f874d24aa4a2c08790b481371c1c06b8011041a049c01790af025e026a06bc7070bae0044106866d005e04ec14c83ff216a3a5409990b706de0ff41a683b7168e1f1c42e90bd0f721bb406b8b1b0332045a09dc20d0cda09a4003813b1e4d04be336802f025e083c53984890a7204f437c84ea841f06dc2eb802f094e045c3508cbe825f06dc2eb812e841b19b4017839321c104be27282110a122732093c20d0022049c0978007216104be2e4820d024e0044003902c824f049c22a8400824f19b4097820d0bae00448588f2120723fec09681270232021487e80d521a23eb417d80c7149d00b6858802d216d0836074866d005e0a7c1c9846321c1082e017906b035641d2101c02f2162)))) (q (q (ReplayFast.packedGroup 6 0x53400a80bb040a07d40458e2704ea0474208846100fe261a00ac37b04d607242404013800e00140148003002242b433981410006005481640078026001a00cc16d0296436c0ab8fa88027012c002804901f6000c00990bb217e036c83590b7055e3e6a009c02900263fdc0a590d121ae043c7d4401381e2012a003c673000a004c0034015800600b2009c0e90ce6000c025802f009e00b2003c02901ee045a001c0070072064c00a804b00160064024800300721d5c009805f066205e201cc0150096002c00c80490052004c3398003007e0dac02881db007600bc02981b503662594111814d0b820b748c78055072e00e4247854d0915015600c80150ce616dc08f827d0af1014e00c800300a20054025800b009219cc009819703e6014c198827905ca1b6436b81c70c7e49345d681770c69014e02580150ce6002c06a8019009200a40098003007e0dac028803b02f2053417586f701fa071c01c811680a30054025800b00320124339801300aa1224003800300a200fc1b5805300be1e5c07e405f85461d5c63a4055800e12dc00a80b9002a002c00c80130ce6012c0248003007e00a407a805f00aa114c897405f88a644f202ac00b0052004c16c83fd09ea3cda028c37b03ba0142029c003036a06cc4b2814d00a3046c31a403f8baa06dc07682431951006600c800b0052004c1c740198172005607980150baa06dc00c403b846a3c7200ac00b0052004c0798015007500660bf800b002603cc00a8029003200ee01790d5219e3ea409390da8033012c00c801301e6014c014803f0b9e1ae420381f7039a01ec17281710756193423283b100760fc41fb845721ad00ee00980f30096006435c81f7080e01ec172801500a604b43b1802f000e00a41258055091e020c09e85b50b5a014424381010a2a042c01d80bf104a3c7201dc029002600bc23a803a80ab03cc0258053025a092c02a403b833a034c01d8fbc80ab00a400a801321ae437c05990da807f002c02985d1003203cc00a802f03b200fc20a808e807f004c014804b00a600bc003803d007e08f4200886f0056034c02f810280a7001c07980150b9a002c0ec8053060e03cc0258007002a173400581d900a603d41844053802a004c928809502ee173402586350662014c072857301ea104200cc01301e600540058104802b012c336808700e1004e025802f0cf6038c0058075054a0a740098067008a03cc06f8007032602ec13180150476048c0a6825d0b9607644c384110a72014c48a807c802b012c071800b002603cc03a867b032a0a740038263054a037c05d8067008a0d143b881d10b96089c1098986802703cc00980070179004e02c81190026002c03a82a5053a0d14071813506d2005405d832b03a10056009834500ea0a94025837b03e60c3c0e8860912b1004e03a82a50096002c14e80e30cf609ac13780bb000e04dc0f980bd00260574305844903b214d45c68b870c8a0f9448a81310801004e0258075054a0a7413580bb03e6038c005817b000e02f41378137005e0ba403289970476051c33d82b7196618240bb872d0e6607644b884470a5a10443238055012e209c0af8013003200544278069140501d6025800b01c619ec0038c1d0196000c0f5826700ea489407381f7032e05d401e82b680eb001c00189650fe202ea025c04b00ea02dc06e80c321a10376025807521b2260c86b40c38626012a042c36f06e20a9c1548084808742dc0218e94816f19ec1c9804a81070eac04183c8811f06dc2ea818e810706dc2ea82ff0755012e041804b017202dc0478367183a03cc1338822817300bc07180c2816f00bc04180c3005e020c025867b00160a7405b801702720eac0ec8503079102de0798083805e42bc00890750106016c4be816c8107020c0b68673005e42bc00889ad20e9020e01790af002241d403190e700521b44041845f091e43ac45881fc81070b3c26f804b10620f1a026c5410ac9012e026804b005e433c872867b016e020c8578011008201aa041c0b7009600bc87290e921ce0134867800301723a6c205808302ba43bc08c82c721d502e601780e321da439c083801721de43ac7d5825b0e721b8425184fc816f012c017804d219e189405b8007215d02de01790e5078200442bd816720ea22ec1408811183a092c3ae4083805e012c02690cf21ce0384870404d80520014026405b802200bc87680dd20e90136025802f21d2012c017829f0f52439478f804d215e00446c192d2809700bc05b910d00b642d40088083009607fc79281e70022067c1db83cb038a2d3a025c0b70172443402d90b50022020c4c190f300de435410d804a80b702dc886800700b5041e0ef801701c619ec12f922502ba334c005814d05d2076409a852d0822015205bc1f1076a02e40838125002242ec0038f2b0d8a02dc87c4125810603cc09290ba820f02e408380830dd603cc092812b816e42c2092c1a10ee6096a083c0b9020e0ed409286c502850496092800b005202dc1dd90d0824b041c00883b51e1a08f443182bd0d963e92083c011000e00140148107215902e609280b8824f0ed411e886315d902e605c8127009a435a093c011216d02e6041812701e6442c85b80b921ad049e189867b222a442c87a83b5047a21bc43187031aed0496083910a822f435c43b90d08213) (q (ReplayFast.packedGroup 6 0x8243e087c30ab60c841f94029847a3eb43d280051d69001e003867502ca03cc4d68020802700a40b280f30042001c009898902ca03cc01080a900063eb41ec8fa8802700a40b280f300420f4c00988d51f5100a600d8497053e1e643df87e110220fdc017401b800e000c14f881102ca03cc010819f11b21d74140824b03960a6c86940078006006c883800302ca03cc010829f0f5220440cf88d90eba49c4140824b21a6272400381152209006e0b280f30042022400d912702ca03cc0108297239602247dd84970c5249dc2ce801c8037006c0148fb90036059407980210066401c00681d3003900ce0b280f30042067c06480c721ba2a644629122805305940798021006600a406880390b9e26b2014cfa9000605940798021033e23144d6802912f2173c0a44039852e472c24b862924ee0cd2019c16501e6254c010401b82ca03cc010802d003643ec3a290d0803700b400d80ad1f71006e47f80ad003a006c7d4402d805a05940798021006600e47fd844b131243ea01cc00d092e05940798021011200cc00e81af112e43ec879804f042d00ce1948012805f05940798021033e031c6c081a701460734040895c805b004c7d6402982ca03cc01088c504b628ec8c787cf005100ae130819f15aa0f8400687ba80030004745402580060a5c8e585230aea2fa411e84dd1d6a3edc46283f51f51008685b8003004242c4859845b1f35008600190b3004242f4012801d0c523e6a012c003004242f4859800d1fe2112c7cd402180423fc40128029801a0072012c00302a1008600190b3004242b4019826104320072010c025000642cc7cd849700420ad400e4021800642cc010902d1f36125c050816504c242e423590b50472053c115824b076231bc4998a948043000c01090bf014242cc0b2852300c2007413090b908d642d411c8f9b04560ec45fe4021800642cc306802106ee0072010c165151209840798021216e42e423590b4803f0ca424b80572161007600e80f3003e42ba013c24b0901007600e8029002242bc00b800b1f56125c2d1802721ca006487640298006438c0d4800b005243ac7fc8fab018e033c14b4029a19e00a40d4801521d900a60d48a410016009e4358342803f004483a819f003e0364867401f802241d40cf88c501dd007600190e2803303cc0db800b0c720a8c15886d304e60aec203401581e60ab40608258802700540098011118a3e3a00ac0130022001c7c78fb701120062009c00700263e6c07c8fb71476005400ccfbb0a3e181c7d9401581f23edc07981df244a16ec47e8cd301763ee4125813703863ec2009c0ff1f59001e7d780038006004c00c800700761002009c67b002a26b400940198802000c00a801312fa007400a804b10d2182c2a083330031000e00e80150006004c025819f080200ac11e888f037201747d88fad01362c4a00ec013002a001c05e8f1d111e3ad2001c007005e3c7c009802f000605b433d8015003a0104872801f21d62bc47d5401f8cf6012c00f8044800700a401386d1091e012c017801d0026141c74d8fab04a6000c87582150e7a4382001c029004e1b4424782cf0a2a08c4001802f00c60074003801501d6004c39c83910a2e0134870402780b6005200ec02f21ce001c793801d03d2445a00ec015009604a487a829f003a435c03380cd207d0076025860b000e005407580130462095427b81a30d3e103c88c4015809600540098003216e0074305858b004b42ec5788f9a803b000c0038f0d005e42bc85b90b100e6088200ac015003a000c12d90b50006004c14c848503790076001801d005e3e7a00ec003216e000c7d18003000e3c3416c812a8027001c0358003000e0044786802f215e42dc0258f9b002642c403890bb013246448d9401382ba012c3058011000642dc85f8013205a019c49c80d72159004e008800700060432003c007002600440128e91004e007415040278026004400380251d221c9483b402580260094037897d015d0096012802700de001c1c740278cda004c003804b008a0444023844100ce190400f852b07ee105c236861903c607e40fa826d11ee0c3438e828105be458424791a31035009601780071d360094013816f21d5009e01780071d3600942058027014a048487040278cda00bc0038e9b004a012c00f84f921c900960038ea300060a4c81f801d21ea009c100401d86fa012a009c003000e036c0018042800f001c001801300de42b2009c0130cfe001c01640138026001c002804b0052007486d4007800a001a00ac00301b5001e009804b008a001c00a83bb005e029c83a40158cf6000c1c980da800f000c0088013009601140e78007026a14540178015217a42bc2628ff0802b000c017823d10f2056420083d50e5242ba009c04b02ba0094001802f000a00a4009801900ed004e002804b02ba009408885410a6a11043058007000619ec0848189002609ac10281f90c962e345c48366802719ec08480030582021415f40078006012c339800707a604440238431042a145429583f70b36123c12087590026001c0258015042a00b60378018802b012c3398007022214ac10a84310b3609043ac848f008e0fdc28a83d3005e013c0018013a17602c41cc800310be47fc04f8710800f001c00280290006004485680130096001c038800318c2) (ReplayFast.packedGroup 4 0x43fc200801521e200f4881910109ea168c14f836108a6102c2028409057a0d3c24e87bf0afe06b417e40158006000483c8011037642ca009c0030025001e001800120f2004485980070006000483c80112166006c87f80151ffa044c7d7812722090056001801b21fe0ed40009079002242cc00a87c7220d006e001800120f200448598015220e06dc0058ffd1f5e0edc063889104ca0a0443381eb19ba1f643d88cb88027000483c80110799001e007801c8003000400d800702ca03cc010802d00263a6474e8c510cfa23641468090802705940798021033e006c0008c51053e096c11e81b910221ea48c780350496360401b83990e4a0094062848f24e205a2000c0130046007400d8007076e061c000823c8027008c00e801b076e201400284c10025008e004816501e60084011801b000e23144d68c51027e173c036402382ca03cc0108261000e00a402c8c51053e008c3d4818d0c4d00a60b280f30042006c0048f1d019200aa012c01b000e00b40ad4013800e05940798021200223cc746400782ca03cc010800704b600940098029001a16cc00e402982ca03cc010888f1fed0096009801b00620594079802101120704003829f045a1efc40887a9106e45dc7dd8d511eea3ea4046802907a63144012819f11b2360431382830512))) (q (ReplayFast.packedGroup 3 0x932004c007003a00041db8003001217b484140098002001c212804f0155001e0078009000e004400181c11b7e3c3400990ad001a42ec24a85750bee03144cd80b5047a0a5c2a8857709e2116426e88b10a5242dc1628f9a801b001c0088003001a3fc411e8f9b0fbe218c8eb8497102631bc00f9277216a092c1d490bc8027001c0088017217608f48eb87df000612542d190b50baa00347f88f9b24ee31bc01390bc800f000404e40038006000483c80112166001c882800f003a22bc7d740078006000483c80112166002c001800120f2004485985d7000e434c6f88ffd002600741db8faf018e024c88380190cd2) (q (ReplayFast.packedGroup 2 0x24003801d00060ad424b8fa9064a3ee2006c00d00160024003801d000622540c38f74801b002c003801d00063ec45468ffe8013001c1db801c800b001c00e800300120edc0024009800e00741db8001002242ec001823d10de1da403c4005892a02d2000c009000201ac0558007003a000c83981ab000a) (ReplayFast.packedGroup 1 0x400880051f36000c00382db003900160008005002e001c00e80030012002c0068019001e3dd40fd9006801f0004002800d036e20e412580170032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38004 : (runProg 6 (evenMask 217) (s38004,get4 s38004 0) p38004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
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
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h4 h9 h21 h34 h50 h51 h53 h57 h67 h74 h85 h98 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u4 Z141 4)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s38004 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3456,(R (R (R Z7338 u21 21) u85 85) u118 118),(R u1 Z13 1)⟩,⟨(R Z1198 u85 85),Z4763,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1932,Z5610,Z1932,Z1932⟩,⟨(R Z2677 u115 115),(R (R Z6479 u21 21) u85 85),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z353,Z3699,(R (R Z7509 u21 21) u85 85),Z353⟩,⟨Z1360,Z5057,Z1360,Z1360⟩,⟨Z2110,Z5765,Z2110,Z2110⟩,⟨Z2958,Z6710,Z2958,Z2958⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3868,(R (R (R Z7668 u21 21) u85 85) u118 118),(R (R Z665 u69 69) u73 73)⟩,⟨Z1499,Z5217,Z1499,Z1499⟩,⟨(R u112 Z2269 112),Z6044,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3101,Z7089,Z3101,Z3101⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4301,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1652 96),Z5391,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2407 48),(R Z6276 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3264,(R Z7191 u74 74),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),Z3527,Z7398,(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,⟨(R u96 Z1236 96),Z4816,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1989,Z5660,Z1989,Z1989⟩,⟨Z2787,Z6570,Z2787,Z2787⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3761,Z7546,(R (R Z480 u2 2) u9 9)⟩,⟨Z1390,Z5077,Z1390,Z1390⟩,⟨(R u34 Z2154 34),Z5794,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2988,(R (R Z6976 u21 21) u85 85),Z2988,Z2988⟩⟩,⟨⟨(R Z720 u74 74),Z3886,(R (R Z7684 u21 21) u85 85),(R Z720 u74 74)⟩,⟨(R u32 Z1532 32),Z5262,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2313,Z6126,Z2313,Z2313⟩,⟨Z3144,(R (R Z7110 u21 21) u85 85),Z3144,Z3144⟩⟩,⟨⟨Z993,Z4429,Z993,Z993⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5441,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2457 48),Z6328,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3324,(R Z7220 u74 74),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3578,(R (R Z7430 u21 21) u85 85),(R Z269 u2 2)⟩,⟨(R (R Z1301 u73 73) u81 81),Z4904,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2019,Z5707,Z2019,Z2019⟩,⟨Z2833,(R Z6610 u118 118),Z2833,Z2833⟩⟩,⟨⟨Z557,Z3813,Z7579,Z557⟩,⟨Z1412,Z5137,Z1412,Z1412⟩,⟨Z2204,Z5833,Z2204,Z2204⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7048 u74 74) u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z764,Z4049,Z7770,Z764⟩,⟨(R u32 Z1574 32),Z5303,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2339,Z6166,Z2339,Z2339⟩,⟨Z3175,Z7137,Z3175,Z3175⟩⟩,⟨⟨(R Z1036 u68 68),Z4605,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u34 (R u4 Z1834 4) 34),Z5521,(R u34 (R u4 Z1834 4) 34),(R u34 (R u4 Z1834 4) 34)⟩,⟨(R u112 Z2483 112),(R (R Z6404 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3361,(R Z7244 u74 74),Z3361,Z3361⟩⟩⟩,⟨⟨⟨Z309,Z3637,Z7471,Z309⟩,⟨Z1329,Z4957,Z1329,Z1329⟩,⟨(R u112 Z2058 112),Z5738,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2888 u118 118),Z6668,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z621,Z3847,(R (R Z7652 u21 21) u85 85),Z621⟩,⟨(R u96 Z1450 96),Z5172,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2235,Z5863,Z2235,Z2235⟩,⟨Z3054,Z7068,Z3054,Z3054⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4117,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1607 96),Z5360,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2364 48),(R Z6210 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3228,(R Z7163 u118 118),Z3228,Z3228⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4709,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5564,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2647,(R (R Z6459 u21 21) u85 85),Z2647,Z2647⟩,⟨Z3420,Z7305,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3489,(R (R Z7342 u21 21) u85 85),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u32 Z1203 32),Z4774,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u34 Z1941 34),Z5624,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u113 Z2718 113),(R (R Z6486 u21 21) u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z377,Z3706,Z7514,Z377⟩,⟨Z1371,Z5061,Z1371,Z1371⟩,⟨(R (R Z2133 u73 73) u97 97),Z5772,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6897,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3872,(R (R Z7672 u21 21) u85 85),(R (R Z670 u69 69) u73 73)⟩,⟨(R Z1513 u85 85),Z5230,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2279 112),(R Z6084 u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3108,Z7093,Z3108,Z3108⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4337,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1656 96),Z5401,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2411 48),Z6284,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7199 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3536,Z7408,(R u1 Z205 1)⟩,⟨(R u96 Z1244 96),Z4843,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1995,Z5671,Z1995,Z1995⟩,⟨Z2807,Z6578,Z2807,Z2807⟩⟩,⟨⟨Z512,Z3765,Z7561,Z512⟩,⟨Z1399,Z5093,Z1399,Z1399⟩,⟨Z2168,Z5807,Z2168,Z2168⟩,⟨Z2992,(R (R Z6980 u21 21) u85 85),Z2992,Z2992⟩⟩,⟨⟨Z736,Z3989,Z7697,Z736⟩,⟨(R u96 Z1546 96),Z5266,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2319,Z6142,Z2319,Z2319⟩,⟨Z3151,(R (R Z7114 u21 21) u85 85),Z3151,Z3151⟩⟩,⟨⟨(R u4 Z999 4),Z4489,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R u67 Z1798 67),Z5463,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u48 Z2471 48),(R (R Z6356 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3328,(R (R (R Z7227 u21 21) u74 74) u85 85),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z288,Z3595,Z7435,Z288⟩,⟨(R (R Z1306 u73 73) u81 81),Z4921,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2026,Z5713,Z2026,Z2026⟩,⟨(R Z2838 u115 115),Z6624,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z568,Z3823,Z7615,Z568⟩,⟨(R u32 Z1419 32),Z5141,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2214,Z5841,Z2214,Z2214⟩,⟨Z3031,(R Z7052 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z774,Z4065,(R Z7790 u118 118),Z774⟩,⟨(R u32 Z1578 32),Z5308,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2343,(R Z6182 u74 74),Z2343,Z2343⟩,⟨Z3181,Z7144,Z3181,Z3181⟩⟩,⟨⟨(R Z1040 u68 68),Z4633,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R Z1866 u68 68) u98 98),Z5537,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R Z6432 u118 118),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3375,(R Z7261 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z320,Z3644,Z7487,Z320⟩,⟨Z1337,Z4978,Z1337,Z1337⟩,⟨(R u112 Z2067 112),Z5744,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2921 113),(R Z6676 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z628,Z3854,(R (R Z7656 u21 21) u85 85),Z628⟩,⟨(R u96 Z1458 96),Z5184,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2239,Z5869,Z2239,Z2239⟩,⟨Z3077,Z7076,Z3077,Z3077⟩⟩,⟨⟨(R Z905 u50 50),Z4213,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u32 Z1629 32),Z5369,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2378 112),(R Z6222 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3235,Z7167,Z3235,Z3235⟩⟩,⟨⟨(R Z1169 u21 21),Z4725,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1905,Z5579,Z1905,Z1905⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6463 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3428,Z7312,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),Z3496,Z7347,(R (R u67 Z139 67) u68 68)⟩,⟨(R u32 Z1212 32),Z4785,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z1971 u98 98) u118 118),Z5641,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2748,(R (R Z6492 u21 21) u85 85),Z2748,Z2748⟩⟩,⟨⟨(R Z400 u68 68),Z3722,Z7520,(R Z400 u68 68)⟩,⟨Z1376,Z5065,Z1376,Z1376⟩,⟨(R u34 Z2138 34),Z5781,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2976,(R (R Z6947 u21 21) u85 85),Z2976,Z2976⟩⟩,⟨⟨Z678,Z3878,(R (R Z7676 u21 21) u85 85),Z678⟩,⟨(R Z1517 u85 85),Z5241,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2286 112),Z6110,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7099,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u67 Z968 67),Z4357,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5413,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u112 Z2431 112),Z6294,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7207 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z247,Z3555,Z7416,Z247⟩,⟨Z1254,Z4859,Z1254,Z1254⟩,⟨Z2006,Z5684,Z2006,Z2006⟩,⟨Z2815,Z6586,Z2815,Z2815⟩⟩,⟨⟨Z531,Z3773,(R (R Z7570 u21 21) u85 85),Z531⟩,⟨Z1404,Z5104,Z1404,Z1404⟩,⟨(R (R Z2186 u74 74) u98 98),Z5813,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z2996,(R Z7039 u74 74),Z2996,Z2996⟩⟩,⟨⟨Z740,Z4013,Z7708,Z740⟩,⟨(R u96 Z1556 96),Z5274,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2329,(R Z6150 u118 118),Z2329,Z2329⟩,⟨Z3155,Z7119,Z3155,Z3155⟩⟩,⟨⟨Z1011,Z4545,Z1011,Z1011⟩,⟨Z1818,Z5480,Z1818,Z1818⟩,⟨(R u112 Z2475 112),Z6380,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3337,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3616,Z7455,(R (R Z295 u66 66) u69 69)⟩,⟨Z1313,Z4929,Z1313,Z1313⟩,⟨(R u48 Z2032 48),Z5721,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2844,(R Z6636 u118 118),Z2844,Z2844⟩⟩,⟨⟨Z588,Z3827,(R (R Z7635 u21 21) u85 85),Z588⟩,⟨(R u32 Z1426 32),Z5145,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2223,Z5852,Z2223,Z2223⟩,⟨Z3041,Z7057,Z3041,Z3041⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4081,(R Z7808 u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1599 96),Z5336,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2350 48),(R (R (R Z6187 u21 21) u74 74) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3206 u118 118),Z7151,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z1113,Z4657,Z1113,Z1113⟩,⟨(R (R Z1870 u68 68) u98 98),Z5543,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z6446,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3394,(R Z7270 u74 74),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3651,Z7494,(R u67 Z331 67)⟩,⟨Z1348,Z5001,Z1348,Z1348⟩,⟨(R u112 Z2074 112),Z5748,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2930 113),(R Z6686 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z638,Z3859,(R (R Z7660 u21 21) u85 85),Z638⟩,⟨Z1473,Z5192,Z1473,Z1473⟩,⟨(R u48 Z2247 48),(R Z5887 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3082,Z7080,Z3082,Z3082⟩⟩,⟨⟨Z920,Z4241,Z920,Z920⟩,⟨(R u96 Z1644 96),Z5375,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),(R (R Z6248 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3252,(R Z7173 u74 74),Z3252,Z3252⟩⟩,⟨⟨Z1180,Z4742,Z1180,Z1180⟩,⟨(R (R Z1920 u69 69) u97 97),Z5585,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2669,(R (R Z6467 u21 21) u85 85),Z2669,Z2669⟩,⟨Z3437,(R (R Z7320 u21 21) u85 85),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),Z3503,Z7381,(R u4 Z161 4)⟩,⟨(R u32 Z1221 32),Z4794,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1977,Z5652,Z1977,Z1977⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6516 u118 118),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z471,Z3756,Z7540,Z471⟩,⟨Z1383,Z5069,Z1383,Z1383⟩,⟨Z2146,Z5786,Z2146,Z2146⟩,⟨Z2984,(R (R Z6971 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨Z697,Z3882,(R (R (R Z7680 u21 21) u85 85) u118 118),Z697⟩,⟨(R u32 Z1522 32),Z5253,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2308,(R (R Z6122 u21 21) u85 85),Z2308,Z2308⟩,⟨Z3133,Z7105,Z3133,Z3133⟩⟩,⟨⟨Z989,Z4397,Z989,Z989⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5423,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2435 112),(R (R Z6303 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3320,(R Z7213 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z261,Z3564,(R (R Z7426 u21 21) u85 85),Z261⟩,⟨(R (R Z1280 u9 9) u57 57),Z4875,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2015,Z5702,Z2015,Z2015⟩,⟨Z2822,Z6596,Z2822,Z2822⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3799,(R (R Z7574 u21 21) u85 85),(R (R Z538 u3 3) u9 9)⟩,⟨Z1408,Z5120,Z1408,Z1408⟩,⟨Z2191,Z5825,Z2191,Z2191⟩,⟨Z3005,(R Z7044 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z747,Z4033,(R Z7713 u118 118),Z747⟩,⟨(R u96 Z1560 96),Z5287,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2334,Z6156,Z2334,Z2334⟩,⟨Z3163,(R Z7123 u118 118),Z3163,Z3163⟩⟩,⟨⟨Z1022,Z4565,Z1022,Z1022⟩,⟨(R u4 Z1828 4),Z5492,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u112 Z2479 112),Z6400,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3352,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z300,Z3620,Z7459,Z300⟩,⟨Z1322,Z4940,Z1322,Z1322⟩,⟨(R u48 Z2041 48),Z5730,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2872,(R Z6656 u118 118),Z2872,Z2872⟩⟩,⟨⟨(R Z616 u68 68),Z3831,(R (R Z7639 u21 21) u85 85),(R Z616 u68 68)⟩,⟨(R u96 Z1440 96),Z5152,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2228,Z5858,Z2228,Z2228⟩,⟨(R Z3049 u115 115),(R Z7063 u118 118),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4101,Z7851,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1603 96),Z5355,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2360 48),(R Z6200 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3211,Z7155,Z3211,Z3211⟩⟩,⟨⟨Z1121,Z4677,Z1121,Z1121⟩,⟨Z1886,Z5555,Z1886,Z1886⟩,⟨(R (R Z2574 u98 98) u118 118),(R (R Z6451 u21 21) u85 85),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3412,(R Z7290 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3668,(R (R Z7505 u21 21) u85 85),(R u67 Z344 67)⟩,⟨(R Z1356 u74 74),Z5029,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5758,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2937 113),Z6700,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z647,Z3863,(R (R Z7664 u21 21) u85 85),Z647⟩,⟨Z1482,Z5203,Z1482,Z1482⟩,⟨(R u48 Z2255 48),Z5951,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3092,Z7084,Z3092,Z3092⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4257,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1648 96),Z5381,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),Z6268,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3259,(R Z7182 u74 74),Z3259,Z3259⟩⟩,⟨⟨Z1194,Z4754,Z1194,Z1194⟩,⟨(R u34 Z1925 34),Z5601,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2673,(R (R (R Z6474 u21 21) u85 85) u118 118),Z2673,Z2673⟩,⟨Z3446,(R (R Z7334 u21 21) u85 85),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3460,(R (R Z7339 u21 21) u85 85),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1199,Z4768,Z1199,Z1199⟩,⟨Z1934,Z5618,Z1934,Z1934⟩,⟨(R Z2678 u115 115),(R (R Z6480 u21 21) u85 85),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨(R u4 Z354 4),Z3701,(R (R Z7510 u21 21) u85 85),(R u4 Z354 4)⟩,⟨Z1362,Z5058,Z1362,Z1362⟩,⟨Z2121,Z5767,Z2121,Z2121⟩,⟨Z2959,Z6712,Z2959,Z2959⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3869,(R (R Z7669 u21 21) u85 85),(R (R Z666 u69 69) u73 73)⟩,⟨Z1504,Z5221,Z1504,Z1504⟩,⟨(R u112 Z2273 112),(R (R Z6054 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3103,(R Z7090 u118 118),Z3103,Z3103⟩⟩,⟨⟨Z936,Z4305,Z936,Z936⟩,⟨(R u96 Z1653 96),Z5393,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2408 48),Z6278,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7193 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3528,(R (R Z7399 u21 21) u85 85),(R u1 Z195 1)⟩,⟨(R u96 Z1238 96),Z4817,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1990,Z5661,Z1990,Z1990⟩,⟨Z2795,Z6572,Z2795,Z2795⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3762,Z7549,(R (R Z481 u2 2) u9 9)⟩,⟨Z1395,Z5083,Z1395,Z1395⟩,⟨(R u34 Z2156 34),Z5798,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2989,(R (R (R Z6977 u21 21) u85 85) u118 118),Z2989,Z2989⟩⟩,⟨⟨(R Z723 u74 74),Z3973,(R (R Z7685 u21 21) u85 85),(R Z723 u74 74)⟩,⟨(R u32 Z1533 32),Z5263,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2314,Z6134,Z2314,Z2314⟩,⟨Z3145,(R (R Z7111 u21 21) u85 85),Z3145,Z3145⟩⟩,⟨⟨(R u4 Z995 4),Z4441,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5453,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2461 48),Z6336,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3325,(R Z7221 u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3579,(R (R Z7431 u21 21) u85 85),(R Z270 u2 2)⟩,⟨(R Z1302 u81 81),Z4910,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2020,Z5708,Z2020,Z2020⟩,⟨(R Z2834 u115 115),(R Z6612 u118 118),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R u67 Z558 67),Z3816,Z7580,(R u67 Z558 67)⟩,⟨Z1413,Z5138,Z1413,Z1413⟩,⟨Z2205,Z5834,Z2205,Z2205⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7049 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z771,Z4053,Z7772,Z771⟩,⟨(R u32 Z1575 32),Z5304,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2340,Z6168,Z2340,Z2340⟩,⟨Z3176,Z7139,Z3176,Z3176⟩⟩,⟨⟨Z1037,Z4609,Z1037,Z1037⟩,⟨Z1850,Z5526,Z1850,Z1850⟩,⟨(R u112 Z2484 112),Z6408,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3366,(R Z7246 u74 74),Z3366,Z3366⟩⟩⟩,⟨⟨⟨Z310,Z3639,Z7472,Z310⟩,⟨Z1330,Z4969,Z1330,Z1330⟩,⟨(R u112 Z2061 112),Z5741,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2890 u118 118),Z6670,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z622,Z3848,(R (R Z7653 u21 21) u85 85),Z622⟩,⟨(R u96 Z1451 96),Z5173,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2236,Z5864,Z2236,Z2236⟩,⟨Z3055,(R (R Z7070 u21 21) u85 85),Z3055,Z3055⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4153,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1608 96),Z5362,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2375 112),(R (R Z6214 u74 74) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3229,(R Z7164 u118 118),Z3229,Z3229⟩⟩,⟨⟨Z1148,Z4713,Z1148,Z1148⟩,⟨(R (R Z1897 u33 33) u53 53),Z5570,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2648,(R (R Z6460 u21 21) u85 85),Z2648,Z2648⟩,⟨Z3422,(R (R Z7308 u21 21) u85 85),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3491,Z7344,(R u67 (R u65 Z128 65) 67)⟩,⟨(R u32 Z1206 32),Z4775,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u34 Z1943 34),Z5635,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u113 Z2719 113),(R (R Z6487 u21 21) u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z382,Z3708,Z7516,Z382⟩,⟨Z1372,Z5062,Z1372,Z1372⟩,⟨(R (R Z2134 u73 73) u97 97),Z5775,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z6905 u21 21) u74 74) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z671,Z3874,(R (R (R Z7673 u21 21) u85 85) u118 118),Z671⟩,⟨(R Z1514 u85 85),Z5233,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2280 112),(R Z6102 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3109,Z7094,Z3109,Z3109⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4341,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1657 96),Z5404,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2428 112),Z6288,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7201 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3540,Z7410,(R u1 Z207 1)⟩,⟨(R u96 Z1245 96),Z4846,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1996,Z5679,Z1996,Z1996⟩,⟨(R (R Z2809 u51 51) u53 53),Z6580,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z518,Z3767,Z7562,Z518⟩,⟨Z1400,Z5097,Z1400,Z1400⟩,⟨(R Z2183 u98 98),Z5810,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2993,(R (R Z6981 u21 21) u85 85),Z2993,Z2993⟩⟩,⟨⟨Z737,Z3993,Z7698,Z737⟩,⟨(R u96 Z1547 96),Z5267,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2326,Z6144,Z2326,Z2326⟩,⟨Z3152,(R (R Z7115 u21 21) u85 85),Z3152,Z3152⟩⟩,⟨⟨(R u4 Z1005 4),Z4501,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u67 Z1800 67),Z5464,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2472 112),Z6360,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3331,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z289,Z3613,Z7437,Z289⟩,⟨Z1307,Z4923,Z1307,Z1307⟩,⟨Z2027,Z5715,Z2027,Z2027⟩,⟨(R Z2839 u115 115),Z6628,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R u4 Z573 4),Z3824,Z7616,(R u4 Z573 4)⟩,⟨(R u32 Z1420 32),Z5142,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2217,Z5848,Z2217,Z2217⟩,⟨Z3032,Z7054,Z3032,Z3032⟩⟩,⟨⟨Z775,Z4069,Z7791,Z775⟩,⟨(R u32 Z1579 32),Z5309,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2344,(R Z6184 u74 74),Z2344,Z2344⟩,⟨Z3182,(R Z7147 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R Z1041 u68 68),Z4641,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z1867 u68 68) u98 98),Z5538,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u113 Z2507 113),Z6436,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3384,(R Z7262 u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3645,(R (R Z7489 u21 21) u85 85),(R Z322 u3 3)⟩,⟨Z1338,Z4981,Z1338,Z1338⟩,⟨(R u112 Z2070 112),Z5745,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2924 113),(R Z6680 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z632,Z3855,(R (R Z7657 u21 21) u85 85),Z632⟩,⟨Z1463,Z5185,Z1463,Z1463⟩,⟨Z2240,Z5870,Z2240,Z2240⟩,⟨Z3078,(R Z7077 u118 118),Z3078,Z3078⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4221,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u32 Z1631 32),Z5370,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2385 112),(R Z6224 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3236,Z7170,Z3236,Z3236⟩⟩,⟨⟨(R Z1170 u21 21),Z4734,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1911,Z5581,Z1911,Z1911⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6464 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3430,(R Z7315 u118 118),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z3498,Z7364,(R u4 Z158 4)⟩,⟨(R u32 Z1215 32),Z4789,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1972 u98 98),Z5647,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2749,Z6508,Z2749,Z2749⟩⟩,⟨⟨(R Z401 u68 68),Z3724,Z7531,(R Z401 u68 68)⟩,⟨Z1377,Z5066,Z1377,Z1377⟩,⟨(R u34 Z2141 34),Z5782,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2978,Z6951,Z2978,Z2978⟩⟩,⟨⟨Z680,Z3879,(R (R Z7677 u21 21) u85 85),Z680⟩,⟨(R Z1518 u85 85),Z5242,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2287 112),Z6114,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7100,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u67 Z970 67),Z4361,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5414,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u112 Z2432 112),Z6298,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3317,(R Z7208 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z250,Z3559,Z7421,Z250⟩,⟨Z1255,Z4860,Z1255,Z1255⟩,⟨Z2007,Z5686,Z2007,Z2007⟩,⟨Z2816,Z6588,Z2816,Z2816⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3774,(R (R Z7571 u21 21) u85 85),(R (R Z533 u3 3) u9 9)⟩,⟨Z1405,Z5107,Z1405,Z1405⟩,⟨(R (R Z2187 u74 74) u98 98),Z5814,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z2997,(R Z7040 u74 74),Z2997,Z2997⟩⟩,⟨⟨Z741,Z4017,Z7709,Z741⟩,⟨(R u96 Z1557 96),Z5280,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2330,(R Z6151 u118 118),Z2330,Z2330⟩,⟨Z3156,Z7120,Z3156,Z3156⟩⟩,⟨⟨Z1016,Z4553,Z1016,Z1016⟩,⟨(R u34 Z1820 34),Z5484,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u112 Z2476 112),(R Z6384 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3339,(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3617,(R Z7456 u118 118),(R (R Z296 u66 66) u69 69)⟩,⟨Z1315,Z4930,Z1315,Z1315⟩,⟨(R u48 Z2035 48),Z5724,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2864,Z6644,Z2864,Z2864⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z3828,(R (R Z7636 u21 21) u85 85),(R (R Z612 u68 68) u74 74)⟩,⟨(R u32 Z1430 32),Z5146,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2225,Z5855,Z2225,Z2225⟩,⟨Z3044,Z7060,Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4089,Z7820,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1600 96),Z5337,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2351 48),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3207,Z7152,Z3207,Z3207⟩⟩,⟨⟨Z1114,Z4661,Z1114,Z1114⟩,⟨Z1871,Z5547,Z1871,Z1871⟩,⟨(R u113 Z2550 113),Z6448,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3395,(R Z7276 u74 74),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3661,(R (R Z7501 u21 21) u85 85),(R u67 Z332 67)⟩,⟨Z1351,Z5007,Z1351,Z1351⟩,⟨(R u112 Z2076 112),Z5749,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2933 113),Z6692,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z640 u9 9),Z3860,(R (R Z7661 u21 21) u85 85),(R Z640 u9 9)⟩,⟨Z1476,Z5196,Z1476,Z1476⟩,⟨(R u48 Z2248 48),(R (R Z5907 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3086,Z7081,Z3086,Z3086⟩⟩,⟨⟨Z922,Z4245,Z922,Z922⟩,⟨(R u96 Z1645 96),Z5376,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),Z6252,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3254,(R Z7174 u74 74),Z3254,Z3254⟩⟩,⟨⟨Z1181,Z4743,Z1181,Z1181⟩,⟨(R (R Z1922 u69 69) u97 97),Z5586,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2670,(R (R Z6468 u21 21) u85 85),Z2670,Z2670⟩,⟨Z3439,Z7324,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z162 u2 2) u3 3) 4),Z3505,Z7384,(R u4 (R (R Z162 u2 2) u3 3) 4)⟩,⟨(R u96 Z1229 96),Z4799,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1980,Z5657,Z1980,Z1980⟩,⟨(R (R Z2756 u50 50) u53 53),Z6524,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z472,Z3758,Z7542,Z472⟩,⟨Z1385,Z5070,Z1385,Z1385⟩,⟨(R u34 Z2150 34),Z5787,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2985,(R (R Z6973 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨Z705,Z3883,(R (R (R Z7681 u21 21) u85 85) u118 118),Z705⟩,⟨(R u32 Z1523 32),Z5255,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2310,(R (R Z6123 u21 21) u85 85),Z2310,Z2310⟩,⟨Z3134,Z7106,Z3134,Z3134⟩⟩,⟨⟨Z990,Z4405,Z990,Z990⟩,⟨Z1765,Z5427,Z1765,Z1765⟩,⟨(R u112 Z2436 112),(R (R Z6304 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3321,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z262,Z3566,(R (R Z7427 u21 21) u85 85),Z262⟩,⟨Z1281,Z4878,Z1281,Z1281⟩,⟨Z2016,Z5704,Z2016,Z2016⟩,⟨Z2823,Z6600,Z2823,Z2823⟩⟩,⟨⟨(R u67 Z543 67),Z3800,(R (R Z7575 u21 21) u85 85),(R u67 Z543 67)⟩,⟨Z1409,Z5122,Z1409,Z1409⟩,⟨Z2198,Z5827,Z2198,Z2198⟩,⟨Z3006,(R Z7045 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z748,Z4037,Z7714,Z748⟩,⟨(R u96 Z1561 96),Z5292,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2335,Z6158,Z2335,Z2335⟩,⟨Z3165,Z7124,Z3165,Z3165⟩⟩,⟨⟨Z1024,Z4573,Z1024,Z1024⟩,⟨(R u34 Z1830 34),Z5502,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u112 Z2480 112),(R (R Z6401 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3355,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z303,Z3632,(R Z7463 u118 118),Z303⟩,⟨Z1326,Z4942,Z1326,Z1326⟩,⟨(R u48 Z2047 48),Z5731,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2873,Z6660,Z2873,Z2873⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z3832,(R (R Z7640 u21 21) u85 85),(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1444 96),Z5160,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2229,Z5859,Z2229,Z2229⟩,⟨(R Z3050 u115 115),Z7065,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4105,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1604 96),Z5356,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2361 48),(R Z6202 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3222,Z7156,Z3222,Z3222⟩⟩,⟨⟨Z1133,Z4681,Z1133,Z1133⟩,⟨(R (R Z1892 u33 33) u53 53),Z5557,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2628,(R (R Z6452 u21 21) u85 85),Z2628,Z2628⟩,⟨Z3413,Z7294,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z3670,(R (R Z7506 u21 21) u85 85),(R u67 Z345 67)⟩,⟨(R Z1357 u74 74),Z5040,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5759,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2939 113),Z6704,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z648,Z3864,(R (R Z7665 u21 21) u85 85),Z648⟩,⟨Z1485,Z5208,Z1485,Z1485⟩,⟨(R u48 Z2259 48),Z6030,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3093,Z7086,Z3093,Z3093⟩⟩,⟨⟨(R Z931 u81 81),Z4273,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1649 96),Z5386,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2404 48),Z6270,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3260,(R Z7185 u74 74),Z3260,Z3260⟩⟩,⟨⟨(R Z1195 u85 85),Z4757,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1927,Z5603,Z1927,Z1927⟩,⟨Z2674,(R (R (R Z6476 u21 21) u85 85) u118 118),Z2674,Z2674⟩,⟨Z3451,(R (R Z7335 u21 21) u85 85),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3465,(R (R Z7340 u21 21) u85 85),(R u67 (R u65 Z125 65) 67)⟩,⟨(R Z1200 u85 85),Z4769,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u34 Z1936 34),Z5621,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R Z2679 u115 115),(R (R Z6482 u21 21) u85 85),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R u4 Z366 4),Z3703,(R (R Z7511 u21 21) u85 85),(R u4 Z366 4)⟩,⟨Z1363,Z5059,Z1363,Z1363⟩,⟨(R Z2130 u97 97),Z5770,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2962,(R (R Z6889 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨(R Z668 u69 69),Z3870,(R (R Z7670 u21 21) u85 85),(R Z668 u69 69)⟩,⟨Z1505,Z5224,Z1505,Z1505⟩,⟨(R u112 Z2274 112),(R (R Z6056 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3104,Z7091,Z3104,Z3104⟩⟩,⟨⟨(R Z957 u3 3),Z4329,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨(R u96 Z1654 96),Z5394,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2409 48),Z6280,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7195 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3530,Z7403,(R u1 Z199 1)⟩,⟨(R u96 Z1241 96),Z4821,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1993,Z5668,Z1993,Z1993⟩,⟨Z2796,Z6574,Z2796,Z2796⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3763,Z7551,(R (R Z483 u2 2) u9 9)⟩,⟨Z1397,Z5091,Z1397,Z1397⟩,⟨Z2159,Z5803,Z2159,Z2159⟩,⟨Z2990,(R (R Z6978 u21 21) u85 85),Z2990,Z2990⟩⟩,⟨⟨Z724,Z3981,(R (R Z7686 u21 21) u85 85),Z724⟩,⟨(R u32 Z1534 32),Z5264,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2315,Z6137,Z2315,Z2315⟩,⟨Z3146,(R (R Z7112 u21 21) u85 85),Z3146,Z3146⟩⟩,⟨⟨Z996,Z4457,Z996,Z996⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5459,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2466 48),Z6348,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3326,(R Z7223 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3589,(R (R Z7432 u21 21) u85 85),(R Z272 u2 2)⟩,⟨(R (R Z1304 u73 73) u81 81),Z4912,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2024,Z5709,Z2024,Z2024⟩,⟨(R Z2835 u115 115),Z6616,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R Z561 u73 73),Z3820,Z7582,(R Z561 u73 73)⟩,⟨(R u32 Z1414 32),Z5139,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2209,Z5836,Z2209,Z2209⟩,⟨Z3028,(R Z7050 u74 74),Z3028,Z3028⟩⟩,⟨⟨Z772,Z4057,Z7774,Z772⟩,⟨(R u32 Z1576 32),Z5305,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2341,(R Z6176 u74 74),Z2341,Z2341⟩,⟨Z3177,(R Z7140 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R Z1038 u68 68),Z4613,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1852,Z5529,Z1852,Z1852⟩,⟨(R u112 Z2485 112),Z6424,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3370,(R Z7259 u74 74),Z3370,Z3370⟩⟩⟩,⟨⟨⟨Z314,Z3641,Z7476,Z314⟩,⟨Z1333,Z4971,Z1333,Z1333⟩,⟨(R u112 Z2064 112),Z5742,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2891,Z6672,Z2891,Z2891⟩⟩,⟨⟨Z626,Z3849,(R (R Z7654 u21 21) u85 85),Z626⟩,⟨(R u96 Z1452 96),Z5178,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2237,Z5865,Z2237,Z2237⟩,⟨Z3056,Z7073,Z3056,Z3056⟩⟩,⟨⟨Z883,Z4177,Z883,Z883⟩,⟨Z1624,Z5363,Z1624,Z1624⟩,⟨(R u112 Z2376 112),(R (R Z6216 u74 74) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3233,(R Z7165 u118 118),Z3233,Z3233⟩⟩,⟨⟨Z1165,Z4717,Z1165,Z1165⟩,⟨Z1899,Z5574,Z1899,Z1899⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6461 u21 21) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3424,Z7309,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3493,Z7345,(R u67 (R u65 Z129 65) 67)⟩,⟨(R u32 Z1209 32),Z4779,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1954,Z5636,Z1954,Z1954⟩,⟨(R u113 Z2724 113),(R (R Z6488 u21 21) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z383,Z3716,(R Z7517 u118 118),Z383⟩,⟨Z1374,Z5063,Z1374,Z1374⟩,⟨(R (R Z2135 u73 73) u97 97),Z5776,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6920 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z676,Z3875,(R (R Z7674 u21 21) u85 85),Z676⟩,⟨Z1515,Z5234,Z1515,Z1515⟩,⟨(R u112 Z2281 112),(R Z6104 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3115,(R (R Z7095 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4345,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1658 96),Z5405,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2429 112),Z6290,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7202 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3542,(R (R Z7411 u21 21) u85 85),(R u1 Z212 1)⟩,⟨(R u96 Z1247 96),Z4848,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2002,Z5681,Z2002,Z2002⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6582 u118 118),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z519,Z3769,(R (R Z7567 u21 21) u85 85),Z519⟩,⟨Z1401,Z5100,Z1401,Z1401⟩,⟨(R (R Z2184 u74 74) u98 98),Z5811,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z2994,(R Z7037 u74 74),Z2994,Z2994⟩⟩,⟨⟨Z738,Z4001,Z7699,Z738⟩,⟨(R u96 Z1548 96),Z5269,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2327,Z6146,Z2327,Z2327⟩,⟨Z3153,(R (R Z7116 u21 21) u85 85),Z3153,Z3153⟩⟩,⟨⟨(R u4 Z1008 4),Z4509,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u67 Z1809 67),Z5473,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u112 Z2473 112),Z6372,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3333,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z293,Z3614,(R Z7439 u118 118),Z293⟩,⟨Z1309,Z4924,Z1309,Z1309⟩,⟨Z2028,Z5716,Z2028,Z2028⟩,⟨Z2840,Z6630,Z2840,Z2840⟩⟩,⟨⟨(R u4 Z579 4),Z3825,(R Z7625 u118 118),(R u4 Z579 4)⟩,⟨(R u32 Z1424 32),Z5143,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2218,Z5849,Z2218,Z2218⟩,⟨Z3035,Z7055,Z3035,Z3035⟩⟩,⟨⟨Z777,Z4073,Z7795,Z777⟩,⟨(R u32 Z1580 32),Z5312,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2345,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2345,Z2345⟩,⟨Z3184,Z7149,Z3184,Z3184⟩⟩,⟨⟨Z1095,Z4645,Z1095,Z1095⟩,⟨(R (R Z1868 u68 68) u98 98),Z5540,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u113 Z2508 113),Z6440,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3385,(R Z7264 u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3647,Z7490,(R Z323 u3 3)⟩,⟨Z1340,Z4984,Z1340,Z1340⟩,⟨(R u112 Z2071 112),Z5746,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2927 113),(R Z6682 u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z633,Z3856,(R (R Z7658 u21 21) u85 85),Z633⟩,⟨Z1466,Z5186,Z1466,Z1466⟩,⟨Z2241,Z5871,Z2241,Z2241⟩,⟨Z3080,Z7078,Z3080,Z3080⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4225,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u32 Z1642 32),Z5373,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),Z6244,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3248,Z7171,Z3248,Z3248⟩⟩,⟨⟨(R Z1172 u21 21),Z4735,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R Z1918 u97 97),Z5582,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2666,(R (R Z6465 u21 21) u85 85),Z2666,Z2666⟩,⟨Z3433,Z7316,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z3500,Z7377,(R u4 Z159 4)⟩,⟨(R u32 Z1216 32),Z4791,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z1974 u118 118),Z5648,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2750,Z6511,Z2750,Z2750⟩⟩,⟨⟨(R Z404 u68 68),Z3735,Z7538,(R Z404 u68 68)⟩,⟨Z1380,Z5067,Z1380,Z1380⟩,⟨(R u34 Z2144 34),Z5784,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2979,(R (R Z6959 u21 21) u85 85),Z2979,Z2979⟩⟩,⟨⟨Z694,Z3880,(R (R (R Z7678 u21 21) u85 85) u118 118),Z694⟩,⟨(R u32 Z1520 32),Z5247,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,Z6118,Z2295,Z2295⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7102 u118 118),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u67 Z979 67),Z4381,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5416,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2433 112),Z6300,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3318,(R Z7209 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z251,Z3560,(R (R Z7423 u21 21) u85 85),Z251⟩,⟨(R (R Z1278 u9 9) u57 57),Z4865,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2009,Z5692,Z2009,Z2009⟩,⟨Z2817,Z6590,Z2817,Z2817⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3793,(R (R Z7572 u21 21) u85 85),(R (R Z534 u3 3) u9 9)⟩,⟨Z1406,Z5110,Z1406,Z1406⟩,⟨(R (R Z2188 u74 74) u98 98),Z5815,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z2998,(R (R (R Z7041 u21 21) u74 74) u85 85),Z2998,Z2998⟩⟩,⟨⟨Z742,Z4021,Z7710,Z742⟩,⟨(R u96 Z1558 96),Z5283,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2332,(R Z6152 u118 118),Z2332,Z2332⟩,⟨Z3157,Z7121,Z3157,Z3157⟩⟩,⟨⟨Z1017,Z4557,Z1017,Z1017⟩,⟨(R u34 Z1821 34),Z5486,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u112 Z2477 112),Z6392,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3341,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3618,Z7457,(R (R Z298 u66 66) u69 69)⟩,⟨Z1316,Z4932,Z1316,Z1316⟩,⟨(R u48 Z2038 48),Z5727,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2865,Z6648,Z2865,Z2865⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z3829,(R (R Z7637 u21 21) u85 85),(R (R Z613 u68 68) u74 74)⟩,⟨(R u32 Z1431 32),Z5147,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2226,Z5856,Z2226,Z2226⟩,⟨(R Z3046 u115 115),Z7061,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4093,(R Z7833 u118 118),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1601 96),Z5345,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2352 48),(R Z6190 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3208 u118 118),(R Z7153 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z1115,Z4665,Z1115,Z1115⟩,⟨Z1875,Z5548,Z1875,Z1875⟩,⟨(R u113 Z2552 113),(R (R Z6449 u21 21) u85 85),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3397,(R Z7279 u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3663,(R (R Z7503 u21 21) u85 85),(R u67 Z333 67)⟩,⟨(R Z1354 u74 74),Z5027,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2083,Z5750,Z2083,Z2083⟩,⟨(R u113 Z2934 113),Z6696,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z643 u9 9),Z3861,(R (R (R Z7662 u21 21) u85 85) u118 118),(R Z643 u9 9)⟩,⟨Z1478,Z5198,Z1478,Z1478⟩,⟨(R u48 Z2249 48),(R Z5934 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3087,Z7082,Z3087,Z3087⟩⟩,⟨⟨Z924,Z4249,Z924,Z924⟩,⟨(R u96 Z1646 96),Z5378,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2390 112),Z6258,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3255,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3255,Z3255⟩⟩,⟨⟨Z1184,Z4751,Z1184,Z1184⟩,⟨(R (R Z1923 u69 69) u97 97),Z5591,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2671,(R (R Z6470 u21 21) u85 85),Z2671,Z2671⟩,⟨Z3443,Z7330,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z163 u2 2) u3 3) 4),Z3506,Z7386,(R u4 (R (R Z163 u2 2) u3 3) 4)⟩,⟨(R u96 Z1232 96),Z4803,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1983,Z5658,Z1983,Z1983⟩,⟨(R (R Z2757 u50 50) u53 53),Z6528,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z475,Z3759,Z7543,Z475⟩,⟨Z1388,Z5071,Z1388,Z1388⟩,⟨(R u34 Z2151 34),Z5788,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2986,(R (R Z6974 u21 21) u85 85),Z2986,Z2986⟩⟩,⟨⟨Z706,Z3884,(R (R Z7682 u21 21) u85 85),Z706⟩,⟨(R u32 Z1530 32),Z5257,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2311,(R (R Z6124 u21 21) u85 85),Z2311,Z2311⟩,⟨Z3141,(R (R Z7107 u21 21) u85 85),Z3141,Z3141⟩⟩,⟨⟨Z991,Z4409,Z991,Z991⟩,⟨(R (R Z1786 u33 33) u51 51),Z5429,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2437 112),Z6314,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3322,(R Z7216 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z263,Z3570,(R (R Z7428 u21 21) u85 85),Z263⟩,⟨Z1284,Z4900,Z1284,Z1284⟩,⟨Z2017,Z5705,Z2017,Z2017⟩,⟨Z2827,Z6602,Z2827,Z2827⟩⟩,⟨⟨Z548,Z3810,(R (R Z7576 u21 21) u85 85),Z548⟩,⟨Z1410,Z5127,Z1410,Z1410⟩,⟨Z2202,Z5828,Z2202,Z2202⟩,⟨Z3009,(R Z7046 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z749,Z4041,(R Z7718 u118 118),Z749⟩,⟨Z1572,Z5293,Z1572,Z1572⟩,⟨Z2336,Z6162,Z2336,Z2336⟩,⟨Z3166,Z7125,Z3166,Z3166⟩⟩,⟨⟨Z1028,Z4577,Z1028,Z1028⟩,⟨(R u34 (R u4 Z1831 4) 34),Z5505,(R u34 (R u4 Z1831 4) 34),(R u34 (R u4 Z1831 4) 34)⟩,⟨(R u112 Z2481 112),(R (R Z6402 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3357,(R Z7239 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z304,Z3633,Z7468,Z304⟩,⟨Z1327,Z4944,Z1327,Z1327⟩,⟨(R u48 Z2048 48),Z5732,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2876,Z6664,Z2876,Z2876⟩⟩,⟨⟨Z618,Z3842,(R (R Z7641 u21 21) u85 85),Z618⟩,⟨(R u96 Z1445 96),Z5164,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2230,Z5860,Z2230,Z2230⟩,⟨(R Z3051 u115 115),Z7066,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4109,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1605 96),Z5357,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2362 48),(R Z6204 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3225,Z7159,Z3225,Z3225⟩⟩,⟨⟨Z1138,Z4685,Z1138,Z1138⟩,⟨(R Z1893 u33 33),Z5558,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2645,(R (R Z6457 u21 21) u85 85),Z2645,Z2645⟩,⟨Z3417,(R (R Z7295 u21 21) u85 85),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z346,Z3680,(R (R (R Z7507 u21 21) u85 85) u118 118),Z346⟩,⟨(R Z1358 u74 74),Z5053,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5760,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2942,Z6706,Z2942,Z2942⟩⟩,⟨⟨Z654,Z3866,(R (R Z7666 u21 21) u85 85),Z654⟩,⟨(R Z1490 u21 21),Z5211,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2260 48),(R Z6036 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3099,Z7087,Z3099,Z3099⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4285,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1650 96),Z5388,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),Z6272,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3261,(R Z7188 u74 74),Z3261,Z3261⟩⟩,⟨⟨(R Z1196 u85 85),Z4758,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u34 Z1930 34),Z5604,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R Z2675 u115 115),(R (R Z6477 u21 21) u85 85),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3452,(R (R Z7336 u21 21) u85 85),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3488,(R (R Z7341 u21 21) u85 85),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1201,Z4773,Z1201,Z1201⟩,⟨(R u34 Z1937 34),Z5623,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2680,(R (R Z6484 u21 21) u85 85),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z372 4),Z3704,Z7513,(R u4 Z372 4)⟩,⟨Z1368,Z5060,Z1368,Z1368⟩,⟨(R (R Z2131 u73 73) u97 97),Z5771,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2965,Z6892,Z2965,Z2965⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3871,(R (R Z7671 u21 21) u85 85),(R (R Z669 u69 69) u73 73)⟩,⟨Z1511,Z5225,Z1511,Z1511⟩,⟨(R u112 Z2275 112),Z6066,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3105,Z7092,Z3105,Z3105⟩⟩,⟨⟨(R Z958 u51 51),Z4333,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u96 Z1655 96),Z5400,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2410 48),Z6282,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7196 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3531,Z7404,(R u1 Z201 1)⟩,⟨(R u96 Z1242 96),Z4831,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1994,Z5669,Z1994,Z1994⟩,⟨Z2797,Z6576,Z2797,Z2797⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3764,(R Z7559 u118 118),(R (R Z484 u2 2) u9 9)⟩,⟨Z1398,Z5092,Z1398,Z1398⟩,⟨Z2165,Z5805,Z2165,Z2165⟩,⟨Z2991,(R (R Z6979 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨Z735,Z3985,(R (R Z7687 u21 21) u85 85),Z735⟩,⟨(R u32 Z1535 32),Z5265,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2316,Z6139,Z2316,Z2316⟩,⟨Z3147,(R (R (R Z7113 u21 21) u85 85) u118 118),Z3147,Z3147⟩⟩,⟨⟨Z998,Z4485,Z998,Z998⟩,⟨Z1796,Z5460,Z1796,Z1796⟩,⟨(R u48 Z2467 48),(R (R Z6354 u21 21) u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3327,(R Z7224 u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z287,Z3591,(R (R Z7433 u21 21) u85 85),Z287⟩,⟨(R (R Z1305 u73 73) u81 81),Z4916,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2025,Z5712,Z2025,Z2025⟩,⟨(R Z2836 u115 115),Z6620,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R u4 Z567 4),Z3821,Z7602,(R u4 Z567 4)⟩,⟨(R u32 Z1418 32),Z5140,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2212,Z5837,Z2212,Z2212⟩,⟨Z3029,(R Z7051 u74 74),Z3029,Z3029⟩⟩,⟨⟨Z773,Z4061,(R Z7787 u118 118),Z773⟩,⟨(R u32 Z1577 32),Z5306,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2342,(R Z6178 u74 74),Z2342,Z2342⟩,⟨Z3180,Z7142,Z3180,Z3180⟩⟩,⟨⟨(R Z1039 u68 68),Z4625,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z1865 u98 98),Z5534,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u112 Z2487 112),Z6428,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3372,(R (R Z7260 u74 74) u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z315,Z3642,Z7477,Z315⟩,⟨Z1335,Z4972,Z1335,Z1335⟩,⟨(R u112 Z2065 112),Z5743,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2892 u118 118),(R Z6674 u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z627,Z3852,(R (R (R Z7655 u21 21) u85 85) u118 118),Z627⟩,⟨(R u96 Z1457 96),Z5183,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2238,Z5866,Z2238,Z2238⟩,⟨Z3075,Z7074,Z3075,Z3075⟩⟩,⟨⟨Z894,Z4197,Z894,Z894⟩,⟨(R u32 Z1628 32),Z5368,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2377 112),(R Z6218 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3234,(R Z7166 u118 118),Z3234,Z3234⟩⟩,⟨⟨Z1167,Z4721,Z1167,Z1167⟩,⟨Z1900,Z5576,Z1900,Z1900⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6462 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3427,Z7311,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3495,Z7346,(R u67 (R u65 Z130 65) 67)⟩,⟨(R u32 Z1210 32),Z4784,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1959,Z5637,Z1959,Z1959⟩,⟨(R (R Z2731 u85 85) u118 118),(R (R Z6490 u21 21) u85 85),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z395,Z3719,Z7518,Z395⟩,⟨Z1375,Z5064,Z1375,Z1375⟩,⟨Z2136,Z5779,Z2136,Z2136⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6934 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z677,Z3877,(R (R Z7675 u21 21) u85 85),Z677⟩,⟨(R Z1516 u85 85),Z5240,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2285 112),Z6108,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3121,Z7098,Z3121,Z3121⟩⟩,⟨⟨Z967,Z4353,Z967,Z967⟩,⟨(R u34 Z1723 34),Z5408,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2430 112),Z6292,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7203 u21 21) u74 74) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z218 u21 21),Z3553,Z7412,(R Z218 u21 21)⟩,⟨Z1250,Z4854,Z1250,Z1250⟩,⟨Z2004,Z5683,Z2004,Z2004⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6584 u118 118),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z522,Z3771,(R (R Z7569 u21 21) u85 85),Z522⟩,⟨Z1402,Z5103,Z1402,Z1402⟩,⟨(R Z2185 u74 74),Z5812,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2995,(R Z7038 u74 74),Z2995,Z2995⟩⟩,⟨⟨Z739,Z4009,Z7706,Z739⟩,⟨(R u96 Z1549 96),Z5272,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2328,Z6148,Z2328,Z2328⟩,⟨Z3154,(R (R Z7117 u21 21) u85 85),Z3154,Z3154⟩⟩,⟨⟨(R u4 Z1009 4),Z4541,(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5478,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2474 112),Z6376,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3335,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3615,Z7441,(R (R Z294 u66 66) u69 69)⟩,⟨Z1312,Z4926,Z1312,Z1312⟩,⟨Z2029,Z5720,Z2029,Z2029⟩,⟨Z2841,Z6632,Z2841,Z2841⟩⟩,⟨⟨(R u4 Z580 4),Z3826,(R (R Z7634 u21 21) u85 85),(R u4 Z580 4)⟩,⟨(R u32 Z1425 32),Z5144,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2219,Z5850,Z2219,Z2219⟩,⟨Z3037,(R (R Z7056 u21 21) u85 85),Z3037,Z3037⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4077,Z7805,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1582 32),Z5330,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2349 48),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3205 u118 118),Z7150,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z1108,Z4649,Z1108,Z1108⟩,⟨(R Z1869 u68 68),Z5541,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2515 113),Z6444,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3393,(R Z7269 u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3649,Z7493,(R Z326 u3 3)⟩,⟨Z1342,Z4985,Z1342,Z1342⟩,⟨(R u112 Z2073 112),Z5747,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2928 113),(R Z6684 u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z634,Z3858,(R (R Z7659 u21 21) u85 85),Z634⟩,⟨Z1472,Z5189,Z1472,Z1472⟩,⟨(R u48 Z2243 48),Z5872,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3081,Z7079,Z3081,Z3081⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4229,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1643 96),Z5374,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),(R (R Z6246 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3250,Z7172,Z3250,Z3250⟩⟩,⟨⟨Z1173,Z4737,Z1173,Z1173⟩,⟨(R (R Z1919 u69 69) u97 97),Z5583,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2668,(R (R Z6466 u21 21) u85 85),Z2668,Z2668⟩,⟨Z3434,Z7318,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z160 4),Z3501,Z7380,(R u4 Z160 4)⟩,⟨(R u32 Z1218 32),Z4793,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z1976 u98 98) u118 118),Z5649,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2754,Z6512,Z2754,Z2754⟩⟩,⟨⟨(R Z405 u68 68),Z3739,Z7539,(R Z405 u68 68)⟩,⟨Z1382,Z5068,Z1382,Z1382⟩,⟨(R u34 Z2145 34),Z5785,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2983,Z6963,Z2983,Z2983⟩⟩,⟨⟨Z695,Z3881,(R (R (R Z7679 u21 21) u85 85) u118 118),Z695⟩,⟨(R u32 Z1521 32),Z5252,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2305,Z6120,Z2305,Z2305⟩,⟨(R (R Z3131 u53 53) u57 57),Z7104,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4389,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5417,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2434 112),(R (R Z6302 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3319,(R Z7212 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z257,Z3561,(R (R Z7425 u21 21) u85 85),Z257⟩,⟨(R (R Z1279 u9 9) u57 57),Z4868,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2014,Z5697,Z2014,Z2014⟩,⟨Z2821,Z6594,Z2821,Z2821⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3794,(R (R (R Z7573 u21 21) u85 85) u118 118),(R (R Z536 u3 3) u9 9)⟩,⟨Z1407,Z5116,Z1407,Z1407⟩,⟨Z2189,Z5816,Z2189,Z2189⟩,⟨Z2999,(R Z7042 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z746,Z4025,Z7712,Z746⟩,⟨(R u96 Z1559 96),Z5284,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2333,Z6154,Z2333,Z2333⟩,⟨Z3158,Z7122,Z3158,Z3158⟩⟩,⟨⟨Z1019,Z4561,Z1019,Z1019⟩,⟨(R u34 (R u4 Z1822 4) 34),Z5487,(R u34 (R u4 Z1822 4) 34),(R u34 (R u4 Z1822 4) 34)⟩,⟨(R u112 Z2478 112),Z6396,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3351,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3619,Z7458,(R Z299 u66 66)⟩,⟨Z1317,Z4938,Z1317,Z1317⟩,⟨(R u48 Z2039 48),Z5728,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2866,Z6652,Z2866,Z2866⟩⟩,⟨⟨(R Z614 u74 74),Z3830,(R (R (R Z7638 u21 21) u85 85) u118 118),(R Z614 u74 74)⟩,⟨(R u32 Z1432 32),Z5148,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2227,Z5857,Z2227,Z2227⟩,⟨(R Z3047 u115 115),Z7062,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4097,(R Z7843 u118 118),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1602 96),Z5353,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2359 48),(R Z6198 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3210 u118 118),Z7154,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z1119 u21 21),Z4669,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1880,Z5551,Z1880,Z1880⟩,⟨(R u113 Z2557 113),(R (R Z6450 u21 21) u85 85),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3399,(R Z7281 u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z336,Z3665,(R (R Z7504 u21 21) u85 85),Z336⟩,⟨Z1355,Z5028,Z1355,Z1355⟩,⟨Z2084,Z5757,Z2084,Z2084⟩,⟨(R u113 Z2936 113),Z6698,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z644 u9 9),Z3862,(R (R Z7663 u21 21) u85 85),(R Z644 u9 9)⟩,⟨Z1479,Z5202,Z1479,Z1479⟩,⟨(R u48 Z2254 48),Z5942,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3088,(R (R Z7083 u21 21) u85 85),Z3088,Z3088⟩⟩,⟨⟨Z927,Z4253,Z927,Z927⟩,⟨(R u96 Z1647 96),Z5380,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2402 48),Z6260,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3258,(R Z7181 u74 74),Z3258,Z3258⟩⟩,⟨⟨Z1192,Z4752,Z1192,Z1192⟩,⟨Z1924,Z5597,Z1924,Z1924⟩,⟨Z2672,(R (R Z6472 u21 21) u85 85),Z2672,Z2672⟩,⟨Z3445,(R (R Z7332 u21 21) u85 85),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),Z3508,Z7397,(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,⟨(R u96 Z1235 96),Z4805,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1984,Z5659,Z1984,Z1984⟩,⟨(R (R Z2759 u50 50) u53 53),Z6532,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z478,Z3760,Z7545,Z478⟩,⟨Z1389,Z5072,Z1389,Z1389⟩,⟨(R u34 Z2153 34),Z5792,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2987,(R (R Z6975 u21 21) u85 85),Z2987,Z2987⟩⟩,⟨⟨Z717,Z3885,(R (R Z7683 u21 21) u85 85),Z717⟩,⟨(R u32 Z1531 32),Z5260,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2312,Z6125,Z2312,Z2312⟩,⟨Z3143,(R (R Z7109 u21 21) u85 85),Z3143,Z3143⟩⟩,⟨⟨(R u4 Z992 4),Z4417,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5430,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2456 48),Z6326,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3323,(R Z7218 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z267,Z3572,(R (R (R Z7429 u21 21) u85 85) u118 118),Z267⟩,⟨Z1287,Z4903,Z1287,Z1287⟩,⟨Z2018,Z5706,Z2018,Z2018⟩,⟨Z2828,Z6608,Z2828,Z2828⟩⟩,⟨⟨(R u67 Z555 67),Z3811,(R (R Z7577 u21 21) u85 85),(R u67 Z555 67)⟩,⟨Z1411,Z5133,Z1411,Z1411⟩,⟨Z2203,Z5832,Z2203,Z2203⟩,⟨Z3018,(R Z7047 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z761,Z4045,Z7719,Z761⟩,⟨(R u32 Z1573 32),Z5298,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2338,Z6164,Z2338,Z2338⟩,⟨Z3167,Z7127,Z3167,Z3167⟩⟩,⟨⟨Z1030,Z4581,Z1030,Z1030⟩,⟨(R u34 (R u4 Z1833 4) 34),Z5508,(R u34 (R u4 Z1833 4) 34),(R u34 (R u4 Z1833 4) 34)⟩,⟨(R u112 Z2482 112),(R (R Z6403 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3359,(R Z7240 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z308,Z3635,(R Z7469 u118 118),Z308⟩,⟨Z1328,Z4946,Z1328,Z1328⟩,⟨(R u48 Z2050 48),Z5733,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2887 u118 118),Z6666,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z620,Z3845,(R (R Z7642 u21 21) u85 85),Z620⟩,⟨(R u96 Z1446 96),Z5167,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2231,Z5862,Z2231,Z2231⟩,⟨Z3052,Z7067,Z3052,Z3052⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4113,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1606 96),Z5359,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2363 48),(R Z6208 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3226,Z7161,Z3226,Z3226⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z4689,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5561,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2646,(R (R Z6458 u21 21) u85 85),Z2646,Z2646⟩,⟨Z3418,Z7300,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3697,(R (R Z7508 u21 21) u85 85),(R Z350 u69 69)⟩,⟨(R Z1359 u74 74),Z5056,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5764,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2946,Z6708,Z2946,Z2946⟩⟩,⟨⟨Z660,Z3867,(R (R Z7667 u21 21) u85 85),Z660⟩,⟨Z1498,Z5213,Z1498,Z1498⟩,⟨(R u48 Z2261 48),Z6040,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3100,Z7088,Z3100,Z3100⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4297,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1651 96),Z5389,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2406 48),(R Z6274 u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3262,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3262,Z3262⟩⟩,⟨⟨(R Z1197 u85 85),Z4760,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u34 Z1931 34),Z5608,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R Z2676 u115 115),(R (R Z6478 u21 21) u85 85),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3454,(R (R Z7337 u21 21) u85 85),Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38004 ok38004)
