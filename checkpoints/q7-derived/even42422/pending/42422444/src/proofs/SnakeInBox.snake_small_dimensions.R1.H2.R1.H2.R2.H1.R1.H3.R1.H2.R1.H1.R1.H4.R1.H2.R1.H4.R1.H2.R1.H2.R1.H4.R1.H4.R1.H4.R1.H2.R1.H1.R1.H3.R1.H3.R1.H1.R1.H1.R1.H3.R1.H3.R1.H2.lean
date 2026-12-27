import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s27943 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 8043618164838932889616) (lf 2113540) (lf 2113540)) (node (lf 128104984289445) (lf 945844442500841494) (lf 128104984289445) (lf 128104984289445)) (node (lf 1695823) (lf 7748371185964799000602) (lf 1695823) (lf 1695823)) (lf 132507192107185)) (node (node (lf 3020136453) (lf 6862963500321660567580) (lf 3020136453) (lf 3020136453)) (node (lf 16174686353) (lf 10805493876) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748119) (lf 8781596025174830497828) (lf 119311441748119) (lf 119311441748119)) (lf 3547567)) (node (node (lf 118208171548823) (lf 8043591150937750011934) (lf 118208171548823) (lf 118208171548823)) (node (lf 9298010295745849426076) (lf 1062924286769856520) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6376087583) (lf 8781596043866528170054) (lf 6376087583) (lf 6376087583)) (lf 3440961)) (node (node (lf 87421577519247) (lf 8043618185729653817398) (lf 87421577519247) (lf 87421577519247)) (node (lf 8486466157489772093634) (lf 7305793440084505690132) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 9150666052579047833768) (lf 3219847))) (node (node (node (lf 2483200005) (lf 6198817661073102192664) (lf 2483200005) (lf 2483200005)) (node (lf 368677) (lf 84671053348890) (lf 368677) (lf 368677)) (node (lf 131406606491847) (lf 7748524308352129875994) (lf 131406606491847) (lf 131406606491847)) (lf 68727329169461)) (node (node (lf 96216999387275) (lf 7379535384781250838556) (lf 96216999387275) (lf 96216999387275)) (node (lf 103915996881045) (lf 7231799291609604079624) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384981) (lf 882796794349125670) (lf 14564384981) (lf 14564384981)) (lf 3178773)) (node (node (lf 84628054252200188107210772) (lf 8043681222930297585694) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516157) (lf 7231871352502177021966) (lf 516157) (lf 516157)) (node (lf 106390194915959185433296928) (lf 1044946172144058442) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3162443)) (node (node (lf 1319057) (lf 725157614459142152) (lf 1319057) (lf 1319057)) (node (lf 128106595147973) (lf 945837293393559572) (lf 128106595147973) (lf 128106595147973)) (lf 132507057873101) (lf 5829855753602429288464))) (node (node (node (lf 11208417415) (lf 7895981166252251250712) (lf 11208417415) (lf 11208417415)) (node (lf 4228243471) (lf 1071947981584711718) (lf 4228243471) (lf 4228243471)) (node (lf 120410953392339) (lf 8781713113267584204826) (lf 120410953392339) (lf 120410953392339)) (lf 16980336827)) (node (node (lf 82209907429036952849072136) (lf 7896161312436369653788) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639145) (lf 738665113598590984) (lf 12416639145) (lf 12416639145)) (node (lf 14832853203) (lf 1044926380800540710) (lf 14832853203) (lf 14832853203)) (lf 3522845)) (node (node (lf 1270046982769180699) (lf 7379481348182792060968) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 855787295642878112) (lf 945833994858676238) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 15906676933) (lf 1062977063193772136) (lf 15906676933) (lf 15906676933)) (lf 3408225)) (node (node (lf 1368103) (lf 725162012908371982) (lf 1368103) (lf 1368103)) (node (lf 181424653697099) (lf 7748371183765775745046) (lf 181424653697099) (lf 181424653697099)) (lf 9298240007368015970476) (lf 9150287701274697891856))) (node (node (node (lf 110512261177481) (lf 6862900449926877265948) (lf 110512261177481) (lf 110512261177481)) (node (lf 1450033) (lf 108862456643654) (lf 1450033) (lf 1450033)) (node (lf 121510330785941) (lf 8707745998485074772004) (lf 121510330785941) (lf 121510330785941)) (lf 1056893)) (node (node (lf 99516339626117) (lf 6862963501421172195358) (lf 99516339626117) (lf 99516339626117)) (node (lf 1532059) (lf 8707754990291166740488) (lf 1532059) (lf 1532059)) (node (lf 6241869853) (lf 8707809066472044118084) (lf 6241869853) (lf 6241869853)) (lf 3326247)) (node (node (lf 121506572230805) (lf 7527109346167288709164) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412634141899923931268) (lf 6125057704176870785044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1621361844068098120) (lf 3211631)) (node (node (lf 22542605918217) (lf 747686058761961492) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710789) (lf 8560199059796312801302) (lf 59928551710789) (lf 59928551710789)) (lf 16040943823) (lf 6420241635954756255760)))) (node (node (node (node (lf 1138823) (lf 7600977371862391160848) (lf 1138823) (lf 1138823)) (node (lf 6789194545579406164104) (lf 738678859909857306) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 43435743043599) (lf 738675009203240986) (lf 43435743043599) (lf 43435743043599)) (lf 132507124957360)) (node (node (lf 1207006483456327684) (lf 7822194192156302082076) (lf 1207006483456327684) (lf 1207006483456327684)) (node (lf 1523892) (lf 639585921796259848) (lf 1523892) (lf 1523892)) (node (lf 118211661586583) (lf 1044925281423130660) (lf 118211661586583) (lf 118211661586583)) (lf 3326217)) (node (node (lf 118209782145159) (lf 8043600158137004769310) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309023) (lf 7748299121773691174926) (lf 4228309023) (lf 4228309023)) (node (lf 1827035) (lf 1044943972986585158) (lf 1827035) (lf 1827035)) (lf 3547567)) (node (node (lf 8191075032088930599054) (lf 8043708259921224646714) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486466157489704943750) (lf 882786898610257940) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906726091) (lf 3441021))) (node (node (node (lf 11074084997) (lf 7600770210677578252312) (lf 11074084997) (lf 11074084997)) (node (lf 3288703013) (lf 909817295487451172) (lf 3288703013) (lf 3288703013)) (node (lf 999912930287337614) (lf 891797396534116378) (lf 999912930287337614) (lf 999912930287337614)) (lf 7986667575)) (node (node (lf 113810124955783) (lf 7896044218846057807900) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416639143) (lf 675614718815289352) (lf 12416639143) (lf 12416639143)) (node (lf 14564368585) (lf 8781541983078813581350) (lf 14564368585) (lf 14564368585)) (lf 3293461)) (node (node (lf 119307280507017) (lf 8043699237328807100446) (lf 119307280507017) (lf 119307280507017)) (node (lf 466993) (lf 747675611388231694) (lf 466993) (lf 466993)) (node (lf 1810649) (lf 1071967769908330570) (lf 1810649) (lf 1810649)) (lf 3342667)) (node (node (lf 1315079681179164676) (lf 738678858701897736) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 128106595147913) (lf 1062930883705405460) (lf 128106595147913) (lf 128106595147913)) (lf 130307900154029) (lf 7600743184681767469072))) (node (node (node (lf 13745036271621) (lf 7822230218754297856024) (lf 13745036271621) (lf 13745036271621)) (node (lf 91277957943850287122137102) (lf 909834887673495620) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119861130453186) (lf 1071941381629263898) (lf 119861130453186) (lf 119861130453186)) (lf 2072701)) (node (node (lf 96767761850504) (lf 9150566931048665137180) (lf 96767761850504) (lf 96767761850504)) (node (lf 12416622745) (lf 8560036922513145774088) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066955) (lf 1062940779444273190) (lf 122610245066955) (lf 122610245066955)) (lf 3490079)) (node (node (lf 102814874558603) (lf 7822230227550390878248) (lf 102814874558603) (lf 102814874558603)) (node (lf 1728707) (lf 1062927585170522126) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 127551268618344) (lf 16040927463) (lf 16040927463)) (lf 3514795)) (node (node (lf 161631833489447) (lf 882794047180668942) (lf 161631833489447) (lf 161631833489447)) (node (lf 129206509478091) (lf 7231871356900223533078) (lf 129206509478091) (lf 129206509478091)) (lf 62129856700463) (lf 6862900443329807499280))) (node (node (node (lf 7379454317793297612932) (lf 7822131141761518780444) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288702993) (lf 1071967772794011722) (lf 3288702993) (lf 3288702993)) (node (lf 990910679573217476) (lf 8560181053094384680996) (lf 990910679573217476) (lf 990910679573217476)) (lf 3187075)) (node (node (lf 954862087519273109) (lf 8043555122140730982430) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4094074925) (lf 8560199052099731406856) (lf 4094074925) (lf 4094074925)) (node (lf 14832853205) (lf 1044942873474957380) (lf 14832853205) (lf 14832853205)) (lf 3195179)) (node (node (lf 990895282853224602) (lf 7822338316140471222316) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1468220762757857351) (lf 7748371182666264117268) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 128108608430249) (lf 3342703)) (node (node (lf 57727112224777) (lf 945844442366623764) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436448837) (lf 8560235088593331830806) (lf 5436448837) (lf 5436448837)) (lf 16040911023) (lf 7600833256674315042832)))) (node (node (node (node (lf 1089541) (lf 8043708236831480463376) (lf 1089541) (lf 1089541)) (node (lf 3959808045) (lf 909815645750247450) (lf 3959808045) (lf 3959808045)) (node (lf 100948774286038799349235726) (lf 747682208323780634) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 974931)) (node (node (lf 25840603766799) (lf 7527055294175667142684) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864357) (lf 7231790284410349322248) (lf 64325255864357) (lf 64325255864357)) (node (lf 999917878962176150) (lf 1071946879187402788) (lf 999917878962176150) (lf 999917878962176150)) (lf 3326221)) (node (node (lf 963870386017198214) (lf 7822257243650597011486) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12819325087) (lf 8559982882616152113166) (lf 12819325087) (lf 12819325087)) (node (lf 14967038111) (lf 108859570946118) (lf 14967038111) (lf 14967038111)) (lf 3293509)) (node (node (lf 1318945) (lf 7896134315027861192776) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 891794097999233044) (lf 57729259987013) (lf 57729259987013)) (lf 1941613) (lf 3383707))) (node (node (node (lf 13221798021) (lf 6420223625954293252120) (lf 13221798021) (lf 13221798021)) (node (lf 103365905588388) (lf 90170758955044) (lf 103365905588388) (lf 103365905588388)) (node (lf 7583965263) (lf 8560235090792355086362) (lf 7583965263) (lf 7583965263)) (lf 113643749955257345633878072)) (node (node (lf 7600842271574581174410) (lf 9297996768450533867548) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12282290327) (lf 7748326140072920563720) (lf 12282290327) (lf 12282290327)) (node (lf 14564270233) (lf 8781559997477323096102) (lf 14564270233) (lf 14564270233)) (lf 3473689)) (node (node (lf 7969822190145161576596) (lf 8855364983772758523934) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564849) (lf 882783600209592334) (lf 1564849) (lf 1564849)) (node (lf 1892581) (lf 1044950570056351826) (lf 1892581) (lf 1892581)) (lf 3342675)) (node (node (lf 125905692598437) (lf 909815644542287880) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044953874296258756) (lf 81371780251668) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 132507057627309) (lf 6346382602065745772560))) (node (node (node (lf 40133852274697) (lf 7896125281440327368728) (lf 40133852274697) (lf 40133852274697)) (node (lf 131404458746023) (lf 107762944999492) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327135158293) (lf 7453232293481722200100) (lf 64327135158293) (lf 64327135158293)) (lf 114852675792886373586534460)) (node (node (lf 46732801155093) (lf 6715371534432717832222) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 7305793433487435923464) (lf 1531963) (lf 1531963)) (node (lf 14698569931) (lf 7748524331441874059332) (lf 14698569931) (lf 14698569931)) (lf 3260709)) (node (node (lf 981886983952629915) (lf 8855337967672552390696) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1459212463857246212) (lf 78073245368334) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 16040911015) (lf 3228009)) (node (node (lf 127005875314855) (lf 1044923633766301710) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314800843) (lf 747680009300525078) (lf 129207314800843) (lf 129207314800843)) (lf 201218077605934) (lf 7895918111459421437968))) (node (node (node (lf 13624270987) (lf 9150296715071022415900) (lf 13624270987) (lf 13624270987)) (node (lf 11879702697) (lf 1062964971585765458) (lf 11879702697) (lf 11879702697)) (node (lf 990909030104334484) (lf 7748542328248197529636) (lf 990909030104334484) (lf 990909030104334484)) (lf 3252619)) (node (node (lf 30238650343447) (lf 7379481342685233922078) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107381) (lf 8560235080896750436360) (lf 12685107381) (lf 12685107381)) (node (lf 14832804045) (lf 1071964471239229508) (lf 14832804045) (lf 14832804045)) (lf 3457327)) (node (node (lf 52228882915351) (lf 8855392013067104190508) (lf 52228882915351) (lf 52228882915351)) (node (lf 179226167328839) (lf 7231871355800711905300) (lf 179226167328839) (lf 179226167328839)) (lf 136905372803273) (lf 3482023)) (node (node (lf 92919941079177) (lf 88520619098132) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886871749) (lf 945838393039405078) (lf 130305886871749) (lf 130305886871749)) (lf 1974385) (lf 7379481334988652527632)))) (node (node (node (node (lf 4630585349) (lf 7526974227183351070744) (lf 4630585349) (lf 4630585349)) (node (lf 19998916652) (lf 1071945232335880218) (lf 19998916652) (lf 19998916652)) (node (lf 113813078204559) (lf 8560172040397571784730) (lf 113813078204559) (lf 113813078204559)) (lf 7852433461)) (node (node (lf 1216014782356914191) (lf 6862999529118679597084) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12685058213) (lf 8781316786604770230280) (lf 12685058213) (lf 12685058213)) (node (lf 5973385289) (lf 7748515307749944885286) (lf 5973385289) (lf 5973385289)) (lf 3440913)) (node (node (lf 31337759301653) (lf 9150422816960100646942) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564855) (lf 7453223274187839537166) (lf 1564855) (lf 1564855)) (node (lf 778333) (lf 945866980207509578) (lf 778333) (lf 778333)) (lf 3227975)) (node (node (lf 270353) (lf 88521021857818) (lf 270353) (lf 270353)) (node (lf 57730333745221) (lf 909808496508747796) (lf 57730333745221) (lf 57730333745221)) (lf 68726792233005) (lf 878304192522305566))) (node (node (node (lf 13355786375) (lf 7600815246673852039192) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877965025444) (lf 909818394999078950) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7583965201) (lf 945840592062660634) (lf 7583965201) (lf 7583965201)) (lf 136904768684216)) (node (node (lf 1140973577) (lf 7600977378459460927516) (lf 1140973577) (lf 1140973577)) (node (lf 3825541145) (lf 7231862342004387381256) (lf 3825541145) (lf 3825541145)) (node (lf 50033349713947) (lf 8781596026274342125606) (lf 50033349713947) (lf 50033349713947)) (lf 3277083)) (node (node (lf 32437673631771) (lf 9298140884738121613342) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548449) (lf 909805197973864462) (lf 1548449) (lf 1548449)) (node (lf 128658297356482) (lf 1062964968700084306) (lf 128658297356482) (lf 128658297356482)) (lf 3473755)) (node (node (lf 1026919682631073957) (lf 1071945231127920648) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1044953874296242312) (lf 8707556839604143472662) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 139104127393965) (lf 7600761199080276983824))) (node (node (node (lf 9740205143287027277828) (lf 6346391615862070296604) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1071953480082833550) (lf 1044943976006484038) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 102762974726248130400632852) (lf 747687706016137252) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1958111)) (node (node (lf 10182981059645284720644) (lf 7895963155152276619294) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12685107355) (lf 882780301540491272) (lf 12685107355) (lf 12685107355)) (node (lf 8191345281055680184474) (lf 8560199085085080240196) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3211559)) (node (node (lf 1946378261) (lf 9150566937645734903848) (lf 1946378261) (lf 1946378261)) (node (lf 125908377247941) (lf 675621315750838292) (lf 125908377247941) (lf 125908377247941)) (lf 66528037642313) (lf 3244397)) (node (node (lf 1035923583082487942) (lf 88520216461326) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8634058123378647646346) (lf 7748515298953851863062) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 132507192058031) (lf 6346436645261274316816))) (node (node (node (lf 5167521797) (lf 6862945485923151052828) (lf 5167521797) (lf 5167521797)) (node (lf 11879686289) (lf 1071984265468428392) (lf 11879686289) (lf 11879686289)) (node (lf 47834326425623) (lf 909817292467552292) (lf 47834326425623) (lf 47834326425623)) (lf 3326211)) (node (node (lf 1252030385236410391) (lf 8855220868584682405918) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685058205) (lf 945830696458010632) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 8781560015069509140550) (lf 14832738461) (lf 14832738461)) (lf 3506491)) (node (node (lf 34636696838159) (lf 7822338317239982850094) (lf 34636696838159) (lf 34636696838159)) (node (lf 127008023060679) (lf 8707610881700160389140) (lf 127008023060679) (lf 127008023060679)) (lf 9150666052579048063176) (lf 3408249)) (node (node (lf 101716168335497) (lf 747686058896179222) (lf 101716168335497) (lf 101716168335497)) (node (lf 120960038027460) (lf 82471291879446) (lf 120960038027460) (lf 120960038027460)) (lf 111225898279995991998988336) (lf 7895990169053459496976))))) (node (node (node (node (node (lf 1106053) (lf 7527172381168909221904) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 1071945232067444758) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535523139599) (lf 8707601877799440515098) (lf 44535523139599) (lf 44535523139599)) (lf 132507192074417)) (node (node (lf 5167620101) (lf 7379472334386467536924) (lf 5167620101) (lf 5167620101)) (node (lf 12550856885) (lf 5460875831733246869512) (lf 12550856885) (lf 12550856885)) (node (lf 119311441649815) (lf 945846089486581796) (lf 119311441649815) (lf 119311441649815)) (lf 3178761)) (node (node (lf 118209782161559) (lf 6863008537417445982238) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341815) (lf 1071931485890396168) (lf 4228341815) (lf 4228341815)) (node (lf 6375989279) (lf 945864781184254022) (lf 6375989279) (lf 6375989279)) (lf 3473729)) (node (node (lf 122606218076303) (lf 7896107283534492270646) (lf 122606218076303) (lf 122606218076303)) (node (lf 7896134315035445444742) (lf 7748515297854340235284) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9150666052578913616040) (lf 3375485))) (node (node (node (lf 4630683653) (lf 6420178589958019465240) (lf 4630683653) (lf 4630683653)) (node (lf 7315234853) (lf 747687708901818404) (lf 7315234853) (lf 7315234853)) (node (lf 122609439662223) (lf 8560181047596826542106) (lf 122609439662223) (lf 122609439662223)) (lf 8121147479)) (node (node (lf 113809185431691) (lf 7527109337371195686940) (lf 113809185431691) (lf 113809185431691)) (node (lf 846777897163456660) (lf 7305586267904576503816) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14564384969) (lf 7453376409769309945894) (lf 14564384969) (lf 14564384969)) (lf 3195157)) (node (node (lf 84628054252200188107210760) (lf 9150485867354883948574) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516153) (lf 7453232281387094294542) (lf 516153) (lf 516153)) (node (lf 1827037) (lf 1062960570519355466) (lf 1827037) (lf 1827037)) (lf 3195211)) (node (node (lf 1351717) (lf 725160912994074632) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 945837293527777300) (lf 110514274869385) (lf 110514274869385)) (lf 132507057873069) (lf 6346364587667236257808))) (node (node (node (lf 13355901063) (lf 7379481339386699038744) (lf 13355901063) (lf 13355901063)) (node (lf 7449600047) (lf 91270270582822) (lf 7449600047) (lf 7449600047)) (node (lf 981902380739748034) (lf 1062934182240288794) (lf 981902380739748034) (lf 981902380739748034)) (lf 1794235)) (node (node (lf 97316511015049) (lf 8043735265026314502172) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639129) (lf 7231871349203642138632) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439131) (lf 1044926380934758438) (lf 121510733439131) (lf 121510733439131)) (lf 3359007)) (node (node (lf 1270064574955225115) (lf 7600842277067709333544) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1614019) (lf 945833994992893966) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 1062977063327989864) (lf 15906676901) (lf 15906676901)) (lf 3440993)) (node (node (lf 30239724216359) (lf 725164211931660302) (lf 30239724216359) (lf 30239724216359)) (node (lf 181425459003467) (lf 8707601875600417259542) (lf 181425459003467) (lf 181425459003467)) (lf 9298226494919463764140) (lf 6198817656675055681552))) (node (node (node (lf 6198790635083801870468) (lf 7379409283991684235292) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288719401) (lf 945866983227408458) (lf 3288719401) (lf 3288719401)) (node (lf 117112149942421) (lf 882795694703280164) (lf 117112149942421) (lf 117112149942421)) (lf 1056889)) (node (node (lf 117110136348821) (lf 7527046288075924013086) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094124077) (lf 891787500795248648) (lf 4094124077) (lf 4094124077)) (node (lf 8389369941) (lf 8781596042767016542276) (lf 8389369941) (lf 8389369941)) (lf 3457321)) (node (node (lf 121508719730837) (lf 8043618180232095678508) (lf 121508719730837) (lf 121508719730837)) (node (lf 8412670170696942895236) (lf 7231862348601457147924) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1621357445551554600) (lf 3244399)) (node (node (lf 57727112241189) (lf 882794047583322132) (lf 57727112241189) (lf 57727112241189)) (node (lf 5167996997) (lf 8781559988681230073878) (lf 5167996997) (lf 5167996997)) (lf 16040943791) (lf 6862963493724590800912)))) (node (node (node (node (lf 1597575) (lf 7822338300747308433424) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123428) (lf 747686059164614682) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 61028197556239) (lf 7231871359099246788634) (lf 61028197556239) (lf 61028197556239)) (lf 132506990739632)) (node (node (lf 1207006484530069508) (lf 8043555121041219354652) (lf 1207006484530069508) (lf 1207006484530069508)) (node (lf 1523894) (lf 5534689829625983565832) (lf 1523894) (lf 1523894)) (node (lf 122609976533143) (lf 1062939679798427684) (lf 122609976533143) (lf 122609976533143)) (lf 3178765)) (node (node (lf 819742003801809030) (lf 7379535385880762466334) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 4228243487) (lf 666610817961197582) (lf 4228243487) (lf 4228243487)) (node (lf 14967070879) (lf 1062958371496099910) (lf 14967070879) (lf 14967070879)) (lf 3178821)) (node (node (lf 8191210140627843104918) (lf 8855419042361449857082) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 882786898744475668) (lf 1646665) (lf 1646665)) (lf 1958123) (lf 3473789))) (node (node (node (lf 13221568645) (lf 7822131139562495524888) (lf 13221568645) (lf 13221568645)) (node (lf 7315234853) (lf 945846092506480676) (lf 7315234853) (lf 7315234853)) (node (lf 1071978770998050958) (lf 8560199061995336056858) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 66528440393833)) (node (node (lf 6420178585566483398790) (lf 8043618171436002656284) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416639127) (lf 6051225685288554807304) (lf 12416639127) (lf 12416639127)) (node (lf 16711885013) (lf 891803993469665318) (lf 16711885013) (lf 16711885013)) (lf 3277079)) (node (node (lf 101715094446217) (lf 8855355976573503766558) (lf 101715094446217) (lf 101715094446217)) (node (lf 96718788214909369626001440) (lf 7748515294555805351950) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810593) (lf 111058594201674) (lf 1810593) (lf 1810593)) (lf 3359055)) (node (node (lf 1315079681447600132) (lf 747686057956655112) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 128107668906181) (lf 1062930883839623188) (lf 128107668906181) (lf 128107668906181)) (lf 132507057823949) (lf 7822104113566684741648))) (node (node (node (lf 40133315338245) (lf 7379517368183718068248) (lf 40133315338245) (lf 40133315338245)) (node (lf 97318524477583) (lf 945863684692525124) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 84670315135002) (lf 1744981) (lf 1744981)) (lf 68727329366077)) (node (node (lf 1220629) (lf 9298140883638609985564) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 8781397851398063046664) (lf 16711622837) (lf 16711622837)) (node (lf 14967070931) (lf 1071947978564812838) (lf 14967070931) (lf 14967070931)) (lf 3178789)) (node (node (lf 120407194820747) (lf 7896026211044618059816) (lf 120407194820747) (lf 120407194820747)) (node (lf 1613893) (lf 1062927585304739854) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 129750291873900) (lf 15638257863) (lf 15638257863)) (lf 3539297)) (node (node (lf 161631833538599) (lf 891801246435426318) (lf 161631833538599) (lf 161631833538599)) (node (lf 113813212455051) (lf 7305658333195195957270) (lf 113813212455051) (lf 113813212455051)) (lf 201218144985166) (lf 7379409277394614468624))) (node (node (node (lf 7379454317793767399558) (lf 7895918118056491204636) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3288670225) (lf 111061479882826) (lf 3288670225) (lf 3288670225)) (node (lf 8117540287063797563540) (lf 8707755005684329529380) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3195139)) (node (node (lf 954862087250813060) (lf 8855211861385427648542) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8389107765) (lf 8781559980984648679432) (lf 8389107765) (lf 8389107765)) (node (lf 14832853197) (lf 1044942873609175108) (lf 14832853197) (lf 14832853197)) (lf 3244331)) (node (node (lf 990895282853224596) (lf 8043699245025388494892) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1468220762757857351) (lf 8560027921910960783380) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 132506789388489) (lf 3375473)) (node (node (lf 89464347826477860678565896) (lf 1044923634168954900) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 6241755205) (lf 8707809041183276679190) (lf 6241755205) (lf 6241755205)) (lf 131407143362735) (lf 7822194185559232315408)))) (node (node (node (node (lf 73733) (lf 5829873772398985314328) (lf 73733) (lf 73733)) (node (lf 163831125229612) (lf 945844442769276954) (lf 163831125229612) (lf 163831125229612)) (node (lf 100949364644900102929432590) (lf 747682208457998362) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8121131061)) (node (node (lf 43432789811215) (lf 7600842270470639566876) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325524299813) (lf 7748299118475156291592) (lf 64325524299813) (lf 64325524299813)) (node (lf 972895731106496662) (lf 90167873273892) (lf 972895731106496662) (lf 972895731106496662)) (lf 3211535)) (node (node (lf 963870386419851398) (lf 7896044219945569435678) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564859) (lf 693632415725469710) (lf 1564859) (lf 1564859)) (node (lf 1827023) (lf 8560235117180634153034) (lf 1827023) (lf 1827023)) (lf 3342661)) (node (node (lf 270367) (lf 9150666036628746534988) (lf 270367) (lf 270367)) (node (lf 40136939708425) (lf 7748542319452104507412) (lf 40136939708425) (lf 40136939708425)) (lf 68727060930637) (lf 878288799225069596))) (node (node (node (lf 9597689991) (lf 6641584554839210524696) (lf 9597689991) (lf 9597689991)) (node (lf 129754184655012) (lf 90170758971428) (lf 129754184655012) (lf 129754184655012)) (node (lf 5436465169) (lf 8707809043382299934746) (lf 5436465169) (lf 5436465169)) (lf 16712007896)) (node (node (lf 7600842271574581174406) (lf 7527172387765978988572) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 855785096552431766) (lf 8559982879317617229832) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 9150562459341049888920) (lf 909818391979180070) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3490073)) (node (node (lf 7969822190145161576584) (lf 9298086841542593069086) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564833) (lf 891790799330131982) (lf 1564833) (lf 1564833)) (node (lf 1925349) (lf 1044950570190569554) (lf 1925349) (lf 1925349)) (lf 3424597)) (node (node (lf 99517145063557) (lf 945844441561317384) (lf 99517145063557) (lf 99517145063557)) (node (lf 972888033719779464) (lf 6051225692985136201750) (lf 972888033719779464) (lf 972888033719779464)) (lf 139104127590605) (lf 6420169578360718196752))) (node (node (node (lf 40134926016521) (lf 7822347312344609701912) (lf 40134926016521) (lf 40134926016521)) (node (lf 131403384938639) (lf 107762945015876) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045637) (lf 7748380198661611896868) (lf 64327672045637) (lf 64327672045637)) (lf 16980484317)) (node (node (lf 46732801187861) (lf 6862945487022662680606) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124059) (lf 7453367386077380771848) (lf 4094124059) (lf 4094124059)) (node (lf 120410684874907) (lf 891820486144081988) (lf 120410684874907) (lf 120410684874907)) (lf 3309861)) (node (node (lf 981886983818403978) (lf 9150485872852442087464) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 117111747322053) (lf 7231799298206673846292) (lf 117111747322053) (lf 117111747322053)) (lf 15503777959) (lf 3309929)) (node (node (lf 127005875364007) (lf 1062938032275816462) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416439435) (lf 747680009434742806) (lf 120410416439435) (lf 120410416439435)) (lf 132507192090799) (lf 8043492064049366286352))) (node (node (node (lf 13624369291) (lf 9297870667660967264284) (lf 13624369291) (lf 13624369291)) (node (lf 11879702673) (lf 115459526393938) (lf 11879702673) (lf 11879702673)) (node (lf 990910679573102740) (lf 8560199067492894195748) (lf 990910679573102740) (lf 990910679573102740)) (lf 3260675)) (node (node (lf 47830836387863) (lf 7600842271570151194654) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107373) (lf 8707809033486695284744) (lf 12685107373) (lf 12685107373)) (node (lf 16980353237) (lf 1071964471373447236) (lf 16980353237) (lf 16980353237)) (lf 3506479)) (node (node (lf 34636696870927) (lf 8043618181331607306286) (lf 34636696870927) (lf 34636696870927)) (node (lf 118211393167559) (lf 7453232284685629177876) (lf 118211393167559) (lf 118211393167559)) (lf 136905372803241) (lf 3506545)) (node (node (lf 128104447402149) (lf 88520619114516) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306960629963) (lf 1044917584841736214) (lf 130306960629963) (lf 130306960629963)) (lf 62129856946281) (lf 7527055287578597376016)))) (node (node (node (node (lf 172037) (lf 7822122132363240767512) (lf 172037) (lf 172037)) (node (lf 19998916654) (lf 88521021751322) (lf 19998916654) (lf 19998916654)) (node (lf 131406606491851) (lf 8781532969282489057306) (lf 131406606491851) (lf 131406606491851)) (lf 68727597867093)) (node (node (lf 1216014783430656015) (lf 6863008536317934354460) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12685058197) (lf 666607519426314248) (lf 12685058197) (lf 12685058197)) (node (lf 5973385241) (lf 8707745999584586399782) (lf 5973385241) (lf 5973385241)) (lf 3457297)) (node (node (lf 48929945346069) (lf 9297996769550045495326) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819226783) (lf 8707601871202370748430) (lf 12819226783) (lf 12819226783)) (node (lf 778321) (lf 945866980341727306) (lf 778321) (lf 778321)) (lf 3293511)) (node (node (lf 1319071) (lf 107762945105988) (lf 1319071) (lf 1319071)) (node (lf 57729259970569) (lf 8560235087493820203028) (lf 57729259970569) (lf 57729259970569)) (lf 1639378441600868428) (lf 927848737299611694))) (node (node (node (lf 10134610055) (lf 7895963151853741735960) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 945847192018108454) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 8707908122574102265882) (lf 1728595) (lf 1728595)) (lf 136904768684216)) (node (node (lf 3288473615) (lf 7822338307344378200092) (lf 3288473615) (lf 3288473615)) (node (lf 8120639529) (lf 7453223270889304653832) (lf 8120639529) (lf 8120639529)) (node (lf 12765570287955625001034) (lf 945847188998209574) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3293467)) (node (node (lf 50029859676187) (lf 9298239963929923944478) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515697) (lf 8560235084195285319694) (lf 1515697) (lf 1515697)) (node (lf 15906709733) (lf 1071972167820623954) (lf 15906709733) (lf 15906709733)) (lf 3539291)) (node (node (lf 1026915284316102788) (lf 88519813791752) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1663051) (lf 693636813771980822) (lf 1663051) (lf 1663051)) (lf 9298240007368016167116) (lf 7822122127965194256400))) (node (node (node (lf 9740205152083120300036) (lf 6420178592157042720796) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1071961176731410574) (lf 1062958374515998790) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 119311307530437) (lf 7305793448880598712356) (lf 119311307530437) (lf 119311307530437)) (lf 1958079)) (node (node (lf 10182981059645553156100) (lf 8043537107742221467678) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1548475) (lf 882780301674709000) (lf 1548475) (lf 1548475)) (node (lf 6241869909) (lf 909834884653596740) (lf 6241869909) (lf 6241869909)) (lf 3227943)) (node (node (lf 4093878299) (lf 7527055302971760164908) (lf 4093878299) (lf 4093878299)) (node (lf 117111747289221) (lf 7231817312605183361044) (lf 117111747289221) (lf 117111747289221)) (lf 66528037642281) (lf 3309933)) (node (node (lf 1035927981128999046) (lf 725162013311025172) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8634058124478159274122) (lf 882787998121885718) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175194319) (lf 6420223621556246741008))) (node (node (node (lf 3020136465) (lf 7379454319987958022172) (lf 3020136465) (lf 3020136465)) (node (lf 16174686381) (lf 127554154299496) (lf 16174686381) (lf 16174686381)) (node (lf 65426781003799) (lf 909817292601770020) (lf 65426781003799) (lf 65426781003799)) (lf 3350935)) (node (node (lf 1252047977422454807) (lf 9150368773764572102686) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091061) (lf 8707908112678497615880) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 909835984165224518) (lf 16980353181) (lf 16980353181)) (lf 3522875)) (node (node (lf 52228882882575) (lf 7896134300734210031662) (lf 52228882882575) (lf 52228882882575)) (node (lf 127007083520135) (lf 8781397857995132813332) (lf 127007083520135) (lf 127007083520135)) (lf 9150666052579048063144) (lf 3449251)) (node (node (lf 128105521160359) (lf 882794047717539862) (lf 128105521160359) (lf 128105521160359)) (node (lf 129756131049668) (lf 6125057707475405668378) (lf 129756131049668) (lf 129756131049668)) (lf 111225898279995991730552880) (lf 8043564121643404345360))))) (node (node (node (node (node (lf 1138821) (lf 7600959357463881646096) (lf 1138821) (lf 1138821)) (node (lf 128105521160357) (lf 88520753315862) (lf 128105521160357) (lf 128105521160357)) (node (lf 52232104534087) (lf 8781388854094412939290) (lf 52232104534087) (lf 52232104534087)) (lf 132507124990184)) (node (node (lf 5167751197) (lf 7527046286976412385308) (lf 5167751197) (lf 5167751197)) (node (lf 12483739828) (lf 7748272096877392019464) (lf 12483739828) (lf 12483739828)) (node (lf 122609976631495) (lf 945846089620799524) (lf 122609976631495) (lf 122609976631495)) (lf 3211529)) (node (node (lf 100615985488007) (lf 7379517371482252951582) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228341807) (lf 1071931486024613896) (lf 4228341807) (lf 4228341807)) (node (lf 14967070935) (lf 945864781318471750) (lf 14967070935) (lf 14967070935)) (lf 3506497)) (node (node (lf 122606218043535) (lf 9150666024534118629430) (lf 122606218043535) (lf 122606218043535)) (node (lf 8486430125394151096454) (lf 8707745989688981749780) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040960235) (lf 3391869))) (node (node (node (lf 4630814725) (lf 6862900447727854010392) (lf 4630814725) (lf 4630814725)) (node (lf 499757) (lf 882795697723179044) (lf 499757) (lf 499757)) (node (lf 131405532684431) (lf 8707755000186771390490) (lf 131405532684431) (lf 131405532684431)) (lf 8121147447)) (node (node (lf 96217938927759) (lf 7600896313666168111132) (lf 96217938927759) (lf 96217938927759)) (node (lf 1499191) (lf 7453160220494521352200) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 7748524314949199642662) (lf 16711885015) (lf 16711885015)) (lf 3227925)) (node (node (lf 84628054252200188107194376) (lf 7600977379558972555294) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516145) (lf 8707610878401625505806) (lf 516145) (lf 516145)) (node (lf 1827033) (lf 1062960570653573194) (lf 1827033) (lf 1827033)) (lf 3244363)) (node (node (lf 1315079681447624741) (lf 725162012505718792) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 128107668906183) (lf 1044916485195890708) (lf 128107668906183) (lf 128107668906183)) (lf 139104127639757) (lf 6420151563962208682000))) (node (node (node (lf 13356032135) (lf 7600842268271616311320) (lf 13356032135) (lf 13356032135)) (node (lf 7449468943) (lf 91270270599206) (lf 7449468943) (lf 7449468943)) (node (lf 117661972979906) (lf 1062934182374506522) (lf 117661972979906) (lf 117661972979906)) (lf 15772377275)) (node (node (lf 87970662170760) (lf 8043744272225569259548) (lf 87970662170760) (lf 87970662170760)) (node (lf 16711622839) (lf 7453232278088559411208) (lf 16711622839) (lf 16711622839)) (node (lf 14832853195) (lf 8781713119864653971494) (lf 14832853195) (lf 14832853195)) (lf 3408159)) (node (node (lf 1270064576834273307) (lf 9297942731852075089960) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1630403) (lf 1044913186661007374) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 1071984262448529512) (lf 15369543845) (lf 15369543845)) (lf 3473761)) (node (node (lf 1324087980348211239) (lf 738678859104550926) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 181425459019851) (lf 738672810045767702) (lf 181425459019851) (lf 181425459019851)) (lf 9298240007367613317292) (lf 6346391609265000529936))) (node (node (node (lf 7379382255801213173892) (lf 7526983236581629083676) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288719377) (lf 1044946175029739594) (lf 3288719377) (lf 3288719377)) (node (lf 119311307415701) (lf 882795694837497892) (lf 119311307415701) (lf 119311307415701)) (lf 1056881)) (node (node (lf 810733705035423876) (lf 7822194193255813709854) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4094124061) (lf 891787500929466376) (lf 4094124061) (lf 4094124061)) (node (lf 8389369933) (lf 945863681672626244) (lf 8389369933) (lf 8389369933)) (lf 3506473)) (node (node (lf 990879889489084564) (lf 7527172396562072010796) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8412670172895966150788) (lf 7305649324896429572116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1621361843598065704) (lf 3285391)) (node (node (lf 57727112241161) (lf 891801246838079508) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241755211) (lf 909809595886157846) (lf 6241755211) (lf 6241755211)) (lf 131407411798191) (lf 7379472327789397770256)))) (node (node (node (node (lf 1597579) (lf 7896125277042280857616) (lf 1597579) (lf 1597579)) (node (lf 8560118009301034123400) (lf 882794047985975322) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 61028197523471) (lf 7748380193164053757978) (lf 61028197523471) (lf 61028197523471)) (lf 974965)) (node (node (lf 1207006484530167812) (lf 9297933718055750565916) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 1482805) (lf 6051198663690790535176) (lf 1482805) (lf 1482805)) (node (lf 999917878962176198) (lf 1062939679932645412) (lf 999917878962176198) (lf 999917878962176198)) (lf 3244301)) (node (node (lf 963857191877664902) (lf 7527109338470707314718) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12819325111) (lf 666610818095415310) (lf 12819325111) (lf 12819325111)) (node (lf 14967038159) (lf 1062958371630317638) (lf 14967038159) (lf 14967038159)) (lf 3195205)) (node (node (lf 8191210140627843104910) (lf 9150566947541339553850) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 44535120453701) (lf 7453376399873705295892) (lf 44535120453701) (lf 44535120453701)) (lf 16040943819) (lf 3506557))) (node (node (node (lf 11074183301) (lf 7895918115857467949080) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577765) (lf 1044925284308811812) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978770998018190) (lf 909811794909413402) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 66528440393817)) (node (node (lf 7600770206283894702214) (lf 8855274910680699322396) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819292327) (lf 7231817306008113594376) (lf 12819292327) (lf 12819292327)) (node (lf 14564368537) (lf 891803993603883046) (lf 14564368537) (lf 14564368537)) (lf 3408153)) (node (node (lf 6789122479188201341064) (lf 7896134291938117009438) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564861) (lf 8781532962685419290638) (lf 1564861) (lf 1564861)) (node (lf 1777825) (lf 8707908153360427843666) (lf 1777825) (lf 1777825)) (lf 3457359)) (node (node (lf 99517413531813) (lf 882794046778015752) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502109321) (lf 1071938082960162836) (lf 119310502109321) (lf 119310502109321)) (lf 139104396091597) (lf 7895891089861657165840))) (node (node (node (lf 40133852209157) (lf 8043618169236979400728) (lf 40133852209157) (lf 40133852209157)) (node (lf 131403519221927) (lf 1044942876494856260) (lf 131403519221927) (lf 131403519221927)) (node (lf 64327135158341) (lf 7231871364596804927524) (lf 64327135158341) (lf 64327135158341)) (lf 14020102025498824769596)) (node (node (lf 15944596496389) (lf 6346436652957855711262) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416524441) (lf 747672312719130632) (lf 12416524441) (lf 12416524441)) (node (lf 14967070923) (lf 1071947978699030566) (lf 14967070923) (lf 14967070923)) (lf 3195173)) (node (node (lf 837756402579759242) (lf 7600959370658021179432) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1459208065542299652) (lf 1071934784425279502) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 15638257831) (lf 130849803501678) (lf 15638257831) (lf 15638257831)) (lf 3178857)) (node (node (lf 100617059377319) (lf 909815644944941070) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314784459) (lf 7453232285785140805654) (lf 129207314784459) (lf 129207314784459)) (lf 1648379043718479918) (lf 7526983229984559317008))) (node (node (node (lf 7379454317793767399556) (lf 8043492070646436053020) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7583703057) (lf 111061479899210) (lf 7583703057) (lf 7583703057)) (node (lf 990910679573217428) (lf 891802893958037540) (lf 990910679573217428) (lf 990910679573217428)) (lf 3219847)) (node (node (lf 954862087519248516) (lf 9297933719155262193694) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8389107757) (lf 909801899304763400) (lf 8389107757) (lf 8389107757)) (node (lf 16980353243) (lf 1062957271984472132) (lf 16980353243) (lf 16980353243)) (lf 3309867)) (node (node (lf 17044242358287) (lf 8855355984270085161004) (lf 17044242358287) (lf 17044242358287)) (node (lf 179225630408775) (lf 738671710534139924) (lf 179225630408775) (lf 179225630408775)) (lf 132506789388457) (lf 3408241)) (node (node (lf 97318121824421) (lf 1062938032678469652) (lf 97318121824421) (lf 97318121824421)) (node (lf 7315497029) (lf 8781596017478249103382) (lf 7315497029) (lf 7315497029)) (lf 16040714415) (lf 7895981161854204739600)))) (node (node (node (node (lf 1409359877) (lf 6346382606463792283672) (lf 1409359877) (lf 1409359877)) (node (lf 163831125229612) (lf 1044923634571608090) (lf 163831125229612) (lf 163831125229612)) (node (lf 122609439695047) (lf 7305793443383040573466) (lf 122609439695047) (lf 122609439695047)) (lf 8389566549)) (node (node (lf 43433863553039) (lf 7895990175650529263644) (lf 43433863553039) (lf 43433863553039)) (node (lf 64324987297813) (lf 8559955857719852957704) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917878962077846) (lf 7305793449980110340134) (lf 999917878962077846) (lf 999917878962077846)) (lf 3244303)) (node (node (lf 1253401) (lf 8043618172535514284062) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 7231862345302922264590) (lf 12819292335) (lf 12819292335)) (node (lf 14966972575) (lf 8707809069770579001418) (lf 14966972575) (lf 14966972575)) (lf 3162439)) (node (node (lf 270365) (lf 88519813898248) (lf 270365) (lf 270365)) (node (lf 48933166964745) (lf 8560199058696801173524) (lf 48933166964745) (lf 48933166964745)) (lf 68727060930605) (lf 878304192388087836))) (node (node (node (lf 10134560903) (lf 6715371531134182948888) (lf 10134560903) (lf 10134560903)) (node (lf 129754989985965) (lf 882796797234806822) (lf 129754989985965) (lf 129754989985965)) (node (lf 5436448785) (lf 8781596019677272358938) (lf 5436448785) (lf 5436448785)) (lf 16712007864)) (node (node (lf 7600842271574514024582) (lf 8043681221830785957916) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3825655833) (lf 693629117190586376) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 909818392113397798) (lf 1794139) (lf 1794139)) (lf 3522841)) (node (node (lf 7969822190145161560200) (lf 8855419026968287068190) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1548473) (lf 891790799464349710) (lf 1548473) (lf 1548473)) (node (lf 1876163) (lf 8781713144053909782610) (lf 1876163) (lf 1876163)) (lf 3359067)) (node (node (lf 125906229502117) (lf 1044923633363648520) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044945627757707400) (lf 7231817313704694988822) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104127590573) (lf 6862891436130552741904))) (node (node (node (lf 40134926082057) (lf 7896134288639582126104) (lf 40134926082057) (lf 40134926082057)) (node (lf 855780697969049742) (lf 909835987185123398) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 51132995510293) (lf 8707610890496253411364) (lf 51132995510293) (lf 51132995510293)) (lf 16980484285)) (node (node (lf 10182836931263069331460) (lf 7379454321087469649950) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 4228341787) (lf 7748515291257270468616) (lf 4228341787) (lf 4228341787)) (node (lf 14698569883) (lf 891820486278299716) (lf 14698569883) (lf 14698569883)) (lf 3326245)) (node (node (lf 981886983952621706) (lf 9298059825442386935848) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 125907840344261) (lf 7453160227091591118868) (lf 125907840344261) (lf 125907840344261)) (lf 1071984270166769830) (lf 3342697)) (node (node (lf 819750800968704134) (lf 1071945231530573838) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8634058124478226456770) (lf 7305793441184017317910) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16175194343) (lf 8855148803294062952464))) (node (node (node (lf 111061010333835) (lf 6346436651858344083484) (lf 111061010333835) (lf 111061010333835)) (node (lf 16174686383) (lf 115459526410322) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 8707773020082839044132) (lf 1761367) (lf 1761367)) (lf 3293443)) (node (node (lf 47832447000599) (lf 7895990176750040891422) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107357) (lf 8781596009781667708936) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 107760059318340) (lf 14832803997) (lf 14832803997)) (lf 3359035)) (node (node (lf 52228882915343) (lf 7600959373956556062766) (lf 52228882915343) (lf 52228882915343)) (node (lf 127007486189767) (lf 7748380189865518874644) (lf 127007486189767) (lf 127007486189767)) (lf 132506789159081) (lf 3539313)) (node (node (lf 97318121824393) (lf 725164212468531222) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306960629957) (lf 1062931983217033238) (lf 130306960629957) (lf 130306960629957)) (lf 62129856946257) (lf 7600842263873569800208)))) (node (node (node (node (lf 303109) (lf 7895909108658213191704) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 84670314455066) (lf 1417261) (lf 1417261)) (node (lf 122609439694991) (lf 882790197145141274) (lf 122609439694991) (lf 122609439694991)) (lf 68727597867061)) (node (node (lf 1216014783430770703) (lf 7896026204447548293148) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12148056213) (lf 666607519560531976) (lf 12148056213) (lf 12148056213)) (node (lf 5973286937) (lf 8781532975879558823974) (lf 5973286937) (lf 5973286937)) (lf 3490065)) (node (node (lf 48929945329673) (lf 7600959365160463040542) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564847) (lf 738668411999256590) (lf 1564847) (lf 1564847)) (node (lf 761937) (lf 8707908148962381332554) (lf 761937) (lf 761937)) (lf 3342663)) (node (node (lf 1319069) (lf 108862456733766) (lf 1319069) (lf 1319069)) (node (lf 99135754527527676485861384) (lf 8707809040083765051412) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1639371844329504812) (lf 963886881576763476))) (node (node (node (lf 11208351879) (lf 6420241640352802766872) (lf 11208351879) (lf 11208351879)) (node (lf 3154436111) (lf 1044926383820439590) (lf 3154436111) (lf 3154436111)) (node (lf 6107619411) (lf 1044919783730774042) (lf 6107619411) (lf 6107619411)) (lf 2072795)) (node (node (lf 5435957263) (lf 8043699236229295472668) (lf 5435957263) (lf 5435957263)) (node (lf 8120639513) (lf 7748371176069194350600) (lf 8120639513) (lf 8120639513)) (node (lf 12765570287955624935450) (lf 945847189132427302) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3391773)) (node (node (lf 50031738724379) (lf 7527046293573482151976) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515681) (lf 8707809036785230168078) (lf 1515681) (lf 1515681)) (node (lf 15638241477) (lf 1071972167954841682) (lf 15638241477) (lf 15638241477)) (lf 3318163)) (node (node (lf 1026919682362613892) (lf 88519813808136) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 50033081294923) (lf 7231862349700968775702) (lf 50033081294923) (lf 50033081294923)) (lf 9298240007368016167084) (lf 7895909104260166680592))) (node (node (node (lf 9740205152083657170948) (lf 6641539521041959993372) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8781505959783715618958) (lf 1071965573770756166) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307530389) (lf 7453367401470543560740) (lf 119311307530389) (lf 119311307530389)) (lf 16040845503)) (node (node (lf 99516339658901) (lf 9297915704756752678942) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819325083) (lf 7453376393276635529224) (lf 12819325083) (lf 12819325083)) (node (lf 6241869901) (lf 909834884787814468) (lf 6241869901) (lf 6241869901)) (lf 3260711)) (node (node (lf 6241361947) (lf 7822203208151649861676) (lf 6241361947) (lf 6241361947)) (node (lf 8412670172896167502018) (lf 693635714260353044) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129453998121) (lf 3342701)) (node (node (lf 1035927981531652230) (lf 725164212334313492) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 882787998256103446) (lf 1679437) (lf 1679437)) (lf 16175194287) (lf 7379454313390888255504))) (node (node (node (lf 5167620113) (lf 8043537106642709839900) (lf 5167620113) (lf 5167620113)) (node (lf 11879653521) (lf 129753177571436) (lf 11879653521) (lf 11879653521)) (node (lf 65426780905495) (lf 8560235096289913225252) (lf 65426780905495) (lf 65426780905495)) (lf 3482023)) (node (node (lf 1252047979033067543) (lf 9297942726354516951070) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12684992669) (lf 1044909888126124040) (lf 12684992669) (lf 12684992669)) (node (lf 6376087639) (lf 909835984299442246) (lf 6376087639) (lf 6376087639)) (lf 3350935)) (node (node (lf 86441664369572614550798350) (lf 8043708253324154880046) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 127008023109831) (lf 747678909788897300) (lf 127008023109831) (lf 127008023109831)) (lf 8855486620552901755048) (lf 3506553)) (node (node (lf 128104447402121) (lf 891801246972297238) (lf 128104447402121) (lf 128104447402121)) (node (lf 129757137707210) (lf 7231862351899992031258) (lf 129757137707210) (lf 129757137707210)) (lf 111225898279994892218925104) (lf 7896026197850478526480))))) (node (node (node (node (node (lf 1597573) (lf 9150485859658302554128) (lf 1597573) (lf 1597573)) (node (lf 128104447385737) (lf 88520753332246) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028197556295) (lf 738675009069023258) (lf 61028197556295) (lf 61028197556295)) (lf 132507124990128)) (node (node (lf 1206988891270283268) (lf 7600833263271384809500) (lf 1206988891270283268) (lf 1206988891270283268)) (node (lf 1491124) (lf 639585921662042120) (lf 1491124) (lf 1491124)) (node (lf 122609976631447) (lf 1044925281288912932) (lf 122609976631447) (lf 122609976631447)) (lf 3293449)) (node (node (lf 118209782210711) (lf 7896026205547059920926) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341791) (lf 74774710485000) (lf 4228341791) (lf 4228341791)) (node (lf 14967070927) (lf 8707908146763358076998) (lf 14967070927) (lf 14967070927)) (lf 3522881)) (node (node (lf 7010483411371519295630) (lf 8043699252721969889338) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8486466154191170060422) (lf 8781532965983954173972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941739) (lf 3416479))) (node (node (node (lf 10000343173) (lf 7379409281792660979736) (lf 10000343173) (lf 10000343173)) (node (lf 892973) (lf 891802896977936420) (lf 892973) (lf 892973)) (node (lf 1071978770998051014) (lf 891797396399898650) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 66528440148023)) (node (node (lf 113811198697611) (lf 7822257242551085383708) (lf 113811198697611) (lf 113811198697611)) (node (lf 65424633159703) (lf 7748308125674411048968) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384921) (lf 8707755006783841157158) (lf 14564384921) (lf 14564384921)) (lf 3277077)) (node (node (lf 84122774184073) (lf 7896125284738862252062) (lf 84122774184073) (lf 84122774184073)) (node (lf 499761) (lf 747675611254013966) (lf 499761) (lf 499761)) (node (lf 1826977) (lf 1071967769774112842) (lf 1826977) (lf 1826977)) (lf 3293515)) (node (node (lf 1315075283132653572) (lf 725164211529007112) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 119310502125705) (lf 1044916485330108436) (lf 119310502125705) (lf 119310502125705)) (lf 139104127639725) (lf 7526956208386795044880))) (node (node (node (lf 1122313) (lf 7895990173451506008088) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 891820489163980868) (lf 61026049777679) (lf 61026049777679)) (node (lf 119860996235458) (lf 1071941381495046170) (lf 119860996235458) (lf 119860996235458)) (lf 138554170359994)) (node (node (lf 96767761850510) (lf 8855419025868775440412) (lf 96767761850510) (lf 96767761850510)) (node (lf 12416622761) (lf 7748380183268449107976) (lf 12416622761) (lf 12416622761)) (node (lf 14832853147) (lf 1062940779310055462) (lf 14832853147) (lf 14832853147)) (lf 3473695)) (node (node (lf 1270064576834289691) (lf 7379508369780556333096) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1663171) (lf 1044913186795225102) (lf 1663171) (lf 1663171)) (node (lf 1062977070777794724) (lf 1071984262582747240) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3490145)) (node (node (lf 161631296618535) (lf 747686058359308302) (lf 161631296618535) (lf 161631296618535)) (node (lf 120410416455883) (lf 738672810179985430) (lf 120410416455883) (lf 120410416455883)) (lf 1957999) (lf 6420178585559972954128))) (node (node (node (lf 7379454313395251101828) (lf 7600770212876601507868) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7583703087) (lf 1062960573539254346) (lf 7583703087) (lf 7583703087)) (node (lf 121510330671253) (lf 7453376408669798318116) (lf 121510330671253) (lf 121510330671253)) (lf 3162371)) (node (node (lf 954848893111279748) (lf 7895981169550786134046) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 8389107771) (lf 7748542312855034740744) (lf 8389107771) (lf 8389107771)) (node (lf 8389369885) (lf 945863681806843972) (lf 8389369885) (lf 8389369885)) (lf 3162411)) (node (node (lf 8117414157133615939732) (lf 7600977387255553949740) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630279) (lf 7453223277486374420500) (lf 1630279) (lf 1630279)) (lf 132506789404841) (lf 3309935)) (node (node (lf 57727649128485) (lf 909815645347594260) (lf 57727649128485) (lf 57727649128485)) (node (lf 7315497035) (lf 909809596020375574) (lf 7315497035) (lf 7315497035)) (lf 16040911055) (lf 7527046280379342618640)))) (node (node (node (node (lf 106661890015364) (lf 7896134284241535614992) (lf 106661890015364) (lf 106661890015364)) (node (lf 8560118009301034107016) (lf 891801247240732698) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100949364644900102929465414) (lf 8707610884998695272474) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 958547)) (node (node (lf 1171471) (lf 6862972507520915324956) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 6124985639985762959368) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 1071946879053185060) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293453)) (node (node (lf 963870386419859607) (lf 7600896314765679738910) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819325103) (lf 7748308128972945932302) (lf 12819325103) (lf 12819325103)) (node (lf 1827031) (lf 1071965570750857286) (lf 1827031) (lf 1827031)) (lf 3227973)) (node (node (lf 8191210140627843072142) (lf 9298140900131284402234) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 48933166964805) (lf 891794097865015316) (lf 48933166964805) (lf 48933166964805)) (lf 1925323) (lf 3539325))) (node (node (node (lf 13221666949) (lf 8043492068447412797464) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884133) (lf 1071946882073083940) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465225) (lf 909811795043631130) (lf 5436465225) (lf 5436465225)) (lf 66528440393785)) (node (node (lf 7600842263877932630150) (lf 9150422815860589019164) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819292311) (lf 7305604282303086018568) (lf 12819292311) (lf 12819292311)) (node (lf 16711885001) (lf 8560199068592405823526) (lf 16711885001) (lf 16711885001)) (lf 3424537)) (node (node (lf 7969714099905612644488) (lf 8043708244528061857822) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564857) (lf 882783600075374606) (lf 1564857) (lf 1564857)) (node (lf 122060556402848) (lf 8781695129655400267858) (lf 122060556402848) (lf 122060556402848)) (lf 3277139)) (node (node (lf 95119098552453) (lf 891801246032773128) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595131529) (lf 1071938083094380564) (lf 128106595131529) (lf 128106595131529)) (lf 139104396091565) (lf 5829873768000938803216))) (node (node (node (lf 22541666230281) (lf 7896107267041817853976) (lf 22541666230281) (lf 22541666230281)) (node (lf 105015105872015) (lf 1062957275004371012) (lf 105015105872015) (lf 105015105872015)) (node (lf 46734814781461) (lf 7305658340891777351716) (lf 46734814781461) (lf 46734814781461)) (lf 14020102025498287898684)) (node (node (lf 46731190542357) (lf 6420223629252828135454) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622825) (lf 747672312853348360) (lf 16711622825) (lf 16711622825)) (node (lf 14967070875) (lf 91267384901670) (lf 14967070875) (lf 14967070875)) (lf 3227941)) (node (node (lf 981871590655615114) (lf 8043681228427855724584) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1459212463588810756) (lf 1071934784559497230) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 16040911047) (lf 3211625)) (node (node (lf 127005338443943) (lf 945844441963970574) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410282221707) (lf 7748380190965030502422) (lf 120410282221707) (lf 120410282221707)) (lf 1648379043718479918) (lf 7600770206279531741200))) (node (node (node (lf 10403045515) (lf 8855148809891132719132) (lf 10403045515) (lf 10403045515)) (node (lf 11879702701) (lf 1044950573076250706) (lf 11879702701) (lf 11879702701)) (node (lf 972894631594852500) (lf 891802894092255268) (lf 972894631594852500) (lf 972894631594852500)) (lf 3227907)) (node (node (lf 1237015) (lf 6862972508620426952734) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 909801899438981128) (lf 8389107741) (lf 8389107741)) (node (lf 14832853149) (lf 1062957272118689860) (lf 14832853149) (lf 14832853149)) (lf 3326251)) (node (node (lf 34636696870935) (lf 7822347323339725979692) (lf 34636696870935) (lf 34636696870935)) (node (lf 179226167279687) (lf 738671710668357652) (lf 179226167279687) (lf 179226167279687)) (lf 128108474212521) (lf 3457393)) (node (node (lf 101716168335525) (lf 1071945231933227028) (lf 101716168335525) (lf 101716168335525)) (node (lf 121509793849541) (lf 945838392905187350) (lf 121509793849541) (lf 121509793849541)) (lf 8855513644349823500462) (lf 8043555114444149587984)))) (node (node (node (node (lf 2483101701) (lf 6862891440528599253016) (lf 2483101701) (lf 2483101701)) (node (lf 19998818348) (lf 1062938033081122842) (lf 19998818348) (lf 19998818348)) (node (lf 131405532717255) (lf 7748515301152875118618) (lf 131405532717255) (lf 131405532717255)) (lf 8389566517)) (node (node (lf 43433863667727) (lf 8043564128240474112028) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622757) (lf 8707529810309797806088) (lf 12416622757) (lf 12416622757)) (node (lf 999917328870719638) (lf 7453367402570055188518) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293455)) (node (node (lf 13745439023113) (lf 8855274911780210950174) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292319) (lf 7305649321597894688782) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 8781596046065551425610) (lf 1826975) (lf 1826975)) (lf 3211591)) (node (node (lf 270361) (lf 88520216551438) (lf 270361) (lf 270361)) (node (lf 57729259986953) (lf 909808496374530068) (lf 57729259986953) (lf 57729259986953)) (lf 62129722466349) (lf 981891931620196380))) (node (node (node (lf 11208302727) (lf 7379454317788934766616) (lf 11208302727) (lf 11208302727)) (node (lf 129754989961380) (lf 891803996489564198) (lf 129754989961380) (lf 129754989961380)) (node (lf 5436416017) (lf 945840591928442906) (lf 5436416017) (lf 5436416017)) (lf 16711876792)) (node (node (lf 1187857) (lf 9150485866255372320796) (lf 1187857) (lf 1187857)) (node (lf 3825639465) (lf 693629117324804104) (lf 3825639465) (lf 3825639465)) (node (lf 52232909840411) (lf 8707809049979369701414) (lf 52232909840411) (lf 52232909840411)) (lf 3244315)) (node (node (lf 1269787) (lf 9150566932148176764958) (lf 1269787) (lf 1269787)) (node (lf 1548465) (lf 909805197839646734) (lf 1548465) (lf 1548465)) (node (lf 1925351) (lf 1062964968565866578) (lf 1925351) (lf 1925351)) (lf 3391835)) (node (node (lf 810742502202318980) (lf 1062938031873163272) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1044953874296258696) (lf 8559982887014198624278) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 130307497500845) (lf 7379400270195359711248))) (node (node (node (lf 9740061028098951421956) (lf 6198817663272125448220) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1071961176731410598) (lf 945864784204152902) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 64327135043605) (lf 747687705881919524) (lf 64327135043605) (lf 64327135043605)) (lf 139104060407996)) (node (node (lf 10182981046451145187332) (lf 7600815249972386922526) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1414164371881811994) (lf 8781532959386884407304) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14698504347) (lf 7748542345840383574084) (lf 14698504347) (lf 14698504347)) (lf 3162407)) (node (node (lf 1286173) (lf 9298086847040151207976) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 7748308132271480815636) (lf 125908377215173) (lf 125908377215173)) (lf 1908841) (lf 3178861)) (node (node (lf 1035927981531660455) (lf 88520216444942) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8634004080183119200394) (lf 7453367393773962166294) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507192058063) (lf 9297870661063897497616))) (node (node (node (lf 1946296325) (lf 6641584557038233780252) (lf 1946296325) (lf 1946296325)) (node (lf 11879686313) (lf 1062977066213671016) (lf 11879686313) (lf 11879686313)) (node (lf 65426781003847) (lf 8781559996377811468324) (lf 65426781003847) (lf 65426781003847)) (lf 3318163)) (node (node (lf 47832447049751) (lf 8043564129339985739806) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 945830696323792904) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 8560199086184591867974) (lf 16980353229) (lf 16980353229)) (lf 3473723)) (node (node (lf 52231030431771) (lf 9150485876150976970798) (lf 52231030431771) (lf 52231030431771)) (node (lf 113812943986823) (lf 8560036929110215540756) (lf 113812943986823) (lf 113812943986823)) (lf 136904835670185) (lf 3252619)) (node (node (lf 128104984289447) (lf 738678859641421846) (lf 128104984289447) (lf 128104984289447)) (node (lf 1062970472097464516) (lf 1062931983351250966) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 62129856946225) (lf 7822203192758487072784)))) (node (node (node (node (lf 565253) (lf 8043483061248158040088) (lf 565253) (lf 565253)) (node (lf 401453) (lf 88521021767706) (lf 401453) (lf 401453)) (node (lf 131405532717199) (lf 882790197279359002) (lf 131405532717199) (lf 131405532717199)) (lf 66528305913909)) (node (node (lf 87420906365067) (lf 8043600157037493141532) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973625493) (lf 5682272789415183171592) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901657) (lf 882796794214907942) (lf 8120901657) (lf 8120901657)) (lf 3522833)) (node (node (lf 48932092846101) (lf 7896107270340352737310) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564831) (lf 738668412133474318) (lf 1564831) (lf 1564831)) (node (lf 1056849) (lf 1044946172009840714) (lf 1056849) (lf 1056849)) (lf 3424585)) (node (node (lf 1319065) (lf 111061479989322) (lf 1319065) (lf 1319065)) (node (lf 119310502125765) (lf 8781596016378737475604) (lf 119310502125765) (lf 119310502125765)) (lf 1639378441399271468) (lf 5756068777307456864272))) (node (node (node (lf 13355835527) (lf 7527046284777389129752) (lf 13355835527) (lf 13355835527)) (node (lf 7449468967) (lf 1062940782329954342) (lf 7449468967) (lf 7449468967)) (node (lf 1522266157846528083) (lf 1044919783864991770) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 2072763)) (node (node (lf 3288473609) (lf 8043708243428550230044) (lf 3288473609) (lf 3288473609)) (node (lf 12416639157) (lf 738665113464373256) (lf 12416639157) (lf 12416639157)) (node (lf 121510733439179) (lf 8707908129171172032550) (lf 121510733439179) (lf 121510733439179)) (lf 3490077)) (node (node (lf 50031738740763) (lf 8043555127638289121320) (lf 50031738740763) (lf 50031738740763)) (node (lf 1450145) (lf 8781596013080202592270) (lf 1450145) (lf 1450145)) (node (lf 15638241445) (lf 115456640712786) (lf 15638241445) (lf 15638241445)) (lf 3375457)) (node (node (lf 1026919682631049348) (lf 725160913396727822) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1486237360290627659) (lf 7453223278585886048278) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 8855504637150434525356) (lf 8043483056850111528976))) (node (node (node (lf 92918464454789) (lf 6715326497336932417564) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176664227982) (lf 108862456627270) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330785989) (lf 7748515306650433257508) (lf 121510330785989) (lf 121510330785989)) (lf 15973728446)) (node (node (lf 117110136316053) (lf 6420241643651337650206) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564859) (lf 7748524298456525225992) (lf 1564859) (lf 1564859)) (node (lf 8389369947) (lf 8560235113882099269700) (lf 8389369947) (lf 8389369947)) (lf 3309863)) (node (node (lf 85837127663781805736280084) (lf 7895990184446622285868) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7822338331541218279556) (lf 693635714394570772) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 66527500509225) (lf 3162479)) (node (node (lf 1384489) (lf 738678859507204116) (lf 1384489) (lf 1384489)) (node (lf 5436448843) (lf 7748542320551616135190) (lf 5436448843) (lf 5436448843)) (lf 132507191861423) (lf 7600815242275805528080))) (node (node (node (lf 5167751185) (lf 6420241642551826022428) (lf 5167751185) (lf 5167751185)) (node (lf 16174686377) (lf 130852689199214) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748167) (lf 8707809048879858073636) (lf 119311441748167) (lf 119311441748167)) (lf 3514795)) (node (node (lf 1252047979033116695) (lf 6862999530218191224862) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091037) (lf 1044909888260341768) (lf 16980091037) (lf 16980091037)) (node (lf 6376087631) (lf 8560235114981610897478) (lf 6376087631) (lf 6376087631)) (lf 3375425)) (node (node (lf 86441664369572614550765582) (lf 9150539922645040398388) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 127008023044231) (lf 747678909923115028) (lf 127008023044231) (lf 127008023044231)) (lf 9150634525732254580904) (lf 3187075)) (node (node (lf 97318121808009) (lf 909815645481811990) (lf 97318121808009) (lf 97318121808009)) (node (lf 129757137707204) (lf 7305649328194964455450) (lf 129757137707204) (lf 129757137707204)) (lf 132507192107241) (lf 7896044212248988041232))))))
set_option maxRecDepth 524288 in
private def p27943 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bd437f4ec186561c243834ebf8a9e109471ec03f0711097e0c08e3c84b30964198825e9d7b358c3664ebb9c960dba339c67300013ae6726836c9d6f00941a74eb5854a0a1a34bc73d0d2d3ace0138da69d6311f41b84907920e024c3fe4db1806e36c2757c1e503913ab626983da9d5700941a84ea9806e003a753c095012e1f424acc9590ab2253a4bbc21d0371248e6b186e8900f248c4bb8091100d3a962008e969b6736cc0e54ea38ba21c623b1c7770ec51c366aa870c8ceb000433a86de9d4300740d346ef82b21bba2e8c7770ec6174274fc23b1b953a7623c8e969d37007c1a64e9988fa3a5e1b8871780021c5c3c0866a8ec31e043b04e9588020f126ddcdbb03953a4e1f382271ba93a461c8834c9d1f07c40dd4dd59baa0862746c7f31012025c3e647fb9b2e1f4c04b87fa9b2f024c04a88f68d2b23c4402406d82da02740008d970d2901ae036800300d53a2e13c80c69d1317341e087270ecd3a1e284865e9d0b355c10a4e8389d614ba2fdc6650bf505ae0ce816a9d0309e411a4e7f85de193a73ec54106c939ee29183fc9cf300ec05546ef80021bbc0a0469b857a127c290869b024139de01980c303fe019a73ac027001d1b8637081c886c70d7c1b1854107f939ce15882869cc30e8473042bb839a09520f5c2bb03d539c62a4857a8d3b1d2434e4e6f89120432736c34500560e8c1b04ddd8a960ee26aec3451ab917f66ee85fc9cd70e8c0324d8f80de363a734c02b08e5399e22084909ccb08d40dd4e638a8a0d8a371c7710dc51abe3bd86ae8e031c041954e618a7a15e272fc53f0a713976357877b0d311ace3a486b28edf01c43b74e5b87f2160a72cc1031bd50bae30e82ea9c83148434dc6af0ef61d0a33ec67d0d351b0e3c886c28e6739043994dbf9b7e0f02336c66d0e2e0db2721c02f06c91a7e72181a88d031a0434f476f807a003a2e2c34d1c86069a2e0c67d0edd160e2e285330b8116062c185310b01395e10381ba9cab0d4c1ff4e5380e6003a728c1ad0471393e1b78e4d869e392e38587149c93032c239465184da10e42fe42eb85d619423c2c7870f09391e01283510e261b540d54e459b8a0722721c6d30e231cf43884e418ef61e2235ac6810d6938fe170828a9c7b01bc0aa472f80021cbc3b286729c770b840a64e398a9e0e2271bc00100ba1a0c3334db98dae1a0e3bf86828dc31b846dc836e92c701ec4b14e3589120e22719c0430711359e037800e911b0a546b3463b8ae618ea176c2ed05ce0b8c44642ed91020bb44584389868a0e220a4c149001d38c616482868b6716cc29c4e2f839a0aca0b4c19d02d138b616482c3050d38ae2a281bc9c53025404988229c4f09bc11a4e2586a60eca711c4a908d9388629383409c3f0d4c27883f88adf15a42b785389c3b13a42758364905320a404888449c370c5414549758be6173248ec545041d23c648e8095012623c248ec91d012225d235fc34306c519fe35f82d70cfe1be21bbc34506ee003a70cc6810e95385e16382c1050d1d1e33f87470a4138560ce84f502d11ade3bb86b69c2714f41b14e118aa614e2707c331065a161c11a4e0d85be0ab414545778aee18ea705c5870b7d382613b82f7035a08c2703c2f3051138162a685389c0714ec29c43f78a8615141fb412d833e04b2700c353077137fe2c385389bfb10241b64dfb93c20d02410c19b033e208214fc29f03de06f26fcc58b1bd137de63d8df58c1a31e26f9c6030bdd37c62568dea9bdf0a740724d918782364410c4ded89e211ca099c19f096204ca6f5c19f0265061e0cd8311030d37a62a785389bcf1ddc34a4de5857e0aca6f1c5450a711bd63c886f49bb70d246ed4de18b1614e21c0c3450701377e1528dce8d7b1e1c35e4ddd86561dbc3b887029bb7118c2234dd986860e841c0476b8ed61cae3c8872a9baf1b9c3abc77f0ead37566c883c29ba708f46bc8dd18dd2085a334c2170dce19a43ab859e9b9f0b4414546dd8dba1aae3b286aa9b6736cc1b6471b8e7a1c6a6e6cd990789372e6e0821a8cdf19bc0004dc9847a086a6e3c0330159371636586d69b87006c0a280010ddf365c35b467b8cf61bba6e0c6ed0cef000433ac6770ce936fe6c3836c9b7b19ec3704dbb8dc20dc46dcc67b0e391a4e3c086929b6f122402181129b6b00a40dd4db38e361cf436f4db18056003a6b5c02b1ad51c963bb87249b5f00940d546eb804a19c637581a70ce21b3a36ac67b0da936b60d58dab8d961b9a6d4c159003602326b7c0011ade06aa350c77f0d4105160ac81449b4f00d40074da5806a08326d1c3a10af1368611f82169b3f091c0e54d9d82b2006c06d46cb8efe1b2a345c77f0d15366e1e18d9980021c946cbc7770cdd365601281a69b270f0c6c1834c9b231bb4393c73d0e4d363e01f800e8db319b436c81c49af719b436c8d7b051536362038d8b878a36261b88d879ac61c8a6c2c3c306a2360e390870b8efe1c2a6c0c02306a135fe152828a9afb087410b4d7b854a072a6bcc66d0db2071a6bbc2a7039135d601d800e9ae706a46b8c0011adf1b2c3bf86669adb05640464d6b8066003a6b4c3e106a1359e01081aa9acb1bb410d4d638f021c5a6b0c7770dd5357e6ac821a9abb12242244d5b9aa235660e58d578dd235563c086d89aa7101c1b84d51847e086a6a7c3730761) (q (ReplayFast.packedGroup 6 0x1732807c1fd04ad3fe60108ff8a01b00941a6500b808a076a804c4b507a9401e3a2859ca00b077c11d8fd69e5f00cc7c5409d9e5e0272325c64b0e0d16662cc8216a00701141c35001844e085a747c0291d1d3ffe0f181c69ffb0ac40854ffb802637027fcc29503513fde1a68ff58e161b9a2e2c0250b893fce1a48fce9fe310046dd4fef851a0a1a7f6c2e109b13fae2c285388b9b17341e04fe980720e1a7f3c0391ce937fe2a18dfe8dd71bac10c4fe58cea07226dfc4071b7d3f8e009866a9fc31a2438e49239246085a7efc6df002619da7eec3430a8237fa7edc283037d3f660f88fd7806e07627eac01f1fa70e441a68fd19c960db27e7c5430a713f362c483d69f9717b432f4fc9858a18e27e3c273018d3f160048005018e031413e806882cb05940b482f901d53f0e27a82f502d13f06038800e9f7f00c41b042fd85fa08d27dec04503b93eee12c825b008a09c40ed4fb9895212841c04fb7939214ba7dac4d5088d1c5e38b836c9f670e2c2be4d5b85120a1c16882a51ab502d605a80ad1f6309cc0644faf880e0f027d6cf4f0e313eae25381349f530f847d3c3511f4b0f0c7d1c44b096a111a7d0cdc104313e7e0ac808d1f3b1a343374f9b9eaa0c647cacf950cad3e6614e82889f2f112c2224f958a46197a7c9c5490a713e4626a84489def087477b4f8f88020dc27c6c27704693e2e1a48d669f1319cc35c81429f0f01bc0a94f85831602d27c1c2f704de0d027c0c54f07093dfe50983408ed7104c3b585fa9efb18ac2b24f7b9b82085a7bcc44d16f93dde14c8eec9ad300043858d689eeb09ec3034f718a9a3dc2559c39315653dce14b82b29ee307cc0ec4f6f8e4a0f0a7b6c2c704193dae0118f031b013da601184571ad13d9e113808a9e4f14fc10383a90af9173679387288b2f0f042cb85cc9e3b0ebc78e4f65896a11227afc4891ebd15b62b685ee9ec700643374f618476086a7afc38708920e947a14f5d8cde3cec39287909eb73d6c00c801516c53d6e55c802315193d66223844508fe3d0a7abcd71034d3d5632383191d0d3d4e16286368ef710243bd4f518d9e3d3e6b082188ef71dec1b64f4d88963d2e78183509e931184223479187161e427a3c4b508ea11227a2c2cf0c6d3d0e26084cb0a5d3d063238657065a197a79fc4f30c8d3cf664c823d16553cee781834c9e7300543394f378be6158a79ac54d049a3cce0fb81d896b730742288b5a9e6318dc2c04f2f8d2e1bb2796c0451e1d3cae34887129e530a9c0e54f278cf6085a792c02b07461afa791c2bd0e0d3c862a583a107093c7e12282169e3b00ac7094f0f8a963c3a78dc0170ced3c66364832a9e2f12d41e24f158802362a789c23d03953c466ac82169e1f0e841c34f0d8afa15e4785c2cf1e13129431b4dab9b56085a783c3430a7a14e2782c127004e01a26c1cd8307813c0e38580009e030b446e44eff803619da77ec4b507853bee11e82169df30e5c1b74ef783be06ea557c39b155d3bd60f881b69b1310246c483c09de7045c00a80fd81fa1aac3394ef18e520f02777c0150cd53bb616d828889f715143c042a1854206fa17fc4fb05fe05aa775c2d104311de63bc87850c993ba62a8824d1dcf07b40ec4ee5862e063a771c0150ced3b8605c808a9dbf088c76d47918f220e1276ec27f0c1536061f0844f1b013b6e0f48017034d3b6633780011ac21b2c76bc21903561d36168874c9dab12d43234ed38d1e1bb2768c25303b13b3e0ee81db0476077c33882169d9b08ec2f885ee9d9702e4009866f0d1a022a764c2b105153b1e1588e3e9d8b085c756c1df0476076273fc2f3046938a62a2803106c920a611383e70b3d1e4620083c08f0f0b841444781806206fa3bfc06f1ae91dee1e0877787160f741b047718326358c1b7476587461d6601c80648e9f0f9c1e0474d851a0a223a5c40906e11d262fc873d8b821cfa1b1c34306c51a6e0cb869a8e1338a441446fd80e63ab2318c6611cfd0bae33182ea832b198c318415f832a057a092c197024904860cb81208247065c091464d8cc21932327c6610c9d17e633285f88df71c2437d46c18e121b02364c7490d9119ae37e866a8d231bf434846898dfa1a2235dc73d0d751aa639e86a88d1f1cf434746878e7a1a1a396c7710e591bc63b886f08e3f1dec38f47378f0e1cda39ac7910e691ae63b286b88d4f1d9435347458eee1d62346c7770d191d0e3c0874e8d0b1e0434247418efe1d32290c74b0a411cfe3a285208e0b1d0c29047038e82148233cc73f0a410cae382832a8ccf1c0c19540018cce0002335c6790001064e335800082fb064c0be40c1833203020bfc19302fd3a2e0d08e8a9cc700c47314ec385e6389a73bc0291ced39f61a18e7c8ca319943284e438686390a71ac0431c6938761a18e1c9c4b12a47124e138686384a14fc02d053d03260d080c8818b06840624167833a059a1b0c34306c1031e0d080c682cb06740b243d7868e0f5a0c7c19b031d062e0cd818a86bf0d0c1af436586860d92222c3490889110e1a4844286bb0d0c1ae4387868a0e1a1c1c34507050e161a28384888f0d242234449869211221eac34707a90f6e1a383da826b067c09a412f833e04ba098c19f02610f661a383d88313066c0c4418d8336063270cc6490c8d1c1e19585211c321c1a37fc32b05ae) (ReplayFast.packedGroup 6 0x24dc2ad82b904d6013c0cd819d06720cfc03d815911c2049411c86b103461b8c0f550b5857242d26cbc1a103361f4c0c8833f0c0e176c380892f016223dc2198d97060a265c87c50b582b242d22bbc19b119604e44178577056a0af44848937221f14b47a94577919604e40cd8577060a0c0c47b890921f707344808e510bc6191a728c33f0666095a480c3390a56195a380c33f0e0115de46581390342066c3e9833f0aee099413688f7126a1c062ee86068aef232c09c90fb0342066c3e982e5105e14b40c887010d5e442c49089010aee24da480c8cb0272066c41781a10fa6064487d82e50e021abc8858921221a24d4760878f067214ac32b88cb05ca04e40cd819d06720cfc87e89390c62193430e859512023944470510d867e15d4305510b80a244260ac8124a1f7066c3328663126a43ec49b51038b1e14e2465c19d067214ac8818657119542d6027826b216a0492883c047076d44162e3865ea207192429383330cbe44062c58646a1ff06840cd87c904da245a457c19b033a246409d88ae8ec7066c0ce8762904b06840cd87c9087210cc48b85db121d205e0cd819d033e205c09d88248243056409048c9919204e449b50fd8272139c49c482f833606740cf882f0272207a87dc33f0ae6182a87cc0c10cfa199a78cc0f1056a3c640bf47638ec6246a87bca1121eb0f9c50b40d38046034c1a850f389de059a878d0f116da113c63150f1889a11445b142d985b20a22877c221034d43b60198d66a1d712b409a50e989de05a2873c3f107b1439671c90451f0136b66d682189c9b39341b5409d813a086a871c02b06bd438627583fca1bf1d0c36645d78bae1822721c54508c6390a7f4c3a31fd1413e00c904ea1bb102c6e650db889603b286cc289057e0a2a6eec525071237741c150d7873e1afa817d025089240bc22350d58b1a0f6a731c3431cc51b4635386d0a1a700fc05650d18a960e8429e857ca19f01ac0328029041543360d0819b067e0ccc05880ad007a095a865c10b021e010c24650c98c222762863c03b01594316308860f1501430e23b8479140d43062958f070a7214ec1ff4dc78342066c6e350bf93660e5c53750bd8a5a06840cf806300d600ac1d850bb8342066c01f8419015942e61c580649b8b37140d350b7941e0e4c4d34e6f8336067c7374fb78a5a149c2958fb7089e273a85ac6af0e0142ce177864ca16314b42938553092942be19e833f005a009c10450ad8d0a064a855c283021542a61cd8391135d421616382bf03b502ce22b839b0c560d3c8428564816302c400480b284bf01bc0c0825f214f0534277816aa14b0ea401c8384a1471f4407887aca14328e415389fe846f0a1c178828a846708cc19b8236a13f14ec7c9509d88123a5a84dc33b066a0afc84cc1bd036e150c11a4e5d84da10e42fd4497857a127c0918e5d0181124e24b85250925425e1a283470a1a10a284ac4a30919424e048830b02fd0c461608271039a08320c3d0950516061c188818d090e424a84ac317020e0634849c50b0891424625484a1070d423e291842aa11b08bc1168340a1170c64287865ea113220c1c450878b123f3a842c7110ea5420e038841907ad42062c585eea0ff154c02290330712128c1dc4ed1807a1544768507d8b1a107c1eb405b8d06016a83dc11701a941e62a681daa0ef076c18a82bf1f0541d61dc8386a0af0c7c28b818c8367000c0d981d89f97076429881ba858b15340f9853f05960b1482b81bc863b0c747e550738a0a14bc25184a11cc541162829044a0e3153c2f7506f87c6360c1a8506d89f205aa835c4f502d5080e0148203037941a61cd834ca0cf00ec832c449088e128424a5033808a40ca831c2fb2061418601481f120b5417e01e855104a6077282ec4f10a5d416e0dd82f7037941660f9854d0376415e00181daa0ab01141c450539d1e07c429881da9deb00a477a46898d121c4a828c3f10471413e1c9834c9f97144c7e54fbd8aa63ef2826c11700b9412e283850d089141262688448a08f07f47eb42818502031a822c4a31d05410e27583f8831f0fbc1cf852e820f0c5c0838511031d410613b82f3068140fe22b834ea07b07cc2a6857e93ef27dc4d290398342067c01b903893c3282c0ac89e0a07300a481c503b82b2268a7fec19b033e3ff281cc1f100c537be016819d033e37ba81bc38b00d520d61538834a06b00bc0734855833a067c073482d8342066c0cf88550f5a024c41650338aa60e12818c5370a6218242de502f89421434297502d89a20f62313cd551ac60dbc31381c8a05701c47e6c58f07b1399e2508e669da70bdc7034577859e15da441c0b3015e1444083831700de062a3f2c3f11f991ede3db807d010a1f923dbc88300fe1eda4a4c2810191174e2d185d30c0d21de1138f671da6085a419c8331292033c43b502989a2111a813c5490bfe17ba812c4eb09e2111a811c46101da039c1648dea9c07161c70150219e060d3a80fc3dd08020f5a4bac98f12711d8e09d88b08d3f009434f834e8ea310641ed45618be615844ba87630ea103e635580f8a03b21ac078881ca03722f44948139130d404e809888491c32164474813d11c1406604980910b99405e01881ba929711f415386e091a323444a580f31069263e4c78139119540561118ed8a02704ec4715011844e))) (q (q (ReplayFast.packedGroup 6 0x6744458077138602447bd40bd83d6140418383bb033606740a88173142e02f44e1817d0d8a1cdc08e8669023f01c40d0819b047602c4055841f007a286411f8a0a823b137c25e40bd82e6066c0ce815103d6285c04882170dce1d5c2cf858f1c3102ee0b9819b033a05440f58a171332064419c833f033e08d4442883f12d6258403b84e10a020c1c172811d142240ac25e89c30e761cdc05d80bd0d823b04381811f02bd04764cc8191203205f436286c70d861af433e815f093a10cc0ca8679042e047437380c10eae09b42ce449d9b320f021cec39b142908e63088a1e83d714ac19c865703d6066c0ce815102e6285c323858f044e08e42c9819b067214ac19f83fd046a238a184c40b048a173211cc19b06720cfc11a88ec832b08ec0d0819b080206520f5c1eb033606740a88173142e0c2411c823b0e0224c42f68a190ae219242e786470ece1da42c787270cf628442cc83c084730c240cd823911e618b447c42398612066c19c852b093a08e41ce819b0bb62404499449d83360ce419f8607093a245a2b8ca171432066c0d0833f0c0e1f542e5875f0eae01f42cd449d842208d4475430982e6066c0ce8151061210040d0819b093a1c0405889c312021f5c04a88fc832b02c40ca449d8a560ce40cd839d8cae24ea184c173033606740a8852b067e192411c8607126a191c2c78a11077a0ff449542398c9244020f5c173033606740a881a1067e1ebc11c886f0c0e1c042ed81ea8473066c0ce815102e6285c295890110e6164c43286470b1e0ff20f5c85b0162219c0cac095138505de3c2864e82e706740bb8173027e066c09e852b0672195c43982e709be07ac0d087af032a21bc21c8665032208e432387030b1e1e14327859307fa219211cc19d0336067c409849f0dc621c20f5c5270666197c0b98177027e04f40cd819d09fe1654433419582ee05cc09e813f0336067419f8607032a13fc2ed8866832b05dc0b9813f027a08e40ca819b033a0cfc305890110e60b9c26f86610aae06843d7819f102614b419e81910e8e1484382878d0dca1ad438f864d03d6218c028839d06960c2431b88708613066c0cf819d102614b429582bd0c360494724886883d708e40cd819d067e182c48088730aae06843d7819f10260cf419c8571221a21c442b82bd0c3a013c13581eb10ba04940d180cb054508e60cd819f033a204c24e849f10c615c4438419582e6066c0bb813f027a06740d087af086618b443341738342066c0b987c9032a10e421989170c5a243a0cac5270666197c1848177102e1b8c457849f033606740b9886109c2064432585210d6a1d1c3be82bd03421f2419f82390c16155c48081950ec6186c88589110aee242a11cc19b02e6178448785c7061205dc40b86e3115e127c0ce886109c2064432585210d6a19e439587470ee60af40d087c90f3214b419e833f122e43fc11c85fb22161a6c2ad890b008e234c10783b9076e15141b3854f0826025447785e30a7117862e3830902ee205c37188af093e066c0ce817310c213840c8864b0a421ad43a38773057a06843e487990a5a0cf419f862d0bc2179c48b90ff047217ec885855b1216234c34d8047041e378c1dc469b8d6a4422325c177033605cc27f890f0d6616562f085948c5f066c1b98417121615645324595867214ac32b86468473155c0b9819b122e05dc40b86e3115e127c15e819d10c213840d087c90b8e15244808e5d0ec61db417787850d3618c430d861d0b26165448888ff121a08e4470462d867e176c3034309833605cc19c852b0cc20c222bbc19b03421f240ce88610a5601f472a890c8ae30cfc2b8860a84730ce4295833f04720ffc29f81ad06a615f2184c657123505ce0b981a1033a05dc09d87b50a0214b419e819b03220cfc18488ad0c0e1c042ed8901111e229405885770ec60994048843313a619844ec863713ae22bc316862f0c950c260b981770a5a0cf418486b30de618dc45746f38b8e06840ce813b0f6a223c048843904da199428088170322127c2bb87470cf2148437987730d861a0412485fb212603042ad80f10392012433a46b38a4e0ccc32f430982ee149c199865f0342067409d87b50a02205c2e385ed114a024c2bb83090dc622ba184c49f061115de0ce83390a56137c32b88b0861306840ce87b5087209b4332852d03221d1c33c85210ee61cac34085fb082603042ab855906ce011c1db88a082e706840ce817702761ed440b832502e605bc1858309111e226c380910f115a22bc21c8497009e43ec43c4177833615dc48a817713161acc185870112e51ace0ce85771156066c48a8177131624044c782ef09ce067c42686e3131a127c15e90b5067e181c0d08801033624540c887010bb625cc4c482650a0610cc383469b8ef206520bbc19f0aee2134371898d216a067445581a11002066c48a8191067214ac090893682bb0574383412184da127c15e82ef0d3605dc0b8832b0d66048234dc2ef09ce10e4136849f057a1c1c0b781590d3542d62bb819b122a067419c852b0cc224da6cbc19b122a0c248878980926f195c4c748cb8d6612748854577833620bc46581390aee127c49b86e38a5a0cf431b46b183360c0c88789088aef066c465813903421f4c172882f032215dc46d804f04d60ae46cb89350cca42d41818909221e) (ReplayFast.packedGroup 6 0x6843da8191102e14041938323086a228c2d687630b620bb4027826b0b220c1c327816f0f121abc0914327833a137c26e87630b5a228a191c04f04d605d4290868101810c1e0d0819d0f6a16440c8851d086a228c2d885ad05da1d8c760878f0c9d05f60cd817d11a606843e4811d017e165405d8307086a10e448689170b4216b43234307902e066c0d087c9009e067443084e1057a127c33185910a4e0644199869b0eea148427f890f0572245c2ed865e8573156c328417d817e066c0ce886109c21e640d087c9023a165440b82bd093e198c05d8591032205f415c8557060e192448b42b98336067443081a10f9214b40c8833f0572245c30483110b8e20942ee890f0cf21484477872b0d6a1a6c04a84132216011c1b383b712150ae62c8852703220ccc0b9d10502e505f60cd8595017e205c08e80bb0b22149c199851b096e13fc27e890f12260ae418889170cbe066c0ce886103421f2415e849f0a5a171c317817d0ee61dd4465869b220e242a188c33f0bb61822183c5671c050ae60cd87990a4e0ccc2bb865e823b165405f811d027a066c09d86e31231047605f85950dc604720bbc1c10336067419f8333011e091c12e885a8243007c7a5411d83360674457813f10e102fe2ca852d067a06840ce812111561efc08e826b04da21f431680bf0c76178a05fc121023a06740d087bf017e09ac43e8265112e0ca40cd886d033e207c19e8333093e05dc09180ef01e238bc44f417782420474325861d033a06843df8269111602ec2ca88ab04da18b42d888bd09ca0c9c2c881770d5905d60b681751c82048a05fc19d034202fc3df411d833a048408e808f033621b40d087bf0122225c04988bf056b0cfc19985ed04b504760cf819d0242207c0d087bf023a013c43e8051116a011c3cb80bb0a5a0cf419f85870ade05761db820d041e154c7e7411d8a5a0cf415a819d034204843df815d01821a7415c88ab033621b4183819f103e02ec2968527067a06441998663057a125c19580ef01e203cc171889f118a222c15984910b4e16d408e42b9833a066c2ca861d0572139480d812110da06843df8797062222fc1918091112e17b42e78e50864704840ce8311117e187415c84e31186066c2ca84e52036146445582e70cc205744368307033e207c0d087bf03223c6444f910f0bc60af4333832b0cfa1b24060817f008e014407988b5118a0dcc7124311833a048430e82b909c6230c0cd859509ca406c28c88ab05ce19840ae886d060e067c40f81a10f7e06440498f19113e443c2f182bd0cce19f439680c1008e014445a8e1f1c4a0eec1b38410857318740ce812111560b9c330819b10da0c1c0cf881f01761644296833d0322193c3c78ec1057a0ad631b85e282bb067409088ab033621b4183819f103e06843df85950176164429681910a3e147421a8439203618b42d885ad0c3a0bb4327878f1d820ae415a82bd10fa227c2f185731f9104862ca80bb0b22066c090882f027219a4336815d06461ac42f1849f0bc2187487e86310f1e1a6c2ca81210272066c0d087d3105e19a4336815d064602ec2c885e121fa1874318878d119624843c585c1060a23dc1818909008e013c46d83110aae15d4328862c8bc316540908139033606740d087d3017601ec47085b90bc119b60d0819b0b2a048409c87d301761994330862d127216b42f046698342066c2ca812102721f4c136862d0176067413488e10b6217820aec595024220bc0ae849f0dc6178a0aec19b0b2a048409c882f02ba0ad415e8909221e178a2f0c07d125105760c8812105ca1784760878f0342066c2ca81390fa602ec2c8819d02ba146403d807d11c2406c2dc864f0c3917860d0819b0b2a048409c87d30176067421a8439203618b42d8807b11c104860d0880112c6068440080bb024209b42f041218d7a18740d08801017604842f0c98b0b6219b2090c6610cd20684400819f109a066c48a859501761644296833d032204842f186391b2e155c32887751d820ad488785e08d7b068440080bb0b7219b603e89868cd3056c2ca45fd84da10e42fe464b833a06843df88ab0b2a02ec134826d111616bc316464988721cf4328462d8336067446381391269178e2ca85e3131918762ca819b033a25d230dcd9d0d4200022f1c19b033a23222f0c595033606744c089030276226a2ecc19b033e000c08645cf8176161c32385270666166c2d9c5510cbd166e2c385b28b3315247834595833606740a88a1b0c1a287a2c9c1a1033624bc408809112f915de2c2909e8ae3107c86a44bd867e0ccc12a855104b507ae19f83330bb218242a6825682fb09b42fc417384da10e43a4411f893e3c8a08ec349051614e422482b1216102f637a82d6817702ec0b9819b033a054450b81a1067214ac19f8235044e02f41fe90f70fcd02f60cd819d02a205cc05d833f067208d450b822703421f8c3f787b105ca13840f58501060e0eec25e873b0df60b5a05dc173033606740a881eb142e06840cf80bb21ea284408e8005001201c405e89c3134e089c1f68091012601945068217071639ac374866d141d04761ee8fcc817b01c405c89c28177066c0ce815102e6285c113852b01760ff419c833f046a066c0ce815102e607ac08e80bd0432220437680770ced04760ce888b00ee047408f8f7a823b)) (q (ReplayFast.packedGroup 6 0x1e66795808c8e7b008439e4797803a08846b747958a2a062a3c9c1e308251e3e1138d6c8f1b007400d8b628f13078c6e28ffe8f0b0884446461b852a186a3bec3ed1e951de613e80c68eeb113c2268ba88ee70fb4748476d88fa03fa04ec40d048a05b404e476989ae0f6a39bc3930e6d1b0600b86c08ec70f7479d475f84461b4c3768ec51b291d262258e9708ea110a3a3c6ed1df51d162068e968e7f33b429d8ce88e7b0a546b7473b84fa1c7a39bcfd1209d1cbe0ef80628e57183c62b456d8a6614c4129856d1da11c7e0ec81dd0582083a382c06500c60e2c0ef85c48c4f189c2ce46d18da23fe2381c015072640fa380c39306d91bf622b8d368df7183c5ac46f58c1e2e5a379c60f17b51b9633180628d93401c387413f87223f4409f46c787262bc2362c3931d711b066b88ede84e709cc1a046bd802e008454846b5847e3dea358c1df1da11abe781817286370c6c0c546ad9f2a3d5234dc4b91b020f847b7870e8d3312e4340c72f087d19b623c836e8cd30aa40ee4667965e183c5954663825a04c425880668ca30d04710852d091d193e29985311be5192e1c887708c93088c6b7463b8592129c6f54631849a075a317c4a108e518b617b82a28c4f1d14367461d9d7a0db220ac415090a377228cc39306dd137626e85188bfb0c342fe45f98a6217e22fec30f1f7917ee847907e8bf311fc84884448bd3148c29284728bc700dc0ed45e18a1606222eec5330a62180412685ee8ba70b0c09845b5888a16d422445cf833e067407245b589d211ca2d7c47f074a09a22d6d04b0851169e25c83c28b37166c23445a5882e0f6c87283d68b3713a427883d88b2b12ac319457387220dba2adc4d1062240bc1ed455989d214ba290c03907520e1a28fc4b91b3511c639483c288df11c4294846e8a3b067c0ce80e9137d146e82283da8a332c2422b8b40826737ac09984fd894e0e02272c0e51be203b226ec44d089e2c2a26dc3dd096f0e2c79d4197847e356a08fc197023d06660cc85fc8167006405944a5807e419a24fc54b1ebd125e01f9088886b153c8404433868641ca0bbc5c702ed104e00e90ee88230b0484d432b80263b82194c4e721650c9e2c490e6864b161481343238a0a399a190c26f0ba50c462c7902c860f00dc82943038a7e4162176c53f20790bae2a58f2685c70d2437e42bb808639ba15cc07121750ad62a9905484d7152c85242698aa6400a133c4a51ea505f62a28fbe82eb189c2b2417380320e6c1a7415d868a384209fc3912019049623e836e824709bc12a40cb84ce17ea05fc271062a0aea05dc5270666152432f40478176011c2c38646808f066c0ce8595017e011c09f813d0176032c27f8867024606843d787930b0e166c29c88650b6a01fc47041238a4e0ccc08ec5e70cbd032e0cd819d0b2a047405f8047027a067c09f8813093e06843d78663017616440c8812306420c1442d8173019621cc327878d0e8e10d421c886510de168432340cb817604743318595017e011c09e813f0336067c0ce8813093e048c181885f060a216c0b9832503421ebc2c8852703220ccc065873f0b820494432807f02ba2382092c0cb0b22066c0ce85ad024a21ba0b9c19b033a1e4c26f84dd10e6219435985e90b3504960ce81a103361ebc19f8333057217e442b85c7039a095a091c19b033a165408e80bf008e04f40cf813f1026127c0d087af0cc602ec2c885270666048c3ba812511c20b8c13481730a3a137c26e887310ca16b443791050bf105ce3c78591033606440ce85210c9e032c4394125833a06840cd87af032204942908435087221942d8886e824b066c0ce8172824704742ca80bf008e04f40cd819f033a04fc40982bd03421ebc33180bb03220494470812302e7137c26e88730b722192091c595033a066c05f8047027e064408e8663027a06843d7819f10260af409288e1093e02ec2c885270666048c439815d8b5e05cc437412585c609a47604123823a165405f8047027a066c0cf819d027e204c15e849f03421ebc33180bb0b220644173864f1d821e3413682690e8e21bc47084350b622192065c19d0342066c3d78435087221942d6886e808f06840ce80bf0b2a05f409d87b5102e02ec0ae84df09ba136c3b188a3114e1694065804f008e21e2065c0bb0b2a02fc0ae817d0276067426e88a309b6229c0d087b5024622b408e88170b22032c04780910126223c15a88a4808f0674451879503421ed402880470ade2282065c1a1033a1ed421c826d057a127c296852b01821a6434e86af0ee6049432880cb0ab211cc1a988a0808f06840ce87b50a5a011c0288e01114105760d0819d017e16540be813b0f6a048c456843904da1e54280811d102e0af424f866301761644296833d03220cfc19186490a4221e42ab85590d0222842c38175008e05720bac1750181048e0ce80bf0b2a05f409d8501023a205c24f866301760644193812310f209ac29087470d6a1e341758881060e0bb445142eb864e06840ce87b5102e0af424f8591067a0ce419f85af0ec60bac44c81ad0546032c092804700a2083c2ba88a0860f06840ce807f0f690bb61938591033a16c42d682ed0c9e1d8a135c0bf0b2a05f409d819d024621e40d087b5086610dc45288a10aea0c42091c0bb0b2a02fc08e8817057a127c331813b033a) (ReplayFast.packedGroup 6 0x29ea83bd03900520cf40d08339067e0ccc0cf8dfb1e7619dc1c586df00ca01ac01981df035a147411e81c6a0e70cfc19c8def0461419e2398446a0bb113c7a55059a15226d41c98a58a0ab006401189a2a0a729843068a5e8d2b10341c98694a09b149c216834b0a5a0ecc0d0819b14ba26e44ea8393209723c434a90458fe2025c3e546958342066c34a503d8a4e06840cd803d015602b41298426a05f12d41688046a05b0d146f45027a04e27544e385cd847e101c2e6502788120c242e6823d14811c160d0819f006a1c12233c46508ce14ba5b1c53f16c53f060198fc0a0370e8c1d0820ca00f13c42365003852e0a1a0e8c1d1050d3bc62a2803103fe3bc40354ffd8722393a6c2c3e31b093f9e25381309fa300c47159041037d3f3622484470942143424a4fcb8cae130427984469f9312542da4fc383b609c40ee4fbf806e01141da4fb38b0e3d527cac1f504963f5a7bdc65f1d0e143c22444a7894e12b422240df895a037a13cc2791f95353e2518d4e9ef309f40644e578a7e395a7b7c4a109e614ba7afc5870b16181a0c4c3170222062279bc03b02213cae01a810a9ca70d1c7294f2782060aca3c1c543037516ee29885370b7509ce18a8272817b02f43c14f23861a0aca78cc545037505260a48fc29e071a3435242fd84ee0bf2778c279037524062a9890081c70a0c224844701c605440a9806f020d3b9e0a88ee185f241aa72cc2c31cb13b1600d81929d8307941cb894a9d0b08fc0e34db984963b9a456c8ad042d1a1e343871100ba0d3c08a844b01d5228675781e51b72228270ac0e51c2a03aa741c2d1051139be2a585388d13115c34440b383ca02ca735c1df1fc939662538e589ccf3bcc79c82a50d4e0a1c14680d881bf037c0984e55855a0ac40c54e518aa6124a724c62f088d38ae0188e2a9c83150c2de4e3d8552010471e82869bcb0a2c6f2828896eb2dd464c8c9f08a22dc25bace411ef22dd2720c457089e32ea71ec2ab0592042a3cac4930922128c1c244f581561e54057416789ea059a717c04105620752710c31504ea0d02190c1f30a7e06f40dc800306423dc206cc117002a036270fc043090604d40854e1989d21284282852e9c03380435f4e1187c60f0a700c365208a111a6f9c5070a5d37c635f8361094241726f1c23d048a32e2440c44d089e22026eec6111a8d371629d8d96815302a40aa40e181c241b2030c54f00c121ce00a88728ee7007c3b941998cca066224fc043093d365e1a39102920300dc4804d8b802a41322adc58f0ab523f629f88fc8f1b007c3c6476580561d92447c073111d1da603987688a43152c2904d8380823ff227ec4b109f936061d28e829af308fc5a64d6f8e1a05ca6b6c0530115356e0f189209aa3105c71c45e38a9a07f42f14d1d868a3f9a5d4cdeb0a5205a25b1c207161700a40de48fd800e002c47e451b80e2106401f851a8edf0d1c3b74b09883238f24c7c28d1add26362ea85ba926f358c6aa836d126e071a4c5c3e31e95223e2c7888e8ed3163c3b44989854e3c4a4c3c1f320f126060de81bf03be087474281c692fb15fc13f860692eb007c33548fd8a9a23f24b9c5890b1a181a4b5c2a51225258e1c5819f0342019485b49618c1e1844625493b8c1e2fe249ccd79032524de0ef8fb29143008c4504935847a2cfa18fc31f0cbd018603085ff11ed24ce33a8d9e926319d478943a7874e0e0a497c4d9008d24ae00c8676828f05b40a3492987c608846ea49219c8a069a313c627034d246e36f81c8922705b4489867292330a94087451b870a146c1c4487d82da21f433949178c22183c6494915803e19da489c6ab01fd24462c783da920340e44804903847e19dc36f86ed1205146e15c84190a36420a487c11701721eaa344c023073607940b98689209924363078bac9217007c3be4909847e240e10b8ef7038d24068308fd903e23a3c0ed81bd04de0c54842834091ff109413548fd9ee207cc0de9077037523e68428f8286270c4c32f48f7884a094c21a45a58b1a1692477ccbd0c1a32ea476c60d17dd23ae5d188e18c1a2e8246dcc370c1a30e2469cd3d0c1a34ea465cd1b0c1a3462464c40b1145231e6e08d50918b113c0b98eef0e25230e11e806c917f006445ec39b1e7522d622b86ae91630e2c225834e915f08ec1528fbc915b375c2ce48ab8c1a2be244cc8990ebd229e1118216914b0e6c08b81e91c6d228e122806c91430e6c826489fa1be3cda44dcd83201922661f087908847108c29748978da61e4638887270f224032447c4d707b1222e115888580460fb40ac879906a11d1e33b87468d931b241a848818c222ec239dc2451ef5018675f842504a6417c76880610e76220a030cebf084a094c82f8ed1110601841c2487d8d72051a43cc22b1d9521ce1cb811703ca0172438c1e5038d21be3068ce690db183469c486387ce147a430c01f0a3d217e307881090bb008c42bc4571e9521362048dcc905f10246c548258c1e33b239fc73f0a7a15046a0481f98f2150c69148019002150c29d8c86902f301c29f8c3c902331e429f8d1e9003322c29f8d408fdf20042a187ee9003347429f8c748fdf14ec63947e38cd6102477847d7803e1f561c88f3a8fa7322c2a08c628f93089c04647bf844e08623b6c16d0ed91ed664185431a6d1ec6641853f1a61)))) (q (q (q (ReplayFast.packedGroup 6 0x1bb20e3c5df094a048c00581c70f360cf4199858b20960acc6e784b5043a06840cd8339067e375410c83dd0dda1c9c11a83c5080202c40f585bb0c820a2a252c1230066002c41a879b12a2087429685270a56011c1688def0b16412c2a483b7094a11b473182190dda19dc82a905113c5177e41a81230f36254410e81a1033602ac056823b0bd6177c20085e51afa011c168904b0a6a001c1a4821313021ba40d68d63126e42f41b8836d218642fa6bec5270a5635f448c84d89afb066c0ce814d1d0624661a4904a90cf08ec7f841c7824620d44a881a10336295451c8867038e08ec05880ab080200cc4d889ff123237bc4f349199dde1c747588a6c838f048c51c89511afa1ba43768d55038e077c6f789e70342067c771867713620044019806290cf08740d0819b1cf2201c11d84011ba21f3e0cd819f1ac635541b881cb08ea2462192c23d0342066c0cf8d631aaa3c4c0e382a503be043c4338475213626c2091c7cf139a28e411e821d042e1f3c4e68a39047a20d452a852708520ccc091879b12a20ce419f86e91ac6355478981c703be219c4d881e514ca0c9411a509b86de424e02a80530f49219e0d0819b033e00a40358063071600d41b789ff10b703d407b88228f9f20d429384290666048c4a88837043a06840cd819d0f9e102451b8efb047a1bb4393885b0f8e1ecc43383c3096a04ec0a78a0e90cf0874041874690b708f4204819b033a067c384809310b61d1c0668def13c91f3e3e7886714fe0f0439280770cdd29fe03e886783360674449809110cd1f3e10e81a10336067419c833f0fea1f3c3dc823d146e424c1ee82350a860f8c0418a7f1469424e0cd819d1b220b4409c814d141529fe018836107161c5a53cc03500c91e6e2938835084e433419f833304ae08740d0819d0f3629fc8138a5d14822754204823d14f1409e53f833f0666095c0d0819d12fe409c4e3823f14f1409e19f833304ae06840ce824514f3224c03e87f48f37149c2138a55147229a44e6840d048e1e6c53c4a7fa04e272c1848a5c94f306840cd819d033e295451c89cd081a091c3a38893108a1fd44798f11019a012407889e713623acc4ff483586720cfc41a82348db31b643744a07868a37e2501ca530c22292a41ac951140e0d1410e833d0342066c19f8333033e37bc6ff854b0a9e29e412b8a4113de29fc00d874713aa00fc05880ab06ea0df40028065021a26e410682b31406045c0f28834a11f0d142a79076a11341dc19c833f0469420611a90778b0a3f3a839c1a103361094869472f948a183452146b5937e08fc10b86e91aaa1bb40d0819f1dc61ad474289a100221cba828cee3135941366ff8234a09725447f6c339067e3f3c11a4f319ac2084a741c5270a563fb2503c3330a4e4412502c19b033e0de41bd810c928706840cf88450fea013c4a147fb940a183450345938342066c3fd859292ff101c20589ca92a7067c032856f00c5212677186ec90671834530461f93d628b4296833d033a0ce4295819f08e60a8c53d829508ae212402a88328abf0cf419c82a3033a067c1cd89a91376268c30f829512fe157c41949479ac23a0c10c461f88ae268c0f4839b128e187c4a94e879476183c521495993c626b4512852d067a067419c852b067e067c29d8a5108e60a8c1078a4d052a07a441949558802371a4a8c339067e08c2440c339067e414225bc0250342067c25b81df1ead12de25b806a900f06840cd90c68b6f28cc3088a2a8b6707a40f28a22827f26a44da813f135d0af6293854b0a9210b20ccd0c9139d04761a58527067214ac19f8333046a0fe42db8199023a365a0ccc2bd0342066c2d98005015a0cfc19c8231035e41cc11a85b10b5214ac1a583f90a5a066428084bd100e154c1dc9059061620de4eb860d13b1066619f8339046214ac1a583f9068e08d42d481991f9d201e296833d1e61066619c852b06960fe419f82350b5216cc00283db057a06840cd80ad033119964d58197137114764d0851d13a223144e741998666048c15e907306720cfc11a85b10b721644295834b07f214b419e80bb077218e40cc90591f023a1a2d9c2bd20e614ac1a583f9068e0cfc19c82350b6216e42db85910a5a149c19e8333001e01c46cb84bd01760ee431c85b3033241647c0865e83330cf419f820d06fe06622d9c527066616ca280c3471f9d0af61ee82bd09cf007c79d437f8666048c18589c713a207944d0430b8342066c82542ef8a5a0cf431c81a1033626844da89bd137618ac40342bd86720cfc11a8231209a41cc1a5852d07ba14ac1fc85a9068e087482c803f1f9e0dfc6f785b520aa00043458f4b09ba220419589b2833306840cd819d033e254441b88d510f625544a987dd1282199413682bd09ce0bbc21c830b023e0664280850312b20f1c4a6504d87ba14ac1a583f906720cfc11a85a90b6241cc00183470462087483b81ad0b9e415425b834b0a560fe41a3907703e6077c7e780090a4e0cf40d0819b067e0ccc2a5854904ae0a2414382d1054a0acc73c842d209a42047a7c1c91e9e1b6a840ca3713561a544e350778a5a0cf47e78f318a960ecc798507387ba41cc83b4fc1868e3f0283cc41f04ad41de296852b069611cc00f833f067208c483b84b7005206840cf806500d600e41038f4b0cd6115c3898a5f1d22) (ReplayFast.packedGroup 6 0x15860cd819f0ac2212c41380f7109d15862b0898301e624122b0c0f501e2247a0d7c06f1c75033606689510ac206bc06689510a4e0ce419f8333207a003411a89230cbd158619c833f068a154c82641d180de053a0d7c951019a14b42938339067e360c4168345035e124415a842b124608d20d8c9cd1d9626c20d7c0cd105a154c022834512a20ce419f8333035e0764840825a835f2554066882d0aa601141a28d8312a237bc81c8527035e06c40d681f3001e14e414381d10bbe0a942248447085611d422590330716158445bc9f30c1a27c22b0c8b711e6399c2c389bd136a26e44dd89b7081609143158560916f3bcc4d8482d819a360c4a88def034622dc41689f7138227fc4ed89fd1402102400a90c31d2d20b64a88def019a360c45b852d0a4e12542149039125e20b441ac9bd0c2226ca416c97b1bde20b44f389bf081220d2416c97b022e20b40cc497b88f211f453a492f935e272c53089e514ae045c23d882c916f14b40668d830a4e12544a88def207214ac1a48445089212d42398545125e26bc52a89e5002a22dc2a88de0925f25446f7852d019a360c2938495089212d481c892f12aa11f453689bd13b227cc20480151b9925560668d830ff524be29680cd1b06149c24a8449096a24bc4e0882f13fd24be4a88def0a5a03346c18527092a11142248429096a112c81c892f105a20bc49bc9b1022e279a496c527085206840cd833f0666096c49b892c925f268473389be925b24b4407809112f507461a480cd12a206b40e882890c8a14e2422c84520b2291a491c55120ed23ce4e089a11de626fa45bc9cb21ba2972252c4a514c520d60098e96838f071c532466d83e615340eb44a58c1e29aa0e3c52d0a4e0d9c1cb8429076e0c2a091c42704ae02c2066c9511bde20d40918009000a067c0d080cd00c606b414482d1043a071c25289e4838f20d40918009038e00140cf81a1019a018c35d80650716077c3368a011476252c53a466d819a25440918005033e00240d08063040e071c6f78835035a1aec14482d100ca0e2c10e866d116e12944ed48b788f23ad43cd466d93f23eb433646bb8a5a149c0cd819f091a0432066c1c712a237bc0918835043a149c19e83390a560cfc19980cd147228dc6fd89ab002a19ac33b87290dda08641688047096a13641e2806f077b10244e340cd838e25446f78123106a0874293852b019a27944d780150cee1d1c37689cb043201bc168892e819b254441a8123038e37bc004821d0a5a149c19e819b0a560ccc0cf80cd08da0ef41db8e63108a123408682b305160b4410c86e90dda358c33b836f20aa430c52543bd801a254419c833f0a9242020e3c1c706ff29b41b4c60d14d5071e2d1852d038e25446f780cd0a920cf431c8531024600240028835043a06840cd8339067e0ccc0cf88f30566043423a82a506fe28dc6fd8a451416278400d88b700c601940d6838b05120b4410c86e90dda358c34786bb06d202341de8144916f28f451b852d033a0edc4d58397148618ac45b48f3838e25446f780cd0a9214c40918009000a20d410e852d0a4e06840cd819f02160a1c1458495035a0b4422480630b6a12d41db836107ba37521bfc33d001200140cd8333033e0acc086905308ea14b40d0819f0f3606f40318283076e011c25a84411cc62114370836f0e321c743928dbd078a072c200823b11060dfa422d059149a0e5c4d6479b867a068419f819f03be083485c86e08b470b8426a8046819b048c41a821d0012168c0cd819f019a04343cd84751472290451b874b048a248a066c1a10336149c213833f0666095c05880090b4624dc0668845047a09145204845801200140d0819b033e085c42287f511e61ba46b1836d06e20e2c02880f300ca2692066c33f0666095c0ce819f14ba09144f28893108a033439d4937923229544bf8a5c923310242068a68909303cc74b479b8336067c08582a50d6b3bec2f2cd571e25168e0d0819b0a4e109c19f833304ae02c42f241c792a237bc0918009000a20d410e852d0a4e06840cd852b067e0ccc0cf81c70bbe109c12b80b10b460a1c14581ad05a2018c3228449088e11d423986b502fa0e2c3cd85e58bca271a3cdc33d06720cfc199879b043237ec42489aa8f373bec37486ed1ac60dbc4f28ee3135d1ad619c833f0bd716a411a45a392a2048c2ef85a3067a0ccc0918009033e066c08682b28bcb1ad44ea45df801a42222d1c475054a071c29981230012001441a8951043a14b429381a106720cfc199819f084e095c44182350b52168c2f285eb0bbe077c0de80630506099c023857b096a11041db8e7d06fe4164524882f1391177e0918009000a20d44a8821d0342067c3708f4f07160b44032817d051206b42be90590bbe27222f5c527084e28e48138a408bcb149c2138a55204e29722efc1c90db6358477d45bb93aa065c4e341c792a2048c0068fec824720d429685270342066c0cf879b0246071c01d8e79100e17942f5810d123212320e3c1c706660ce419f833d12a237bc6fd8835146e048c10e89f9148a11f42dd82d104321ba43768d631dc60dc44aa89aa8b770ccc6f241c7906a048c3cd8951043a0ccc0e3858b1bde27942dd86ed04320b446f245bb8342066c33b8ee3004626bc52380331b8e0d0c05585eb2095129610c81eb9dfe)) (q (ReplayFast.packedGroup 6 0xa9423a852d06b638ac1f8860b086a0edc18582ef07a6271a1adc52d0a4e14ac23983b9088e3e0424641438102066c0cf810b054a043423a833f0666033c6c18255068e14b4293852b001e00442c783d907b610043598417091a111c225835b028637bc75990af07fe38942bb884505de0f4c51b8e4d14690f4e0d0819b04221b843ee894111aa02444e5421183c20794516414386b614b42958472819f06840cd833f066600ec0388e79015a107c6c18256810306840cd833f0666360c0a18081007601c473c9079015902060a184d11b06066c0cf808108ea043402180cf1476291423b8a36819f067c0cd808108ea043401a80430012043c1528d83019e08444ec8477139508460cf819b08ea043401a8043021e0a9410889bd1fbe3c4a108c4771e263f7c4d740cf867e0ccc12a89cf136608f478986db1ac2033c1e9821a819f066c0ce8f010299020619f83331b06095429685270342066c0ce83390a56067c04080030bb2042c24682a504221d94014802708d608c47438501139e27a4515823d0442257441e80cf10fd140600885008f67222403e87ea8423360c04080031d0e066c0cf810b054a00441088501136508460cd819f0102000c08582a5000a004419f83331b0609540ce821105a2053428083d28daf02e411087e08a03184449889d887a70cf40d0819b033a0ce419f8333139e3dfc11e80b90f6604e43e342118336067c001810b054a00441088931139d084615281098c2217944ec40818a5a149c0cd819f01020a948654081867e0ccc6c18255010206640a18339067e08d42c482310a8637bc6c1852d0a4e06840cd819d033e0424108810d1ca612342808a07140a200c86289b31426378c4f480b902b21eca108c589043a002401a83d70fca0f7408e8ecb135904260cf852d0a4e066c8658143068e360c20083d3001e369c02181091d0e084411e8dba842306844ff4081833e14b4293819b21960cfc1998d8304aa050c1a381a1033a02044e38211078e0f4c0078da7021226ac05c84418f7a1fb4042880c84230d1c6c181a1033616b41e7800f1b4e04244d5844101723a9c40740818102067c29685270336432c19f83331b0609540a183470422003c1e783d30b5a1b0e30889ce8b5b06840cd819d105a3a342d6895b00f622422d6c091012a2492108c33f0666360c12a8043006a04240d085ad1396268422086d70fda084411082270ffe271436189d28daf067c36b884100a2013c37046d7833a0844110822700f627144e988a90d87150c7ed44418342067422045ad8342067411e8441912a1fe403d895e8103067c29685270336432c19f83331b0609540a181a1148a276411e8081006a04244fe89bc81033c4c36f823d068e067400783cf07a619dc4168f11010222420a1cd830a4e066c0ce852b019a050c26c8e3b1c7e01bc15284410949071e25a81c688833a1c19f833304aa066425a8f130dbe1c9c0e3c3c3078a100441641439b06066c295819f0576050c52a8a39038e00ec086810b08ea11041528867000a25fc4d880130ee20e2c1c983631491071e0cd8d830576050c52a8a39069203340d0833f0666067c2d68255139a08f436184750fea042c1528f131b761b7c36b86db12321c6c3658d6106de0e2c0e38803005201ac51481df0825071e4e681c70aee400453347f5819a0d2415d81430b5a0cfc1998d8304aa28e44e6823d0d86110423a8a55096a06840ce819f000600d442a89b113ee02e43d287b3019e1fda361c9cd14aa06840cd819f021a00d44d881c70172212c3fa90e10aee24620a1c1430576414a0a1c6c30336067c0a1803b02160a94086844108ea0aec1a48d83096a0684433800512fe265c78a80b0932f14ac19f83330476095c0e586df0db61c6c3938d6106de0f0c1c58363108a40041f18577149d219e01d81a1033639e443380ac8d87360c39741438576066c0668d83096a0cfc199819f0b5a09540a186c3146e20bc23a810d006a26ac009884c8d8712d44fc849b8e461ca46aa84058cf605fe7898ddf1b91050e2d182bb069212d407781911396265c4e1817f139201d41f18143078626fc3908def1d661c2c4e289a10726403216ac0230cd505fe15d89cb1386265c0778191138226fc0a1c4b502b2006c335866f0ce61ca435b86a707860f140a2814307ca0f7c20282d105aa05fc14486c3051a19e46ce849b01a9280651b85e58bca37224ffc9af047a27f605c87f893f320b41e14965804a06a2459c5410b850ef61de8a38900706840cf8a788f6f06840ce87b71166200c03d896493ef20bc4f349db93ce29ac3c28a28938306740cf8463206926e61cb8a3c934b06840cd819f006a00a4795810d00c60a9423a82070f35147628e89c891270cf40d0833f033e00d4867425d93420e5c4e84177946e297429381a1033a0cfc19989cb085a097412381770f66024c4494983941a12e452449818742384a4bfc1a1033e018c03281df07161b824aac1df00d525464e68e9313a524be1f1885c923f0f9c11e9010920b29ac4f3885d1491213e4d889a3136e26cc7b589ac909706840cd882d01723a32416c1a1033620b4425884f010a1f1404b87e0909f06840cd819d0f66025c3d7484b8336067403f809300fa2162416ca7f0fd306840ce87e9010a1ee20e3c9b1038e29522efc5f31159) (ReplayFast.packedGroup 6 0x4240a185ad08020aec0ca8a3913620714514419587c6065215dc1a1146a26b451281c5847a1b5a0cac1a1032a288c4d4823d01721fca0cac2211b21050e19f833d041214ac1fc80cd134227144e389cd139208840f083e31279042619f83331b060954295809107f202ec0668081008e0b440d0819b033a04244e289cd1392088449483e30e0a1f9c4ad90131b2200140a781948213067c0cd8091006a0434040833f0666360c12a852b07f202ec0668527033a16b42009097085210ac15d83731006224c00280270aee053c74381091422279c5248a6314ce28a4227888a821314ac296846b14060f8c48f823d14e21dd44bc40bb9b0602ec04880cd0102011c16881a1033614ac19f8333033e042401a8f2b0052200c0318207021a0a946a781df050606fc1fb8143011e09542d641438342066c41b80b104761cbc0e286db021f358410d4109812202ec06680810a5a149c0cd819d0a560cfc199810f029e04246f7836707660c9c001800b0076095421483f90f6e211429f813f0b5a050a193c0bb0a5a066c0ce8081021e053c08483671bde149c295819f021a05de833848c821f02440668081008e0cf40cd833f033e0014004810b050606fc0db853f0419042605d8091019a02042968527067a14ac19f83331bde042408783b9041a06dc0dc8005000611cc29883f70a86111c3db86bb070a197c20090730e5e1474427817714ca0e6c524417794060e6c48f8a76821f0204023833301220a1c15280bb019a0b4429381a1033614ac19f853f037e00140018007027e0fe412b80ab0856043c15d854b1c0616b44e689cf12a212e44e1410f9402272a084c081008e0ccc0488def017614b4293833d033614ac19f819f0506043c0858e1f08e600ec2148a551396283c22382550b2612e452b40bb812203340408047067a066c0ce819f068600c42a281bb037e02ec0f98e571bde0a0c087810b1c3e002401d814f027e04240bb8325941e0af60ac89e4821300c42a28091019a06ec05d81f31cae0d0c6f7819b033e06fc04080470506042c01d813f02860b4408489b1019e26aa0a1c9c7134226fc4ea8015120504fe2a48de082130cfc1998091019a00c42a281bb017607cc0cd819f037e02040238e570506042c01d8255001206740a785271bde043c19e8e1f08520b440848a3913ce0c9476241098342067420480cf13c202e43dc40cf881208f46e487cf0dd102ee04880cd006215140df81bb0102011c0cd819f21560cf419f80411b490246040833d06720cfc1a380cf1b0602ec0048003008600d42c783d907b60424106813f1bde024419385451cc9024629683b7067a0cfc10683dd033606740a7833304aa21140488143057a28d40f289ac857b14ac08e878307fd050e52689eb10ba29ea09fc52d0176010c01a8347019e00240408333033606740a7858f07b20f6c08483b7067a360c19f820d08020f7412a8143064e211409f8091039308442d98a3c8123066c0ce88d510f6253c048813b138504fe09f89ac812306840cd894111aa02443ee414381760024040858f0086033c1ed8527085a179c1a380cf017600240018081008e066c2c783d907b6149c084852b07fe14b401a8d8305a2067c29c8359088e215486582a50391042615e90c08177360c06783470102011c2968527033614ac199819f021a042c1528283028600142e7858f01760f54084835b07960af47838473088e197c20b848c8797011c16883cb0393072420743cb867e0ce4118858f07aa0f2c6cb85d70b7d103e4e389a1137e27144e88015061708846ad41c9867e0ce4118833d041206840e48a3f1356288c51e82230b6602e43ec41c9861608440e486db1ac237221e9c9410fb6014441843cb8a5a0cf431c833f04120ccc12a85270a5615042398d4f12b2111c28e848d1d0e105c11e86650a5a14ac23982111282157c30f435b867a0ce419f82ef041a4262177c2bd1cbd042604080470286163c05d83d50336067c0858005054a043423a8d83019e0d1c168833d03420cfc401806306e615bc105810914021e6c3974109938e26944e540bb8102050c0cd819f000a04346c183470a5a149c19e81a1067e02ec084889300c6082c177848d07620d4c22342ef834214ac0cf8a050eca37fc1ff41098102067c0cd810d008e042c0a1828306660ce405d83cb054a0cfc0678d8304aa0eec2968527067a14ac177838b041a04242e38f81091a211421d8e2b07e2195c1ca835b04ba272a1adc35b0b250e5651b89b913550d6e0cd8191061608441e9835b0cc2137c27f842f09761ce439a872d0cf20e5420743d3928a255c04b88dc861726a400e893082130cf46c1833f0102067c0cd810d008e042c0a18283000a173c19980bb041a0bbc1c583cb07ba163c15280cf04aa0d1c168852d0a560c2c15d83850a6206f408483f108d63a1c28e83d30cc9042619f833304aa10d44e38109139d10d619e833f041a19941e98a3f10f2288a1e9c1a1033608441ad823d0fb6024c467435b8342066c4a187df0122235a185c52d0a4e12342aa8845088e0d6429c40bb8b1e0d1c05d90c085df050c1e58081008e0ccc2c7819b033e042c14180050b9e043419f80cf1b0609541a3852d0a4e0bbc860854b0a9212342dd84471c4a0c2a177c19b033e042c08685270666197c19e833f041a))) (q (q (ReplayFast.packedGroup 6 0xcfc19c8231046a150c6cb846b03261a4c0b6808f0b1e0d1c01d852d0a4e0cf40d08333033e1004177806d013202e41be8651085a0ec42a882b30ac241640358e09050d19460d0819f082e05741ba820b047a09140358aca86fb00ec19e8339067e0ccc1be86508e0b14b429586d920510e760f3888f0b1e0d1c382831109a240a4224800500120f54225866b0e2606840cf877d069e285c1c5896300ca0df44d38e0307391c160f3888f019d16b60f3888f08d60cf419c833f066616b44e18071057219e43308311141e100474e8f7e8b5b079c2d68005001201c4382872d0e5e14b429584688e5f11ac01d852d0a4e066c0ce819f01ce26fc0ac881b10d203cc24888c08e5b06740cf844b1f6e039c4df47058b1e00ec293833d0342067419f8333033e1344824804707aa11d4168870521621cb412d842d03ba0dcc152828300ca1394479472d89a2105c7e647058802271c46389d5082e3a5c4e545ad83ce163c0d0819b067e0ccc0cf831107ae10042d689cf057219e452b866b0e3a0db41c58393072226cc537803300d6403c05545ad83ce16b415c90c88dc3231c11f819305a235ea2d6c46b0b5a11ec23c8a608b5b079c2c783d708023a5c3078a5e87d715346e241e787d6079c370866b0cde1ca46b085ad14220f0c25a804705a208646f78221141116b637085ad1e9a3ed22d6c5ad07d51b861f581e707c628442d185ad8a5a066c0ce852b033e11a407380051c750fae0f3852d0a560fac1f18a1108e629ac7da860f14c50fae0f383eb0b5a217450d819b033a06ba30fc2910c3d10be0ce819f085e20622d6c19b033a06bc4ee43eb87d619ac39480cd120a0f041e18401096a16b4023823b0acf0b446e5442f8342067c41f807b0f4d0fae4df885d13ad0fa623589e7139a05640a0c16d028240bc26f439988962152148c1a103360674148886500f61f32148c1a103360674042807f0f5d079e066852d0a56079c23982910a5a14ac23981a1033a279c535890502b2115c21787ba852325d439483e31c2212d425c844713d2217453941e792ea1ca40ce819f03ce03a41468def0f2e28a44c58a31089a28ac2238a29096a38420f3c0cd0a5a14ac225846912160d240f385010aae3d2c1f18a2914ce1fbc01685871bfe159c0dd41e7921603344ba871303ce262c5148a6714ca00b42a1834f0d5e0e440dd838b1362295481c820a83cf033423589150da625d438981911d560d3c1f183e907d6267c5358a6504421e5c20983990c3e0a4c14881e702e205bc38346d99bde11ca36bc54d1c05159e2b385be8d770f8c1e189750e5119e6038907c8ccb009c7e0466180e2433232bc1a1033619ac6e5872904760f1420080b08c3f06840cd819d11c6216403e87c48bb308841138a2520ee293a2ebc01b003a278c6f78a248b9f06840ce880912ce01ec45c45bb833a067c40a807d107d16ce1228dca8b27009c073456f8342066c0cf8097012a1e822afc5851bd11476012850184423b6226fc16d1f11134e0cd819d029d12ee4bd8e96891b088410b446b80761fea21ac2d11b59073e0188545019a06ea091c3430a4e06840cd81231bfe154c0e784270161048e293833d0342066c19f8333033e08343b2812287b3066c0ce83d8885f01fc44443f7833606741fb413b89a604ea207c78504423d421fbc06f02990f6626983cb80e6053a1dbc38b1cc50d6e3068a52864f00ec50689c910fa27ea026c1a10336067c3e5804d0f41082e19e81a1067e067c106820b007200a403242bb8342254a108c1a1033e00ac1d7806483a3118c22241c5807627d423e8a1e832b37bc4d141779bde0af20a1c3dd02f9033e11c8a12817727a430889f2812328ac6f789e88103000c35f403b810214b429381a1033614ac19f8333033e033c01d810d1b06024405d8e7904ae41cc2468349088e3acc7348da68177020402380cf1b0602440cd819f0076042c141810d017614b4293833d034214ac19f80051006018c2e7820b07520ebc0bb413b833606740e840918336067c067803b02160a94040804705a2050c11d80911abe26aa048c72f067e0ccc0a18257047602ec19e82090336067c067803b02160a94040804705a2024400282830b9e04ec4ef8eff1ac904ee11081e10db2084a048c19b033e0244067803b02160a94086847501760334040819d029e201c83988670802289c11081e10275050e0cd819f019e00ec085810d08ea02ec0408047050606840cd80b10802050c51189a90026065c74b8a2f084a289a0a1c04705a2042600e81088277011c16881a10336067449f88cd10ea1f6403e813b1b222842067c0bb0102011c1688195019e26844e28013021308847d040cf867e02ec19e81951b06082419982550286042404880cd0102011c16881a1033e071451189a9019e08f405c8a270fb61e9402a821107421fc20e2c1a10336067411082190dda1b9c34786cb038a26ac11e87e111be21fc03e9018838b088429381a10336067c05c86d706563b6c3e287a30fb2025c11e83dd0fd228f402a842907421eda0cac10901760cf40d0833f033e00d4015880300c60ebc6c1820a8287042405d8091019a068419f8333139a28a46c18221003a095451c823d0dae1e244d88a6500560ebc4014109817602440668081008e0b440d0852b067e0ccc1fc8d8304aa) (ReplayFast.packedGroup 6 0x3cb418e871e832b009c4e0819f03421d9401d833d06720cfc1998195008e111c22482d105460a1c15990b1008a07140bb815d0e3e0d5c18e9032838b011419e852d0c6e067c01381a10eca012419f85330b0e162c3038da31d3e1c7a0cac02713820cf419c82a30c860a220bcc23b067e0ccc12d804904361b9c365865713b505de2a58f06823f0f3c007411d804e14b42958def08da398a074c0490ced034e024907b08d5020e1e18a5480ef0e2c4a589d8809b27ac4f8862b13e5012e20583c08093009c01d852d0a4e06840cf80e90092006c0098def13461d9424a801b0026268c0cf802703421d944f2846b0096013423e89f2809b006c00989a3207200ec19e8333056606840ce889d00ee1ff2025c46b0342066c0ce819f01ee407403b90a2809303a4041801b00920654013804b138222da025c19f004e06843b2846b007614b4293848f01a637bc0bb40498336067c02680490096209a041c0e9023a009c00d801301060d4c08f417793ca11e44f4411f88ea068c013846b0342067c6f78445134602443b2847913c9020e0d0819b033a020c3d7807910c9020e0d0819b010601dc3e6411d81d2009c01d852d0a4e06840cf801b0026034c6f789a30eca1252074c01d004e006c4ef89c10b6d034e0d0819b033a1f4403b886a804f009c19380d18336067404cc0731c75009e1938347023e04740bb8589004e152c860402781a20c9c08e82b90522034c4e8801f028205644f5809906b6009c1c581c481330a4423580d1064e047415c80d313a2007c3378de702da14b40d0819b033e0ee44da80b90f961e8404c805508021f0c819820a81a70344193811f023a0ae414883dd117e034c1c580e9038a268400f8141207603a40bc41c58342067c3ac41798522047c1ee801f07323d2a074c0d10522047c1ee88bf064e047415c819d033e00440bc89a11e9605042258159134600b407489a902f70a343cb41798022034c1c5846b01a204740d0819f00d600a401381df041640cc134840108ea05e403688af122505e608f8327078e047415c829107ba26fc4e282ef0da61c44755844b088e3eda069c11f05220f7427340d185220c9c08f801f08d6047415c89c313320f740d0819b032206740cf866b0cee1c4c36981c5134e00e415d806b00ca077c0148027141227748068eab035212dc24c845505d20a3c06880d30452204c3cf817b02f210dc38342bb8522047c00f84da838b0474148811f07ba22fc50a854b064e05dc2c48347218105de08f852b07fd047608f852b07fe11ac0e2811f0522047415d801f0766150c0bb81bb037200a4016828d135e279415e839d822e3ce435380d482ef0ecc08f82bb038a0a441ee81df02ee26bc45f8a5903e60e7453041778522007c08f811d0a5a06840cf83cb00520ec40328033139605dc0a043b38576289c148811f003e0f740d0819f0766077c1f28a371e7607841ef43e5864e047c1d981df0522007c1ee822107ca26bc7b18f3b0d1a35b21f2c03707d642f21efd037135d0ece1488413122a1b4a1cec46b146e2454153891a8577047c23581c5052204741ee803b0a5a149c0d0819b033e0aec1ce866b032619dc38e87131aaa1b4c1d9849507960f7c1c5806b03be07f42b0806500660f9423e8d771446271c25b816d028201ec3e845618342067c235866b0e3a1c4c1ef838b00d6077c33b86d303263554002802707ca3ac42008dc71aee271c4f0814087cb104c51943df88d60a4408f83dd201a049451943cb8052395a1d9c52d0522047c1ce83dd0076149c7a5844b092a0d6c1c989bb0c1e11144d9439d803e0a4215dc291003e047c14883dd0cd61c4c7488f3b0522047c1ee819d033e41647a5844b057629bc227859313d50aee8148326838b0a4408f83dd0a56283c1ff81c5003e1f5450a41c5838a283c1938347052214b419f83330b1214ec1ce8005001201c44e1813f0576286412d89a707661a521cec3270b1207141ed84d1019d0d6e1488763023d0716148801f0802283c0e28e96864f14ac1fc811e85df3fe44eb429186b62942133c19b033a0f2a0f3cd99077d051e47a80f1108d047e2358147023e223c50681e7139205b41338339067e0a4425a804705a208c46f785d70dde278a148c14703ce272408f888f141a099c10e85d702820c9c0ac82d113c637bc144898f1449079e0a3811f03ce11aa133c147023e223c506846b0c3e05b44e481e780e20ae433c86610622291c2008a4b08f2175c74b4171885e05be1be807d027302143d1411f83ce0bbc25a81470342067414889c9019a175c2358a0d0c3e05bc0b88a491336066c32b866b0cee0b4416981390e521bb4145837d07860f1407983df07ca1004058823b042e087c03f811f0f7a099c3e042ef828e0a444e485d71492079c296852b008e0b4417789831496111c33b86ed0432088436c8a2486fb06840ce819f085e205403f879e85df011c1688656852311ac0a381e7141a05b4066861e83cf051c524819b033a0cfc1998e3b05c2003403780cd008e27242eb866b0cee1ca437681c7047612f412d85d9042d050623586730d7205020a3c01f03ce16b419f833908d60e740b6861f046208d438285430cde1adc48a86df0522163c19e83331bde365c17783d5096a051c26f82d102b20a2c152873b1e2627bc2a88dfa85df)) (q (ReplayFast.packedGroup 6 0x2fc0e340f7834206740cf881d0f5a01ec42040f58a823faa067c0490d0102c633787251d290136296803b0a4e013424a80f5209202c406740e98a821afa058c0f50a5a00ec293804d092a012423580f72092048c53a8a6108f203a43768ea5004e0684038819b01621f9411d900114f9048e296803b0a4e013424a80f501ee4124038846b004e0684024819b024625ec0748e970dbe1bb420080b1015a1f9411d803d1e52400451f41238a5a00ec293804d092a03d48248198823b00ac7e040f78a5a00ec293804d092a03d40138195023a048c0a080f7138206620a0c46b02da009c024847d02823a5c20087e5033606843e88339067e01ec11a88e6824711ac0ca816d004e068407a852d0076149c02684950092066c5308141024627044bd87d100fa01ec49388e71bde220208ec0f50a5a00ec293804d092a41240e1852d0076149c026849501ea41240cc852d0076149c026849501ea4124004800508d606540b680270342163c0248343067a066c19f8333033e11f408e8e9712263a9c1c582a511ea019425e825b04aa3784783891d03b5065607a852d0076149c026849513b24124361417988120f0207ac04d009211ac0d0819b01ea287c5078a1108fa3a5c33b81930802102420386df1ac6270c50c81c904a602c2091c04913b227cc0ac814081eb013401d8027032a2704024846b038a19cc35381931ac60cf429680f50c6e112c29384950342066c19c80cd045208240928eb104720e2c20080b104a6112425a812305460a2416881788247013481e8005004e14ac2a282ed037605f409183fc8413082454042399ac61834235847d14d61d2c4eb42298092013423581c50326358c33b86df04522a0452181c91312275a114c1c5019a013401d8027032a2704024846b0ce61a9c0c98d630cde1adc33b86df01ea112c0d0819f041211f40928eb103920e2c1de83e9054e35dc3a5895511e50826024802713e6186c6ce8a33051a13ea0e4c46b004e06840cd833f0666067c0928eb107161004058823b04ae3ca42c58599072a00ac0198064838b013452f804d1065065607a844b009a0124235819514c2295c5078a5508f61a620cac46b12f6149c29584d9008e0b44024867703261bb46b184a5032a01240d0819b1d2e10043a589cf1ec202c20cac0490d3208e207ac52d0076149c026849501ea110c0ca81c3a18a29d20cac52d0076149c026849501ea110c0ca81c30a56009c2a083fd0a7a0da4235897b0092009c0d0819b0ee23a5c1c5840108120d7c8718005000602b412e41c3809a070a0cac52d0076149c026849501ea110c02382d1032a070e53081998c22295a0cac46b009225ec0c98d63032a066450f8a7514da012425c8656833311ac01381a103360dbc758838b08021afc002800301590656235897b0332012402681931ac614b401d8527092a009c1a1833d0342066c199892d1bc2154474b874b0566241c8508a6c823b0124235897b0ee103de0268049141e0c940a089ca81eb14b401d8527009a1254295844509b103c607880f6809b009c1a1852b01ea15140e48539023a011c0268e29079a37fc1fe404d804e03d4018811d008e0cf4199803b0a8a072414582b3032a12d41a185391bde067c0d08765067e112c1918269056a0e2c1a9840107a2281c6ff8f5f0512033414681bb03be070c4f589ef13da17cc02641c388d6070c35186a50d0a1c946c583c513610136296833d0c7201344f689e707ce264a0cac02700763cb41918980823b009c1a180f50a8a072429c8031033e06843b2852d067a14ac19f8209037618dc114833d0a5a03d401385450686072429c82090f0218dc141828d05a204746f7819f03421d94295833f1f7a0c0c11d8a071b2e37fc30483fd1c52112c0ca81c5009a26120e4c54f0d65047601380f5006215140cf81a10eca0d0c19e8339067e04740e4828f02ee14e41068379037605f411a83f101990a3e0e4833d0a5a03d431b8027006215140cf81a10eca14ac19f8537041206ec114d01b041a05f42bc89730b420ff2104c5371b2e03320e4c2a50a4e00ec296811d09220a2c1688287051a03d46f780270a8a067c0d087651f7a057411d8645088e112c45b81c58386043c35241c388d603646ce89a6832b11ac10d86ed0d52065445b80d9136a17cc4db4195943236744f7411d854a03d408e8553008a0ad47de8027006215141a18333140e3eec053800e823b1acc2a7833d033e009c0d08765067e0a940ca820d023a009c07a80310a8a06ec6f783430a5a14ac29c8389038638a4236828b0c8a11220e1c52b079216a41fe411d804e03d4018833d033e06843b2833f032a08342a281bb1bde0d0c19c852b0386112408e8e2306f638a42f5853883870a94321828a832b03d40138545067e152c3718da31ebe05da078c0f108d5051e0e489b51352078c4d540f58a4e00ec29681950922067c01381a10eca0124235833d067e0ccc0e282b304121acc2c58a071d7e153c2cc854104aa182c2f7840101ea03dc0e489a71342230c4d540f788d6066c0cf88d081eb0cfc19e820908d6051c0e180f181e203dc07a88208387070c0e489aa81e311ac0cd819f107603c446c420b8a96380a0a3c46b0336067c0a3846b0336067c42d41c58a4e00ec296819509220ad40cf802703421d942a98045067e) (ReplayFast.packedGroup 6 0xeda1d9c3ed209d0ec620583e307810eae1418f548733154c8054395872e187476d437f87e22f621bec4f901cd0dee7f0805c86ef0ddc1c88ab286ef2abc6114375806a3c121b4ce4503510d6e23a8f97069d0d5e02183848683078c4b2433f8e361c441b6901f06990cf6748834d07362b7a191c48906450ce62618f48817f02fc224433388c63ed20b2c16501cd0c9e31d80e6864b0e4475d87728647112402180be81f303e4339431d846a37fc118431588621daa177c2df06320a2a176c50708550ba622f8446859f14f44c08da321a2000c1678f091e1d0b2e20b83db07aa00241f98e391f021964161c4a3019d0af6186812285770eac709418d8a16063215cc221044e300a148c4f1019d0a3e0ee8fc3210a0a2c178830f019908ae00e822b07ce17cc31342738aa219a20ccc031008a154c0ec900b1c563c6418a819884cf14cc29b8f0c84bb3c2c2be425b83d2227c76f425797962f4c23b8bce8483121406741898312063211cd0f118be320c22b8b68845b2e143ba8b9c8453088c6214225859204b210fc02f08c6009a108c4d51c7e038c3c3420f856a082628380ce83cf00346fc41db88b6033a0e7c01b02b2137a023c10d022612b402341c98a16144422440ff83961b7407f41c7824e04320e2c1f503f203320e1c50f092906462868190836319c410c41af8692380a0d0c3a90072019a0cfc58f0a35009e0138444833b1314067419b80321b12013c0271c01066601388f8832b009c1394191804e37c20c7c02708cd060e0138f6e82fb009c7104179804e38620b8c0271fa105be0138d80829f009c47e4147804e108a0a0c0270ab504ee01385a48273009c8724135804e4232091c0272081046e01384328233009c0c740f7804e3e0a079c027093d03c60138f5881a7009c7a140cf804e14ba066c027068102fe01385310712141c22285f90ab102d601383d707b60d4c70c83808133009c79080cf001238641ed409187e2150400480030fca0ddc1b04083803e3ff203ec0710ae101de0188f191c5614fc0be86bf0b62160425582cb0c6d015e116827f1e3101360378183016901260868047858604d201dc02700560e8c2448383070e14c405f86bf1aba409422d8df2804f0134024846b012201bc02b8099004e11e484e90c8804f026402b8049009a02440378027007627043358729008e0f740bc89ce80af0134048807306fd00ee026809100de01cc0668049004e11ac0d0819f116e01dc4e6803b14aa1d944d8893701721e8c0c982210d0a28a402b81df039d00ee024804d012219ac38e80730a4e0d9c45b8077019a0024002846b007614b40d0819f14da125423e812501ee0e2c032893680ef0124026809100de19ac39486770dda009c295804700e60ff42a080cd001200141ee846b0342066c0ce819f07860f0425a815105a2086410d82250442087c03e89c50f02073c14681df010626843b2903900ca272c03b83bc810701240c986850ce61a9c235811701a601ec02b407d89fe009c23581a1033606440ce819f080610241208097012a15bc3d78119022e046c2708707133a1d944ca4047810620dc0a08083009a009c01d852d0a4e06840cd819d06720cfc091807307b203c424784b5008e04e411a82310fca10040798147124e21ac03e87d081e7009c0be838b0342067c079814702761eb20a3c97b08d504ee0ce819f103a01f442840f3809211ac079866b0e3a0daa09cc047009211ac30f81390126212409d4123807614b429380cd0852187c0918093092a04e6235861f027203cc0d0819d088104e60d0819f085e04e41be414186ce026604c804681e3099c02640998336067402684b505c20542041c19b033a0134037814f010602647418083096a009c4e080f10066026416880cd0342067c0b8846b0092195c49b413b885e01fc2dd4123833a173c3f4807f00fa221a078c04d01320b4403780490342066c74f80aa81330fdc0264083809a01bc04184b50cf211ac023804d00de4334200813b009212ea041c4d30099011e026819b033a026402380f1009219ac39481230342067c04180cd07ba05ba091c04708d603cc026802706720cfc0918141046a0fc44474141809a011c07880270336187c1f88a5b044e135c474412388d6011c07980f10092033452a861f0cd60f7423840f188ea0134024802708d606840ce819f0eca02440028073019a03c413482b50802048c079861f07ba0d4c07381e7126d048e23a80f1056a1004134838b009a024403980cd033e009c0d0876500920674091879f0f4619ac0c987290d0a016404283bf1361048e293804d00de01cc15a842b0802033401380091e1e067c0d08765067a0cfc0a0820f033e009c0d087650a56048c1be908f07f90506293804d00de01cc2158553001217b40ec4123809201f403d81e7036103c6026809100e60334013847500123c3c002819f03421d9401d833d067e0ccc1068f19028e0acc07840d19c460d92067c54b1bb102fe298837506c102ee2a29016808f01340688046812301340cd819d1c75011e026819b033a06bc02380bf0176009c0ce819f005e0394073828d0896033c3cb8090817f168c026404788d6013401381a1033606740cf8e3b05c2168c71f8009008e0a9477980bf0eca20d205fc0cd0092009c52a89cb135e19ac10890bd0e52))))) (q (q (q (ReplayFast.packedGroup 6 0xa344a340859b5e391c369844b0e4e3bf4223407f8d7e401c1b0407b80f61eec03f88ba80f701ec042880a81ff05b411e80fe8f4715e467147338c1a184467246eb92263d1c43e41b788ee06da331c0211db1069611181a48a6b088c37540a1806e1ccc15487510a6214d47ec81f1005202843d1829d0532065433147a39dea3b0c14444b7805a12da107c045041d1de60518778857b0af42c147a185120a2c6f282bf065a0a8a3b5c4d50ed51e7e75e8ef88f3700940d48d950ac60a3410e85f1051219042c147978e361c443cb836e8c27184c2b2479788ea3e5c75b45358a6a00a475440a19fb207c40504789854a2482221c71d08850da60f182a706d1028600480050142018a3c2c28b0c8e162c8454781865a0cdc16d86dd0b163dea1e7cfcb05f63bb2070c00505c21e1c44784d701c2054a0fac1f5079d1dae29982e10f0201bc3b54783807e3e2a071c44705160a240a980e31dc11e0610882e109aa191c17f81528efb01cc0a0477588ea12d441741498c1e1cfa072c009000a14d414e80eb0512052407247738a6a43b23b5c44708920a2c144810701c63b9a246c66b0e520f147a38e96882714c436986ed082640142464763847612323acc3e3112e104a39fc8010a3a1cfa2b3c23d0cee1b7c0e582a50ace0a2a3a8c04105621cca3a1c0250e7319bc33587250e6b1c4c7d447338a620a3a1ecc03706860eb401580670d7e14c41ec81d88d330cc434c472f838a3f5a396c23d12711c263848c690a7631aa384c5430a7e341a383c4630a8d1c1611388ac8dff0f9c0ac801b0f911bbe776828705520332371c4071d611b76145864705120bec15f80cc85570aac14346d987221c5a362c3f3019d107620e80ce8d870e7c23f83868d6f079474246b38c1e323a07dc16d022e03ec79c46a98c22344220dc41b019d1a8e3078c108d3b2ad43068ab68d3309f427a46958a520d8a349c60f19e91a0600d8672898f131c06746718fa6150c676451f87ce006c28f46678876199a330c60f0cc119a609e82188cc3184467a46579e721a9c06c45798c1e33c21e9c97d0af1013e1e990930fe2013c42145ed8cae17b45904657847a091464e4327864e03b2328c3ed1e7505d61cb81e50e8605d2322c6031ce1083e2749091041d18e60f9900a8247048c14441919fd20e8c0c883848c570f8c45f462783d2005c0d441dd8aa2077223bc2c108ed10be00c842e8597163c16545b1805616c2106c32f0419187e2c7902c8c3b007c83741718a8a05c2030c03d00c10f3e01e83ce8c3700a448041c7806a071a01dc0390075015e01880568ae300f46dc42bd85820af2275c4250ae108262758208852312a4148460b8a9a411a18fc517063d0dee00d861a856f00643574293872e07941bd8ef880b3008c08b805884c70bbc32f4217804a088c36986ed1b2a06ac10c8217056e098c14983050dfd17f61f688768bdb08fc596447b950e1834544425784ae11ec6568479197911ee23d847d194917ae06984488bb3133c06745d7929a1f7c028883886ef0ddc55643138a1e0c4a284c5090c8d0c3e18780f68b9f14a41fc45bb89d6141406745b78e121ea43d080970f490fde27183f68b630eb473184ad00c916b6394867b0e421b2c1118ed6864f0c9c22245a987260d6e33587710e260d6a2d2c58f09a20f522d1c071007e04ea2d0c06b01bf0b2406f4593843a0f2a2c0c393080e1c5a2bfcbd10c1a2f4a2b9c74f00260f9c05c87210d163d9a2b8c03f1f010e7600a839c895701142a981d880ef081c1d7807686373a146ab8da0859f152c1d0853d0af212ac16741438716050a056c0ad063602ba0abc68b0e1602341a8815721b515be2b78b5917b6113c5f7456f8ade2d5c22b8bd88adf11442268b528ac31a74060455b8baa197a070c2f901c1156602082b1051d14be7488e4b0ae514b62c783d4877f0e441df44df89be3e620bcc3d502f20e22147c28f050d136e17880450aa617f47e184da8a5714f410f429b85363bb2293c33b1e1214dc299826704fe15fa28dc0710281144622484470a0f121427fc45f019d1386017854509bf0a74091c123050d136e84280cc897f12fc067444387220d6c2b9436b872600641b583c508ea12d41a7844b088503ee35580fa89a7128c22244c38d1a022202cd0ad00b1108621080ce897b416c11a44bb85120a1c16882a50bc912de22a829d06320a2414384e5061a048c17a85310a8611dc0db8e2703b112c6560860d157d0c6614e8e7283bb094418c81dc895f183454d44a5840206ea24fc60d153912661a4813e891f007c00d8013152111de15981ed0199083619882ad041911c62388ad5002a2e0a238c02300322a4a235c40d1145119e3068d1a88b3183461b44558552400a220c29701ed0f6e0fe83da886f01c43a84433889210c622283890a0e13a484880ce885f0e4c79d4423896212b4294836307f1100e0668531026a418c0df43f78c9a1ccc22c43eb895e18da1f4c50d019d053e29f814f1c090f961a28e6e82470c340df81bd0582048a1efc38b1b150f6e2a68fd7006e0d0c1d7802b00ce0f6675480a181423f1a1e8c3e311350f3e12581d4879b3f9c25685d31c610f263068ad884ab0cb419b8254878f0fb4113859e877f008c81f43bd8a66190c1ed43b7806215143c081bb051a077c06c8d8b0896) (q (ReplayFast.packedGroup 6 0x2e540ac8c2a84db0ba4067426188be13042234239819e034c2438448841f0bec1d541cf9f5e361c6a941a58e521cd20b7c553088a083c224413b8a960e941c341339b7a101208cc01b003a004c546410181da04cc07340f98aea3b72075c01f07da069205ac85d173502664388ecd0201024e00c870d20d1024626484be8103105c2c685a30ed203ac0408009008a010c01c814112220f5c25a81190122024c04c80b5173a2bcc00a80f8816b0fc45c18c17039e2caa04cc37f17d5024e04884170b1a020400483d707ba050402180eb01262d5c42e8bee8127024420b80810012244425a8141007203ac3b485a301262a1455881cf1525024e040803901d6007c04881190a9e105c0048911098a133402181410b1a0f5c06784fd07ba12d43b485a30bc202d402280f90132031404988bd1735024e08b826d01260fcc5a140938126115c0e78c3681f330cc59e8d39173a32dc0b682a7022e03e2048c2390122020420b80090b1a0f5c1ee832a812720ac42980930f55024611c8091082e1da407580810012153c48884c5099a16341eb80cf09fa12d405a80390b4604ec1f880c50cce073c5568b5b121d04ee08c8825082e1634040800907ae244426284cd019e08e4048854f096a168c05a80390276435c1aa838108ea1844165409181d6020402186fb082e1da40408009008604642c683d7007202445dc8a9f01320fc45db88c502dd024620b80810012010c08c8911098a13342c683d7019e0f7405a813b065605bc04890d70a8a2fd45e1845106f505be02186f28233153c20b8081001224442668043028216341eb83dd00720114075823904c211d41c0838b02de0464148861108e20d4c79d8bd887e72cec15388a086a73cec56a8c9919be045c1a94291852211c479d8ce685230a441f984e715b50fce00a81171e7633ac650835383ca38da148caa917e623145ee4261882e020400489110086050411c84b50ed2168c01c8261052224ec165c76905962adc0e78a888657007c82e42cb85960cac2288b50859703ec165832b887e3bbc39842cb88a2312a148caf918722d0c07d8bf084c3105c2c6808100120f5c1ee8141008603ac13082910696007c2b78f4a8523098420b80810012244426284cd008605042c683d7019e0f7405a80390276168c3088b0f17b22a9c86b854510f22f02136c04510ba32ea130c6110472020400481410072105c3b485a30c1a2bdc61b80fb168108e60408009028203ac0a4419d8c2223820bccb8b0c1a2e220a4c8eb021f184423440818b46163420b876901d635440ce808101321ee4814854f070a128c13084c507aa0f7427b861f04d6123c2a78385018a155c1c585c706ce15ac29f86470bde08cc82b82d1047605240878e9b0436089c0bc86ed0dce08e434786cb0eae06ac2cf8621165e0cac56c4179844e05e4456826d0fd505262ab838b0e7e052474d87130c1e0b545ce41498aae05246704261819e0ffc28283d4833b105c2a783851aa2128c2c6861f04c20d541ea86590339098620b854f070a354425180eb04c240a46f685a484c3105c2a78347052237fc075876904c20b2c2a7838507160d4c30883f286fb007c3cc834c86a70df4349835308d3183c5d84353889e183c1a98c4a86fb339c5d18c3906fa34fa1f9c3f3089b006c00f8b8287e70fcc3068ce487e70d34387868d0c1a2e843c78c3686fb115c1a9c227110909862a78417070a3544251858d07ba09841ea43158c1e2b620f5c1eb20010b2e165886d1a6d0b2e30786111a9508b611682cb19c2114467642cb889e1bf2148c61f082e153c1c28d510946151c1658261899a06720d2cff7200103ae20b854f0b1a03ac1eb83d5001213342628385058635420b1c01d00262ae209cc60d168104060f2856281d7153c20b80eb02c604040998769027604e400480b5122213140b24133859204ca09cc10102c603ac20b876902763544148863b06fa0592080c16307ba03ac20b813b0a9e16342d1804306ae38cc245848306a604e4148811907e613e427b80e70592153c1ab8e330206040424183b9034a191a109c4a50199069632d85570a9e0d5c062838b1c6a0a342e3836705a20bc426d87af019a0f941308603053a193c11d8213034a3a6c087c10f0e1d069664c8ad518be06946704213862a11342348212834b07840d24469803a06ac79886ce8427084c376868f0e223a6c55c832b1629113611082270e7e113463043158292089c0bcc8e50fd625c44b7850301260c520b1c4170276153c01c83851aa2128c14890290cb2033c27c80e7024e1242075c13b082e153c234817901d603b427e81630b37196406743539c66122c0674179882e153c2c680b51aa205e4148c54f070a0d4c14840b58a9e105c7dc858d016911a609d84170a9e16343db8fb908d202d60048141016a166a234c54f02761edc20b858d070a11a41a9817888d3153c09d87b7082e3ee46a8858d052216941ea84e908d10a462a783851f720a44278848508d11ee620b854f0b1a020404c817909e20ffa09dc005000604ea3dbc4170ed21634076816921d213e41ea41a5844636ac0d243a5874a033a04cc53b068e157a040c417074214f404c80811e411ebe713823504f617ba04cc58d082e02623d6c23d10e11ea611f8d591b411e9e0f681ef01991e961a88e470e1e) (ReplayFast.packedGroup 6 0x1a7417583d9080e11e62f08c4887b30e4c23c4293804a16ea114c54b02ed085e5fe8bfb17fe3014555823f080e0e4c14987008363118c2228ddb08ea12d46c6410192c2085c0d885750202174c46d8fdd0ab213f42ef8229188a30fc62582230e7a2d7c23183d9088a2adc23a86248453177c3068c3d177608a423e8625156a0f643318b5c87b338342318ddb0536111426581c507b21252312c79f1db5177e1a183db0a7a14ac09f85df188a312c5af82230e79177e3068bbb156a311c00b85de8ba704040bbcc290c1a309a080c1b1042e3f742ac84fd11b605bc0bb81010ba618346228c3f0d822ada2e9cc43187a1b0455a4101808a0a3c3618343005604041d1800f0ba640cc032877900d118865af860d16b905de1d081770456149e2938f5e8c3f00f41258f3281f313ac47b80f91da1085e4b082168c27101c2464511880e354c7a383c4842f236c10b8c09183e15d4625802507c6088404286190f49126e0f486d30ea6184c313441382de0dd6297836389823d2210bc413042e15d41a481b10c3e13f42a38de106ea0d8c0128511080e1d0c24d8c3a8c3f13f41ba860d0ba2310a297c48508fe033a209c375042e06c42ba84130a5d04961c881248a5f156427e80250c1a30f46138bbb072211f47278797093614bc22586d30ea6101c20483dd088e311c58986b10f35104e10b81b10aea0d242c3853909fa01141f182210f2218343698413187a3b6c55a45e18c1a311a2efc4071d31174602288988b77005c556453588fa073a288c74318811386010867689370e4423cc36d1d721c6422587251e2e111a21ac49b07890da67a3874a806b0ebc01a43638e863092185c23f1b421ba46aa8ffe859f08fc0b942939b661c64152830a84db1a8c60641b1836206462858c12820304040c88fe9007217e424285bb04d908ae8688e61059e3d1207ac34301e906c6149857509fa0d8c1b48c3f189606c43078c3883633f7462283cf03c6088c00e822b07ce16b40d88c4907860b442c58ed4832300ac01c819086d30d8c27e82931fba183461e81e3045200743c4843486c713f4149836306d211662708c3886d314f41a181af043e37846228b5f189208fc11188a70dce1b2c4468c4a86c70a4c27e861108b214f41a181af043e37843068b5d0452311c010823f086a0a9478843418a220d8a185c28b1ac20b4410d429385260bae1ba8c1e85270bac1498341181230fc60982a5004a0c2a1a0c29305d613f428582a5004a18341858c3c85d7258410bc57505d628745108c09183e30e40d78c451896009410b87110e4e3ea2175c37508b215d427e8369004a0bac1f085ad04460d021c3c1cb0ba21b6a1a0cfa50f49051e01f8147070d0a4e2ba82931812304c60f847909c2302461c81af0bc23112149c2930a1618441ba853509fa0a1c1468341184230c42ef8c36868318346138c3d07220d043cb86d28bbf078c1c885de8a6b0dd427e8369004a18341148435850e0a2c146843486d306bc22c429392c20a4c1b48c091826307c23ccc3f03c60094143828d1ae50da6149847918322ff46058c17050e10c41468bb5003a0da223cc2930aea11e427e8535181e30342f0c3e1050e0a3411180848a6b00942f08c311866078c6e785348bc30a1c1458431051a0b446d6822318760da45dc447988f2142e3068c1088f313f401285870c1a0d1461e8c370a720c8c5dd8fef06d10a4e149847909c3183c62544798c220a4a090c3e302410a4e2ba82931812307c61c802505961ce462242938aea0a4c1bac60d18390a4e14982eb07c213f43068223186e0a1c146808485d718346214293868a380a094c4e11f3100d60158375006a04a403f426b88f20a4a0d0c029040e09ac17581a101460a0226fc02d09bd1176222845d09d2071c28580ce81b31b4406c45df9efa437c4b2430783e200dc183830f03a90a4e00a81170525168e0e184810471167e7bb80cc870b35bc757417382e61c344384147828e0e12218c489008610c46ae4575985a1834617456f9aa6101c7514565803e19422b1c4010131047e0158343099a1314288811f21c514461d680ce8a0b1c746de87150e82079475786250ac9140e110801d1b5913f6604860d180d12a625684a900c907de06681f70565051e23f814689f308843d444f7847e34a2273c1890219136e6b887928883023433483c288370f9c1138ea1003a1b4c0d8868f0e4e04f6046813d078504be253812e87ab386c22043738912357428584ff08890d7e2c488b286bb163420d83d4820300bc23181d106be0e8c017835d08c61214244835f06e60de428880cf09de0402245c245047e2c8a161d0830832122c29b82c289a712a4269446d8a46149423644a38a0e17aa1aec45b073e0d741af80030bf11146228844509461122245c48b210501260248112897f183459b41db89e2076a252c02b1e5d09f613e805f0191128e22d8090891714dc584448385ee08d201ac03500d111a625084fe88a311fc2838091088d10fe113822118fd105e13b8e7e858700fc1618384880b00ac25184a10d290fce5f28aed022e2e5a1f7c02b07460d7c812836287a7089c18d43a586263d021bfc54b074214f41e9435581020c4a056c0ad01923ec41988f8486a70a9c07f432b847e177a174c3ef019d0b2e2a581ae8263174c71881308523))) (q (q (ReplayFast.packedGroup 6 0x14e40fd857b06420a640be42cb810a14fc3a582cb09320ec45908c9b0bda327433b866b0e76102c3b387290b2d0ec6042853f09320b2c33587390e522c941d88cc483430d1401c80290342003a042c69907761d2c07987890f9a021439c8bbc810b0eec3c487cd0e96152c2ab8739010a2c523e6c2cb01e6152c58d87db17851e263c49015059603cc5fb860d17e91e262a587cd05961f643c447db8aae02163cc87d501091f662ab83bb0f3202142a587d5808a05bc147847512d51f360228677034f088c36986ed034e3ab4453469985961d2c34c874b0596174436e860d0e86327a36ec60d198d1a6662a8739189917463e68ca089ff116c27f41618a5205821acc45b06b10b062a985d083ef0b040fb463385de1b72138c2710d31060e291818283f707ec31943d587aa0a22050c5430141141e22d85068ddf3834377435f87e20d7a3e9c3491bc11f461a4800e82c7007c0b146398a9a18e20abc01f02ad1a1e00c86868b0300642c0422b8a9608aa3e7c45701b51f3639c8cc88f97115c73343c387ce0f0a276cbc91586399c5b8426f84de40940c1858284df3b4c118826f0e5d060e2768183088d1f265e38ac11de62dba0fdc6371ea607ec1cc416182c2408a2d6c60d18c512a625480a307050f0e2d683c28f8f351c3068d44831b3574260818c8f8b18345f2470d8c221c322afc3450abd1f06307861117f10ea6576860f15cd051e47f83a9028d1ef637085c48f770f8c7ae47b985c21e1c037818104be0be471d420b84163402293c60d1a19099e3068ae4828f152c0a380f1098213cc189852704cd1b2e21f8ed885270a4c7d186ca8f6f19ac39483e31c223e8c7a5415b82b60fda3d7c03f1e1d1eae1a18d6a8187030c03146cb9c221c8439486cb045319ec11447a9a14e05523cfc513027116ee2dd8b3a8f37159c28947999f2213543c38e3f05c208443c282bf054619541e74793854a24ca25fc4bf1671139e015854104c2009c0c6c45b0471011e0218d5d0912132c22284e7008e43ac197818c8ceb19d46bb478f968e18345a24789969618345a447799666183459a47758c1a2b6a3b4c541043d1d5e67c80f317c51d4e56e80f315491d2e07884a388b6128a0f3c03903cd1d262318ddb0eea111239ec60d19e517e63068cdc848333543068cd283cf079c2fc80390482079a0c4c0390311071e01c873c831335742448127038e132c0c4473d8e7a281a0e3c489038d1cf62fc8241848202fa39ac8ab15ed1cc60128ce7004a1cca386c60f160d1c0666e86fd8c1a336a37dc6110c1e3532379c6110c1e34aa2ccc58b0b311aa62a780f4827304e45a145138c22183c5a8420b868a082a26bc6d10a361b4426b846989a211a422344d78da21344289878d0892111c2508f4909ae0d9c2d145138c4e144c333cc630bbf183463245138da2177c26bc6d109ae114436884d70c32189c58b86a916c9135e31384d7020a1b4226bcc5b0c4e199a1aac08105960d5222ecea50b490416040845c81c341242d28481090e1b12054c07309ae1da4038834701c20b840548d6680b7016c38a407380e6135c3b481050a2638fc1708ee502a9041603984d7068e038471f82e1001e04140aa46db803e319219fc393067d1b4631386c38d621af63518c828d63189c48b46a99dfe05fa351c60d19091a5658f860d1639199e58b891502fd198e1ee842e8ca31ccc673464f804a1af231dc2df051501ae08a8087016e01aa313c221003a3b6230cc4d11bb5184e597860d166111a6824850f08d117c63a48f4a8bc311d42258ffc82ff1bb436f817e8bbf1344223844b089211d474b8f4b08020f742d245d385de3dea2e6c6ed0da608a2189c3130c8d17163088b048b77183c5a2456f971e14d63068b908a17425403544fd8c1e1aa227ccd330c1a34c226dc0331ce912562f385a486ab40a482484d10b1e12141aa445da0921166242826286ab0e9427983550c8d10f600e83ed0f490f46682860d1a050d661ac845f06b90e5628786c48617101c74b843d1b990bee4b081e311b508a600e82211dad085e17d82a2810b021411441e3842e13f404281010a6215d40f1822906160bac0c8821f0aa211e41ca869d0056009c22d845f080e0f445af83d9804212321e8c60d16ba008474c823917750e56203822107290e1e78d849a8617007426d41e3842e13f404281010aea08a41c881e30322154423c840707a1078e1c881e304420f8c2e242b982ea064a149c02504420f8c3d2421782ee04042a98217032108a661f860d1879085e080808509fa153c114860d1892085c61f42298202021427e854f187a311c10bc22106150216114857502020214298821f0a92152c27e8177042e31245af826d8042184a10bc54d0a1615242a584fd02ee178411f821709f102160428229820215241148c490c2230d2114c54d04da15d422c8229080e08fc10b83868453152c61486111841085e314856e810b04042a585490a9a15d410b8229010a302c60f8c1b176a0a9c27c422997fa30245ff8c0517660f8c29a42178aea040410b82eb010b15242a6822908f2101c1f182210c3a02142e686191821085e08082170a9615242a685310aea2ff45fd8bff180a08fc20383e30b9a073c744821d057211d42f88e0b0892173c22e85b4842f15d4080854d0a92152c10b82930452) (ReplayFast.packedGroup 6 0x36a407642bd8e862d82119c3bb057a03b63cc81e281bf0eec095803b00de078c076878d046613ac1c582bd07c60d3438787111ac20b5411380df0cd20df216ac5cd18a90af664d8c4d16e21bfc34785cc84671e341dd81e307f608cc30282cb07c60adc0d28691044e36a44b68b770be62dea15bc29318a904ae01d803f0aa60a3c7ca80ef05520ab406684c10f0103b601d841301da13ac2a7838b01de3d2425a812b048b007c06f412b9936313436e83c281db104c01d806f000a0d8c1e780ed01de14dc1d5828b05be3dea076c29b06c605a4076812b1c29024e0498eae83f700440074091807600fc20c82e3012107767bc80aa838f007c3db4189843a0eda048c43709920244056847f074d05b600f8d8481ff2b0c7798b7081f707fc6da40ef807600fc297843281bf0f8c6c940859f3a1bfa01dc1050075011e22b82b68077011c25f8085008e03bc01d8189010a03bc2a2803b0062011c10f8123004e0a3406f844b061a03ec5778657173103ee04280ef0a8a00c401d80270246037c186829907de087c0238a0704b21aa42ba818702da183469383f30916208a077c08501de068429f854b008e0d9c07987d301f603fc3ab875317ae006437040ff81f60214077853f0a961f4c02380ff0666337207fc2a71e261b7c33b801f0df903ee077808503f6011c64b808503f614fc2a587d3008e32c412281a1158a00640798bcd0d52137c2ba8b7305aa01b407d8713080211d41c040ef81fe03bc02382bd17cd03be07f81c70382021402380ef19ba08f41778de505a212ec0ee8dca866734a425d86e103bb0a740ee40ff808e03fc2a784310f8a071c0e080ff0a9e10c41778de505a2108207fc1c7008e0af43548575030e1f140b682a70382096411e80ff08ea11142ca862311f50af615e808483bb008c5cc41c7838e0ccc0428047196a01140ee8352838f0ccc02381c719690cce0238333010a0bbc0258353808a0cd622a83b88667011c0e3804a810b021402384510c4e37d40238c7a848f3fd41a74085820a011c0428627163231742a78431177e091c6288431177e1e640f18c7b13120d4c36f8475125610cc01c8aba848f1e640f1854f066506263e28be6810b011c042862718ee3174023848902de31440798c73088a112c58c824702e62aec3cc8189030e2d9c6db80230f2502163cc804703c6189c63b8b1918f62efc19a8c51054e021449943358aa60cce04287d482cb0fac2bd409b89e60c4a042c01f003a317203cccb5009718346594047896e012c0238545140d012e0428011096e011c01d854509be009c09183cd05320c342f283330a520fbc0b282a7066a102c6cf82470dbe1a5c393809b00f2012a19ac01b06690fbe2a98045051e066415687a68667006c2ee416580360cca023c4b7010a004402383ef02ca046225bc0850e8e012400d801f02f1041e083828a8093137c0248045014212da30dc0a10c35041e0838150836f3ddc26f829d06c614c42a182ef050e05a40db841108ee13947138fd705651d1e04281630f1a34741dd821100e9128e00f84a28c43008c310412b8256037c39dc2871e460a22251cb87002a2b5a19ac01315310cce0098a8e82cb0d8c19984631bb61114193816508fe43a419a8dea87df0eec25183ee8e5b006c5c546eb8dd600940118b6e8dd731940108b8a8dbb0074626464f95b63bcc5c546498c9e3d6a319c01f00262b0a2f2c545043e006c0098a828bbb004c54545678026007c56d45298026006c54e4459958200545b742bd89123e4422c420f8a8a087a042c085057a083c294860d0dc22d3a15ec2bd041e0d142a787d320ee15142b3860d16961ce45984567841e0af41a2854f20ee1f4c2a28b490e722cba0dbc29d005a06dc14345298dc22d32239c6df0dda242222cc1870912010c19180471aba043422284df0982129c2394421854e1792186c34500720e8c3b28fc5001d012626f829d1f3200b41918287061a165a01dc32300861224018803b0092009a1b9c7471dee1cb217ec1bd05fa06fa15ec6270d2a083e2b3808483232f1c3068bc4827714a4292847f027502160428191038f11640b740bf85520ab4377820f019902160c880450aa60a3c15482ad02de11fc04283450b16378405f83b90a8e192415e833705b618cc26081c706e50af60228553051e0aa4156816f08fe033415185dd0c020934144842103b2060c81282bc8c93154c1a28de1008a0a3c15482ad02de11fc14d8363019a10842ee43b99dd2167a1b9c3b906e517b6066824d0e5d17463068bda8b5f18345c541918f6e0644023857f99420b2e3068c9e832306442f6857e8323153c2e387b7032216447ee82cb0763183465041918afe1a643db854f068a37841778de505a20ec40c886eb054a0a1c14685af0c921b7430685d10a8a316236ecc9f0a8a315a2f6c6a90bda0642354cf91211638fa34ccb270c1a2ca22f6c5ed0c1a2ca44648ccc8bdb2c9c4648cca8b5f1b7466443b18f323e446ff83b08703111445883808b2f1044159437384d240cc23f84208093087c22d83730091141e3a783e7200202547b340bf8fa602fc28380f0808f1224191803b1f22087c02342cb993e332c3548cc683cf0d8c0f38d1c810b02140fd82ca8aaf3e441d8c4d505c20f3c3c241fb8a7e152c1a281f30b5e011431c81d908aa)) (q (ReplayFast.packedGroup 6 0x3dea123c5870892086e223831303f713cc31741e780e235d20f0c015036d072e00d830a836f12743bb871683433fec3df418d80e210744884183802603ba0b9c23f039505be16e8284828f103438b413b847e07aa098c5d30d8504ae0048140820b116c2f54103888e178422440ff81fe37da079c39701e503fe26b80d881f3183462c40f38ac60db2078c39106b503be1cb877081db1cac62940d983f6316206bc049034d018603080f881630fb411e822701d622b42ae8dd2807f0f8c2a9803e814f102c30e40a38cd619dc00087290dda1a2c283409180560e8c01c803b068a09a4819850d080a003c24880a701463ef40818764809705643e740498e4e1d3a023c5f30e0900fe3ac879103be1bb43b184aa807700ec0238489088a0634225810501e63afc01f87010092189c6fb80910096348457784f702e5012e01d804709123afc0798105088a112c01f818d0e0201243138df70122183468f8d27059e2bb2024c0470912041401f816f00f100fe01f8047091211142258449096a05b201fc03b008e1224222818d089212d4079803f1d7e0c8c024804b0122137c2da84d3094e0e0c0888401054a0f143918d5501621834061cceb1d5e2b6a058cad919d21adc67840918076011c2448445031a0c8c01f83450052003c26f81308097011c244816f088a06342bf40498c4e199a023c74b009200ec01f854b086611d41aa80470096030c0488cdd15de2f9c5cc87cb1a55024602480b1007600fc023854b06aa10cc23a804b01860d1409d853f07ca03fc06b85670f6e159c5c58adb01de024477182a50aee1bb41458cef05a21efa06bc0ed16fe32d44978cce8163030c025804906aa011c05880d719ba2bbc63d8be717320784695829508ae036206bc0470096086a058c0c3009600ec01f80490a9610cc23a8355008e02c465a80d704c502c601d803f0186012c02380490a9610cc23a80b101db328407780d7854a0a3a061c03b007e01242a58147086502463708cf28097012401d803f0a960dd42194049808e00ec02580910ace012406180d70a361edc5778d2117ce34ac3448b9881af159c5ee8ceb17162b6c37081e51d8a33cc34283df09d5030e02580910076011c082818301e10246061804b808e068409580d70096189c6448bc716de2b043448c92809704ac01d803f009610640488415048e0ffc161404b808e04ac2b3804b0341035e09581a1008e035c07681b681af04ac0d08047007600fc0f380d70aa605bc1478475054a1f24149826395de2f9c7798b9883cf06840238413036d04ae01d851b008e04ac0f387a105a2098c63d8d2b081e2e62131c1e7008e086e05881a08097189c02541e7808e068409581b7008e189c0f386db0dc232420dbc03b18b20a4c28d8cb48343011c3138c6481e332846618cb50c562b3a077c64f17b9035e3758ca1198631645bf8bd3114a2b3a058c6eb0f6d012e3db8c7a808f012c06b80ef0162012c024801f008e041407881a1154a2f845aa80b317c9068615386770dbe183468f8eaf15d9011e058804b008e00ec01f834506aa068429f84df0a9610cc23a813b0a7203fc0db803b007e007c3dd40df82b20e72023c0df008d06de5e68b73158a1f2c65940f1838e02c2023c0ef016200ec0258105030606dc0e38cb3195e2dcc0238ac481df012c061c61b018502c602580b101af00ec01f854b0866121429f8a0704c502c607780b101ae012c08280df01e22f5c66c8ad303ca19d2058c0ef007600fc02580df01e206dc10d8449096a16d426980b10705086e02580df036e03bc06b84750ba20a9c0bc8ef3079106de01681b681df035c0e0804b018700ec01f80290fa21e0c0db80c301de1114098c5b509a612a2077c0290a62048c14b8f7700760de473b82ef0199030e01d80290f0600fc1a281b71eee10cc0778dff08fe13041e781310f0a0b7c2cb8287052e03340ff80c281ff14fc22a81f31ee215c431b857b049e033414c832081af012c06b803b020a060c64b40d781ae037e3b58a070d51035e02580df007603c40c18bc918162b0c33586770ce619bc39486ed0d4e1a3410d8c9b0a86137c5b8811702b2035c06a844b051a11141438475054a03fa10dc3e7044e11020c1cf7708aa383406685530ae103c600881b7091d037e025861b0595012e06f803b007e09bc2a584330a5e12140c181c100960d141b180f10f42192422582d104c61094275813f0b160e2c2b5821b20e1091e01d803f067211847a480ad09de00141934183809609bc01d803f0a9610cc2978183090a11d41a284c106c603c43c287810c92112c16882df056e13b4131842509d604fc2c5838b0ad617bc10dc23b048e086a15bc54b007e0a3c15481f7019a092c255426f820a09bc02585ad0c1a31e455f862b190d09be025851d0c1a2b64119c0170a0103b601d841920fd012e02580ed01be0244313860d003e164437087b718ee207c2af4091812200ea076c0df020a189c076860d18f2007c39c40ed803e1edc63a40df8c4e16b2025c03b0096051c290404b8076037c025809180e21624048404b81be03b402580df01da0b2c14981fb8c1a315a076c03b007e154c0b7828f00c23e5430480ef090a0ab413740df8076037c095851b0095037e01d803f068a0eec09580df09b607ec11983e3056e06941138691057a) (ReplayFast.packedGroup 6 0x34cc14e829b1f320f84143878705be0a94049812715f108660168d2d053a3e64113815705a21b9c10c4313872236fa186c60f11950c2e03087330d26018432842e3872201d428286290a310b763888727059d0b562c7850f0749039626f829d05de03941438e2d1e4d08f611e8d7880eb006403a8eae859f007c1f18fa6858f11cc38d87270a210b0600f80f0857701c420f83bc856f3e6416f829d0f0e0a1c14d8127805a049c70a42b583ca0e6c3434099960e02646a642a7803e055c000426f826a06ea052c019067d026600c890280c30704313826f043e1514295803b08c611146ed80ff096a14c423a8061014a0a3c25882a7056a183404c8c86856b0264644428f9bb6132c1b184630c3200bc1a040999df20e5c38a87190e3a1d043928dbd1d2a0262142c02f08ca435a0c6c523031909ce11f893484df189c09486c2831b14940c641438a8a101c239871b0e4e0db40a18fae842704d4109405b8172016c6fe4101805e040201ac545040e00d2093c1270b2d09a6015830c84bb00ec832425b803e1b72119c5510bd9079e1a381e6842b314c00ec01d009907461b185a2836f00943d2407380e61a520c7d0011bae0f1a039c0730d8504060c782bb019d01ce15e80730776013407f4073809a01cc03680fe80e701cc62840759b7a03d2039c0d900db1024142404d809a189c34a404d8da2189c09885510ab2189c0c88627057a01b43138073009a37da039c7990aa2156403686270776102403a81b7091a11d423e81d108b101b631386950da201b431382bc80db1ac4313806d18be04c42a8855900e6071462e4073977a319423e81b7026101b6313806d026215442ac819080db189c039806d003e04c42a887d3038a31ec33580f50c1a2042036c799026215441dd8101003e1024335806d0db21c7410a823b1d62182c64442158e3a09bc7588ac080e7189c3588c8508fa01cc600801f0ee2244c1c98391054a2af42f18c7c80e7189c3588c8508fa01cc1348c7083eb00ec3bc4075869201d20e7c60d1a4506de01d882f096a06da03ac0751b6107162a88559007613440dbc65920c906ae01d8cd4834f15442ac419f8cee0a1c369828d0625061620481b6829b383414d828f055217b2088c6510e661a4a07ec4fd07a103d6389844281af10242b940bf8f2e126a048c39719b10186299821e809b00fc2688359205101260c0814c807f15443e9401d807a01242a9819f003a01347ee88cb00c21a8c01f886e80c301242a9819f003a01344658fdd007a320c01f8ce4809b007402485531fba01343308917007a00fa00ec01d0092154c0cf803d0122018405f8d15007e338205fc061012200740248553033e232c160865080c30244024806106150246024804d017e00f400e8091007e2092048c049017e0074026861105821a4a026c0490aa6067c379401d8092018402680f50aa6067c048811101fa007457980170d95007611180490aa6067c0488061007a00740d38ecf0d1e06145788af507ce035c0458047080202dc11d8883056906160248553033e024401e801d04463b3c27c8edf0d9e3584453823b09563de424b840101ad044607e804d009201842a9819f1a2a345c0488ae701ea344c2f9825b1dbe0e2c36690330ec210042e540fd8d7a013602480bf0aa601840cf809101ea18440248553033e156407e804d04662c02026c0490aa6067c01e832101ae0404200804c81fb18446908d250d822bba07ac55305aa0e843d7837f0a7a181c12e40bf8092018415b86b28093029402486b107a204442a880f520be3b4415682530d7a077c01e8273017e339c6998d3f07220e1c57c85ed05363bb45d1828d08ae1a7a05fc1110aa21564476847d01ea1af4398860d1a62192c67240a58c4e04c2024c0490d623b4435e81df087e00747ab40498d620f443588131014a34f469c80bf0092346a05fc2230ede004476c40a58d6204c405280bf08fa183468c8d3b1a6e0f9c0e740bf88fa02fc07e860d0e6634dc1928d3081fb11f405f811d087e183457b86251a6102963588131014a03f45f58bdf17da012620380490b9903f67648e7305a20a3428140a58d6204c405f80fd11da38347648e7305b6029430687331a7634dc57b82dd1a6103f63b78011017e047421f802f01fa3b2473982d105b60a341518313058e1b3c7178d610476085207ec2cf17d902fe01e8e0d0a9a0b5405f8559051e1bbc2c782a505520a34066829b11da03f430688eb0e6634dc270875e81fb10fc1ed8119035603f436982e309c22e7a088c5510ab2162c768905f1c1a0b542ff853b03ee1bbc32a82f70b790296158803d03ea071406681d5059238f40888185014a142a05fc03d0a9a0b5405f828e81af007406b4321803a0f9c0d387270b4d0636266818c862708840d5430b856e320217ac55101e909f617a84e4822f09f43b740fd97262b9c5ef8d1b022e11f407e42e38e3613843718ba285bb0e4412d42cf97d62fa41678aa685ab153430f416582ca15f213ec55100e2107c129827c859f0e5c12d42cb87220e4c574427d807a02bc13e81d88587150c09a85be82cf059c22342bd80760a9e1538c6e856f171c09842a78c1a31b2026c0450aa60ad40268794852b0f8c6df4285826610d438e836884df1c74394871306d509a61f18d88835f15340d742639c1a)))) (q (q (q (ReplayFast.packedGroup 6 0x19bc394868d0279049e018854502460a5c14c802708b6117c09382391fcd049e01980310a8a049c0ff80cf0cba0332090c0310a8a009c2258123051a030a081cb970187055c340409181222b4a035c03b00d605dc035803b0692011c1758621038e15d428d84d12052412408182b70bd211d4812852d080210b41b8813f0e3a04cc588406b80760d24023806b0482030c66987b719f6134481482b70896409448586e10a5a342c68785e71bfd03560d286910dfd030e023803b00d6030c2b780470076090406a81aa81b7183467e40d588ae00a401d868112161a9c025828d0246150c293406b81860d2402380d5054e048403580db06b22e5c09f821a81b7011c1f180db0fae2e9206dc0290692011c29f813f058e2eb2035c047054e0d54335867307221c74353806b01b611d41b884010f6e060c68f41218186035402382a7171219ac34083330e3a1a9c06d847506e210040908cdb030713442d29025056d048602382a7171219bc34683550716068c03686ff0ce2060a035cb63040e0f2c146806a81ab030c0148121048a0b3c06a87b7008e086c190c60d1731086e268858f04364122167c12100520d24023813f01aa1edc16784d1020618345d342cf869204fc1608b94848b048412286e10e7909160618121008e091419185f8848b011c12285ae84cf033409a80fa848b01b41aa866f07161a3437f81830a86183467741839eee00a409182970c2639dc0a2c65b0199048600f80470c1a1cb206ac1a30cd6217434082c10e3a0f741f683e30d4e1ae402580db051a11d4144812306e20b4429987ef080240240a2406b843a056434083550cde1a9c1c5868d00d6035207ac68106a6060a061c0c301ea00ec0bb40f5808e123c06182eb0d3a0e4c07a84750a321c54385834f069a112c1f190290ae903d62249049096a09142ba40c3808e123c01d80f5018604841908b8f1dde19dc39487130dbe099c01d8d09059e1eb467d851b1665099e370803b069204fc687412181ea030c023848f0076099c29a803b0346115c37086730d5e1a9c195890b0242012c384832719ed0cae33986a708ae00ec1a4853f027e04840258cf9064f0a3419542678076099a07ac047091e0c9c19f85a901e90d665d28b9709a2040a1aac6730ee20d4e353847501b503d61a4866b06a604fc07a8afc86a71b84581433f864e011c2478ad917120d2433986a7066604fc06d8475030633a2199c6e119e10c9e023848f064e16a419943398c1a2eba199c047093e19ac22b86e10ce60d6c07a86a70666242c6ce812115f60a34165854306550cce1a4853f027e3674090828d15d60cae0758122864f011c2d78775008e123c33586730e3a1a9c19380db08ea0cac1b740db82b21114224844b096a036c3a68dc286570e5c3068cea864f1b841a4813f0e790c8e2689049056e11d4812845c827f14fc09f432180762b8a18dc9771f41037e60a8bd515a2037c5c0430d8b1a3e4a185c2351eda06ea174c2af0c7506ae30681aa82cf43cc0b342e380763f2215dc4470bd2097215bce4908910a9e00f801b1711090600f801b170108fe0148207097a0f2a11ec22707ce0caa10ccd1b1a722e8c37f8c3883cf0d9435f83ad05d105ce03b8172832f081c1e58b63075e3c7474585a0830300cc03780ab03021b9208ac1150cf105ce014820707960ebc82d8e8100cd04561ee8da881df1c4c1df405d8cee1b7c00086831a0a2d0c6998ba303ca0e5c07788731d5e017423a811517e1050618f8150822b0a9408a8f3680a708fc02940eb800a0502029c22701d617f4029831a82af1a9c6ce41278376416c7408062824b340457a83b31a6903960938e14814b2cec0928b4280eb340c57b8bef1a7e3b046984047838201d4023904901ca0502023c02d00ea0a7414380a9053638542088173005a137c2a1853f00ea0a7425d80a506163e6416885bb008e183c59e83ed02ad011e5998b4901020fb411e80471699029626f80751f320a7405284bb0f3e199415d81e70c1e065c57a41e7832e2c0a0b9c66503ce049e5d484e4814b0c2c01684df0a7e01d414e8287054a3e642998241097616ec03882bb014a1b7c0b98d450c1e34ba03ac21900ea137c2a1802d03820a7414d8f9904220a1c70a82d1024e0adc01d8add15c239647b28e92824f137c0938219053a0a1c152802d0482071c15342b58d6a144a10cc12709be00b414e8f99050e1e1c16882a50432090419084df07c600b414e8f9905a21e1c2a181c1056e0ad4307886115690ad65798157844e1efc0ab86e684833abc15a86de843314fc2a181a304820f8c10c860f1a82205c25c8e928483217c689412780ea018418580c38076090203ac30d0186071c061830d09be070415380750c1a0b8c14e829b04220bbc5768127050d01d606184df061a0a9c0e0829d053608441778287054a01d40938aee854f00b40d187ef044e0fb414e82a681870c3403084df06463e64168829d050e0bbc108829b034619c429f8ce90382030c3df81270dd205d456c43238c1a030e26f854300c233bc03084df0a7e0c3414d82ef053a0a1c10882a51f320b440e081270186355c3df430d86420c3418584df06460f8c3eb43238a7e150c0d18d311a820a7400f88630f0e205a190c30d1a321844695430d8616137c29f85430382183c306830d1a72) (ReplayFast.packedGroup 6 0xffa03ec1e70126014c2a280a9008e08640ba828d021e00c42a283730c22183c2898c4b00fa00cc061844b023d08660498047021e079c049813b00a6020427e8053006215141b983470c221c3430785131a9201c41358d750f81079e0238093028b006c087409380a61514018813b015201ac0238093020e05d4146865903ce112c08ac8db018623aa083c081008e0f4446d88eb0002041c1b9868b044e045409c41079a5a34e40bb8af28127006c4754053820e014c29f80470276024c5b182030532051429b80b104321bca0a1c60f054d024e08386f3012608f4083409380a6041c09d8093002200140188143008e1ee43cd414380d6011c0e080fb0de61b8410d87a281f73ddc71f878705c21ea414b831705650266356828a8127041c37980530276041c29f809301f619dc239860f0c22026467840fb8a7e011c25180fb08e5024e02981070276065c0a1809302e705cc37d41438a9608ac09f86068127011c09d8093028613f2049c093021d072e00a870c81f703ec087419d85a20a0c18d410780a6041c5b18299027614fc10181450a6e02c40ce4145805214fc09f823e820f014c09d806b008e041c0088031119623ac0e58734820f067402981971eee04ec0588537027e03341748106827f14fc10081bb04f60592083c04700d6090471f82a51eee014c09d80b10a7e07042cb8e0f020d04ee09f8007032e3ddc0a285490a7e0804322860307d615f2099c47105722b52029c06b00a60602058ce3f05c23e6a029c053008e04cc09d80b104371844307810f18961a6c6a540b1843600a42a28773016104ee029813b0265086e023813b021e06d6308860f0e1a23146a4413b8a8a1982099c05300d6011c10d813b0052011c035854508de38fc3c38773054a06d432883fb07c61134099822d09ba089c35a413386a225a4389822702662cf210dc06b008e23ac023806b00a6151439a86510346086c116845707c222fc3d8421b808e01ac02985450ca211c40d1821b1ad21ed210dc60d1ad234e20e5ceef0dc21c4c69a8d3b1ed2338a0c0c6f3119503ee771870c80a7011c07d8053021d05d601481bf037a105c144405380a61e1c00d817481f7014c03587870301024e00a85c480a7024c3798053047a024a029c0fb0126014c3798029008e086c0e5810e84370d1410d8d8f0163184430785131a92352c0588cf48397184427e860f0396353207dc09301f61bcc11ec04704331844307810f1896147c6a540fb85320a5c0498053008e070471f82a50cb6033415980fb0f7207fe10e82b48127024c0cec06b0303011c09dc8eb0036232c09d860d1a6e021461b413b80363e7410c409380d6232c09d806b00a6024c3068d311a6e08f469d40939c7e0a9414b829900d6024c2418db503be34e41e98d3c812700a402381ff01f608747138e810302024a09dce3f054a01ac02982970532011c0e0865b019a0acc07d87b9043a1ad409c41079cd606ea029c053020e04ec0ce81e5808e043a0cec01502eb000434586110c1e34ac62586ff1a9504ee3868052820f011c0358053020e0ea414b8e3f054a04ec0ce86f4827738fc0e0865b05661ee409d810e820f014c0838175008e38fc152819d00261b84486419d802a3f9437081e51bb905d60238e3f00a60a5c0e0865b05661ee43cd813d808e047209dc0150f35041e0298107008e04ec54b8a95047a2a6209dc01b0f79041e71f8297008e070432d82b30f7201ac083867702fe11ea083c047016b006c0ce852880b7240c469405380b6281c035804700a634545c9813b1a2d014e035805b140e0914023805304ce0f8c31580b51a61014e035805b140e091402980470482041c09e8c30820f01ac083413d986608f461a4107827a05cc69a405380a6016a049c2731e21014e71f82a5140e01ac02381c10482091408380531a32344c5c9817519ad014e13383e3012634b40298d2e820f0b8471f8a07068a0a5c14c80310342060c6c7830b06620acc35680430a6e10ac1ab8389073e131c083426799be338411e8ce2848b2bcc5738af1047a2bd202ec4f9008e23ac00a837300b905d622b838480b7011c03582410e6a232c1e884f903ca0e5c02d805d832605d402e42418026006c549421b9cda3c9427883fc840b0d1c84340d181a20d8208ec6110a5101fe01c80290a8a0e8c08e8f2500fe16c42568ef1018d080e14b8202832f14fc14b82050379062679c81931f421a9c342818882e700c42a28902806b151401a81730066065a0d5c0310a8a0bf417c8182834311b473d8364830741ac836836480d7011c035812180da038e1708fb509aa3e44071906b0241055e2a18266824301bc0834103896a366a036c29905b101ae03580310a8a01b4091828d004e112c01d8047020601b401d81210c1a30a2090c03b00da01ac018854502460a34013844b008e030c29a4103984e030c5c7406d820601ac018854508d201b42ba82c708f1040e0ab806a80db01ac018854508d2048c14680270896011c03681030242050c0ab8bac82ef005415c406d80d600ec0e0806d1fba049c2aa815780621514013845b08be166a093c0310a8a048c14b829905de084a036c06b024211a4023832100da00c4090804702860ce2036c469008e04841908121008e01b43068b0d024e2eac54e8529027b0f9c1138fe30342)) (q (ReplayFast.packedGroup 6 0x2b2207fd0292092128423a844b0a360204041873f197e14fc039837b03a22de207ac44b093203d40418cbe81eb1f4c24a86590d8903ce29b8531131903be3088ace81d323bc069c60f00d1031e2a886d10002024c2a8860f0167183465e40a5995a1834655409f8c1a2dfa049cccf0c2232ea042c4d10076112481484a1038501d61a484da80d706c41368b7c80d3184466740638c4e012c000803b0d85012e015851d0056012c00081c100af071c07f402b8056014e000862700e500ae313802b00970004361402b8002135c01586270002199a015c0010382012c0f180530c4e03fc000862700c200cc015805700d618346368b6d00c60d540428fe5071601a4645406b800201843138057006600ac6378b6f00c60d540428fe507163234034c1df00d203a427383cc80af01ac306805680d7006c5b7406380021eac019802b00c20a9414382370546385c164806300d2027c2698f2b01a617ac287825c80af006c5b640538002012c0f180610c4e04c42cc80530232015c000860d18da2db40bb8c8680af31bc5b780f51911014e31380010961012e0008798808f36a47818d9c80730b340dc401580363e7a003c5871fe500060038053014a01d40008015020e011c2a18203005208147bb8fc102ae0cc416f828b054a00e40ff83ca807307042aa81430072031a000c04700d6001c054807500a61134052805701262d8c14680010dc21a8469d8b9f009630d2049c06b000e014c00a8075020e0294023844d00ae161c33b86e10dbe34ec5cf8d2f17da217407783dd1a7a420c4c48b3e80eb011c03a8053091e0294049407580ea014c0528047091e005403580470cd61b843898af51a762e7c381820b01e501d60238053014a123c03a805300ad029600380530166045400a8543040600a402380a51eee3f040ab82df05160a940a186770dbe3c4c28940a580d6011c226806b01020f440c98d630cee1b7c00a8543068e0c3400a81070a86080c014806b1eee3f040ab82df05160a9478980a5161d0456029806b022102ce08a800700a602cc00a858705d2043c7bb812507ba011c2478543068e0c34040806b023e0472092c0cd0c020b0a08fc66b0e260cf479d86c719fd04766738cdf0266334208ac2ef022902ce02380150a860d1c18680b2822b070408a82891ee60a2a08ac053008e123c00a85431eee045414b828708ee067208ac587019a04d4300811c820f150c10182e91eee055a003c007002a150c1018f77020d031e73580c70dc9041e177815680ff3a2c372405b880e1cda003c053008e123c003809300b501d6370857880b7014c023848f000e01ac03f405780d61b846714007802a014c023805b000e15dc05980150a86157c003857700d6011c083807500ae119a083cf7705d2041c087c2970555041e2c38543019a04d43008e411c16194c1fc405b802a150c02d81971eee196c109405b80b6014c08a40b3820e043a02dc05300d6011c02d8cd71a362b9c68c8d1301662e4a02dc06b002a150c2af8053008e015e24788eb0ca219ac1f1871310ba0cf46984053802a150c03580470062014c1f880d100ba194c177813506bd014e029805700b6011c0a2817280b7016c00a400f8062150c70e83430086003c0a5811b0219015e02b8053012604f4029405780a600c402e813d002a3ddc02b828b054a3f940ef80bb0cb604d202bc58705be033409a8057023b18fc72040fb85c23ddc12f806f01f5014e00a8fdd00620d0c2c3854300d6011c0e08053023a01dc10185551cda3c941d1803907ba0fd4225846d200e12b40328ef1016e100c06382df1b1e136432385b909f60a3446d88eb1b3a006c0ac84c30d490476029804700d6090403fc6e111a5014e00a805b00a501f62a1820302ae04d416d82990caa0c0202dc54304063ddc32d815680a701ac00a85430abe0f44018805d00d6011c120805305d2016a02ec29708220a1a02dcf77002a161c066813500ae02ec72081df0c7e35fc7f2405380d600541a185770a86157c03a806b002a150c2af83430aee00c4306805d15f100560238015021e005403e8093002a016c09c401580d6011c475806b00a6016c00a802900fe3f0408f407f8046194200ac07f008e043c03f805b00fa0054049407f80fe016c03e806b008e23ac035804708e2047429f8124823b014c2c783e500d6011c238812480ff01f403f805b008e123c049c6110c1e1b846a6407f80fa016c035804708e2024a02dc07d00a601ac02381c10a8a365c02d803500fe155202dc05b00fa011c08e817280b701f40358047048200c42a2805a81df008c680866b01dd005601180150629049637080f281270004370870b012503ce6978d3b19c622d457a4093824a338a03ec07d012603cc023810f0052014c7e0879b0273008c33040f3812601f4014805300d6011c07988eb1f82008c08fc67702fe04e2079c06b0ca1024e049853100fa04ec02980810b1e01ac023811508e21cd41e884f90cd6064c38e87551aaa03ca049c093008e043c08f80290126014c00d83731f82144a08fc093027601f408ac1e5020f184430781b519e9024e029807d015201ac023844d012605d41468115045a23ac0e08227000207ac34588db1b520f741f686791e79024e023807d00d611340298d970276163c0548107000a179c48883d7098a) (ReplayFast.packedGroup 6 0x1d600480b08047008c0b940718b0a0492037c00f0e3d019e2c7812a80c300242ab405b811e01ca02cc39301720162024c8f1208a2012009c2150076313a007c03d00990036307801280171834656400980160d0c7ee80090aa23834354801d00620452005c063001608441708f99003a03a2005c7871c7e0afc00585430b0e0a8c17b82f9065a003c00e846f05c200342d5805b00de0124159405b80a60a045ba807a801b161c007800b0a86007400687871c7e0afc151821705ee0cb405485830b9e082415983ab0f720954033400b8b0e1e1c71f82bf0152002c00682170c5a010e82185c28017161c007846f1eee1e1c71f82bf05c2010c02d800b029e38340ae8fb30c6a055c249865305fe08941da81410966176202dc0430002161c00780a900f200645ba811901f604cc34c860f1932029c65c40438b0e003c0008ec701d100362c3800f0f0e38fc15f82e10c8e0bbc32986550546150c0b5800c806b0ed4259400d85c2054c0a8800d0a2e00be099865e801f0b8426a811d0c8d00262a08009043e04843cc40099fba15041a187871c7e0afc170858702660eac329800f005e155408084cf05de050418f850f05660374086800902a900be007802f0b0e1e1c71f82e10a820d0c09983ab0ca60afc142805b019e0bbc0a0831f0a1e0acc06e80430219003e3c38e3f057e161c1708fdd0a820d0c09983ab0caa018432980a9054600c4038818301f616e40a0825905da016c0dd811b084600d42a5800f04d2083423b40358d3200c42a0855502c200d42b48201042603bc06482af062e095c2db880f00a22642030c00100c20a8a038c0d106ca13a479f406b8002034a00bcb7f0c1a005a008c0110d321d2404f80128023004400dc46900f1004634c8409002215141ec807280231a64204801b0022123200dc69900360612034c2c50af5019e2c580c70bdd016e70e85d8804b183400cc093002f004c64f801900462df400b8c57004a137a00cc0250032332c02d84991981016e01d8cab002603c464f4025804a00ec6558013193e005c62b853f01e23302012c013003e327a010c3e30fc5004e00b8c57068600c40108cc7004a3044049803b08d232ac03c805b159a004c3bf80d70d31004e033805b159a004c049846900f200946088021198e005c62b8bd100fe2df40d5818901460b447c3869880cf024c23480790042331c1f3805b159a004c081405b812611a403c803b1956009460884a50d32008466383e71b1211d47c84025804a01e42348092804b024c00b8c57041e2df42a28021198e00c40918027051a112c0c94021802e315c01885450686006466585851f9e031c1078b7d0246009c7bb828d0896038c0ba401781a632ec2808017004200945be8769193d005e663822301a632ec00b807908d240a464f844b0879005e3a18c9f0446005c76c8acd00420a3c5be40198126006462b805b0a3a327a02dc03b1956006462b846900d601e200cc1771956016c03c8077193e0064566806919761344033869900e201d4815891116fa0f7420080230be1019e02d807900d232ec3be8c1109a200640bb8cab0b1e01dc64f85c7011e019c5e88083209240a404d82d480cf05dc655805b00f21df46088077193e11ac04e802305a23e645be401982ee32ac02d807900ee327c00c869900e2024c3318310803305dc6558077193e0e4c00c814680b701dc64f8067159a022c02d817c811701dc1f18c9e80cf01dc64f83e302ee32ac2038129006600a403b8c9f07821c8434583131982081c1e5821d003e022c05b806707160a52094c17d02522b3434c840b00ee327c00f83e31fa60c242c98cc0825301dc64f81770b0232aa03bc17d02fe2b341b380310a8a171c0948b7d00d232ec23481230d52009c03c828d1822112c03b8cc70327089c1f3804680ef001c03b855482ff024c018854508d2087c03c8b7d080e07820beccab02ef00ec0494175818630420b9c44f204105860b08ca3081632a20b0c40d081232c208cc34906860d1408c413f8a9a14fc09f816504ea06ca0a5c455055a065413c80cc8273028409c414588aa0ac47398307051503fe022855303e618e407f8f70828717ec022855320fe10ac29283e920e904f6020879e81ff05f40b240f7805a150c14f813501fe06ea00bc017202901fe0188e4302c20ff201bc12308aa00dc74781f11c5e0c3c1ea403788aa07c401b81391d1e0a7403f40e185be0b6c3d34083a092121c2c780530076164407080830859010609e81f4807338347bb87a708aa01043a88e731d920c641588e2f01ee0c1c01c413d8286098c09e4143828604f4026858b029e0b043c74143827a013401f85450c2504f60298698827307c45854117822e013208ac54308aa1b5c08a826e8227150c26f410b8a8606f40df822f0f4d03d611c848101e900e608581131f560b2401c410f85d2043c09a4133818e378207fc54301fd04ae28d814f0099047e22a802d053a0392077c0ef158d047622381fb089101ee03d87b312d10466237849316ea095c3ce411583da04d43d38655206104161748ec91ce60bc43d3400b9c1a0cd4005892281ff1e9c09a82a081eb0414222408386960d1c095902901d6146c82484d1089611d425080f50a6203fc2bb83950b4a0d746a786530c8e176c2c18e8b05e60c7413b80670106))) (q (q (ReplayFast.packedGroup 6 0x540188545024600540188545001e0064146821f004e112c00b80610186004a00ac00f0136003c003800b038e326a005c00f00320ec40078019001e00ec012800a801f01842e98015009a094c768800f00ae0ab42a88559011e0aa400383491bc201240a68363053600ac0ee81f702d2001438380e68093174c1a485511bc200540268253022e015c1548559009214f402f80050cb20974260864305120a8c19b806f09fe0d02024c5d3069215446f08015009a3b440ef8117001e156400385471e6a07f42b686ef02c610041468049057612d46b981910cd6373438e8eb118f501266b982bc802b00542e985510ab2015c15682a9051201040b886430575010609c811f005a09f200ac5d3038a174c2a88057055a0aa414c80cd049a156423b8ed100823ba403d803b04660a7409780071f960a0c146808f054a0d246f0858b0a8a14243238fbf085212d42f78949091e0124027805b0896111423a837712262a8c00a8aa0809f16dc024804f00aa01442eb80970f85016e247803b00b612bc061837680b72bfc0538ada80af174c82f8287046e013414b8e0d0097417c02685510f4e18c40664043800e00fe3068cc88073000400c4025802a007c1f68025044e00fc01c83510d921c3c2fb85f50d1a35847b3808d20021efc78f82e50b92090c16b819b0ac21be201fc063044e00941f68015003e00e41a886c90e1e1a346b08f67011a40043df826505ca0c1416b86f70de2170412484391e3e02547ea80ca8073089c1f6801f0c2a114c22b818f078e1d6c3ae868f0cf602343df82e5060a19fc0af402587da005400f822712160094046868f0eb60f1c27186ed20021efc18282e7017a1932012c01f004a0f1c33b875a804b1594194878b0b8219f41f6842f003e0e341c880251f3a3d9a012cdc1044e400413280c10cee3c7c3ad8e5d0b39005600f802507da3d2c01f802507da007c21d844b088a11d400a8ebb0699005630683ed044e007c1c7866b0eba0f1c01c868f0dda1efc169801507ed00e66d4815b0119009601f8063004a00e40e38042807300e40424043807e001c0e74039826e007c15885590aa200e40cf8130807f00fc00f8007122a19ac07886ed0e26010c6a18067038e3492021c01f12161ce480083b3089608ec8148d210c162bba01fc01f000e018c01f80790526332462c822701aa06945bf867b1dd63e6201fc063003e001c28d90492052010423a844b19921d1411383ed064a33340db8cc30276016a01ccec905b60ba422a8039020a03340c3824b1c5d00ae2538dea802718346094009826a1e9c0dd4007800e150410f803f00863f7402e805721b20b4408480070a823f7410f803f0086017402b800906761bbc1a5803b00560362004c0070a823f7410f803f0086017402b90d90676002421d846905f60d2c2c3803b051a0194038817b046216f432084470896012c01580128097030c0254071800e15047ee821f007e010c02e8057051a436416882f50a0604c2032c0070a82087c01f804300ca3f72025c04b16c101962ea8f7a80bb161c77682db0caa0bdc284855b0b79015e0038541043e00fc151828905a2015c17a81090261015e0038541043e00fc151826101ea1cea021c32d065e383417482a30e7500fe01f8127000d00fe00380310a82009c22d85eb000e3f7401f803b0aaa00c402e8f770a82009c17780710a1e076a01fc00700623f741a482f500c9001e2c3800900760d240038fcf007e044c02b807d1246053c22a8e0d048e01941da813509a2132c021800500061904764828b025e023c0e98427015a04f406285b70092071c16580db07e5010e2a1804280fb001c089803f003e161c1a48fcf0002006404f807d07ba0f8c03c84d1048e0474079407d90ae006202bc00700123ddc089816700fa3834000803f020e0aec25a84d10d7601e201fc0890b0e001c02b814f0076021c1da8349007e3f3c2a1800908aa044c7068f7705760194247808f026a1e9c06684b509a21304265800500060fe421381b9015a0b0c146813d018a09d406f8049109a0242044c587000e015c01f8543011203ac01682471d92043c32080428113015c2c38007069200fc0328fce810f015c01f85870692001c7e7802900cb383408a4057800e000401f8c9d007632546508113048e12d42688079080e0f143918d630dc62f240838633091900fe00380010b0e0d247e785510afd001e00386270126189c02b80078012013428d82fb001e06bc2c8803b1c1a3dec32c81a70aa200fc7688253000e017c12e81df03f205343978005096a3f9c3c682e31dda134c1468065016e02c4043808b07c63844390868b0e1602240ac8b651d222daa043c9650da61c9c708868f0442021c0ac829101e20272058c0b103520884369868f010e05640bc40b18bbe19c2053c03b02da03c456e40078aa2001c1a485770cb2029c0d38117009a09747688253098218f4037827704fe396a053c063007600643068cad18b2330c5678ca1072202fa051c24b049e033204ec03b17020b745c6409b8a3601e2049c0631899023e0e4818a811700ec63380f118e5020e01d80a480bf003c2a8905f1da2094c3e882ad04e213d402f806e80d301a429f81f30a9a3dd40b240698a7e3dd40f7854d00d101fe1f68ca680f707cc09f40778a7e03fa025c3670095) (ReplayFast.packedGroup 5 0x6400e40058036001409e8007003a00c415680090a8a0d0c335871d0e523ddc099877b0f4e0604715858f05060262002c2b1000e00740188545000a002e003801d053e0a74007800a800b001c05a4003805600d401c80050006005409e803b0032006c003814905620a9400f8021030202a433586730e261aac01283930e0601640118bee804b001c386869d15f21db45534021803e008200ac003000a00ac01a8039003200542c78081068a154c6ff801f055a3ddc35687a705a23a7c2554015808a11547bb802700ee050a001c005007200ac01a8003002703841454011835a0a1a001c015002214fc4c383030006416c22a801300d100460038455004a031c0eb82370021009601d80070732006c00f813d0cd61c4c0a4828b05a216cc3e38391077e008c69d4015803e0a2c16880e1006e000c74f81d4800b00ac01a8455000a00f411b828b014603840ea4005800e00b40128455007a00ec00c846f055a0a0c1588299025a028c3d38ed103b212ac29b8e51002a1ab403a83ab0012194c00284f512920b0c067818d07f100b60128455007a3dc414c80a2804b0ac4012803d003200b418b803f037206fc0e687a7000a01b47bc84f4805b009400c802d007f14c42b886ee805b00f40dc81bf039a00140ee402588aa00941568134804b381c3c38455014600f47408f8d046a15c429881bd000a02ac05785151ca9003e07b832d0a860a7c016800f053a0c64012403b86320a7422a828905c2010201cc0070221002622a8008806f115470680099eee150c0044035805601ac0038033800202cc01c402b800e1b0a012c10b004a0392014c0d3000e23ba00cc0290142006401b40279c1a0cd2012c2ad02dd006e00380fc8033001c00e80a10052080c01981f1001e051483086e50146052c0ea4017800e0074018876e8027001c00e866d00230944025400f800e007414e813880170bf427240078016014c0078013001e001c00b80790022006430687431941001e0078019000e00fc007801900220ec4008800f002e068c12d8223000e00ec26890292092112c23a8027036e1c741ee807f1f1e14b2008c025001e002c008801a804f005c36a867b1dad00960078082802f002c0398001001e00ec052800b00e600040078017000e00643068ca1004a332200bc00b00e60004007803b003211a403c860d002232b200ac6350069002e031800f0016004e02180188017003c00c801301f2003c04d80130776018417d800f001600642e9860d0b3200545678cc303d2106a00ac00b001e0064009860d0776018417d8221051e0f9c00a8b7f0c2a185c023401590521d7436a82288027)) (q (ReplayFast.packedGroup 2 0x60028001001a001c01980058012001c00e829d000e001400e8e2b002213ea004c007003a00640038005003a0a2c00982d1029202ec10e8fa103960902002c007003a00140188545055a0064158800b000e00741a18545002e00c400481a1005d0016003801d000a06640f681ef055a167a002c005000e) (ReplayFast.packedGroup 0 0xc600a40008007003900060d1800700060014000806301d9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27943 : (runProg 6 (evenMask 217) (s27943,get4 s27943 0) p27943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h21 h50 h57 h70 h73 h89 h104 h122 h123 h125 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u85 := (R u21 Z1042 21)
  have u25 := (R u89 Z1254 89)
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
  have u61 := (R u125 Z3105 125)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s27943 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4854,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1028,Z6266,Z1028,Z1028⟩,⟨Z1977,Z7404,Z1977,Z1977⟩,Z2870⟩,⟨⟨(R u6 Z264 6),Z5091,(R u6 Z264 6),(R u6 Z264 6)⟩,⟨(R u96 Z1247 96),(R (R Z6702 u122 122) u123 123),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2219,Z7548,Z2219,Z2219⟩,Z3339⟩,⟨⟨Z545,Z5242,Z545,Z545⟩,⟨Z1570,(R Z6876 u123 123),Z1570,Z1570⟩,⟨(R u48 Z2405 48),Z7778,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3616⟩,⟨⟨Z761,Z5658,Z761,Z761⟩,⟨Z1812,Z7248,Z1812,Z1812⟩,Z2679,Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4921,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 (R u6 Z1101 6) 21),(R Z6343 u123 123),(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨Z2020,Z7454,Z2020,Z2020⟩,Z2965⟩,⟨⟨Z329,Z5138,Z329,Z329⟩,⟨Z1350,Z6769,Z1350,Z1350⟩,⟨(R u112 Z2269 112),(R Z7595 u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3412⟩,⟨⟨Z588,Z5272,Z588,Z588⟩,⟨(R u32 Z1627 32),Z7097,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2471 48),(R Z7806 u123 123),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3661⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5958,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1847,(R Z7275 u122 122),Z1847,Z1847⟩,Z2763,Z4734⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4960,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u21 Z1162 21),Z6434,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2110,Z7479,Z2110,Z2110⟩,(R u125 Z3141 125)⟩,⟨⟨Z378,Z5172,Z378,Z378⟩,⟨(R u96 Z1444 96),(R Z6804 u123 123),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u125 Z2327 125),(R Z7620 u122 122),(R u125 Z2327 125),(R u125 Z2327 125)⟩,Z3458⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5330,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z7155 u122 122),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u113 Z2554 113),(R Z7834 u122 122),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3759⟩,⟨⟨Z936,Z6106,Z936,Z936⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7313,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2784,Z4765⟩⟩,⟨⟨⟨Z186,Z5062,Z186,Z186⟩,⟨Z1201,(R Z6594 u123 123),Z1201,Z1201⟩,⟨Z2169,Z7526,Z2169,Z2169⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z502,Z5211,Z502,Z502⟩,⟨(R u125 (R u89 Z1511 89) 125),Z6851,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨(R u48 Z2352 48),Z7749,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3506⟩,⟨⟨Z704,Z5455,Z704,Z704⟩,⟨Z1761,Z7202,Z1761,Z1761⟩,(R (R Z2649 u50 50) u51 51),Z3820⟩,⟨⟨Z992,Z6182,Z992,Z992⟩,⟨Z1930,Z7371,Z1930,Z1930⟩,(R u127 Z2827 127),Z4799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1036,Z6294,Z1036,Z1036⟩,⟨Z1990,(R Z7409 u123 123),Z1990,Z1990⟩,(R (R Z2891 u104 104) u128 128)⟩,⟨⟨(R u6 (R Z269 u5 5) 6),Z5095,(R u6 (R Z269 u5 5) 6),(R u6 (R Z269 u5 5) 6)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z6746 u123 123),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2230,(R Z7555 u123 123),Z2230,Z2230⟩,Z3359⟩,⟨⟨Z558,Z5253,Z558,Z558⟩,⟨(R u32 Z1578 32),Z7046,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z7784 u122 122),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3620⟩,⟨⟨Z772,Z5727,Z772,Z772⟩,⟨Z1817,(R Z7254 u122 122),Z1817,Z1817⟩,(R u113 Z2713 113),Z3876⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4929,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u6 Z1107 6),Z6370,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R Z2025 u104 104),(R Z7459 u123 123),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u57 Z3015 57)⟩,⟨⟨Z344,Z5142,Z344,Z344⟩,⟨(R u89 Z1388 89),(R Z6777 u123 123),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2279 112),Z7601,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3418⟩,⟨⟨Z600,Z5280,Z600,Z600⟩,⟨(R u32 Z1636 32),(R Z7105 u123 123),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2477 112),(R Z7813 u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3670⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5974,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1854,(R Z7284 u122 122),Z1854,Z1854⟩,Z2770,Z4743⟩⟩,⟨⟨⟨Z152,Z4984,Z152,Z152⟩,⟨Z1173,Z6538,Z1173,Z1173⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z7484 u123 123),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3158⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z5184,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u96 Z1451 96),Z6812,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2332,(R Z7625 u123 123),Z2332,Z2332⟩,Z3465⟩,⟨⟨Z652,Z5345,Z652,Z652⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7164 u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z7840 u122 122) u123 123),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3763⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6130,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1900,Z7322,Z1900,Z1900⟩,Z2797,Z4773⟩⟩,⟨⟨⟨Z191,Z5066,Z191,Z191⟩,⟨(R u32 Z1215 32),Z6614,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2183 u122 122),Z7533,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3318⟩,⟨⟨(R Z508 u73 73),Z5217,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1530 32),Z6857,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2375 112),(R Z7756 u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3519⟩,⟨⟨(R Z721 u70 70),Z5474,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R Z1786 u33 33) u51 51),Z7208,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2664,Z3825⟩,⟨⟨Z1005,Z6206,Z1005,Z1005⟩,⟨(R u6 Z1937 6),Z7377,(R u6 Z1937 6),(R u6 Z1937 6)⟩,(R u127 Z2831 127),Z4805⟩⟩⟩,⟨⟨⟨⟨Z35,Z4878,Z35,Z35⟩,⟨(R u21 Z1044 21),Z6318,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1999,(R Z7420 u122 122),Z1999,Z1999⟩,(R u57 (R u49 Z2907 49) 57)⟩,⟨⟨Z308,Z5106,Z308,Z308⟩,⟨Z1322,Z6754,Z1322,Z1322⟩,⟨(R Z2238 u123 123),(R Z7562 u123 123),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3380⟩,⟨⟨(R Z562 u73 73),Z5261,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1601 96),Z7076,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2434 112),(R (R Z7794 u122 122) u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3639⟩,⟨⟨Z777,Z5762,Z777,Z777⟩,⟨Z1821,(R Z7263 u123 123),Z1821,Z1821⟩,Z2734,Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4938,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1142 u70 70) u85 85),(R Z6390 u122 122),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u48 Z2038 48),Z7468,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3078⟩,⟨⟨Z350,Z5146,Z350,Z350⟩,⟨(R u89 Z1400 89),Z6786,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2286 112),Z7608,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3436⟩,⟨⟨Z614,Z5288,Z614,Z614⟩,⟨(R u96 Z1645 96),(R Z7135 u123 123),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2506 113),(R Z7820 u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3706⟩,⟨⟨Z922,Z5998,Z922,Z922⟩,⟨(R Z1865 u104 104),(R (R Z7290 u122 122) u123 123),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2776,Z4753⟩⟩,⟨⟨⟨Z159,Z5023,Z159,Z159⟩,⟨Z1192,(R Z6558 u122 122),Z1192,Z1192⟩,⟨Z2146,Z7493,Z2146,Z2146⟩,Z3184⟩,⟨⟨Z475,Z5196,Z475,Z475⟩,⟨Z1466,Z6839,Z1466,Z1466⟩,⟨(R u125 Z2338 125),Z7734,(R u125 Z2338 125),(R u125 Z2338 125)⟩,Z3493⟩,⟨⟨(R Z667 u73 73),Z5378,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z7170 u122 122) u123 123),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R u113 Z2614 113),Z3795⟩,⟨⟨Z971,Z6146,Z971,Z971⟩,⟨Z1911,(R Z7329 u122 122),Z1911,Z1911⟩,(R (R (R Z2813 u51 51) u53 53) u63 63),Z4778⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5070,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1232 96),Z6634,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2187 u122 122),Z7539,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3322⟩,⟨⟨Z518,Z5225,Z518,Z518⟩,⟨(R u96 Z1546 96),Z6863,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2385 112),(R Z7763 u122 122),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3540⟩,⟨⟨Z737,Z5490,Z737,Z737⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7217,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2671,Z3830⟩,⟨⟨Z1018,(R Z6222 u122 122),Z1018,Z1018⟩,⟨Z1956,(R Z7381 u123 123),Z1956,Z1956⟩,Z2840,Z4816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4912,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z6334,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z2016,Z7447,Z2016,Z2016⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5116,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u89 Z1338 89),Z6760,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2253 48),Z7590,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3394⟩,⟨⟨Z568,Z5265,Z568,Z568⟩,⟨(R u127 (R u96 Z1605 96) 127),Z7087,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u48 Z2456 48),(R Z7800 u122 122),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3645⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5895,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1832,(R Z7270 u123 123),Z1832,Z1832⟩,Z2754,Z4212⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4944,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1147 u70 70),Z6418,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u48 Z2050 48),(R Z7472 u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u6 Z354 6),Z5157,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨(R u32 Z1430 32),Z6796,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2313,Z7614,Z2313,Z2313⟩,Z3446⟩,⟨⟨Z621,Z5305,Z621,Z621⟩,⟨(R u96 Z1650 96),(R Z7150 u123 123),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z7825 u123 123),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3738⟩,⟨⟨(R Z931 u81 81),Z6014,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1870 u104 104),Z7302,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2780,Z4760⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5058,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R Z1197 u85 85),Z6578,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2159,(R Z7499 u123 123),Z2159,Z2159⟩,(R u127 (R u125 Z3251 125) 127)⟩,⟨⟨(R Z483 u9 9),Z5202,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u89 Z1498 89),(R Z6845 u122 122),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2343,Z7742,Z2343,Z2343⟩,Z3500⟩,⟨⟨(R u6 Z676 6),Z5409,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1755,(R Z7185 u122 122),Z1755,Z1755⟩,Z2645,Z3813⟩,⟨⟨(R Z985 u81 81),(R Z6162 u123 123),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1922,Z7355,Z1922,Z1922⟩,Z2820,Z4784⟩⟩,⟨⟨⟨(R u6 Z260 6),Z5077,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u96 Z1241 96),Z6658,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2204,(R Z7543 u122 122),Z2204,Z2204⟩,Z3327⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5231,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),(R Z6867 u123 123),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2389 112),Z7772,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3595⟩,⟨⟨Z741,Z5552,Z741,Z741⟩,⟨Z1799,Z7222,Z1799,Z1799⟩,Z2675,Z3859⟩,⟨⟨Z1023,Z6242,Z1023,Z1023⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z7395 u122 122) u123 123),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,Z2864,Z4820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,Z6278,Z1029,Z1029⟩,⟨Z1981,Z7406,Z1981,Z1981⟩,Z2873⟩,⟨⟨(R u6 Z265 6),Z5092,(R u6 Z265 6),(R u6 Z265 6)⟩,⟨(R u89 Z1281 89),Z6731,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2224,(R Z7549 u122 122),Z2224,Z2224⟩,Z3351⟩,⟨⟨Z548,Z5247,Z548,Z548⟩,⟨(R u32 Z1573 32),(R Z6878 u122 122),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2410 48),(R Z7779 u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3617⟩,⟨⟨Z765,Z5666,Z765,Z765⟩,⟨Z1813,Z7250,Z1813,Z1813⟩,Z2680,Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4923,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1102 21),Z6350,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2021,Z7455,Z2021,Z2021⟩,(R u57 Z3002 57)⟩,⟨⟨Z330,Z5139,Z330,Z330⟩,⟨(R Z1359 u122 122),Z6770,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u112 Z2273 112),Z7597,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3413⟩,⟨⟨Z590,Z5274,Z590,Z590⟩,⟨(R u32 Z1628 32),Z7099,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2472 112),(R Z7809 u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3663⟩,⟨⟨Z883,Z5962,Z883,Z883⟩,⟨Z1848,(R Z7276 u123 123),Z1848,Z1848⟩,Z2764,Z4736⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4969,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1163 21),(R Z6438 u122 122),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2130 u121 121),(R Z7480 u122 122),(R Z2130 u121 121),(R Z2130 u121 121)⟩,(R u127 (R u125 Z3147 125) 127)⟩,⟨⟨Z385,Z5173,Z385,Z385⟩,⟨(R u96 Z1445 96),Z6808,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2328,(R Z7621 u123 123),Z2328,Z2328⟩,Z3460⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5332,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7156 u123 123),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),(R Z7835 u123 123),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3760⟩,⟨⟨Z941,Z6110,Z941,Z941⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7315,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2785,Z4768⟩⟩,⟨⟨⟨Z188,Z5063,Z188,Z188⟩,⟨(R u32 Z1206 32),Z6602,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2171,(R Z7528 u122 122),Z2171,Z2171⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z504,Z5213,Z504,Z504⟩,⟨(R u32 Z1521 32),(R Z6853 u122 122),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2360 48),Z7750,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3512⟩,⟨⟨Z716,Z5459,Z716,Z716⟩,⟨Z1762,Z7205,Z1762,Z1762⟩,(R (R Z2651 u50 50) u51 51),Z3821⟩,⟨⟨Z993,Z6194,Z993,Z993⟩,⟨(R u6 Z1931 6),Z7373,(R u6 Z1931 6),(R u6 Z1931 6)⟩,(R u127 Z2828 127),Z4802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4869,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1037,Z6298,Z1037,Z1037⟩,⟨Z1993,Z7413,Z1993,Z1993⟩,(R (R Z2892 u104 104) u128 128)⟩,⟨⟨(R u6 (R Z270 u5 5) 6),Z5097,(R u6 (R Z270 u5 5) 6),(R u6 (R Z270 u5 5) 6)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6748,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2233,(R Z7558 u122 122),Z2233,Z2233⟩,Z3372⟩,⟨⟨(R Z559 u73 73),Z5258,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u32 Z1580 32),(R Z7050 u122 122),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2431 112),(R Z7788 u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3632⟩,⟨⟨Z773,Z5743,Z773,Z773⟩,⟨Z1818,(R Z7255 u123 123),Z1818,Z1818⟩,(R u125 (R u113 Z2718 113) 125),Z3877⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4930,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u6 Z1114 6),Z6374,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R Z2027 u104 104),Z7462,(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3054⟩,⟨⟨Z347,Z5143,Z347,Z347⟩,⟨(R u89 Z1389 89),Z6779,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2280 112),(R Z7602 u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3427⟩,⟨⟨Z605,Z5281,Z605,Z605⟩,⟨(R u32 Z1642 32),Z7130,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2480 112),(R (R Z7815 u122 122) u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3680⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5978,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1858,(R Z7285 u123 123),Z1858,Z1858⟩,Z2772,Z4744⟩⟩,⟨⟨⟨Z154,Z4992,Z154,Z154⟩,⟨Z1180,Z6542,Z1180,Z1180⟩,⟨Z2136,(R (R Z7486 u122 122) u123 123),Z2136,Z2136⟩,Z3176⟩,⟨⟨Z459,Z5185,Z459,Z459⟩,⟨(R u96 Z1452 96),Z6814,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u125 Z2333 125),(R Z7627 u122 122),(R u125 Z2333 125),(R u125 Z2333 125)⟩,Z3488⟩,⟨⟨Z659,Z5357,Z659,Z659⟩,⟨Z1712,(R Z7165 u123 123),Z1712,Z1712⟩,⟨(R u113 Z2604 113),(R (R Z7846 u122 122) u123 123),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3764⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6134,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1901,Z7323,Z1901,Z1901⟩,(R (R (R Z2808 u51 51) u53 53) u63 63),Z4774⟩⟩,⟨⟨⟨Z192,Z5067,Z192,Z192⟩,⟨(R u32 Z1218 32),(R Z6618 u122 122),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2184,Z7534,Z2184,Z2184⟩,Z3319⟩,⟨⟨(R Z509 u73 73),Z5218,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u32 Z1532 32),Z6859,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2376 112),(R Z7757 u123 123),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3521⟩,⟨⟨(R Z723 u70 70),Z5476,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R (R Z1787 u3 3) u33 33),Z7209,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2666,Z3826⟩,⟨⟨Z1015,Z6210,Z1015,Z1015⟩,⟨(R u6 Z1942 6),Z7378,(R u6 Z1942 6),(R u6 Z1942 6)⟩,Z2832,Z4806⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4904,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z6322,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z2002,(R Z7421 u123 123),Z2002,Z2002⟩,(R u57 Z2950 57)⟩,⟨⟨Z309,Z5107,Z309,Z309⟩,⟨Z1325,Z6757,Z1325,Z1325⟩,⟨(R Z2239 u123 123),(R (R Z7564 u122 122) u123 123),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3384⟩,⟨⟨(R Z564 u73 73),Z5262,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u127 (R u96 Z1602 96) 127),(R Z7079 u122 122),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7797,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3641⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5811,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1822,Z7265,Z1822,Z1822⟩,Z2748,Z4124⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4939,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1144 u70 70) u85 85),(R Z6394 u123 123),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u48 Z2039 48),Z7469,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z351,Z5148,Z351,Z351⟩,⟨(R Z1411 u123 123),Z6787,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2292,(R Z7609 u122 122),Z2292,Z2292⟩,Z3437⟩,⟨⟨Z616,Z5290,Z616,Z616⟩,⟨(R u96 Z1646 96),(R Z7142 u122 122),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2507 113),(R Z7821 u123 123),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3710⟩,⟨⟨Z923,Z6002,Z923,Z923⟩,⟨(R Z1866 u104 104),Z7293,(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2777,Z4754⟩⟩,⟨⟨⟨Z160,Z5029,Z160,Z160⟩,⟨Z1193,(R Z6562 u123 123),Z1193,Z1193⟩,⟨Z2153,Z7494,Z2153,Z2153⟩,(R u125 Z3192 125)⟩,⟨⟨Z478,Z5197,Z478,Z478⟩,⟨(R u21 Z1474 21),Z6840,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2339,(R Z7738 u122 122),Z2339,Z2339⟩,Z3495⟩,⟨⟨(R Z669 u73 73),Z5379,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1749,Z7178,Z1749,Z1749⟩,(R u113 Z2617 113),Z3799⟩,⟨⟨Z980,Z6150,Z980,Z980⟩,⟨Z1912,(R Z7330 u123 123),Z1912,Z1912⟩,Z2817,Z4779⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5071,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1235 96),(R Z6642 u122 122),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2188 u122 122),Z7540,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3323⟩,⟨⟨Z519,Z5227,Z519,Z519⟩,⟨(R u96 Z1547 96),Z6864,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2386 112),(R Z7764 u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3542⟩,⟨⟨Z738,Z5537,Z738,Z738⟩,⟨Z1796,Z7219,Z1796,Z1796⟩,Z2672,Z3831⟩,⟨⟨Z1019,(R Z6226 u123 123),Z1019,Z1019⟩,⟨Z1958,(R Z7386 u123 123),Z1958,Z1958⟩,Z2841,Z4817⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4914,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R Z6338 u122 122),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z2017,Z7449,Z2017,Z2017⟩,Z2958⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5127,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1339 89),(R Z6761 u122 122),(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u48 Z2255 48),Z7592,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3395⟩,⟨⟨Z569,Z5266,Z569,Z569⟩,⟨(R u96 Z1606 96),Z7090,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2458 48),(R Z7801 u123 123),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3649⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5915,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1834,Z7272,Z1834,Z1834⟩,(R (R Z2755 u50 50) u53 53),Z4392⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4946,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,Z6422,Z1148,Z1148⟩,⟨Z2083,Z7474,Z2083,Z2083⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u6 Z356 6),Z5158,(R u6 Z356 6),(R u6 Z356 6)⟩,⟨(R u32 Z1431 32),Z6798,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2316 u61 61),(R Z7615 u122 122),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3447⟩,⟨⟨Z622,Z5308,Z622,Z622⟩,⟨(R u96 Z1652 96),Z7152,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2549 113),(R Z7827 u122 122),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3741⟩,⟨⟨(R Z932 u81 81),(R Z6018 u122 122),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1871,(R Z7304 u122 122),Z1871,Z1871⟩,Z2781,Z4761⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5059,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z1198 u85 85),Z6582,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2164,Z7522,Z2164,Z2164⟩,(R u127 (R u125 Z3252 125) 127)⟩,⟨⟨(R Z484 u9 9),Z5203,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u125 (R u89 Z1499 89) 125),(R Z6846 u123 123),(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨(R u48 Z2349 48),(R Z7745 u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3501⟩,⟨⟨(R u6 Z679 6),Z5422,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1756,Z7192,Z1756,Z1756⟩,Z2646,Z3816⟩,⟨⟨(R Z986 u81 81),Z6170,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1923,(R Z7359 u122 122),Z1923,Z1923⟩,(R u127 Z2821 127),Z4785⟩⟩,⟨⟨⟨(R u6 Z261 6),Z5078,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u96 Z1242 96),(R Z6662 u122 122),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2205,(R Z7544 u123 123),Z2205,Z2205⟩,Z3328⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5232,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),Z6869,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2390 112),(R Z7773 u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3596⟩,⟨⟨Z742,Z5560,Z742,Z742⟩,⟨Z1801,Z7223,Z1801,Z1801⟩,Z2676,Z3861⟩,⟨⟨Z1024,Z6254,Z1024,Z1024⟩,⟨(R (R Z1973 u70 70) u104 104),Z7398,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,Z2865,Z4821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1030,(R Z6282 u122 122),Z1030,Z1030⟩,⟨Z1988,Z7407,Z1988,Z1988⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨(R u6 Z267 6),Z5093,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6741,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2226,(R Z7550 u123 123),Z2226,Z2226⟩,Z3352⟩,⟨⟨Z555,Z5248,Z555,Z555⟩,⟨(R u32 Z1574 32),(R Z6879 u123 123),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2428 112),(R Z7780 u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3618⟩,⟨⟨Z768,Z5702,Z768,Z768⟩,⟨Z1814,Z7252,Z1814,Z1814⟩,(R u113 Z2708 113),Z3874⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4926,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 (R u6 Z1103 6) 21),Z6362,(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨Z2022,Z7456,Z2022,Z2022⟩,(R u57 Z3003 57)⟩,⟨⟨Z334,Z5140,Z334,Z334⟩,⟨Z1360,Z6771,Z1360,Z1360⟩,⟨(R u112 Z2274 112),Z7598,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3415⟩,⟨⟨Z591,Z5277,Z591,Z591⟩,⟨(R u32 Z1629 32),Z7102,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2473 112),(R Z7810 u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3665⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5966,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1852,(R Z7280 u122 122),Z1852,Z1852⟩,Z2768,Z4737⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4971,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1164 21),(R Z6442 u123 123),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7481 u123 123),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,(R u125 Z3151 125)⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z5178,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u96 Z1446 96),Z6810,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u125 Z2329 125),Z7623,(R u125 Z2329 125),(R u125 Z2329 125)⟩,Z3462⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5338,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7160 u122 122),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7837 u122 122),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3761⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6114,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7317 u122 122),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2786,Z4769⟩⟩,⟨⟨⟨Z189,Z5064,Z189,Z189⟩,⟨(R u32 Z1209 32),Z6606,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2177,(R Z7529 u123 123),Z2177,Z2177⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z506 u73 73),Z5215,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u32 Z1522 32),(R Z6854 u123 123),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2362 48),(R Z7751 u122 122),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3514⟩,⟨⟨(R Z719 u70 70),Z5464,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1763,Z7206,Z1763,Z1763⟩,(R (R Z2652 u50 50) u51 51),Z3823⟩,⟨⟨Z999,Z6198,Z999,Z999⟩,⟨(R u6 Z1933 6),(R Z7374 u122 122),(R u6 Z1933 6),(R u6 Z1933 6)⟩,Z2829,Z4803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4870,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1040,Z6310,Z1040,Z1040⟩,⟨Z1996,Z7416,Z1996,Z1996⟩,(R u57 (R u49 Z2895 49) 57)⟩,⟨⟨(R u6 (R Z272 u5 5) 6),Z5100,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨Z1307,Z6750,Z1307,Z1307⟩,⟨(R Z2236 u123 123),(R Z7559 u123 123),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3375⟩,⟨⟨(R Z560 u73 73),Z5259,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1599 96),(R Z7051 u123 123),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2432 112),(R Z7789 u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3633⟩,⟨⟨Z774,Z5744,Z774,Z774⟩,⟨Z1819,Z7257,Z1819,Z1819⟩,(R u113 Z2719 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4931,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1134,Z6378,Z1134,Z1134⟩,⟨(R Z2028 u104 104),(R Z7465 u122 122),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3055⟩,⟨⟨Z348,Z5144,Z348,Z348⟩,⟨(R u89 Z1397 89),Z6783,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2281 112),(R Z7603 u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3433⟩,⟨⟨Z612,Z5286,Z612,Z612⟩,⟨(R u96 Z1643 96),Z7133,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2483 112),Z7818,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3684⟩,⟨⟨Z920,Z5990,Z920,Z920⟩,⟨Z1859,(R Z7287 u122 122),Z1859,Z1859⟩,Z2774,Z4745⟩⟩,⟨⟨⟨Z156,Z5007,Z156,Z156⟩,⟨Z1181,Z6546,Z1181,Z1181⟩,⟨Z2144,Z7491,Z2144,Z2144⟩,(R Z3181 u61 61)⟩,⟨⟨Z470,Z5193,Z470,Z470⟩,⟨(R u96 Z1456 96),(R Z6815 u122 122),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u125 Z2335 125),(R Z7628 u123 123),(R u125 Z2335 125),(R u125 Z2335 125)⟩,Z3489⟩,⟨⟨(R Z665 u73 73),Z5374,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7167 u122 122),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u113 Z2605 113),(R (R Z7849 u122 122) u123 123),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3793⟩,⟨⟨Z967,Z6138,Z967,Z967⟩,⟨Z1905,Z7324,Z1905,Z1905⟩,(R (R Z2810 u51 51) u53 53),Z4775⟩⟩,⟨⟨⟨Z193,Z5068,Z193,Z193⟩,⟨(R u32 Z1221 32),(R Z6622 u123 123),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2185 u122 122),(R Z7536 u122 122),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3320⟩,⟨⟨(R Z510 u73 73),Z5220,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u32 Z1534 32),(R Z6860 u122 122),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2377 112),(R Z7760 u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3524⟩,⟨⟨Z735,Z5477,Z735,Z735⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7212 u122 122),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2667,Z3827⟩,⟨⟨Z1016,Z6214,Z1016,Z1016⟩,⟨(R u6 Z1943 6),Z7379,(R u6 Z1943 6),(R u6 Z1943 6)⟩,(R u127 Z2833 127),Z4807⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4906,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z6326,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z2014,Z7444,Z2014,Z2014⟩,(R u57 Z2952 57)⟩,⟨⟨Z310,Z5109,Z310,Z310⟩,⟨Z1327,Z6758,Z1327,Z1327⟩,⟨(R Z2240 u123 123),Z7588,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3385⟩,⟨⟨Z565,Z5263,Z565,Z565⟩,⟨(R u96 Z1603 96),Z7085,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2436 112),Z7798,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3642⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5875,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1827,Z7266,Z1827,Z1827⟩,Z2749,Z4148⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4940,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1145 u70 70) u85 85),Z6410,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u48 Z2045 48),Z7470,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z352,Z5152,Z352,Z352⟩,⟨(R u32 Z1419 32),(R Z6790 u122 122),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2295,(R Z7610 u123 123),Z2295,Z2295⟩,Z3439⟩,⟨⟨Z617,Z5303,Z617,Z617⟩,⟨(R u96 Z1648 96),(R Z7143 u123 123),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2509 113),Z7823,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3733⟩,⟨⟨Z927,Z6006,Z927,Z927⟩,⟨(R Z1867 u104 104),Z7297,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2778,Z4757⟩⟩,⟨⟨⟨Z161,Z5030,Z161,Z161⟩,⟨(R Z1195 u85 85),Z6570,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2154,Z7496,Z2154,Z2154⟩,(R u125 Z3193 125)⟩,⟨⟨(R Z480 u9 9),Z5198,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u21 Z1480 21),Z6841,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u125 Z2340 125),(R Z7739 u123 123),(R u125 Z2340 125),(R u125 Z2340 125)⟩,Z3496⟩,⟨⟨(R Z670 u73 73),Z5380,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1750,Z7180,Z1750,Z1750⟩,(R Z2626 u123 123),Z3800⟩,⟨⟨(R Z983 u81 81),Z6154,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1918,Z7353,Z1918,Z1918⟩,(R u127 Z2818 127),Z4780⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z5073,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u96 Z1236 96),(R Z6646 u123 123),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2189,Z7541,Z2189,Z2189⟩,Z3325⟩,⟨⟨Z522,Z5229,Z522,Z522⟩,⟨(R u96 Z1548 96),Z6865,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2387 112),(R (R Z7766 u122 122) u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3589⟩,⟨⟨Z739,Z5543,Z739,Z739⟩,⟨Z1797,Z7220,Z1797,Z1797⟩,Z2673,Z3832⟩,⟨⟨Z1021,Z6234,Z1021,Z1021⟩,⟨Z1967,(R Z7389 u122 122),Z1967,Z1967⟩,Z2843,Z4818⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4915,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1095,(R Z6341 u123 123),Z1095,Z1095⟩,⟨Z2018,(R Z7450 u122 122),Z2018,Z2018⟩,Z2959⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5132,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1341 89),(R Z6762 u123 123),(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u48 Z2260 48),Z7593,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3397⟩,⟨⟨Z580,Z5269,Z580,Z580⟩,⟨(R u127 (R u96 Z1607 96) 127),(R Z7092 u122 122),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u48 Z2462 48),Z7803,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3651⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5919,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1844,Z7273,Z1844,Z1844⟩,(R (R Z2757 u50 50) u53 53),Z4652⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4952,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1160 21),Z6426,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u57 Z2095 57),(R Z7476 u122 122),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 (R u125 Z3134 125) 127)⟩,⟨⟨(R u6 Z357 6),Z5160,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨(R u32 Z1432 32),Z6799,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2319 u61 61),(R Z7616 u123 123),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3452⟩,⟨⟨Z628,Z5318,Z628,Z628⟩,⟨(R u96 Z1653 96),Z7153,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2551 113),(R Z7828 u123 123),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3756⟩,⟨⟨(R Z933 u81 81),(R Z6022 u123 123),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1873,Z7310,Z1873,Z1873⟩,Z2782,Z4762⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5060,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1199,Z6586,Z1199,Z1199⟩,⟨Z2166,Z7523,Z2166,Z2166⟩,(R u127 Z3257 127)⟩,⟨⟨Z497,Z5206,Z497,Z497⟩,⟨(R u89 Z1504 89),Z6848,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2350 48),(R Z7746 u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3503⟩,⟨⟨(R u6 Z680 6),Z5424,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1759,(R Z7199 u122 122),Z1759,Z1759⟩,Z2647,Z3817⟩,⟨⟨(R Z988 u81 81),Z6174,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1924,(R Z7360 u123 123),Z1924,Z1924⟩,(R u127 Z2822 127),Z4789⟩⟩,⟨⟨⟨(R u6 Z262 6),Z5083,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u96 Z1244 96),(R Z6682 u123 123),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2209,Z7546,Z2209,Z2209⟩,Z3335⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5233,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),(R Z6871 u122 122),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2402 48),(R Z7774 u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3613⟩,⟨⟨Z748,Z5561,Z748,Z748⟩,⟨Z1808,(R Z7224 u122 122),Z1808,Z1808⟩,Z2677,Z3863⟩,⟨⟨Z1025,Z6258,Z1025,Z1025⟩,⟨(R (R Z1974 u70 70) u104 104),Z7401,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,Z2866,Z4843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4865,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1031,(R Z6286 u123 123),Z1031,Z1031⟩,⟨Z1989,(R Z7408 u122 122),Z1989,Z1989⟩,(R (R Z2890 u104 104) u128 128)⟩,⟨⟨(R u6 (R Z268 u5 5) 6),Z5094,(R u6 (R Z268 u5 5) 6),(R u6 (R Z268 u5 5) 6)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z6745 u122 122),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2228,(R Z7554 u122 122),Z2228,Z2228⟩,Z3357⟩,⟨⟨Z557,Z5252,Z557,Z557⟩,⟨(R u32 Z1575 32),(R (R Z6881 u122 122) u123 123),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2429 112),Z7782,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3619⟩,⟨⟨Z771,Z5720,Z771,Z771⟩,⟨Z1815,Z7253,Z1815,Z1815⟩,(R u125 (R u113 Z2712 113) 125),Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4927,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R u6 Z1105 6) 21),Z6366,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R Z2024 u104 104),(R Z7458 u122 122),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3009⟩,⟨⟨Z342,Z5141,Z342,Z342⟩,⟨Z1380,Z6772,Z1380,Z1380⟩,⟨(R u112 Z2275 112),Z7600,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3417⟩,⟨⟨Z593,Z5279,Z593,Z593⟩,⟨(R u32 Z1633 32),(R Z7104 u122 122),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2476 112),(R Z7812 u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3668⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5970,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1853,(R Z7281 u123 123),Z1853,Z1853⟩,Z2769,Z4742⟩⟩,⟨⟨⟨Z141,Z4973,Z141,Z141⟩,⟨Z1167,Z6534,Z1167,Z1167⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7483 u122 122),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,(R u125 (R Z3156 u121 121) 125)⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z5183,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R u96 Z1450 96),Z6811,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u125 Z2331 125),(R Z7624 u122 122),(R u125 Z2331 125),(R u125 Z2331 125)⟩,Z3464⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5342,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7161 u123 123),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2574 u122 122),(R Z7838 u123 123),(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3762⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6118,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1899,(R Z7318 u123 123),Z1899,Z1899⟩,Z2787,Z4770⟩⟩,⟨⟨⟨Z190,Z5065,Z190,Z190⟩,⟨(R u32 Z1210 32),Z6610,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2180,Z7531,Z2180,Z2180⟩,Z3317⟩,⟨⟨(R Z507 u73 73),Z5216,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u32 Z1523 32),Z6856,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2364 48),(R Z7752 u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3517⟩,⟨⟨Z720,Z5473,Z720,Z720⟩,⟨Z1765,Z7207,Z1765,Z1765⟩,Z2661,Z3824⟩,⟨⟨Z1002,Z6202,Z1002,Z1002⟩,⟨(R u6 Z1934 6),(R Z7375 u123 123),(R u6 Z1934 6),(R u6 Z1934 6)⟩,(R u127 Z2830 127),Z4804⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4877,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1041,Z6314,Z1041,Z1041⟩,⟨Z1998,Z7418,Z1998,Z1998⟩,(R u57 (R u49 Z2901 49) 57)⟩,⟨⟨Z300,Z5104,Z300,Z300⟩,⟨Z1321,Z6751,Z1321,Z1321⟩,⟨Z2237,(R Z7561 u122 122),Z2237,Z2237⟩,Z3378⟩,⟨⟨(R Z561 u73 73),Z5260,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1600 96),Z7061,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R Z7791 u122 122),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3635⟩,⟨⟨Z775,Z5745,Z775,Z775⟩,⟨Z1820,(R Z7262 u122 122),Z1820,Z1820⟩,(R u125 (R u113 Z2724 113) 125),Z3879⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4932,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1139,Z6386,Z1139,Z1139⟩,⟨(R u48 Z2035 48),(R Z7466 u123 123),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3056⟩,⟨⟨Z349,Z5145,Z349,Z349⟩,⟨(R u89 Z1398 89),Z6784,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u112 Z2285 112),Z7606,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3434⟩,⟨⟨Z613,Z5287,Z613,Z613⟩,⟨(R u96 Z1644 96),(R Z7134 u122 122),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R u112 (R Z2487 u104 104) 112) u128 128),Z7819,(R (R u112 (R Z2487 u104 104) 112) u128 128),(R (R u112 (R Z2487 u104 104) 112) u128 128)⟩,Z3703⟩,⟨⟨Z921,Z5994,Z921,Z921⟩,⟨Z1860,(R Z7288 u123 123),Z1860,Z1860⟩,Z2775,Z4751⟩⟩,⟨⟨⟨Z158,Z5015,Z158,Z158⟩,⟨Z1191,Z6550,Z1191,Z1191⟩,⟨Z2145,Z7492,Z2145,Z2145⟩,(R Z3182 u61 61)⟩,⟨⟨Z472,Z5194,Z472,Z472⟩,⟨(R u96 Z1457 96),(R Z6816 u123 123),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u125 Z2337 125),(R (R Z7630 u122 122) u123 123),(R u125 Z2337 125),(R u125 Z2337 125)⟩,Z3491⟩,⟨⟨(R Z666 u73 73),Z5377,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7168 u123 123),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R u113 Z2613 113),Z3794⟩,⟨⟨Z969,Z6142,Z969,Z969⟩,⟨Z1906,Z7325,Z1906,Z1906⟩,(R (R Z2811 u53 53) u63 63),Z4776⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5069,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1229 96),Z6630,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2186 u122 122),(R Z7537 u123 123),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3321⟩,⟨⟨Z512,Z5224,Z512,Z512⟩,⟨(R u32 Z1535 32),(R Z6861 u123 123),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2378 112),(R Z7761 u123 123),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3525⟩,⟨⟨Z736,Z5481,Z736,Z736⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7213 u123 123),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2670,Z3829⟩,⟨⟨Z1017,Z6218,Z1017,Z1017⟩,⟨Z1955,(R Z7380 u122 122),Z1955,Z1955⟩,Z2836,Z4808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4910,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z6330,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z2015,Z7446,Z2015,Z2015⟩,(R u57 Z2953 57)⟩,⟨⟨Z320,Z5110,Z320,Z320⟩,⟨(R u89 Z1335 89),Z6759,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2241 u123 123),Z7589,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3388⟩,⟨⟨Z567,Z5264,Z567,Z567⟩,⟨(R u96 Z1604 96),Z7086,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7799,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3644⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5883,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1828,(R Z7269 u122 122),Z1828,Z1828⟩,Z2750,Z4172⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4942,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1146 u70 70) u85 85),Z6414,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u48 Z2048 48),(R Z7471 u122 122),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z353,Z5154,Z353,Z353⟩,⟨(R u32 Z1424 32),(R Z6791 u123 123),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2310,Z7613,Z2310,Z2310⟩,Z3445⟩,⟨⟨Z618,Z5304,Z618,Z618⟩,⟨(R u96 Z1649 96),(R Z7149 u122 122),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2511 113),(R Z7824 u122 122),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3735⟩,⟨⟨(R Z930 u81 81),Z6010,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1869 u104 104),Z7301,(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2779,Z4758⟩⟩,⟨⟨⟨(R Z162 u3 3),Z5057,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R Z1196 u85 85),Z6574,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2156,(R Z7498 u122 122),Z2156,Z2156⟩,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z481 u9 9),Z5200,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R (R Z1489 u25 25) u61 61),Z6844,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R u125 Z2341 125),Z7741,(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3498⟩,⟨⟨Z671,Z5395,Z671,Z671⟩,⟨Z1752,Z7181,Z1752,Z1752⟩,Z2628,Z3810⟩,⟨⟨(R Z984 u81 81),(R Z6158 u122 122),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1920,Z7354,Z1920,Z1920⟩,Z2819,Z4782⟩⟩,⟨⟨⟨(R u6 Z258 6),Z5075,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u96 Z1238 96),Z6654,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2203,Z7542,Z2203,Z2203⟩,Z3326⟩,⟨⟨Z531,Z5230,Z531,Z531⟩,⟨(R u96 Z1556 96),(R Z6866 u122 122),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2388 112),Z7770,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3594⟩,⟨⟨Z740,Z5548,Z740,Z740⟩,⟨Z1798,Z7221,Z1798,Z1798⟩,Z2674,Z3854⟩,⟨⟨Z1022,Z6238,Z1022,Z1022⟩,⟨(R Z1971 u104 104),(R Z7390 u123 123),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2844,Z4819⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4916,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u21 (R u6 Z1098 6) 21),(R Z6342 u123 123),(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨Z2019,(R Z7451 u123 123),Z2019,Z2019⟩,Z2962⟩,⟨⟨Z328,Z5133,Z328,Z328⟩,⟨Z1347,Z6764,Z1347,Z1347⟩,⟨(R u48 Z2261 48),(R Z7594 u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3399⟩,⟨⟨Z581,Z5271,Z581,Z581⟩,⟨(R u127 (R u96 Z1608 96) 127),(R Z7093 u123 123),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u48 Z2468 48),(R Z7805 u122 122),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3654⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5923,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1846,Z7274,Z1846,Z1846⟩,(R (R Z2759 u50 50) u53 53),Z4733⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4957,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1161 21),Z6430,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7477 u123 123),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u127 (R u125 Z3135 125) 127)⟩,⟨⟨(R u6 Z365 6),Z5167,(R u6 Z365 6),(R u6 Z365 6)⟩,⟨(R u96 Z1440 96),(R Z6803 u122 122),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2326,Z7618,Z2326,Z2326⟩,Z3456⟩,⟨⟨Z634,Z5322,Z634,Z634⟩,⟨(R u96 Z1655 96),Z7154,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2552 113),(R (R Z7830 u122 122) u123 123),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3758⟩,⟨⟨(R Z934 u81 81),Z6102,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1893 u5 5) u33 33),Z7312,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,Z2783,Z4763⟩⟩,⟨⟨⟨Z179,Z5061,Z179,Z179⟩,⟨(R Z1200 u85 85),(R Z6590 u122 122),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2167,Z7524,Z2167,Z2167⟩,(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨⟨Z501,Z5208,Z501,Z501⟩,⟨(R u125 (R u89 Z1505 89) 125),Z6849,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨(R u48 Z2351 48),Z7748,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3505⟩,⟨⟨Z694,Z5425,Z694,Z694⟩,⟨Z1760,(R Z7200 u123 123),Z1760,Z1760⟩,Z2648,Z3818⟩,⟨⟨Z989,Z6178,Z989,Z989⟩,⟨(R u6 Z1928 6),Z7370,(R u6 Z1928 6),(R u6 Z1928 6)⟩,Z2823,Z4791⟩⟩,⟨⟨⟨(R u6 Z263 6),Z5088,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u96 Z1245 96),(R Z6694 u123 123),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2217,Z7547,Z2217,Z2217⟩,Z3337⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5236,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),(R Z6872 u123 123),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2403 48),Z7776,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3614⟩,⟨⟨Z749,Z5635,Z749,Z749⟩,⟨Z1811,(R Z7225 u123 123),Z1811,Z1811⟩,Z2678,Z3866⟩,⟨⟨Z1027,Z6262,Z1027,Z1027⟩,⟨(R (R Z1976 u70 70) u104 104),Z7402,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,Z2867,Z4853⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27943 ok27943)
