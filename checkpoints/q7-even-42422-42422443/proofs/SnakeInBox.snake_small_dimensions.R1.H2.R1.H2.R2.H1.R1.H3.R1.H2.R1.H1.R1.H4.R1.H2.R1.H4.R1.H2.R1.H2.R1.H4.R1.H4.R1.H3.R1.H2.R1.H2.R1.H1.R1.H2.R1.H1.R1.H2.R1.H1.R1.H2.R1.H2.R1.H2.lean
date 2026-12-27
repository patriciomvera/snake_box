import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s30798 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244397) (lf 8707709972986590625834) (lf 90117)) (node (lf 31339370061833) (lf 1116985074618040360) (lf 31339370061833) (lf 31339370061833)) (node (lf 120959836651660) (lf 14496292900) (lf 120959836651660) (lf 120959836651660)) (node (lf 140753663541484) (lf 76969035464716) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476885643) (lf 819747502097350696) (lf 9002857882564526833714) (lf 11476885643)) (node (lf 3288703017) (lf 131948912312364) (lf 3288703017) (lf 3288703017)) (node (lf 134704470319253) (lf 1004403883919212594) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303956283609) (lf 81370840072212) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3691192343) (lf 116559172075604) (lf 1098997069488488516) (lf 3691192343)) (node (lf 466985) (lf 1135024762163822678) (lf 466985) (lf 466985)) (node (lf 68725987057693) (lf 1099000917779185732) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 9002956945263654748180) (lf 2105591) (lf 2105591))) (node (node (lf 1319055) (lf 981901273039798296) (lf 1319055) (lf 1319055)) (node (lf 4094107697) (lf 122604942589964) (lf 4094107697) (lf 4094107697)) (node (lf 16040911047) (lf 7231790284410349322248) (lf 16040911047) (lf 16040911047)) (node (lf 3244337) (lf 1062952873400696868) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204363) (lf 3416479) (lf 118759201587248) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 8855392010868080934952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 1004400584578973734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 7305676342096147333132) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723147) (lf 10939531308) (lf 972886383511781432) (lf 5301723147)) (node (lf 8929061901273685835922) (lf 963865984212058158) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002018649834291348) (lf 1099000916571226162) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16980599003) (lf 882786895388868628) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959660571) (lf 131952334995552) (lf 990910679370924114) (lf 3959660571)) (node (lf 67623924949035) (lf 74773166325768) (lf 67623924949035) (lf 67623924949035)) (node (lf 1135028616763703452) (lf 1098987173548294214) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067577) (lf 91266444738596) (lf 8658067577) (lf 8658067577))) (node (node (lf 6509830173) (lf 6862945485923151052828) (lf 6509830173) (lf 6509830173)) (node (lf 15369674949) (lf 1004406080929234964) (lf 15369674949) (lf 15369674949)) (node (lf 16040960235) (lf 747672311913824264) (lf 16040960235) (lf 16040960235)) (node (lf 3522881) (lf 1062964968028782628) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 107214866432024) (lf 990895278289027120) (lf 10000343173)) (node (lf 33538124898317) (lf 1116988373152940076) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605092925651) (lf 1004403883382341674) (lf 133605092925651) (lf 133605092925651)) (node (lf 9298276040563618513108) (lf 972878683977482252) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10738581644) (lf 95668451147822) (lf 8707746011679214305340) (lf 10738581644)) (node (lf 7852204053) (lf 1080963973644025910) (lf 7852204053) (lf 7852204053)) (node (lf 136903762043093) (lf 1099000916973879352) (lf 136903762043093) (lf 136903762043093)) (node (lf 114852675792889672658419772) (lf 9002812830075578630164) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51129237020685) (lf 92361929850904) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227823600260169882) (lf 74773770788872) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 115455701016658) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 107756703318052) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 1134992876326191132) (lf 1368103) (lf 1368103)) (node (lf 4765294601) (lf 81370840555540) (lf 4765294601) (lf 4765294601)) (node (lf 13429788193594314407980) (lf 9002812823478508863496) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3195219) (lf 91266444820518) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1122313) (lf 878301993364799516) (lf 118761349333040) (lf 1122313)) (node (lf 61026049810471) (lf 113256140750892) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995624981) (lf 107764957872176) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 990910674673303564) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 102265520914490) (lf 1098981670956892220) (lf 1220629)) (node (lf 135802102669463) (lf 1117005965339394126) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410684874907) (lf 909834883244310596) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664527037) (lf 846758100785922068) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121508719730837) (lf 131948911886360) (lf 121508719730837) (lf 121508719730837)) (node (lf 8389107757) (lf 860285394758287372) (lf 8389107757) (lf 8389107757)) (node (lf 7047258181) (lf 1098999263142862940) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 846777889042399268) (lf 3391773) (lf 3391773))) (node (node (lf 1384489) (lf 8043744272225569259548) (lf 1384489) (lf 1384489)) (node (lf 15772377291) (lf 101161445556260) (lf 15772377291) (lf 15772377291)) (node (lf 16175194319) (lf 972886380290555912) (lf 16175194319) (lf 16175194319)) (node (lf 3318163) (lf 909820588183650346) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3277173) (lf 882798992432857130) (lf 155659)) (node (lf 89464347826477860678565896) (lf 783718700582027304) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 129757137633420) (lf 122610311200804) (lf 129757137633420) (lf 129757137633420)) (node (lf 17181843692) (lf 891789696731217932) (lf 17181843692) (lf 17181843692))) (node (node (lf 1155085) (lf 1134999476013858856) (lf 9002920932959310135346) (lf 1155085)) (node (lf 1466419) (lf 1135039055815114796) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 882803389875388466) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153058410315284696) (lf 6936723450620822208532) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14429642899) (lf 1135023667417153620) (lf 9003074065242245660740) (lf 14429642899)) (node (lf 3825541145) (lf 9298239996915272777818) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441861148) (lf 945864779774967878) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056439) (lf 1098997066267262996) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 1135023662652096536) (lf 1269903) (lf 1269903)) (node (lf 1441222253529661472) (lf 1099000914021089292) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 15503777959) (lf 765686706262540296) (lf 15503777959) (lf 15503777959)) (node (lf 3424565) (lf 118760409694244) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3359103) (lf 882806686598234160) (lf 1597587)) (node (lf 837765199679471754) (lf 9298140890235679752232) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 925793) (lf 1004406082137194534) (lf 925793) (lf 925793)) (node (lf 68727597867093) (lf 8707628891700623392780) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1433743) (lf 131948912074796) (lf 990910677626093624) (lf 1433743)) (node (lf 7852204083) (lf 1080959575597514798) (lf 7852204083) (lf 7852204083)) (node (lf 12618104422856248573974) (lf 1004410481391730744) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846250203) (lf 118757188304916) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 138551552344160) (lf 1062970472834891868) (lf 10537361547)) (node (lf 103916399648923) (lf 882810539452432392) (lf 103916399648923) (lf 103916399648923)) (node (lf 778327) (lf 118760813355082) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 828755793682972708) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319069) (lf 8855193845887406506012) (lf 1319069) (lf 1319069)) (node (lf 5839118407) (lf 891794096455729172) (lf 5839118407) (lf 5839118407)) (node (lf 16040943819) (lf 7305676339897124077576) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 129756868476964) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221666949) (lf 117660831105048) (lf 891820483057057840) (lf 13221666949)) (node (lf 26941055082509) (lf 100062001020972) (lf 26941055082509) (lf 26941055082509)) (node (lf 133604958691475) (lf 118760074985514) (lf 133604958691475) (lf 133604958691475)) (node (lf 1135041812513980628) (lf 7305757406889440149516) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5570207763) (lf 1135002774548742190) (lf 8707755018878469062716) (lf 5570207763)) (node (lf 7852040213) (lf 8043735281518988918842) (lf 7852040213) (lf 7852040213)) (node (lf 136354006221012) (lf 1004411581171810364) (lf 136354006221012) (lf 136354006221012)) (node (lf 139105067245789) (lf 7453313349478921994260) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127537679366701088780) (lf 954855485616750616) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4094124061) (lf 1098953083654496264) (lf 4094124061) (lf 4094124061)) (node (lf 1990887) (lf 120960775348316) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 120952453464100) (lf 3318163) (lf 3318163))) (node (node (lf 100617059377319) (lf 819740900531290140) (lf 100617059377319) (lf 100617059377319)) (node (lf 860229) (lf 1098983322371915796) (lf 860229) (lf 860229)) (node (lf 16980484331) (lf 9002839845076273135624) (lf 16980484331) (lf 16980484331)) (node (lf 3359063) (lf 6936804525309719674918) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11342520453) (lf 963877533110681628) (lf 129756868476976) (lf 11342520453)) (node (lf 96218744414351) (lf 963886874261880876) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045637) (lf 14497079344) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 1062926485121990668) (lf 16577650871) (lf 16577650871))) (node (node (lf 5704491029) (lf 1135009371618508858) (lf 891820485338775620) (lf 5704491029)) (node (lf 9076653869361651925142) (lf 963886874932985940) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 1004418178778546244) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131196) (lf 7748515297854340235284) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8117414157133615939724) (lf 95663954444312) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389107741) (lf 882782499154460684) (lf 8389107741) (lf 8389107741)) (node (lf 7315693605) (lf 134148204068959) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 118759604289572) (lf 3490079) (lf 3490079))) (node (node (lf 57727112241189) (lf 9150566931048665137180) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478159274122) (lf 107764957872164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 1062924286098735112) (lf 16040911055) (lf 16040911055)) (node (lf 3490145) (lf 1062942977795948586) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 972888581595545642) (lf 1138821)) (node (lf 101166412513416) (lf 819747497601056808) (lf 101166412513416) (lf 101166412513416)) (node (lf 7449731143) (lf 129755190755364) (lf 7449731143) (lf 7449731143)) (node (lf 7718199347) (lf 990868890009763852) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887652997285959254020) (lf 102265520603180) (lf 972880885953560632) (lf 9887652997285959254020)) (node (lf 102816619585683) (lf 7822347324439237607470) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510330671253) (lf 118759201955890) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315055288) (lf 6936741465019331723284) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 963870385950048390) (lf 1080981571400237142) (lf 9002956972751445442630) (lf 963870385950048390)) (node (lf 12416630952) (lf 105015709261880) (lf 12416630952) (lf 12416630952)) (node (lf 121510733455517) (lf 990900776048754758) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023663) (lf 1062930883168501780) (lf 2023663) (lf 2023663))) (node (node (lf 1564823) (lf 1117012562409111576) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 860280997248581652) (lf 614467) (lf 614467)) (node (lf 66528037642281) (lf 846751500763168776) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522871) (lf 1098986069003108388) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483101701) (lf 3506559) (lf 118759604289584) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 9150666016837537234984) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026216531) (lf 1004418176765280294) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434676557187077582389332) (lf 891789696731316236) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745222791) (lf 138549404860460) (lf 9003002001051137835064) (lf 11745222791)) (node (lf 3422855189) (lf 9298239972726016966702) (lf 3422855189) (lf 3422855189)) (node (lf 119311441649815) (lf 1004418177973239864) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 1098959680723877908) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 1135043458626453624) (lf 1062970465587101788) (lf 14698111123)) (node (lf 102816351084699) (lf 1004411577682149384) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 1004423676739420234) (lf 1827023) (lf 1827023)) (node (lf 1056881) (lf 909820588183601188) (lf 1056881) (lf 1056881))) (node (node (lf 417827) (lf 837755296490553372) (lf 417827) (lf 417827)) (node (lf 118211393151111) (lf 945837291984273428) (lf 118211393151111) (lf 118211393151111)) (node (lf 15772246187) (lf 828737101985349640) (lf 15772246187) (lf 15772246187)) (node (lf 3244363) (lf 1098999263142838308) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10134560903) (lf 136352529055768) (lf 107759119401008) (lf 10134560903)) (node (lf 59926672416781) (lf 954865381221548076) (lf 59926672416781) (lf 59926672416781)) (node (lf 8929206034056162730178) (lf 93465468461098) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147495) (lf 9002857861673805905932) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 107214598307894) (lf 945859282820808764) (lf 12013707411)) (node (lf 31339772796967) (lf 9298239979323086733370) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 103361073111100) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067049149) (lf 828743702276407316) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 103914386186389) (lf 1116985074618007576) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389107771) (lf 105012755988492) (lf 8389107771) (lf 8389107771)) (node (lf 1925315) (lf 129756868477023) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 828760191729549348) (lf 3293453) (lf 3293453))) (node (node (lf 127005875314855) (lf 7822347314543632957468) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175328519692063694914) (lf 122606686879780) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484325) (lf 972880882732335112) (lf 16980484325) (lf 16980484325)) (node (lf 3539287) (lf 9002857875967457067046) (lf 3539287) (lf 3539287)))) (node (node (node (lf 5033271307) (lf 107212853477404) (lf 1098999263142838320) (lf 5033271307)) (node (lf 855780147877691534) (lf 1117009263874179116) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510599237843) (lf 6980100144) (lf 121510599237843) (lf 121510599237843)) (node (lf 13872528070710259515496) (lf 828743699055018004) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 85771907383428) (lf 981897981551394894) (lf 8117477227315245695044) (lf 85771907383428)) (node (lf 466999) (lf 9298140914424935563348) (lf 466999) (lf 466999)) (node (lf 53332555817045) (lf 1004423676336767044) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445872510601273245884) (lf 9002893894868871446548) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 778273) (lf 1116992771199516696) (lf 778273) (lf 778273)) (node (lf 16912982202) (lf 909804096918732812) (lf 16912982202) (lf 16912982202)) (node (lf 16443613413) (lf 630578717038575624) (lf 16443613413) (lf 16443613413)) (node (lf 3309861) (lf 1098979471933243428) (lf 3309861) (lf 3309861))) (node (node (lf 57728185999399) (lf 9298239962830412316700) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906611403) (lf 108858027065380) (lf 15906611403) (lf 15906611403)) (node (lf 1974385) (lf 6936642381429482881036) (lf 1974385) (lf 1974385)) (node (lf 3195235) (lf 6936804527508742930474) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1062968270724628522) (lf 1138823)) (node (lf 32438747504683) (lf 927833888658145320) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998051014) (lf 134148203995172) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662515) (lf 765688905688498188) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537246853) (lf 116561319460908) (lf 7748515317645549535288) (lf 10537246853)) (node (lf 837769598262853778) (lf 9298086850338686091310) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8117540287063797563540) (lf 97863514972210) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389615675) (lf 9002776801278559600660) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330428896601853558792) (lf 1080983770423492698) (lf 8117513259410799607882) (lf 10330428896601853558792)) (node (lf 16644513960) (lf 1004379691844468744) (lf 16644513960) (lf 16644513960)) (node (lf 16980353237) (lf 122608834904134) (lf 16980353237) (lf 16980353237)) (node (lf 1958079) (lf 828753594659684388) (lf 1958079) (lf 1958079))) (node (node (lf 8191210140627507527822) (lf 138546787385368) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 860288693830090772) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 74773770305544) (lf 1925227) (lf 1925227)) (node (lf 3375425) (lf 1098987168514752548) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 10939105304) (lf 1098979471933243440) (lf 2483200005)) (node (lf 59926672416811) (lf 927837185984806956) (lf 59926672416811) (lf 59926672416811)) (node (lf 102158438002440724053245970) (lf 1098983323579875366) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028069) (lf 76972793659404) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10805682313) (lf 927848737299611694) (lf 7305793462074738245692) (lf 10805682313)) (node (lf 4094107669) (lf 8855392018564662329398) (lf 4094107669) (lf 4094107669)) (node (lf 8191327264458147414166) (lf 101162049855544) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329366077) (lf 7305712375291212873748) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1286173) (lf 954848888546885656) (lf 1286173) (lf 1286173)) (node (lf 7010609527555859234970) (lf 122610043125768) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942187) (lf 1098989367538212938) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 1098971775351734308) (lf 17249018097) (lf 17249018097))) (node (node (lf 3020234789) (lf 981870486713892892) (lf 3020234789) (lf 3020234789)) (node (lf 1035945575395639430) (lf 122610043224084) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930605) (lf 118756382998536) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211601) (lf 6936741474914936373286) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355835527) (lf 138551552344088) (lf 990900775847247920) (lf 13355835527)) (node (lf 59927477723149) (lf 1135009369000722476) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929206034056095482002) (lf 1099000916034355242) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 8707754992490189996044) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013756563) (lf 927848738104918074) (lf 1098997068951617596) (lf 12013756563)) (node (lf 101717107957927) (lf 963883576398102606) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 891820491177246788) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224653533) (lf 7305757411287486660628) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506840682645) (lf 116553870049304) (lf 121506840682645) (lf 121506840682645)) (node (lf 499757) (lf 860280996711710732) (lf 499757) (lf 499757)) (node (lf 8929278100447367282850) (lf 120953259155548) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408153) (lf 118759201587236) (lf 3408153) (lf 3408153))) (node (node (lf 8486322024707362447522) (lf 8043735265026314502172) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291233317385788735498) (lf 14965669924) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 7305793433487435923464) (lf 7584210991) (lf 7584210991)) (node (lf 3178845) (lf 828755793683021866) (lf 3178845) (lf 3178845)))) (node (node (node (lf 11476770955) (lf 92361929850915) (lf 972878686527619122) (lf 11476770955)) (node (lf 3288719405) (lf 1080981565829988396) (lf 3288719405) (lf 3288719405)) (node (lf 121510330785989) (lf 129757338239024) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872528070710125199416) (lf 909808493555646484) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 954848892909928580) (lf 1117005970372755534) (lf 945863680867319876) (lf 954848892909928580)) (node (lf 3825655833) (lf 9298239993616737894484) (lf 3825655833) (lf 3825655833)) (node (lf 51133398294557) (lf 1062957277017636932) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007711) (lf 972888580119150612) (lf 1007711) (lf 1007711))) (node (node (lf 778263) (lf 113256140750872) (lf 778263) (lf 778263)) (node (lf 16912982172) (lf 118756651819020) (lf 16912982172) (lf 16912982172)) (node (lf 1892455) (lf 666607514057605128) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 945859281344233508) (lf 3162411) (lf 3162411))) (node (node (lf 57727649128485) (lf 927833887449907240) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832672909) (lf 115461539381284) (lf 14832672909) (lf 14832672909)) (node (lf 7584194609) (lf 8707529812508821061644) (lf 7584194609) (lf 7584194609)) (node (lf 3178857) (lf 7453331375972059414570) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 286725) (lf 3309933) (lf 9002857878166480322602) (lf 286725)) (node (lf 57728186064937) (lf 1134999473395957800) (lf 57728186064937) (lf 57728186064937)) (node (lf 129755929673868) (lf 14967046180) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175186156) (lf 828739301008506892) (lf 16175186156) (lf 16175186156))) (node (node (lf 13624369291) (lf 954870334661230632) (lf 972885283597484082) (lf 13624369291)) (node (lf 7583703085) (lf 136347495694380) (lf 7583703085) (lf 7583703085)) (node (lf 121510599237829) (lf 860290894866645042) (lf 121510599237829) (lf 121510599237829)) (node (lf 141303956283577) (lf 1062930883167944724) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5838675991) (lf 116561319559252) (lf 9003002007648207601732) (lf 5838675991)) (node (lf 466969) (lf 1080983764853325914) (lf 466969) (lf 466969)) (node (lf 68725718556701) (lf 909835989198389318) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105583) (lf 990910675210174484) (lf 2105583) (lf 2105583))) (node (node (lf 1564833) (lf 116554675683352) (lf 1564833) (lf 1564833)) (node (lf 1441184869865881632) (lf 1062926485121916940) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 16040911015) (lf 666607518621007880) (lf 16040911015) (lf 16040911015)) (node (lf 3326257) (lf 1098981670956531748) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1335435) (lf 3441021) (lf 1062947375842476080) (lf 1335435)) (node (lf 90068884532266470469812234) (lf 9298113868637915480104) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 794703) (lf 860288695038050342) (lf 794703) (lf 794703)) (node (lf 16309182643) (lf 7453250294686092181516) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 13087014956) (lf 891813888269008952) (lf 5301985295)) (node (lf 4094107699) (lf 8855401021365870575662) (lf 4094107699) (lf 4094107699)) (node (lf 1761367) (lf 1004406083345154104) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 891794094777827348) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107144219) (lf 131954482479200) (lf 1098997070428012626) (lf 6107144219)) (node (lf 11585104750433446281242) (lf 122604673597448) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1826911) (lf 1098987168514957382) (lf 1826911) (lf 1826911)) (node (lf 8658067569) (lf 1062940778772611108) (lf 8658067569) (lf 8658067569))) (node (node (lf 270361) (lf 7822176177757792567324) (lf 270361) (lf 270361)) (node (lf 14295801989) (lf 882810540257738772) (lf 14295801989) (lf 14295801989)) (node (lf 16846266603) (lf 765686706665242632) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 1098993765584617508) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 113262784528408) (lf 103361072824368) (lf 13221568645)) (node (lf 59927477723179) (lf 1135002771930857516) (lf 59927477723179) (lf 59927477723179)) (node (lf 118211795902611) (lf 882810541734133802) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982863588) (lf 8707691942095406694412) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10738581640) (lf 107214061436974) (lf 9002893916859104002108) (lf 10738581640)) (node (lf 4093943829) (lf 1135007169977778230) (lf 4093943829) (lf 4093943829)) (node (lf 136354006221012) (lf 882810542942093372) (lf 136354006221012) (lf 136354006221012)) (node (lf 114852675792889672658288700) (lf 6936804515414115024916) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569877) (lf 783718697226534936) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 122604674154504) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 122609640210514) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 108856349163556) (lf 3227907) (lf 3227907))) (node (node (lf 30239724216359) (lf 7600842270470639566876) (lf 30239724216359) (lf 30239724216359)) (node (lf 860231) (lf 122605479460884) (lf 860231) (lf 860231)) (node (lf 13429788191944845590572) (lf 7231952413996934955016) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3227987) (lf 1098969576328527910) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1677795335) (lf 837759151358033948) (lf 1098993765584617520) (lf 1677795335)) (node (lf 11142328842871013457934) (lf 1080977167783411756) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 64327135158341) (lf 107758515421232) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 118756651892748) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946361877) (lf 107214866743354) (lf 7748524331441874059332) (lf 1946361877)) (node (lf 100617327796375) (lf 1135020364117311566) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855771) (lf 1004413780731969604) (lf 138003407855771) (lf 138003407855771)) (node (lf 139104664395965) (lf 8707709960891962720276) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719730829) (lf 136347495268376) (lf 121508719730829) (lf 121508719730829)) (node (lf 8389107741) (lf 1004403881369075724) (lf 8389107741) (lf 8389107741)) (node (lf 7047258149) (lf 129749620686943) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 882806686598234148) (lf 3490077) (lf 3490077))) (node (node (lf 26940786663461) (lf 963856088607408156) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698504331) (lf 122607894986788) (lf 14698504331) (lf 14698504331)) (node (lf 16175194287) (lf 891787499989942280) (lf 16175194287) (lf 16175194287)) (node (lf 3375457) (lf 118758664699946) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 286739) (lf 3309941) (lf 8707746001783609655338) (lf 286739)) (node (lf 101716168335497) (lf 8855220874082240544808) (lf 101716168335497) (lf 101716168335497)) (node (lf 1695823) (lf 12818645028) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 909804095509135372) (lf 1990771) (lf 1990771))) (node (node (lf 1206980094170578948) (lf 95668450738220) (lf 1098997068280528946) (lf 1206980094170578948)) (node (lf 3959873587) (lf 1135043453861691436) (lf 3959873587) (lf 3959873587)) (node (lf 119311307415701) (lf 891817741525762098) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153058410315284664) (lf 9002758786880050085908) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282159239) (lf 981902379597906006) (lf 7748542346939895201862) (lf 12282159239)) (node (lf 8120639529) (lf 1117024657037197408) (lf 8120639529) (lf 8120639529)) (node (lf 12839492372788973043740) (lf 1004418178912763974) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056431) (lf 990873288862040084) (lf 2056431) (lf 2056431))) (node (node (lf 1564827) (lf 117654187327512) (lf 1564827) (lf 1564827)) (node (lf 1441222253261226016) (lf 105013292859412) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 1108016365720617126) (lf 74770012209160) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359031) (lf 990899676335603748) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 891813885987192880) (lf 7158066364012550996100)) (node (lf 1053944579064422562) (lf 1080956277062631464) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 184725470445646) (lf 1004410480183771174) (lf 184725470445646) (lf 184725470445646)) (node (lf 8389599349) (lf 801717702841729036) (lf 8389599349) (lf 8389599349))) (node (node (lf 1695887) (lf 131954482479148) (lf 118759604682808) (lf 1695887)) (node (lf 4094058533) (lf 1116988373153349678) (lf 4094058533) (lf 4094058533)) (node (lf 119311441748167) (lf 891813887665029176) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250171) (lf 990873288056373268) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 1117024662070427760) (lf 1098999269853921372) (lf 12550643867)) (node (lf 138001394393267) (lf 882780300131205128) (lf 138001394393267) (lf 138001394393267)) (node (lf 778319) (lf 118760812568650) (lf 778319) (lf 778319)) (node (lf 8658034785) (lf 846770192460890148) (lf 8658034785) (lf 8658034785))) (node (node (lf 303139) (lf 9297915703657241051164) (lf 303139) (lf 303139)) (node (lf 56630687948871) (lf 1004411578487455764) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943787) (lf 7453250292487068925960) (lf 16040943787) (lf 16040943787)) (node (lf 3342661) (lf 134154915053604) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 119859854393368) (lf 945863679390810160) (lf 2617319431)) (node (lf 59926672416805) (lf 1080963973643681836) (lf 59926672416805) (lf 59926672416805)) (node (lf 133605361377491) (lf 118758665084970) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982748884) (lf 972880883000770572) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5570453523) (lf 927848737836482614) (lf 9002902924058358759484) (lf 5570453523)) (node (lf 11363716799950966112292) (lf 954865382027067450) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 16644776150) (lf 118760075132988) (lf 16644776150) (lf 16644776150)) (node (lf 139105067245757) (lf 7748461254658811691028) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736280084) (lf 981877083783626776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107771) (lf 1099000913752653832) (lf 8389107771) (lf 8389107771)) (node (lf 1892547) (lf 14496366687) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 6979715108) (lf 3326211) (lf 3326211))) (node (node (lf 96218610196615) (lf 837755299040804892) (lf 96218610196615) (lf 96218610196615)) (node (lf 565257) (lf 1098959680724262932) (lf 565257) (lf 565257)) (node (lf 139104396091621) (lf 7231970428395444469768) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408215) (lf 972878685722312742) (lf 3408215) (lf 3408215)))) (node (node (node (lf 92368171745412) (lf 981874339434151964) (lf 134154915053616) (lf 92368171745412)) (node (lf 131403384971431) (lf 981901273039798316) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995510293) (lf 14967046192) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 765693303332306964) (lf 2039929) (lf 2039929))) (node (node (lf 83418980732527781374738436) (lf 1135014320964337722) (lf 8707755023276515573828) (lf 83418980732527781374738436)) (node (lf 9076653869361651826838) (lf 8855401042256591503444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 118760409915460) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 972885281584218132) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117414155484147122316) (lf 1080959575597105176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570745373) (lf 1004410478438940684) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852564549) (lf 134155384815720) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 990893079265738788) (lf 3178789) (lf 3178789))) (node (node (lf 31339370061863) (lf 9298140883638609985564) (lf 31339370061863) (lf 31339370061863)) (node (lf 14832722117) (lf 107758515421220) (lf 14832722117) (lf 14832722117)) (node (lf 16040911023) (lf 666609713080860684) (lf 16040911023) (lf 16040911023)) (node (lf 3514795) (lf 6936777505910978658346) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 909820590197129258) (lf 1204357)) (node (lf 101166412513416) (lf 8855256902879259574312) (lf 101166412513416) (lf 101166412513416)) (node (lf 61028197556295) (lf 129749620613156) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 76972793561100) (lf 16577896691) (lf 16577896691))) (node (node (lf 1206988891270258692) (lf 113260637044780) (lf 846777891995222072) (lf 1206988891270258692)) (node (lf 133603213631667) (lf 927837187193028654) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206549) (lf 122610043469874) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153058410180837560) (lf 7453250299084138692628) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 31337759285257) (lf 1135024766928781398) (lf 990910678565617734) (lf 31337759285257)) (node (lf 16644513974) (lf 107764958093380) (lf 16644513974) (lf 16644513974)) (node (lf 16980353243) (lf 1004423676470984774) (lf 16980353243) (lf 16980353243)) (node (lf 2023647) (lf 1098959680724336660) (lf 2023647) (lf 2023647))) (node (node (lf 1826967) (lf 1135026961187029016) (lf 1826967) (lf 1826967)) (node (lf 680003) (lf 105013292957716) (lf 680003) (lf 680003)) (node (lf 7584161833) (lf 882780298319003656) (lf 7584161833) (lf 7584161833)) (node (lf 3359035) (lf 118760543928356) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 990893079265738800) (lf 1409392645)) (node (lf 26941055131685) (lf 9298239969427482083368) (lf 26941055131685) (lf 26941055131685)) (node (lf 50033618214931) (lf 122610043371558) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028083) (lf 909804095509233676) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706439) (lf 138551552344108) (lf 1062950674377801784) (lf 13892706439)) (node (lf 7852154917) (lf 837769592691966006) (lf 7852154917) (lf 7852154917)) (node (lf 135804116164807) (lf 118760075100216) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084845) (lf 6789203541226405904404) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627467) (lf 756690501989793816) (lf 1099008059235991656) (lf 12550627467)) (node (lf 138001260109995) (lf 909801897895477256) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 111057654505546) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056865) (lf 118758664650788) (lf 1056865) (lf 1056865))) (node (node (lf 1368227) (lf 927827290380140572) (lf 1368227) (lf 1368227)) (node (lf 1035945575865442498) (lf 1004418175557320724) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9224444023324234301610) (lf 846751500763267080) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260747) (lf 129749620686884) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208302727) (lf 138546786885656) (lf 1062957271447273520) (lf 11208302727)) (node (lf 33538124849165) (lf 102261024309292) (lf 33538124849165) (lf 33538124849165)) (node (lf 8043744303020015894674) (lf 122606955855914) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147479) (lf 972885281047347212) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 1080971125167358006) (lf 990910677894529084) (lf 14161191059)) (node (lf 30239992635415) (lf 8043735292514105196622) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626072694859) (lf 122608163815484) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304224719085) (lf 8707691946493453205524) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506572230805) (lf 95660598984728) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064438813) (lf 122604942032908) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925283) (lf 134154915668084) (lf 1925283) (lf 1925283)) (node (lf 3326221) (lf 846774590507466788) (lf 3326221) (lf 3326221))) (node (node (lf 100617059360903) (lf 8043708243428550230044) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175256455500754599946) (lf 105014769303588) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1135039063399416036) (lf 846751503716155400) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359067) (lf 882796793409601574) (lf 3359067) (lf 3359067)))) (node (node (node (lf 5033517067) (lf 1116999920441557020) (lf 129749620686896) (lf 5033517067)) (node (lf 1071961176664260774) (lf 1135023662652096556) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530437) (lf 14966128688) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955258445950943288) (lf 846758097832935444) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 954848892909928580) (lf 113260637192270) (lf 9002920942854914785348) (lf 954848892909928580)) (node (lf 3825655833) (lf 1080980466318442580) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057755) (lf 107764958167108) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056887) (lf 7748524305053594992660) (lf 1056887) (lf 1056887))) (node (node (lf 221207) (lf 102261024309272) (lf 221207) (lf 221207)) (node (lf 138551150198940) (lf 945832893937762316) (lf 138551150198940) (lf 138551150198940)) (node (lf 15906676933) (lf 6272523563778688778248) (lf 15906676933) (lf 15906676933)) (node (lf 3326245) (lf 882808885621522468) (lf 3326245) (lf 3326245))) (node (node (lf 57727112241161) (lf 783718697226567720) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832722061) (lf 122608834625572) (lf 14832722061) (lf 14832722061)) (node (lf 62129856913457) (lf 7453151215494289850380) (lf 62129856913457) (lf 62129856913457)) (node (lf 3228003) (lf 972878685990748202) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1062942977796407338) (lf 1204359)) (node (lf 25841543503883) (lf 8855364989270316662824) (lf 25841543503883) (lf 25841543503883)) (node (lf 999912930287337614) (lf 134155384815652) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880275) (lf 6789167508031340363788) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155205) (lf 117660831105068) (lf 972885284000137272) (lf 1155205)) (node (lf 1089973376620322978) (lf 8043735274921919152174) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9003002018649834406036) (lf 122607492726834) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8255135803) (lf 801722100888240148) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428900450345598984) (lf 1117012567442522202) (lf 9002956974950468698186) (lf 10330428900450345598984)) (node (lf 1531963) (lf 860268901815189512) (lf 1531963) (lf 1531963)) (node (lf 14832803997) (lf 1062958376529264710) (lf 14832803997) (lf 14832803997)) (node (lf 1827007) (lf 846767993437601828) (lf 1827007) (lf 1827007))) (node (node (lf 1318945) (lf 1117024657037197336) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 828743701672427540) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 1062924286098178056) (lf 7315742795) (lf 7315742795)) (node (lf 3408193) (lf 1062960569982205988) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 13086588952) (lf 882808885621522480) (lf 4630683653)) (node (lf 33538124898341) (lf 954858784151683116) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438020455122562727954) (lf 1099000915765919782) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028053) (lf 1062926485121531916) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 87970460827784) (lf 954870335063883822) (lf 7748515319844572790844) (lf 87970460827784)) (node (lf 7852236857) (lf 963870382258569270) (lf 7852236857) (lf 7852236857)) (node (lf 9076798002144061571222) (lf 122607895380024) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329235005) (lf 972875385979420692) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129237069845) (lf 981870486713761816) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224227824150620029098) (lf 990866691188293640) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 118761349439570) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304157634800) (lf 97859890708516) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 3020201989) (lf 85768349777948) (lf 3020201989) (lf 3020201989)) (node (lf 8486466157489704943750) (lf 990896931314827284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 74773770403848) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260753) (lf 828753594659766310) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11208417415) (lf 89620667007004) (lf 108858631045168) (lf 11208417415)) (node (lf 1433647) (lf 954876376337989676) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 122607492284464) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 972888579582279692) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 954870335869190202) (lf 8707854098070271393852) (lf 14161240211)) (node (lf 101717107957911) (lf 8855401038958056620110) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139091) (lf 891820484734795844) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224653501) (lf 7453331363877431509012) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914654638221) (lf 117653515894808) (lf 103914654638221) (lf 103914654638221)) (node (lf 499741) (lf 765688908842614796) (lf 499741) (lf 499741)) (node (lf 1876069) (lf 122610311299164) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 97863514603556) (lf 3424537) (lf 3424537))) (node (node (lf 8486285992611741450374) (lf 954848889352650780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698537163) (lf 105015306240036) (lf 14698537163) (lf 14698537163)) (node (lf 7449731119) (lf 972885280778911752) (lf 7449731119) (lf 7449731119)) (node (lf 3195229) (lf 846770192460939306) (lf 3195229) (lf 3195229)))) (node (node (node (lf 13624254603) (lf 92369915838504) (lf 9002839868166017318962) (lf 13624254603)) (node (lf 62125695688749) (lf 119853210615852) (lf 62125695688749) (lf 62125695688749)) (node (lf 134705007206611) (lf 134148203995184) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775554777) (lf 945837291111481364) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 116558702747780) (lf 1135020368882270286) (lf 9002956971651933814852) (lf 116558702747780)) (node (lf 8120639543) (lf 981902372954128470) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605853) (lf 1062957271447494724) (lf 68725718605853) (lf 68725718605853)) (node (lf 974943) (lf 9002920916466635718676) (lf 974943) (lf 974943))) (node (node (lf 10551960966120767406094) (lf 1080977167783411736) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1564859) (lf 122610043158540) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 6567707497755597504520) (lf 7047274567) (lf 7047274567)) (node (lf 3309867) (lf 118759872757796) (lf 3309867) (lf 3309867))) (node (node (lf 31338833158153) (lf 954855485616783400) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906414733) (lf 115455096930340) (lf 15906414733) (lf 15906414733)) (node (lf 7584161841) (lf 9002677717688710758412) (lf 7584161841) (lf 7584161841)) (node (lf 3211625) (lf 972880885014036522) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 548869) (lf 3342701) (lf 7305793452179133595690) (lf 548869)) (node (lf 57727649128457) (lf 7600842277067709333544) (lf 57727649128457) (lf 57727649128457)) (node (lf 129757137682572) (lf 120959097602084) (lf 129757137682572) (lf 129757137682572)) (node (lf 140753663541484) (lf 846753699786424332) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13624500363) (lf 92369916264488) (lf 9002893911361545863218) (lf 13624500363)) (node (lf 7583703081) (lf 138546787385388) (lf 7583703081) (lf 7583703081)) (node (lf 134705007239381) (lf 1004406082942500914) (lf 134705007239381) (lf 134705007239381)) (node (lf 136905641107641) (lf 1098959680723779604) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5838921751) (lf 1080980471888609364) (lf 1062957271447568452) (lf 5838921751)) (node (lf 991289) (lf 1117012562409160794) (lf 991289) (lf 991289)) (node (lf 12839492374438441861204) (lf 909835982755938374) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105567) (lf 118757188763668) (lf 2105567) (lf 2105567))) (node (node (lf 1826977) (lf 1080980466318344216) (lf 1826977) (lf 1826977)) (node (lf 1441222253529727024) (lf 1098983321835044876) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 16577781959) (lf 9002677715489687502856) (lf 16577781959) (lf 16577781959)) (node (lf 3277107) (lf 891820483057057828) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1597579) (lf 3506557) (lf 1098976173398310960) (lf 1597579)) (node (lf 102816082649227) (lf 981877084186689576) (lf 102816082649227) (lf 102816082649227)) (node (lf 925775) (lf 1004403883113906214) (lf 925775) (lf 925775)) (node (lf 9224480056519836713138) (lf 972870987395973132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171595) (lf 131948911886371) (lf 972888582535069752) (lf 1171595)) (node (lf 3825623077) (lf 981880382721572910) (lf 3825623077) (lf 3825623077)) (node (lf 47834326425623) (lf 882810542673657912) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846315739) (lf 909808493555744788) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 136352529055840) (lf 1098993765584797778) (lf 6107389979)) (node (lf 11585104750433446215706) (lf 1004393985495842824) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 794719) (lf 1099000917913403462) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 1098969576328445988) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830169) (lf 8043537106642709839900) (lf 6509830169) (lf 6509830169)) (node (lf 15369543813) (lf 882786897200971796) (lf 15369543813) (lf 15369543813)) (node (lf 15906726091) (lf 6936741458422261956616) (lf 15906726091) (lf 15906726091)) (node (lf 3178821) (lf 120960775323684) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 116561319460888) (lf 1062952873400696880) (lf 10000375941)) (node (lf 59926403964941) (lf 927841584031383596) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605361361107) (lf 882798991828877354) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135043461982863572) (lf 9002839847275296391180) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10738565256) (lf 1080959579020197934) (lf 972886383780216892) (lf 10738565256)) (node (lf 7852236837) (lf 9150666024534118629430) (lf 7852236837) (lf 7852236837)) (node (lf 14564376788) (lf 882808887433527356) (lf 14564376788) (lf 14564376788)) (node (lf 114852675792889672121417788) (lf 7231952420594004721684) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569869) (lf 819747494782369816) (lf 51131384569869) (lf 51131384569869)) (node (lf 499771) (lf 1062924286098661384) (lf 499771) (lf 499771)) (node (lf 1876131) (lf 1062964968028889170) (lf 1876131) (lf 1876131)) (node (lf 3252619) (lf 111055640854564) (lf 3252619) (lf 3252619))) (node (node (lf 88859811084653856798556166) (lf 783712103512260636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581641) (lf 1062954525352886292) (lf 581641) (lf 581641)) (node (lf 13429788193594314358828) (lf 972878683709046792) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3277139) (lf 6936777503711955402790) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2751668233) (lf 927848736091652124) (lf 120960775323696) (lf 2751668233)) (node (lf 11142328842871013425166) (lf 1117005965339246636) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 46734814781461) (lf 108864469516336) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 1062968268711362572) (lf 16577781975) (lf 16577781975))) (node (node (lf 46731190542357) (lf 1080966176089964602) (lf 972886384317087812) (lf 46731190542357)) (node (lf 135801968418983) (lf 9150666037728258162766) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 945863686705791044) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104127525053) (lf 9002857866071852417044) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6936696433977169445004) (lf 138546786959384) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094009373) (lf 1004406080392364044) (lf 4094009373) (lf 4094009373)) (node (lf 7852630117) (lf 129757338239080) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 909828284765110308) (lf 3522845) (lf 3522845))) (node (node (lf 31338833174565) (lf 981870487116922908) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314800843) (lf 105015977410596) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 8707754990291166740488) (lf 16040943823) (lf 16040943823)) (node (lf 3408225) (lf 990885382684278826) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 891806191687614506) (lf 77978150488493595035746308)) (node (lf 12349415590) (lf 9297942731852075089960) (lf 12349415590) (lf 12349415590)) (node (lf 5302214727) (lf 6980100132) (lf 5302214727) (lf 5302214727)) (node (lf 8255348851) (lf 945832893064970252) (lf 8255348851) (lf 8255348851))) (node (node (lf 1206988890263601156) (lf 100066497314860) (lf 1098976173398753330) (lf 1206988890263601156)) (node (lf 63225878470707) (lf 8855256906177794457646) (lf 63225878470707) (lf 63225878470707)) (node (lf 134704738771093) (lf 1004411580500721714) (lf 134704738771093) (lf 134704738771093)) (node (lf 9445854497302812229816) (lf 765693303735009300) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14429642887) (lf 117658683703382) (lf 9002920943954426413126) (lf 14429642887)) (node (lf 8120639513) (lf 1135039055815114848) (lf 8120639513) (lf 8120639513)) (node (lf 14832853205) (lf 118760544133190) (lf 14832853205) (lf 14832853205)) (node (lf 2056415) (lf 8707854076080038838292) (lf 2056415) (lf 2056415))) (node (node (lf 1826971) (lf 1080981565829988376) (lf 1826971) (lf 1826971)) (node (lf 1597507) (lf 122605478903828) (lf 1597507) (lf 1597507)) (node (lf 8121032807) (lf 801715503818375176) (lf 8121032807) (lf 8121032807)) (node (lf 3424567) (lf 107759119400996) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3408255) (lf 909828284765110320) (lf 1089541)) (node (lf 1053937981793255562) (lf 1116985074618466344) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 1004411579695415334) (lf 1728595) (lf 1728595)) (node (lf 8121131093) (lf 828739301008605196) (lf 8121131093) (lf 8121131093))) (node (node (lf 11745222795) (lf 136350381572140) (lf 1062968271664152632) (lf 11745222795)) (node (lf 4094058517) (lf 1135002771931267118) (lf 4094058517) (lf 4094058517)) (node (lf 119311441748119) (lf 1004411580903374904) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846119099) (lf 81370840170516) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 1135039060579942512) (lf 129756868477032) (lf 14698127515)) (node (lf 103916399583387) (lf 891817738707189768) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 122610043666506) (lf 1827035) (lf 1827035)) (node (lf 1056889) (lf 882798990016725028) (lf 1056889) (lf 1056889))) (node (node (lf 319523) (lf 783712100156801052) (lf 319523) (lf 319523)) (node (lf 47834057990151) (lf 909808494965243924) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250187) (lf 765686710423339016) (lf 16846250187) (lf 16846250187)) (node (lf 3162443) (lf 120953259130916) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4765048839) (lf 10939531288) (lf 118760409694256) (lf 4765048839)) (node (lf 33538393350157) (lf 1116992771199516716) (lf 33538393350157) (lf 33538393350157)) (node (lf 120410953375891) (lf 990885382885965866) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 846753702739410956) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 954870335600754742) (lf 972888582803505212) (lf 10134659219)) (node (lf 11363716799950966112276) (lf 963872581281824826) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 16644776148) (lf 122610043551804) (lf 16644776148) (lf 16644776148)) (node (lf 139105067180253) (lf 972878684514353172) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127663781805736280076) (lf 92365419511832) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124077) (lf 860268902083624972) (lf 4094124077) (lf 4094124077)) (node (lf 1892515) (lf 14967046248) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 129749620228132) (lf 3178765) (lf 3178765))) (node (node (lf 127005338443943) (lf 8855274910680699322396) (lf 127005338443943) (lf 127005338443943)) (node (lf 7046995977) (lf 1099000914557960212) (lf 7046995977) (lf 7046995977)) (node (lf 16175177957) (lf 7305757404690416893960) (lf 16175177957) (lf 16175177957)) (node (lf 3424599) (lf 828753597881057318) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1138699) (lf 981891931620196380) (lf 120953259130928) (lf 1138699)) (node (lf 131403384971407) (lf 116554675683372) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045589) (lf 122610311200816) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528440393833) (lf 81367081975828) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 117108525670547) (lf 954876383787122766) (lf 9002902928456405270596) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 981901273442500692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 122610043617348) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513899808129212) (lf 8117450179329202356244) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8117414157133615890572) (lf 954863182198259736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139100906021021) (lf 891789698409218060) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564517) (lf 1099008059235991647) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 101162049536036) (lf 3195173) (lf 3195173))) (node (node (lf 26940786663433) (lf 1080949679992864796) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906463941) (lf 122608700391460) (lf 15906463941) (lf 15906463941)) (node (lf 16040714415) (lf 666609713886167052) (lf 16040714415) (lf 16040714415)) (node (lf 3539297) (lf 7453286339975785627690) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 9002920928561263624234) (lf 1335429)) (node (lf 12349415560) (lf 9150404808059149271080) (lf 12349415560) (lf 12349415560)) (node (lf 131405532717255) (lf 129757338239012) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 1062926485121433612) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537246859) (lf 113262784528428) (lf 9002857885863061717048) (lf 10537246859)) (node (lf 133602945163411) (lf 8855364992568851546158) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470204565) (lf 990896933328093234) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 8117333085738890510356) (lf 2056315) (lf 2056315))) (node (node (lf 84626873552489231146975240) (lf 119857706958938) (lf 118760544206918) (lf 84626873552489231146975240)) (node (lf 136351858475176) (lf 12818645087) (lf 136351858475176) (lf 136351858475176)) (node (lf 14832853149) (lf 108864469794886) (lf 14832853149) (lf 14832853149)) (node (lf 2023615) (lf 9003074038853966594068) (lf 2023615) (lf 2023615))) (node (node (lf 1564815) (lf 131948912312344) (lf 1564815) (lf 1564815)) (node (lf 1614019) (lf 860285395295158292) (lf 1614019) (lf 1614019)) (node (lf 8121032745) (lf 891787497707962376) (lf 8121032745) (lf 8121032745)) (node (lf 3506491) (lf 108858631045156) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 89620666875928) (lf 101162049536048) (lf 2483134469)) (node (lf 33538393350187) (lf 819750793317302316) (lf 33538393350187) (lf 33538393350187)) (node (lf 102158438020456222141603906) (lf 105014501376038) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905641320661) (lf 118756651433996) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13892968591) (lf 837765199141748782) (lf 1098979471933636664) (lf 13892968591)) (node (lf 7852154901) (lf 927841585239539766) (lf 7852154901) (lf 7852154901)) (node (lf 118211661586583) (lf 122610043519032) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727731888189) (lf 6936777493816350752788) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 14698111115) (lf 85764859985944) (lf 14698111115) (lf 14698111115)) (node (lf 138001260109979) (lf 945830694914506760) (lf 138001260109979) (lf 138001260109979)) (node (lf 876645) (lf 122609103339594) (lf 876645) (lf 876645)) (node (lf 17249050873) (lf 93465468026916) (lf 17249050873) (lf 17249050873))) (node (node (lf 1400995) (lf 954848888547016732) (lf 1400995) (lf 1400995)) (node (lf 963883583311200390) (lf 118760074805268) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1941613) (lf 882780298319101960) (lf 1941613) (lf 1941613)) (node (lf 3293515) (lf 134148204068900) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355786375) (lf 138549404860440) (lf 1098986069003108400) (lf 13355786375)) (node (lf 59927477723173) (lf 1080966172666970156) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929188018558074372242) (lf 1062954526829281322) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147447) (lf 8707745985290935238668) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 1135007172595253302) (lf 118759873118268) (lf 12013723795)) (node (lf 11437512781245968695318) (lf 954876377143345230) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 104576584825608357357961242) (lf 1062952873400983612) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719069) (lf 9002839851673342902292) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914386186381) (lf 100059182366744) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860077) (lf 860278797688422412) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990851) (lf 134154915053663) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 882803388063301668) (lf 3326229) (lf 3326229))) (node (node (lf 127005875364007) (lf 927827291588378652) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328513094792527882) (lf 122606955348004) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 8707709954294892953608) (lf 1957999) (lf 1957999)) (node (lf 3391835) (lf 891803992664358950) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9597722763) (lf 1134996726765027356) (lf 134148204068912) (lf 9597722763)) (node (lf 1071961176664260750) (lf 981902372551442476) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771155) (lf 129755190755376) (lf 134704738771155) (lf 134704738771155)) (node (lf 13872528070710259515448) (lf 882786895388770324) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 116558702747794) (lf 113262784675918) (lf 972892981386952772) (lf 116558702747794)) (node (lf 8120639543) (lf 1135023662652194900) (lf 8120639543) (lf 8120639543)) (node (lf 53332555816989) (lf 107759119622212) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056863) (lf 972886381095862292) (lf 1056863) (lf 1056863))) (node (node (lf 778267) (lf 963883575726948376) (lf 778267) (lf 778267)) (node (lf 138551150198940) (lf 1004418175020449804) (lf 138551150198940) (lf 138551150198940)) (node (lf 16443547845) (lf 972854494452875272) (lf 16443547845) (lf 16443547845)) (node (lf 3162407) (lf 891816085010481188) (lf 3162407) (lf 3162407))) (node (node (lf 31339370061861) (lf 819747494782402600) (lf 31339370061861) (lf 31339370061861)) (node (lf 15906463885) (lf 111063492804644) (lf 15906463885) (lf 15906463885)) (node (lf 7584194665) (lf 972858892767887372) (lf 7584194665) (lf 7584194665)) (node (lf 3260771) (lf 8707691958588081111082) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 9003074050948594499626) (lf 1335431)) (node (lf 32438747488267) (lf 8043735271623384268840) (lf 32438747488267) (lf 32438747488267)) (node (lf 1071978770998050958) (lf 860280998456541222) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 6936741460621285212172) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286285) (lf 119857706909740) (lf 882806689014251576) (lf 1286285)) (node (lf 1089971177395601554) (lf 954858784957300782) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9002984002601856041108) (lf 1062954527366152242) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980599027) (lf 828743699055116308) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345582600) (lf 1135026963804553306) (lf 1098997069891141706) (lf 10330428900450345582600)) (node (lf 33539064487979) (lf 666607518017028104) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053717661) (lf 1062958370959122502) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445859000902036996286) (lf 882796790993436708) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 2214830105) (lf 756690502258327580) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 1004403881905946644) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 1098953083654012936) (lf 7315742763) (lf 7315742763)) (node (lf 3440961) (lf 1098989367538040868) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 95668450738200) (lf 891816085010481200) (lf 4630814725)) (node (lf 24741897609229) (lf 95663954444332) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438020456222074355730) (lf 105014769352746) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905641205973) (lf 9002812825677532119052) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 87970460827784) (lf 981880387217866798) (lf 972885284268572732) (lf 87970460827784)) (node (lf 3825508373) (lf 8855401025763917086774) (lf 3825508373) (lf 3825508373)) (node (lf 9076798002144061472918) (lf 1062972119954849848) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68726792364093) (lf 801722104512135188) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129505521685) (lf 85768349646872) (lf 51129505521685) (lf 51129505521685)) (node (lf 9224227824150620029082) (lf 1004423672310235144) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 122610043732050) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 101158828245028) (lf 3162371) (lf 3162371))) (node (node (lf 6778363941) (lf 1080949679992438812) (lf 6778363941) (lf 6778363941)) (node (lf 581701) (lf 990873288258060308) (lf 581701) (lf 581701)) (node (lf 110016824881924623630630956) (lf 1062924286098276360) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3293521) (lf 846767993437683750) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13355901063) (lf 107212853051420) (lf 1062958370958917680) (lf 13355901063)) (node (lf 26941189349415) (lf 963883575726948396) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995625029) (lf 103360468844592) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 9002920912068589207564) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161436819) (lf 981886984287633466) (lf 9003002003250161090620) (lf 14161436819)) (node (lf 135802102669491) (lf 981897974907617358) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439131) (lf 1004411581708681284) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224522429) (lf 972880883537641492) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103914386137229) (lf 119852807585816) (lf 103914386137229) (lf 103914386137229)) (node (lf 1024061) (lf 105012756086796) (lf 1024061) (lf 1024061)) (node (lf 7315726437) (lf 1062970465587028060) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 1062947375842476068) (lf 3490073) (lf 3490073))) (node (node (lf 8486322021408760414342) (lf 8855392004271011168284) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772278987) (lf 122607492284452) (lf 15772278987) (lf 15772278987)) (node (lf 16175194347) (lf 882780300735184904) (lf 16175194347) (lf 16175194347)) (node (lf 3244381) (lf 882798990016774186) (lf 3244381) (lf 3244381)))) (node (node (node (lf 11476787339) (lf 92363473387560) (lf 7231970451485188653106) (lf 11476787339)) (node (lf 3288719401) (lf 1080983764853276716) (lf 3288719401) (lf 3288719401)) (node (lf 134704470319301) (lf 134155384815664) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554745) (lf 118757188206612) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1237015) (lf 963886881576763476) (lf 990910678431400004) (lf 1237015)) (node (lf 31339772715033) (lf 1080981565830070358) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057749) (lf 1098986074036666436) (lf 68725987057749) (lf 68725987057749)) (node (lf 14093889000144529899614) (lf 972892978165727252) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1319067) (lf 1117005965339246616) (lf 1319067) (lf 1319067)) (node (lf 1564855) (lf 1004423672578670604) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 6789068426640514777096) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 990895278289027108) (lf 3359023) (lf 3359023))) (node (node (lf 57728185999397) (lf 92365419544616) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906611341) (lf 122609640030244) (lf 15906611341) (lf 15906611341)) (node (lf 8657969201) (lf 747674506507878412) (lf 8657969201) (lf 8657969201)) (node (lf 3342697) (lf 8117414162626811232298) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 7453367404769078444074) (lf 90119)) (node (lf 57728185999369) (lf 7822203205952626606120) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062970471896088716) (lf 120952655151140) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 17181843694) (lf 882782497342259212) (lf 17181843694) (lf 17181843694))) (node (node (lf 7453250302387237781643) (lf 1080956280485314600) (lf 9002902918560800620594) (lf 7453250302387237781643)) (node (lf 11216124826914795126824) (lf 1117024657037197356) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 121510599237781) (lf 882810542271004722) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303956054201) (lf 747678905225494548) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12282159251) (lf 1117009268907638868) (lf 1098986069003403332) (lf 12282159251)) (node (lf 8120639513) (lf 1135026961187078234) (lf 8120639513) (lf 8120639513)) (node (lf 12839366271999406669852) (lf 1004413780866187334) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105535) (lf 1062968269248233492) (lf 2105535) (lf 2105535))) (node (node (lf 1269911) (lf 1117009263874179096) (lf 1269911) (lf 1269911)) (node (lf 1441222253529727008) (lf 1098955282677751820) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16577781927) (lf 747672307484622856) (lf 16577781927) (lf 16577781927)) (node (lf 3391797) (lf 945863679390810148) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3539325) (lf 846777889042399280) (lf 1335443)) (node (lf 129205167055019) (lf 8855419032465845207080) (lf 129205167055019) (lf 129205167055019)) (node (lf 7584096335) (lf 860290894061338662) (lf 7584096335) (lf 7584096335)) (node (lf 2007157) (lf 765688909446594572) (lf 2007157) (lf 2007157))) (node (node (lf 1171591) (lf 131952334995500) (lf 9002956965054864048184) (lf 1171591)) (node (lf 3825623061) (lf 8855419035764380090414) (lf 3825623061) (lf 3825623061)) (node (lf 12618104422856248672278) (lf 882806688410271800) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315707) (lf 945837291111579668) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 138549404860512) (lf 120960775422044) (lf 10537361555)) (node (lf 103916399648939) (lf 1004403881100640264) (lf 103916399648939) (lf 103916399648939)) (node (lf 778331) (lf 945866978798223434) (lf 778331) (lf 778331)) (node (lf 1056893) (lf 93461709930532) (lf 1056893) (lf 1056893))) (node (node (lf 794657) (lf 756690505747988508) (lf 794657) (lf 794657)) (node (lf 1026937276495052932) (lf 1004410478975811604) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726059) (lf 7231889363602151653384) (lf 15906726059) (lf 15906726059)) (node (lf 3260741) (lf 14496366628) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221601413) (lf 117658683621400) (lf 1098981670956531760) (lf 13221601413)) (node (lf 33538393350181) (lf 954863182198259756) (lf 33538393350181) (lf 33538393350181)) (node (lf 120410819158163) (lf 1004410480452206634) (lf 120410819158163) (lf 120410819158163)) (node (lf 1117027414004498644) (lf 7231970430594467725324) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1204243) (lf 1080971124630487086) (lf 891816087292264508) (lf 1204243)) (node (lf 7852236821) (lf 927843784262795322) (lf 7852236821) (lf 7852236821)) (node (lf 136354006221012) (lf 891817742196850748) (lf 136354006221012) (lf 136354006221012)) (node (lf 139105067245805) (lf 7305739396888977145876) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85835946946058649289785356) (lf 927833887449874456) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094124077) (lf 1098983321566609416) (lf 4094124077) (lf 4094124077)) (node (lf 1925351) (lf 1098993765584724050) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 14495907876) (lf 3285391) (lf 3285391))) (node (node (lf 88859811120682653817520134) (lf 8855220867485170778140) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047012361) (lf 1062930883168428052) (lf 7047012361) (lf 7047012361)) (node (lf 16175177963) (lf 828737105206640648) (lf 16175177963) (lf 16175177963)) (node (lf 3342675) (lf 9002812839971183280166) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11342520455) (lf 954870333855924252) (lf 14496366640) (lf 11342520455)) (node (lf 11142328842320922066958) (lf 1135020364117164076) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 64327135158293) (lf 122608834625584) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 8707854071681992327180) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704458261) (lf 1116999922454822970) (lf 8117459212916736180292) (lf 5704458261)) (node (lf 9076653869361651925158) (lf 9298239990318203011150) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191345281055680184474) (lf 945863680263340100) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345131228) (lf 7305793440084505690132) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117288054694580748428) (lf 927837185984806936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8389107757) (lf 882810539720867852) (lf 8389107757) (lf 8389107757)) (node (lf 7315693637) (lf 134153237332072) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 945857082320945188) (lf 3359007) (lf 3359007))) (node (node (lf 22542605918217) (lf 8855419025868775440412) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206509461643) (lf 122608163455012) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943791) (lf 118756383457288) (lf 16040943791) (lf 16040943791)) (node (lf 3440993) (lf 93465468076074) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 8707755008982864412714) (lf 1106053)) (node (lf 11342758024) (lf 7600878305864728363048) (lf 11342758024) (lf 11342758024)) (node (lf 7449731147) (lf 14966128676) (lf 7449731147) (lf 7449731147)) (node (lf 7852679251) (lf 118756651335692) (lf 7852679251) (lf 7852679251))) (node (node (lf 1206988891270258698) (lf 107214597963820) (lf 9003074055346641010738) (lf 1206988891270258698)) (node (lf 92487031319406406267060242) (lf 837765194645454894) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 134705007206597) (lf 118760075051058) (lf 134705007206597) (lf 134705007206597)) (node (lf 1121531563521802424) (lf 6789167512429386874900) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14429905047) (lf 117660831187030) (lf 972892981521170502) (lf 14429905047)) (node (lf 136901614297257) (lf 105013293342740) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103053766869) (lf 122610043633734) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056383) (lf 9003001981259928535060) (lf 2056383) (lf 2056383))) (node (node (lf 1237135) (lf 119853210615832) (lf 1237135) (lf 1237135)) (node (lf 565315) (lf 860278798225293332) (lf 565315) (lf 565315)) (node (lf 8121098345) (lf 828737101985251336) (lf 8121098345) (lf 8121098345)) (node (lf 3506487) (lf 1062957271447273508) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 945857082320945200) (lf 1409359877)) (node (lf 1053944578863022218) (lf 1134999473396383784) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033618231379) (lf 909832139229970470) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389566549) (lf 846753699786522636) (lf 8389566549) (lf 8389566549))) (node (node (lf 13892706443) (lf 136352529055788) (lf 1098997068683182136) (lf 13892706443)) (node (lf 7852236851) (lf 9150666020136072118318) (lf 7852236851) (lf 7852236851)) (node (lf 135804250415303) (lf 1004413779926663224) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298289549712696230074) (lf 1062930883168043028) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 1135043456478969976) (lf 134154915053672) (lf 12550627475)) (node (lf 138001394393259) (lf 891787499385962504) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827031) (lf 990902975072010314) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 891806189405683748) (lf 8657969249) (lf 8657969249))) (node (node (lf 352291) (lf 819740897712635932) (lf 352291) (lf 352291)) (node (lf 127008023109831) (lf 945860935041040404) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 8707628889501600137224) (lf 16846250155) (lf 16846250155)) (node (lf 3195211) (lf 1062970465587003428) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9597689991) (lf 13087014936) (lf 990899676335603760) (lf 9597689991)) (node (lf 59927477755949) (lf 1135007169977434156) (lf 59927477755949) (lf 59927477755949)) (node (lf 133605092909203) (lf 1004423674591936554) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147507) (lf 8707709956493916209164) (lf 8121147507) (lf 8121147507))) (node (node (lf 10403094675) (lf 981891933365026870) (lf 972892980850081852) (lf 10403094675)) (node (lf 11363716799950965997588) (lf 1080966172667281466) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1794139) (lf 105015977771068) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 8117396136133673811988) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 86322065875085) (lf 1080956277062172696) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124061) (lf 666609717040283660) (lf 4094124061) (lf 4094124061)) (node (lf 1990891) (lf 129756869156972) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 134148203610148) (lf 3244301) (lf 3244301))) (node (node (lf 100616656707719) (lf 9297996768450533867548) (lf 100616656707719) (lf 100616656707719)) (node (lf 860169) (lf 105014500835364) (lf 860169) (lf 860169)) (node (lf 16980517101) (lf 7748479262460251439112) (lf 16980517101) (lf 16980517101)) (node (lf 3490135) (lf 8707709970787567370278) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2885787659) (lf 89620667432988) (lf 1062970465587003440) (lf 2885787659)) (node (lf 131403384938639) (lf 1080980466318344236) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 12818645040) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 801722100888141844) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 117108525670533) (lf 963883583041880142) (lf 972888583340376132) (lf 117108525670533)) (node (lf 1515577) (lf 8855419056655101018196) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 990899676537126980) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 882786897804951572) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 270359) (lf 1080963973643681816) (lf 270359) (lf 270359)) (node (lf 12685099164) (lf 1004411577950584844) (lf 12685099164) (lf 12685099164)) (node (lf 6778560549) (lf 1099008066416705644) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 1062950674377408548) (lf 3227941) (lf 3227941))) (node (node (lf 57727649128487) (lf 1134992876326617116) (lf 57727649128487) (lf 57727649128487)) (node (lf 13624713357) (lf 108864469516324) (lf 13624713357) (lf 13624713357)) (node (lf 8855513644349823500462) (lf 6789068428839538032652) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162467) (lf 9002812842170206535722) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 990910676686569514) (lf 1597573)) (node (lf 1400875) (lf 837761896110571560) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 134153237332004) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 1098955282677268492) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155211) (lf 116559171977260) (lf 7305793459875714990136) (lf 1155211)) (node (lf 133603213598867) (lf 9150512897748741242926) (lf 133603213598867) (lf 133603213598867)) (node (lf 9003002018649834406084) (lf 105015306682418) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389615707) (lf 8707628896098669903892) (lf 8389615707) (lf 8389615707))) (node (node (lf 10330428900450345598996) (lf 119859854442586) (lf 1062958370959196230) (lf 10330428900450345598996)) (node (lf 136351858475176) (lf 630578720997998600) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103053766813) (lf 108858631249990) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958111) (lf 91262686642212) (lf 1958111) (lf 1958111))) (node (node (lf 1826959) (lf 136347495694360) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 1004400583371014164) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205487820840) (lf 118756382900232) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3350935) (lf 1062958370958917668) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 107212852920344) (lf 1062950674377408560) (lf 4630618117)) (node (lf 26941055131661) (lf 837765192095219756) (lf 26941055131661) (lf 26941055131661)) (node (lf 102157552558725185994768402) (lf 1062954526560845862) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104664576213) (lf 990868890009862156) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9597722761) (lf 927837191689322542) (lf 9003074058645175894072) (lf 9597722761)) (node (lf 4094107685) (lf 8855364996966898057270) (lf 4094107685) (lf 4094107685)) (node (lf 9076798002144061571270) (lf 105015709335608) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329366109) (lf 7231925398996240449556) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 927827290380009496) (lf 14698373275) (lf 14698373275)) (node (lf 138001260044443) (lf 118756383383560) (lf 138001260044443) (lf 138001260044443)) (node (lf 876647) (lf 1062960569982378058) (lf 876647) (lf 876647)) (node (lf 17249050865) (lf 1062942977795899428) (lf 17249050865) (lf 17249050865))) (node (node (lf 1466531) (lf 963856087935975452) (lf 1466531) (lf 1466531)) (node (lf 1035941177349128326) (lf 118757188689940) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68726792478765) (lf 891787497708060680) (lf 68726792478765) (lf 68726792478765)) (node (lf 3342667) (lf 1099008059235991588) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208351879) (lf 138546787147800) (lf 118760543928368) (lf 11208351879)) (node (lf 59926403915789) (lf 1116994970222805036) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929206032956583854226) (lf 1062972119015325738) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986667575) (lf 972886380558991372) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 1135014320695902262) (lf 1062968271932588092) (lf 14161207443)) (node (lf 11437512781245968597014) (lf 8855392031758801862734) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 104576584825608357357895706) (lf 1099000917242314812) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719037) (lf 7231970434992514236436) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914654638229) (lf 113254932512792) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860061) (lf 1004393985764278284) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 134155385634932) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 891810587452260388) (lf 3375385) (lf 3375385))) (node (node (lf 6715398561535624495238) (lf 8855364982673246896156) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328519691862294538) (lf 12818186276) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211023) (lf 9002857859474782650376) (lf 7584211023) (lf 7584211023)) (node (lf 3490139) (lf 118758396723238) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10403029131) (lf 1135014318951071772) (lf 6936804531906789441586) (lf 10403029131)) (node (lf 1071961176664227982) (lf 117654187327532) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307530389) (lf 129749620613168) (lf 119311307530389) (lf 119311307530389)) (node (lf 13872528070710259417144) (lf 891794094777729044) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 116558232961156) (lf 1080977173353726030) (lf 8117513256112264724548) (lf 116558232961156)) (node (lf 3825655849) (lf 9150666041026793046100) (lf 3825655849) (lf 3825655849)) (node (lf 68725718605909) (lf 122608700686404) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007735) (lf 9002902902068126203924) (lf 1007735) (lf 1007735))) (node (node (lf 188431) (lf 981897974504865816) (lf 188431) (lf 188431)) (node (lf 138551150198940) (lf 118760074739724) (lf 138551150198940) (lf 138551150198940)) (node (lf 134156258156740) (lf 8707493781512778776584) (lf 134156258156740) (lf 134156258156740)) (node (lf 3424553) (lf 909830483788398628) (lf 3424553) (lf 3424553))) (node (node (lf 26940786647049) (lf 837761893560320040) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906611397) (lf 111057050353700) (lf 15906611397) (lf 15906611397)) (node (lf 62129722695729) (lf 8117234002149041668108) (lf 62129722695729) (lf 62129722695729)) (node (lf 3309923) (lf 7231970447087142141994) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 846774590507466800) (lf 1597575)) (node (lf 58827831894059) (lf 954855486422417448) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998018190) (lf 860285396503117862) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315731) (lf 7231889365801174908940) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537246853) (lf 119859854393388) (lf 9002893914660080746552) (lf 10537246853)) (node (lf 1089973376418857106) (lf 8855392014166615818286) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002017000365523092) (lf 1098983324385181746) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599019) (lf 846758097833033748) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 1135026965952036954) (lf 9003002010946742485066) (lf 1269787)) (node (lf 32439015923739) (lf 1004384089891045384) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353181) (lf 1062972120894373958) (lf 16980353181) (lf 16980353181)) (node (lf 2105473) (lf 118758396182564) (lf 2105473) (lf 2105473))) (node (node (lf 270365) (lf 6420223628153316507676) (lf 270365) (lf 270365)) (node (lf 11953940565910645915652) (lf 860290892853379092) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 747672308155727880) (lf 7181262891) (lf 7181262891)) (node (lf 3506497) (lf 990907372917112868) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 107214597963800) (lf 118759872757808) (lf 9463472261)) (node (lf 59926403964965) (lf 1080959575597105196) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410953392339) (lf 860285396771553322) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664461525) (lf 6936804511016068513804) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9530605704) (lf 981891932828155950) (lf 882808888037507132) (lf 9530605704)) (node (lf 7852204069) (lf 981884780768084022) (lf 7852204069) (lf 7852204069)) (node (lf 9076798001593970114710) (lf 1098983324787834936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419804) (lf 8707664924895688933396) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537050976269) (lf 1134992876326060056) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150619963546) (lf 105012488110088) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925349) (lf 990907373118521426) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 103358119936036) (lf 3187075) (lf 3187075))) (node (node (lf 88255274378863047984037892) (lf 1116978477548273692) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047012421) (lf 105013293416468) (lf 7047012421) (lf 7047012421)) (node (lf 13429734148749317144620) (lf 6936777487219280986120) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162451) (lf 118758396264486) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13356032135) (lf 783715955829489692) (lf 118760812396592) (lf 13356032135)) (node (lf 25841409253391) (lf 981897974504865836) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045651) (lf 122608163455024) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 972892977628856332) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 981891933633462330) (lf 1062952873401057340) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1080977167783559246) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 909834889686761540) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664527069) (lf 8117414150532183326740) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572181645) (lf 6442811416) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094009373) (lf 122604942131212) (lf 4094009373) (lf 4094009373)) (node (lf 7852597349) (lf 1062972122370768988) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 1098976173398310948) (lf 3375389) (lf 3375389))) (node (node (lf 8486322024707295297670) (lf 9298113862040845713436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893197963) (lf 105015708942372) (lf 13893197963) (lf 13893197963)) (node (lf 16175194343) (lf 8707745983091911983112) (lf 16175194343) (lf 16175194343)) (node (lf 3277149) (lf 891806189405732906) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13624270987) (lf 783718705078321192) (lf 972880885550907442) (lf 13624270987)) (node (lf 7583703087) (lf 1135026961187029036) (lf 7583703087) (lf 7583703087)) (node (lf 117112149942421) (lf 860288695843356722) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775325369) (lf 990873288056274964) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1677910035) (lf 981901280086278228) (lf 118760409989188) (lf 1677910035)) (node (lf 66524279136281) (lf 1117010363385905238) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555767837) (lf 1098986069003329604) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105595) (lf 8117513229723985657876) (lf 2105595) (lf 2105595))) (node (node (lf 1319063) (lf 1135020364117164056) (lf 1319063) (lf 1319063)) (node (lf 1564847) (lf 76972794044428) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 6936642379230459625480) (lf 6912794663) (lf 6912794663)) (node (lf 3211569) (lf 103361072824356) (lf 3211569) (lf 3211569))) (node (node (lf 57727112224777) (lf 1080956277062205480) (lf 57727112224777) (lf 57727112224777)) (node (lf 129757137682628) (lf 14497079332) (lf 129757137682628) (lf 129757137682628)) (node (lf 140753663541484) (lf 765688905285795852) (lf 140753663541484) (lf 140753663541484)) (node (lf 3178861) (lf 846770195413827626) (lf 3178861) (lf 3178861)))))))
set_option maxRecDepth 524288 in
private def p30798 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c4056802aa40b14943998532a4073aac820813f1c6d43e687c846708c63baa87ccefd08de43d23eac37f015235da3e9c46f08ce43e23e5c72b0a52135421787d30faa20ac41087e30f9614cc0b784a6a4031cac27f91f9034247d63f6814b0ecb1e8c3b24f9f834e47d226ac1250d3610bc26a4f8b8d460cea7c3cf9f1f0e39d42308f8a874f010c1d351ffa1fe3c142359126a3fb177c2ee8558a3f71f9c408c813102147e629281a109fe14ca8fbc7010e121b9a831d0551d62119483147458e6e1d148f38558a3eb1494399853323320e228f9c3990b62156219ec37b067947c60698456a3df479c8f551ed8a5e131a8f5c05303b947a6296852f08a1479e2c385830e39096612782591c0111561cd80d308a94796351833c9f3f3e7c73d845d1cfd3e7e23584651f3d1d1639b8744a3c70e6c22a51e1808201aa876d0ed081a43ca19fc37b067d477e1bd86a3067d47762d88085045d476e390862b0d8509de1bf8276a3b309cc8ebc5eb0bce15628ead1d521fe0f1c8725191848a46428eac3cd078244528e9c7230d8547461bd86150c320d02111c1af00e6088a8e7c567073d46462b3859d071e06bc0378037044646441cf47a98fc21ea28e6c6e32397121432247558f2e1d52357c5470a921aba8adc58922b54726074814aa38f02a406051c58e4e0e1a3e2c5650f89470e34f87350e3947061cb85310a5e0eea062c073044102fe0628181017d46fe05580bca21346fc2b68569221146fe7c785651f2146f606e8458a3770e5c02c80b5077546e616c915aa36f00ac8af829505d146d629791610056049c0cc477d90561df28d9c183032a02f28d8c7e50ec320843b0469f8d3e1a742ac51af8b5217ba0edc1b303b5456e0d9915aa3531a8428b86ec883b14c405a841ca3371a9422284e8a3331e7c3f4c7eb0fd1463e0d3838aa31301148b9802aa14b1a6c092832290030dec35587458bba1c7239fc52d06f61ab438e416d8c46037414e416b82d605f40b64693a1561cfc6e28f6903fe46bc8c790a50ab61a4c2b990ad0b36466c0df876f0e8a20048cc91890b79466639f8dc51ed207fc8d7855b0d2615cc856919b037e1dbc3a2874f231e42948cc90af0d6e42a48d4918b80e20232349c73f23163712347c6930e021a3a8d7c0311ed1463e39f8dc5233242bc2ad918f213615cc7b490ad03fe0fac1f790a91c821adc12b85f5037e14d48d6d19f0edd463e39f83cd1b8946363e4882b0ead462e1e6909aa14307fc0df50918d6e170a39fc73f215a15cc848477983f208cc0df473f9ed216d485091990aee1de439f4fcb8a761ffc40c87ee8ef3166c8c5473f8b6a46642bb90a1231a42bc852807b1c8200d48c787790e7e1dac7e582b320f1463e85090a5010a3fcc2ce85b5233215dc8c681ab00da088c18d918ea35717dc2df51a987f239028d3c257234b17d42cd85bea1433da48cc90af214201041648ecca1433da48509199215e15142a1802b05920acc76680d120f1468e028804f017246861968198a33f203440050a180aa0f0c850519d827203ca8c8d1910ef1466e1259030a33315d41e4909aa123464c84d4fcba156156c2a285430a8214f46598cb5059206fc76681e103fe07a4162804901a237147e5829f053a424402982e303b60ca401580ad0332055c07851979ed20acc85751958cd2043c1745193879242aa8c8c8190f49463e2a08023004215d48578f6905660a7c83c518b8ae642b47b4918d2156156c29e806d072217d48c585bf22d60f528c6c23f04ae3fcc03c8e40a317009400c840b081a0edc85051898bee40c28c3c56b007611bc1cf51858cd2043c25d51838282024a8c0c1030ca645fe08d867722fb1d743f58814a2f7123407a51798bc218128bbc18102fe09dc38882ea9aef178c13b45c58202195416b86770f1620ac40740fb8d4213a207ac0fb002603d22e0c5c1049609246bb45c19ae209446cd45358b8a14d42e04609a2e603c2301c6030e0618228bac59b0b8545ce06780cd033145be2b98fb2883b17b420e46f186fe09d2377c6ef0dfe1bc28a6c1b722990016002800122dd45c6298841c8f6b1ed43bc47ad90321eb23fdc8190ef1000e00180010b3a08823e2c6b90b851d1e3a387c48e831d043fd47858e8e1e128b7c59b07a945b63d8880d0f851dee3a4877aa2d71eb43dac8190ffd09c61bf82708e931d243da51698916459a3bac8190ee9459e1ca83a6a2cb034c23b80f8a2c706a404c8166a2c30424086802aa2bf042c083802aa2bb1a8409684e8a2b7017c0ee51598a5a0f6c20e515781a20a72325c06700d200aa322c64b0a82191250ac30505e20c0450a4971860a0bc41818970a2ab38a470c82571fd138a61258249046638a28a9ce011e9a091479351519f523d1c1288e0ea29f17ec2fc90b2a29b034430c829ca29705fc0c38168a29306040c48168a28f0efc1e68de0a28b0b6418941bf835606fa89fc1b30a920a4c0ef42a9a0f644fc1548f83054a420283dd07b05760a8c15b8f5ea283450415d82b71e9d0aa615482bf1ea5450e79f82b3203d44fe89f907ba0f60abc1628f50a0f73dc4155907aa2833cf41629038a27f3d8483b82b3212944f689e85f90bea410a89ed0450bf6437a89dc303060a214202dc05700b6066289cc04501f144de121824f04aa3c9a89ac1a7070d) (ReplayFast.packedGroup 6 0x4bd621f84b6a5e7010407952f18022006403552ef83460d743938303070d4bb61bd812b03314bae095833ea5d304b41f084eaa5cf1bfc30352e58a36027c093802aa4ff08b42f2927ea5c7109457052e1813a02fa96fcb0b15cb108c57252dd8bda02d420f5231815e48c296dcf3f1c5e08f47ed52ab820a4aaa96cc15722e54b5e03c92d58b4e08b2969c5cf0c054b46116807d00f20302934c36d24d148860d39220a59f04ac8f252cd8c32191a93cd2a5026e49e419f52cb8162074c13b52c9887e12ea95fd2bf02620a62963c5710c854ab62f692aca57f05b495f829aa58b16bc11752c381c606740a552c18d2e1b1295fc62109d14af6138822522bd4aee1489206824f049c0768166a5730a2c85252b789fa069495852b581a20a62959c10f09794ac690c91770d854aa6954843f0e1213a2957c39b0732139a956c0b504ed4aae32b82d4a55310fc27384bb07c64582953c41d23ba46da952c3e3026a13aa951c01b01e14a761ed929ca54318bc0748f0ea53f04c40cc529d8dfe1c0c94dc4eb253306248b852978eca053294ac7650d854a4e0c484ea8fdf1d043f7529181c6040408b528d839209cc138871125194a3e0e48277251b063c175528b8b12017c1dc51b7816a46da944c7530f554a1e04e91bea50b0104416802aa507062406152818eb61e741c5527f8b6245c291ac6a12469499e0d080e524ce47e293ec49522cd49ee06880f6a4f308b411485b1247d49de1c4814d24eb1d8c3cf527383a60a440154129824e04a43255271812a49be04c91b4a4ab048492a526d824e04a4015526b825e066292ac35724a949a609591dea4cf484408e52658e021c2437652638b9e1bb2930c2191fb5497e330871c8c3b187438e42638bb6098a92ec5af0461496e0908349029949661b187270711495e09092558d320c92929c5a7045549462ba9166a49f1c9c926c3890d8a492e404879a81df04b491a409f813e03bc0b3524984e209dc2f3822ea48f0e1c8ec811aa48b457c17552438d5a13b2920c6a7025e0a5c1a0523f826e13aa3b2c765104d48f605580c2a477014c0ed52398baa181291bc1030235135e34b84d6a46b0f6c2755233813a06a4912523187be021a917c3db083948b6055922b813a0302914c1370d5a13aa913c0e50295489605580c0a44702a437852218e660e2290fc5d10c7e1b9a90ec1411d5946c68d8814ca39f02a48e7521b8156485a8f7c6a109d547663ae879ea39f178c37851b78bda1bc28c1c7470f4d20a64048828a2ef20243f2509183e63d2a419c09d02cd20c63f987e2905f121c07a482d809e01440cc482b8bc2107a410c4631d41207e06e881b8c460a7a40cc089017d1d160d9874484df0dfc137481386fa46da13ac1b304e91f2e32987ca901b0dfc8ec47eb836647ba299c72b0a651f8601991828faf159484845c585fe171226ac52709a9096612a82588f470e3c8e740c58b3e03123bcc18322ed0f662b18778844306bc11043d587220f620e3c1ad038d07160d681c4851f0e441ea41b183620a3a1cfc38f073d10e61c98438886b0e4c21a443d872610f221bc393086d135e29384d68f431e8c3d047918f461e420bdc7eb02f51d8e3f587628f2f1fac3eb475d8fd61d72006c79700191e0e3cb87828ee71e5c3b947538f2e1d4a3dec7e10f791d463f087508f13204c3c447cd90261f32404c821103d1e1e41087868fe720ac3f9474b90561d2a3e4c82b0f911e4e41587928f1720ac3c54807900e20223efc8070fbd1f7640687dc8f6320343d84781901a1e023a7c80d0e9d1ee640d87b88eff206c3bf476990321da239ec8190e791efe40c87be8dfb20cc37e4829905a1bf23fbc8310df91fd641786fc8fe720a437e453b8fea14ea3f8c7f30a751fbe3f8853a8ed31fbc29d47678fee14ea0bdc76902f51d2e3b3817a801b1d2c00647438e86003239ec73d0019129e29484a6895314a425443d387220f4a1ebc39107ad0f461c883d088770e4c21d52198a4a14ca905c52d241548160d392049f170dec7c543a7872a0e9a07dc52d01f547ae0d991eaa3e706d48f951e586f647928f8c39b23e146e62c491b8a31f1ccc8c742238b3e088a8dec6232379461e1c79186a33714b48cd4d7786fe35da8aec51722b909ce1bf8272884314c42104229836a08a2116c1b5045908ae0da822a89cb14b427243e987320fa28abc1b722ad106e298841a883314c420c441f8a62107a173c37d05cd0bae1be82ea85db0df41764451873611421a0c37b06810cee1bd833a86730dec19c41dd836607720ecc1b303b1077e0d981de845f06d41174299836e0a6214ec1b7053911661cd845888a70e6c22941d78366075a1dcc397077112fe29784be897b14bc25e44bb8a5e12ea174c37d05d10a860db82a0853706dc14d429f836e0a7a118c1b504610eee1cb83ba876f0e5c1db43b3872e0eca1dac3970769115e1cd8456896f14bc25b44b98a5e12e290bc5e122b113b629684ec89d314b427444e78a5a139a275c52d09d548261cb9208a3d30e6c8f451dd836a47728c2c52f230905b60db816ca32b0df48ca52158bc6181a909c11724231f9c3adc8130eb509d60eb81dd0b0609d2907c0d301f11dde40987768f9f1fac3e7478d90261e32906c5870d15482e09a80fa84df1c741378198a413017c2c483baa40f)) (q (ReplayFast.packedGroup 6 0x7a45df4b8b847e0ac42b7803d005e0e7c3d58773037e07a464b437386f6058c371837296bb184421d4b478b862a6c5a38c8305622e7a5a8c5710c912d1e2e18a9b05560b0c5ca4ac98f42205a2e1ca9b1592170c5ef8bdb17ca0abc5ae45c395362f6c5f48ac917be2d441bd85c3185e2e2a2e1cb51168e2e4c2e182b5182d170e401837b186e0dc45e986b10dc230442b3859d0b8608e45eb4b9380760dec3d482b5182e0dc437087a318212e1699f880a968f2e145fc845b06f62d1c602816306e61b8c60b846f1716034c89c4b8588c62d765ff9351182d2d1e2358b8b17fe01140ae916495932f6c5a88ac917160dec1518c2f17c92b261538bda95372d1c5a8933506f60df41bf8299256a0a6c010854f0c3208c45e98b5d06e22fe45f48b8b08ca1c3c1bd871b0e0e0dfc1b7816322ba301424f86e707ea2fd42688ac9153608645354b5d982e2e2c1638be496b31e9c8c34b4785122d1c2b7856d26d92d1e5ac8bef168e2d745c28b4717de2d645ae82c916992d765ae82c9187a359a5aec37b06fa0a6c99a8baf187a2f242318b930a9e2d745c8803d005e078c1198b5498ff0dec1b84b85987a2e125aacb55037d30f61bd837d18452fbe1bd837d25692d761bd837f26d12d661e48b4696ab4cfc3b84b4785120dec1be92b526da2cfe1648ba2965b095c0df4b2980e213441eb402f805e2d549b28b4726e2322a2d9d1ad0b7d00be59f83c316522c6c1f783fb0b6600bc5f78b3f0ac62d549b28d1b1a0617d42cd85bf100a1dcc0df81e103fe4ccc5964b4787862cfa58dc195030603022d9cb29073a2fbc5aa8b470b662c6a5a3cb5526c22fbc124823d18792ca659f8b5526ca2ca41e18cd896530f2459f4b1b96aa4d845f78b59047e2d722d9c3fb07de16cc5ae402f97de00c401e802d054a0acc58d802f165249f45a34b1b97de2d54383837d0e2a0dfc029937703be329458d8cbf0a7a15249a084950d22191a62ac4750d212cfe5aa8b3f26ee32dc5f782a526f92cfe62a8b3e98eb30e40df4c5596aa4d941e28d1497df302c5aa936507862fba5aecb5526c231546308c75187a0fec11e8b5c98ab2d549b0824904664e045ac83fb18a92c6e9b88b1b17320ac463f4b1b857a4dfa017c039005e2c6a9c1c54f04614e06119936118854dfe152937117294df69b88c96a6c30dec1be837f04564d84114537b82c203ca9bcc7410b2d4dd68be8116a6d712343484d218a9e190a663c37b26e2331c5f48c8726ea0aac67e93371985331e9b28cc718160efc5f74ccf8c2e034c24091e2998f0dec9bc936b05563484667837126ca331a667d3650dc2331e66783bf198d4dde10593329a434d9469083bf1acd4dae9b8936526ee4daa9bcd37126ca0acc6459377877e325a9bacbe926e70acc643537186f60df41bf829b053215249b7c01b03bd4db61bd837d19fa308c643536b86f60df46458c231a414da603c8230811b01bc04645b38e1e0dec38c837d06fe4da42a385b303be0064114536986f60dfc125823f045630f29b3c5b1010a08c2017c031005e2e2a9b2c37d06fe4d8e2c4805f03bd4d862a3801903bd4d7e2fa85bea6bb12ac9adc05507714d66039859f07ad4d5e0388090a6ab12ac262533f8f520e7a3c7c78f0eba045a99ac37b06fa46ae06e8623054130e699c808c986f0dec1bf9346986b0be45264bcf86f60dfc9294b5596aa2f3a617c15d06dd309e2ae91aa9847186414d4c1f80de024260ec15f01e92e3e01080f696ab4cd40f0933f183e0ac415582b3171e309c61c8c37184630d42b18c2f02ba2d5401a81bf183a4ce63a7876e985f0dec99c80f4983b0dec1bf813902ba2d54048806d00de01c460e8c2f0b6208c2611d33f183e0a949a68c22986f4cfc60f82b318720aac61382b1171e0dec1b7837102ba1b8461b5353809249f29a8c37d269f1a14189534d86fa0c4a9a5c04126894d260af9138a68f01e4114428d851a1da222ac4ab08a94d1606980f6a68715d424483a6a68301042469250a4fb15d493e533f86f60df414d92b50c322e3c1648c38986f30dc12b8b54a67b01248b3533b8aea0e9a99bc6e106e14cd65e79335183e0df41529336a67318ec1b953378622308a99ac37b06fa0a6c95a8619171e30e41648bcea6670df41bf81d780a6075a998c35d23894cbe34c87f2a65b1e2c3cc444f8a920edc227532b836a06cc139444f889e12fa994c7390c011876310861ca64f18dc31f91d6a64b02740d48168a64704dc35684e8a5631c949585321814a029c015531f82421a64191531d8cce0bb298dc657020a0b5a92bc36b0432495a98cc50102994c5e0818653094d4c5682d83c120a14c4e2808a2283f707ec7a55311a6224c4c7b681f720694c4e10281ff1e794c466d88dc703f2363a987c475097d462603c81b523114c3627d84f915e92b962148ae493af10a421189d6a61710a458453098342048c27a91b1a3624862983ca4b260b0bfc080865505ad4c0e981825704a23d2a981ce390496384a980d3011c5a092c701530184ae094479e4e439c8609247b74df59f6641cc1248e6894ff050c0a28df4937326e453f84f5138126e62798501137145468a8930104ae092c71a5301a0d2092473252ff821e12fa97ec4f3127d4bee0d2811a81b7069491b40d781b6035c0cc52f9808601aa97bc2511f5d) (ReplayFast.packedGroup 6 0x14b41b3450b9ad614bc296850b06cf350c1cd91bd193635341b3847708a5142e6b5856b073e1e9c40387a50f7e183c21a843b01922f0c2858d5b12fe25d4318866b12f925fe382871305de1a2c4becd4d12ef121c8f649759ab62f0c6b580a10e0a1c4c296897515da121c3158689160925d608181a50e4a484c90c450b9ad615ac1cf87a70c1e1e943df843b01922f0c06380090fbe1eac3a98975008203c409c850b0d76334c0ae808b170125d61e58b42926f01548e043ab88de118c1d58bc290af1a148f648538a5e14c460b480b884e2bba3aac473074d1d0e29689df15e213d457a46798a5a14c4252c0850b620fa2219c6e30a4110c630c829e827b08f460740a18142353465284871786121409e43ad8a5e13121d5c4531a850d9e15a8bc281db204433b40a1830a06342968d5b014224ec41983670142356c4cc852d132613c44c48d7b01d90d9e6ad83ad07560d9c66943ab9ab614b4050893b0756303c639824904662e04629815d064e2f0c1588c9a875731cc2188d650756314c1198c0e8863092c60743ab8b4e08bc03c8b810492303a076cd5b0a5a028449d813d17860eac0ae8b81181e33646ad80ed075b14b44ae84f312bd03b609e8bc31ab614b4050893b075605745c08d6b027225d4298899310a6215c4bf899909e226240768c0f056600d464d8d8d1a8610cc2688d3508620a7c2a4854f07d201b400c80852382314c68c823d183e0eb43a144319ab602846b58c0f0566326c09e8bc30a5a24ec1d5815d17020c9c4b2823d18a50eae6b58cd3058a303a09ecd6b01d70b2460740a1981e04ec6ad880b178603ac1588c9b1b1a350c2308cbf01420db430c829b130204f48b2830f130d04f66ad880b178603ac1588c9b1b1a350c2308619197e02841b6829f018e1b846b28569007206ac4c089750a5a14c431d91cd12fa264468c84d108620eac69a413b8a5e19ac68d40eb901603ac5e140a190162f0c05080eb859235aa050c80b178600e40d58cbf13020bbc6ad89750a4614b429886270dc235941588569193636346a183930192118449c863b239a34642528d4d091233dc1cf87a50f561d54075813d027624dc4c7897713220eb439586790e7a2054050817a926f202c5e182b1193636346a18d5b126e460a49cc52d12714736298852f0c76132c1da805519053636297852d16dd24de6ad893710162f0c1588c9b197e1b846b28569007206ac4c089750a5e14b41cc91bd1a86032421784310756346468ac52f0a5a14c41d983b50a8e00641f443ab872614bc2968531075a0eac6a68685098e122467b839f0f4a1da439e859900da0fa249bc531126e13d44bc480b901634546c6518389a234d26c6c80b181e35ac6c68b81008a03c406882b3193536364058c0f1ab636348c184f519b2257a8c1c52d19b225726c6ccd912692d5601e8b5490370bb4189480b981e202c64d8cbf02ba2e046ad852d056635ac370881b1aca095c4af84f112b9206e0ae8b810dc2359412b8d7b12b1202e65f815d17020db43588d5b0e0a1c4c068829f1036182c30c8d431ad6117c607856d006a363433586890c62202c3d4839f19ee45ee024848b01ed45964a481b912b136362978d1a99b309246394cbf8e1a1c140c2818d19a61bac65f8cd902d2011460782ab1936034407b8d7b891a353266cccbf0e1a1c1468a86ea997f334c5e182c3181d260666c8d6b197e32ea49dc93b1302263c2808992930313d427d8998927326044c184f51271346e2658d4c99b332ec6ad852d19b2346c60782b7057a0a946698bc31936057430c80d117020a7c1938c53047a257c4ae84f312c9346e6078d1b1975336665d8cd9181e346e15e8bc31a2b45ec6a64cd99976336466982b7181d336665d8d5b0a5a1b846b28d1519b205745c08c0f04ae257c4ae84f112b134561b68cbb03261c4c31d863712e2336417480ed053d336666c8bc29a071a2c26542638146098a66cc2bd181d32fe15f8c0e994b14bc2628d4c8e9f173c30047438e9e1d0a64ecad9084a2bf264ac42315b5263638b87050c0d25d638b87050c0e14c429789751316109c4c64c8ba4961b0a641cd4d079e2ce258ccb19170130fe029806a88a714bc2968452985f185c8f4445381a6114a5b7c39b23792d5e5b7920916ad305e02a83b4963314bc29883bf16de0f341da8055163130464ef89d989e62762602c6ad026e0cfa5fcc7270d2e49325fac1b304192f9629284fd0c5214cc8fd8674927724ec97e893c97bf11f41d34bdb81ae11d48f14bd7809a07125e9cbd305660ad46bc4bd39af60b246c648038a7210ea3ebc7d710061d443f04bc98e1613925e2c6a109c92eee343871c975f04b42764b9f899a19742624b99864e0a7a147c0710b360a3a5cac2d903b92e4e16c829c96c319a497f4b4d83c20c425a3d183073d2a6e56486748b870dec99b43738b862a6c1b98c8705622e8a1b9cb470b862a6c1b98b6105622d325c5c68523990dce5c58b93172a11ac2378c9506e6327a5c9cb8b05622e4c5dd82b306e62f225c9c46917922ed49a882a517312e460cf9276971730dc5c58b91186e0ac461f4b8b97262e2c5ca82c9193d2e4e5c582b305622f225c5c56f007a0dec5c5839f0f561dcc5c9823f06e21b845e24b8b97160ac41bd933719392d760658b5c972715bc01e802f037e))) (q (q (ReplayFast.packedGroup 6 0xdc499fc379266b04ac1a0530ba62207d41018d9880df01bc2ce8220a34701e4027805323464bfe9248228a5fb45cc07c52b38cd24aca944c51125114bee32a82d4a53f01e403a86f0a51310fc93b52878c0649f61fd80bea4ef04b4274525b857a0b046ce42fd80ca0bf497d524d8e221c2c31291fca49701741da51fb830e05fc0b3444f8036042422751ed8b520fa28f4c51b0a2a115a874c581076d3c2e38c87110a5e043425e80590331081e0e782ea83f7080410381fa9bc706a405381989bbb11a42378f0a9bb343a46ec8de3078637726eccdd921d30f2c8744dd99bc637620e2c57d03893ae675c82b305623bda75cceb90592421a75ed1e9211a0b2475e51e985660ac478950e9879e0f148744de387920ef46f151cd8c3a0a7a8e0c5310156066289cc1a3022d428697f810f08ea12f2424c4f52431211e42388490ab1356e3ee87c295ff14942948afe9a0f13fc7814cc987fe45c42ba8c8d8bca1562633c70b22e130b603c822e98531c0c38586e6984b1cd43444c218a5a4a7a608c1a9250d053609181a102992f0e0cf925a96af0b2415a8bdc9663185c22c4b258c32190a13ac3c304e9278699e8b8093bf30444ed499989120eb24c4c32705d11da63b485991ab525fe3959308926f24dc5ee82c3190924de15882ad17cd200e268880316510eae2308d3c84eb09d42978531178509d649b83ab131209d459283cd1332277c24582c917010eae4bf8c5317022d5c4cc848d1ad60eac612497f857a30944cc868512fd277e297853113bd0eae02282b7054a0eac4f0815d01a203e249bc3ad13311c6e1da800f22cd15ee23a8c2e875714bc2988c2884eb214c13a8cc9185a24dc5f983ab09030b0c5c043ab85560adc4f083ab184909d64298c670bf61c1438b8607185a24dc2bd85470a5a2fcc0fc827518a62e045ab84810866356c5988d131a0e134451381d10416453461282a513c109d64298c2d17e6014c2bd85490e36065c15882bd13c2309416c820b05360c9c13a493790a62fcc4c482c9185a15ec2a48b8105660afc4f08c2505b2455a2bdc93717e615ec4f091cd184a24dc61690a1057e0adc6298b81131233245ab80d102ba470489c457b926e15ec61282a517e515ee49b8bf3056215ea5e8ca2b0e93108c50d457b985a264c5c045798af215f42bd8749164a24dc6168bd1170232344f08c2113263092646c5790afa15ec3a48b25126e2f445c091cd184a47a46468989238312344cc4bd18afa15ec3a48b250af230b45e890a185620af44f091c1184930861528bd093c314bc2988c208e9315ec2be89990e920f344f047498af615f42978749184a47a44c48489098932362bd857d18a62e045ab8bd1054a0adc64690a1199147a615f8bd08e931d242bc91bd0af615f48f4898909121a142ba86470c3232341588bd0a3d30b245e847498e922e024c8c043132147364298c2d2383082c0298b949a1718ec1bc4c31813a03d2614ccc9241230a2610cc8d24123082598c52f0a6230c49048d0a964b14bc2988b3124122c928dec52f0a620eca612c52f0a6232b49048c2496af14bc2988b56a307082c8f54bd18a5e14c45e8516580f208b2850c0d102ba44e26b5c6851ad535ee6bd82a5056e32126bdcca3055632026b5c48d23d91206240845296332c645b54d6585b20a6a6adc52d0a6201ec1f44d4d877e33b26a1c16101e934d62cd87689a370c0c68cc11719ef47641c34cdd961227c23f7c7ef0b2d3366586842315cd311e1e48c4699a70f245f64cbf88f630ba65dc02101f1326e64d89bc96132c2427a8b0c994b173c1bc4c9b8a5a2a0427a8a7c98e703440784c6b806a158c12481f9037d314e0448c3b832e06140604c338ffe0a3e3d6828e809715f402581f3038930ae2b190a0983f158c0df443382c214b42498432981f169c1174bd18afa15ec5e1cbd124122fca5ccc1a70e660e2c8cc9204970302841e18bab10a60f3c58f4b5d81422d0e641876790a60f0c687474989160eb2005c4d107222ca43d987490e8e1d9c005843a93c314bc298857d0af6277e615920919b926662978531186648246874993808226461058c3e931314bc2988c3b241234924c0c05523c125fe29784ca92fb214c68949758ae6459a403c45d075a33b23ebc5a70ba51e8e2ba933c8ce313445ae450b8c32034414f43ab85b245321b3c24918d504ee30c8b9881d7091460f92890f45028609d8cf7194a03ac050852f1a9a12345e184cb0d0a32ec0898b43075601541b343ab8a5e04ec67b8531076a0d9e1de8d18827b19c440887f48277329407584891a9903ae6b587170e1a1c1429680eb19ee04ec6a683f91ab632942398d4307de0fec69a8d650dce17fc26886b726162c1a09dc0eb19ee35ac09d8d4d10a634645c0852f030a06342968531098a120c239848b1ab6350c5e18167028204f469a84d113a60ea44f0413d8a5e13142458bc30906356c33c83ed18a63594122859d0fad04ee0cb8185017903ae6b580eb08b60eaa075c0eb007a303a075cd6b01d604ec5e18d6b06ce183c285856b073e1e9c40387ab0ea618c409e8d5b12ea359435c8cd302c225f24bacbc31ab625d409c897d905e35324bac3fd07e22e0469a8071011504f6296853109a213ec35b8d351aca19e41fa85a507d2314c5c0806d027a02421b3cd6b0a5e) (ReplayFast.packedGroup 6 0x229445483430ab614f42ea871103460c341c38f6f17c23db43ce87990b1a1d6c3c4878d0efa046c9838177147e077c13393b10b3a0b2c7b8866d0fe61acc3068fcb0b79056e38187110d161ae40ad42cb85120d0c31382ca82b7056c4b053d3842a27fc4b0830900ca363a02bd3c1018a015c9ec93d2a7b71c843158674a7b30d0c9ec8a87041601844b0872d05de1c2c381871103460e1c3ce875b0f12046c08e80fd0202292c176828901ce038c1658a6f137a189c3158a890a3a1b9a9ecc06105de0c3c525896127af04049eac1a302361d6c3ce913515014f4e9e093cea7a34bc41164f1f9f4e07bc78f53cf93fe4f3613e8a3f279717b49e4ca6308462a020e9c05300a20bb202bc0c52782074c1078057277f14fc29e870b062645140e485ef015602fc061916502fa06a43fec34106dd056e31386390c7a2a2453792ef01ce1e743c482ce80af0c3c107853f0a7a056c2f781df00ae017c3fe85750d0a4efa3fec5770f0702fc1f7841a82b719ac10781e10ab6096c2f681cb04d643a49c8815b050e1ac43c187fd100a16f429b859d0b2e3cd20e9d3c113fe2584188827d147e17b40328d9903de361c0e990e907863652526c30505e229329d3cfb3274e3e5a9e3c32718594f1602e93ada49246841384f0ba1d20ecc00c80b11e164924196827082b715041bc815b27594f062fc93c0a7871a1418c53c18bf63eca9c8cfb32722366a9dfcd971f120f047c953bd88b61332996d305265a0e1a8b7d16f0cde3eda9ddc32d010249229dcc07904e14eb60d493aca76f0ea425453b584fe0a144f953b3823603f408082eb14954c1e0e081c9260d4ec617480fd02354eb69d69395831e02ea8ccc0ab0bdd43ae1e383cd21d509be90291992269056e135870b0e2e1c0c388837106f204ac0ad939504dd20c634d883094e329cc3158a70a75f1464373539594ae0d021c0c09d06f103160629395070103e628f80f8a72b3dfc12785f91efe1c2c3819394936b039c4da53ad8a7e14f438c8bdb0176470405485eea7531a14076c4850999024e34284cc811f1954076400181260004047523f895604dc2764591815209c21c0cfb3018b14fc2c893a90702093c11c93871e5601e4116826b041a03123dac3050606266a1c0c5f707021ae47b0923f042a01843da53858c724e1291fc6b91ec227fc0f78f19270248fc9cc46b9860625821c0c5f70e061c2c38886e90d162a2454393ad07021ae47b853ad8c560c1484a53ab850628c29d4c5911f020e047b753a7877e3e3a9d2c26b0bdd4e8e1ae834514b14e861818962a73f02a49cec1a901854e6e7fb8c2d1c8d48fe38592eb247d4dfe2a0853f0a7a1c2c9bf82d9053a006c09781df04d60cfa9ccc34514a94e5e13f89ac97b705f40c480ba94af035414e46bd835205922c8c5410a7e1c2c38185fb0b22295c35e9387049e08e47958079045a17b41e48f730aea0e841fc83ef0dd23e0c7be8f770d6e2be4573846d08be10347bd8e731ef211547ba46bd94ae17ec29e870b0e062f6c2ba83a10dd229bc54483cf078618bc7c18d9d1f323eac35e80551f6243a41dc83eb07f202ac9b884ab018213b40d4852097b717ec385870317b64e569c286ed0a3e48fe1ad89bc94af17ec29f853d0e161c0c7c08a57046a4e1c79b8079045a17b4135820f07923e3c2ba83f907de1ba47db8faf1f361aec573840d1f2e3c9602a83b694af17ec385870314ae15d41d086e91f6e29bc3178a8894af0f247c745918bf61c2c3818591018a093c4ff81ef040a295c2ba86e915121ae46ce89911e49295e12785fb05de15dc3dad3850e161c0c52b86ec818b14fc0628bdb270e0fe41f7923e818b17ec29e89ff03de081478d8d910f6a4e0491d8f2b04b6167461387ff0ff603147bb83ef17b70f247b945918bf63e042c88235270e3cdc9c08f2303de02741b289a88b233e04385870313fe07bc1028f2317b6164431c86e8a72717b48744a57a43e18e428f8a56a7230f1c7cb538f8d6e2a229c3d387049e093470a53879c0a09447c053818a7e14f49c0523f8e161c0c3768f7d1f0217dc11c8f2b00f230b4116826b1e3607bc04e8a33135213ec91f8a2694af29bc54389bd15021cac9c345918a7e14f46cd805324762e54135937f1eba3cdc18e8a550b22295a9c6cf8f079a366a5edc53f0a7a366c0298b9526fe0a145ed538b835202ea3dacf811c0a17dc4ff82051b2248ec12d826b1e56167403787b5184d4e26501836313394e1e9338960a70b0d74544538184d6076c00c822ca6ff1c2c19d833d04d64df6040822ca6bf09ac1154bdb95120d2c52a457b8af62f6a999c70b25cd49ce0db92729027155440951a78ad2469a5f2c72117c94c0e2ae935e9beb4c0c6fa531983424c6295bc725256d49e63569278a543140c95047eba6661faa424c1a11091053627a814c965b00d4596531f806e0e7a8d2c55d23494c3627a930c813f146c04f521f8a32487a299c5250a6501be122806e840f042c10350a18cd24282615c03118552f7e2ba8bdea5d30d5c98f445588ee115292cc51525d148d60cf9258835f144c91a40ef8a2a03ba062c1af018944d63999134905702ac415515d8a5a45729bbc24704663ffa9b8c17d031203029b6c3c307923e129b4c3c31f254d96449842311414d8613c827d10f54d460db81b52683)) (q (ReplayFast.packedGroup 6 0x46c3ad879d26622a24374834327a94e1631c938515121c9c3fe4f23a74e00c4030896102ee0bbc543872d19ee1ae44de4cf78352027479146b98346038c1ad8cf7023105de2a2874900624e9c35c8176999302dc03480670a8a150c29f853d0e321c5c38893990bdd05de4b08a87061a1a4c03380610e161c0c3888a81099a132c2118a630156487c5448cc906ba05da664c3a10bda15142a185410a7a077c2bb90a1090a105466446b9a74e1c0c018896100c21c44345863d0c7229bc54486b901ce4bbc8ec8118a733077c10e864b22be0ba49bfc0d903310876055821ca4cf17b4530c42508522982454c655020245fa3c0c20b0a8a150c5b0810f05da037440f82250c95087603b807b2382017420d40318a8a1d249d393ad05de00c410e830f041e258403193d714951cf639987fc843b00c49d682ef274e15143a48a8715021cac1078423017e298c04e8783137a10544b0926714de018c1d0826f09de0ffa031c34326fe4e62018d3ad274e15143a481e100ae14fc2ad853d006206fc3b78781050e096c2f78063061e083c0ef805f0f05018e9d385450a7e14f43a481e100ae156c01881bf0ede1e04143825b0bde1dac9d688a90356150c60889bd017e459404d809712c2018c107878300be00ac06393bf26fe1cf41ad8a55043a0f3c7ff53bb899a10fc26553ad8a8a08543a453ab86b609ba9d3c425085229842f6939384fe28f29c0c4a309954d7e25f8137025e115a3c1c0ab0f0637628bec11b22fa19d272cc3c31cb14ce608782ea9ae735cc71083c71c4d4cb62438d428b8b1ca42e25307879e406a882cde9220a0f0488b52bd8e161c0c1b686ec800716742df87ff100a1fec3b98003037d2f5e2bf8bd69bbb03646ee52a1833e0d8c8e251c786b60e1a8d1ca0b276a27fa046c03523320232000c0350002466699c81bea03b048c94b92c08e93407402b81b9203a0a0c5158a0b0bda1d225e9cbd31b0a0ac46e0501da03a0a149e6516f8846298a80ec9ff276a17b475fc9f9084e27f208ec039037d046608e816f023128ce0b9814a9427284c16482b1203a4f1c8474a139e2a3a5c1598c2d064e3afa4c4ca3313524a8451041eb876e02c41384155a772017c9c940c58a7e14f4388805304d64d7c4c481de80af015c0628155257a07ac50980671f3214fc29e87030e220834135935f03be0c9c8ca83b9274e15d468191509e4714fc29e91c71e4537f626684cb08e212fa509d2bd03d6019c02b81550a7e14f438187111bfa45949838a1307924eb42ba868b248d37f610685ed04d60edc98383c327b9284e7b7877984723ca2337c12f0c9507ae0aa80570cde3e649c0932d1bfa07ac50580a901820a0c3bc8a129ea33d4415a8e708cdf031402b8155257a00fc2a1853f141602e49e091a30cde16442588c2d17c2284c79cc20303d63c82337d381260e19bc2ba83c9275919be98387030e221a2c2bb919922de19bc79c51a3807e1c6438b8f6f04723ca48d1806aa71b1cb43fe532da6023dba562cac5060e0bd44b74ac5958a0bcc4cd52bd82aa08549dd5247850609e41828aae94270bc450951bba71a3eca8ccc28127553e6695e932c9e47466406047fd8346491a0aac05702aa45443fe93bb0a7a019c02b80c502aa37d410593c107863c8c1db85ed26e214fc38c871100ba47040d48f9904560c9c17683130597183417783430e161c0c34282ca9f33015c3fe93bb0a7a019c06281551bea4f041e18f23076e17b402e871926e2470430681a907924eb42ba82ef06861c2c38182cb86f21b9c277826e82ab03143fe80b701724eec03480670416015c2a1853f0a7a1c6416585ef22ca4c1c1e483c3275a4f749c8857500ba47040aa807700560fe409791ba8597150c29e87190e2e12c42c882cb033201e48b08f9926d14f8631c8380a6d34da47d353df97160fe42bb4f998996131434283a10aed3d5e7cc8e77056a3d5a9d6d3ad1f1d4f7679782391f2d4f661d084cca7a74f3c7c753a79e4637d41df93a7279f09447034f239c1209447cb4dfd9e4609446fe53ad84723cb26cbcd9707963e22505c28314151ff602b80c50ffa4eea8a3c3c71c111ff629f80bf0ffa451c9d647fd8a7e083c05f853d0e16451c2f791650156030c0be81a9279e15dc3c1805f03be0b643fe53cf8d0a0dbc8a28340a78b04dc1a053bba7824eec02b5307a60e3eca9ddd3b314170a0413c8a0aa773017c0ed4d879b0e07bc6cc53b38bda4ec61408bd0a75b45949c8cfa904723cca996cf37046e3852983c2391e693ce611c8f38815b02b49dc52bd84a208e46ff4d9d97a6367295dc72d03464cb28ddcc2906e9451e2f6820f039609ac8748fcba72208e479a83cf1b112af6081810115793c4632a8be49e17379c8a38dda896306249dd827080bb017425883b89bbb0ca414f4be197c2063c95e4be18e321c5c388819925760bb2452c9ed15e64a8458646b38dce058c1b7460d84f22aa22c6c9c7154e1ccc98442cb8b1a0b2c306466d876e37622dec75b0f1a20442de460d8bda1c6438b83bb237600649e245bda5f6045c15a86748b1b17b478542cb8bda1c6438b84b121d2006405893ac84cf3bbc6ee8f1282b717ec2fc8f1080af03149e0805702b505de39681a3061a0e1c3ce875b2765056e1a193d3279e056c5438061041a014c4b081c10e5a) (ReplayFast.packedGroup 6 0xc0c68cc1a31a315026073862d26e94ffe26093fe91370e6c1cb889b16c2223aa03c1c92802043c79282ed25562d82a02c1c9061e4ce268cc0e306b63462253c65702021c2c38887570eb61e2c3e4879d05aa129c9778289085a2a143198624a80707241768591052630b2a00c1c9041d4ffe220810d897612dc08683b6a7fb0e6c1cb84b6986b0c3461a52ab836e0e6c3118558915b20e441d8558912b22b445785589127224c44a8558914722844518558912f225c44c8558a4cf499c95553cb807e01aa955c5e32795041632b81050e161c443e6878d25554fee1638faaa7f30ad47ac5213834a039490991f8a7ef42ac0fc8f68a7eb09ac17653f39f2a0f047c653f18c4612727ebc1b50366164278fcfd71e3d4fbe4da895901d224d27ebc1f91fad4aae25392ab085a0a243124fd783c63f5a985c6170c8d080698582012621281e13c8a06a7db4ed44fe4a3984fa28e29f5c5cd0c0513ae28984ea94e318b453853e9884626ca9f3c34304dd402e25e900b096d4f9603e822c941b4f9413c828114194f96521827d14054f8e54293e18846299a9efc4ed030e12fa9c8c0e71345406680c9390947328e42118a3ca7bb2a642118aac85fb040417e53d98d864f5e3b2814a940f0a0450353d584f20a0450453cd86c20c348e253c790222024794496984f225a2794c62b1e510816265820509994066119824b20314efe1ae826ea76b09f451e4da183f2078c6d053b392ae108c4af522b88e612fa7ccc363137500c6915860300613c8621189f8840b10fc5b041ed840a07b40fb8f209c5338a47cc53ad86861e741c352b7834a2f9431486f7256d4dd69ba8674a60f0c9c11552df821e0bb2915c5cd00612f4e3c08e59078e2f4a8c0c0ad24913ed607180e713b926d607189b49ccb01841074d9d839208323c0cebd1cca1e047da4bd397a636727adcf1307923bc2794c6c10dee19d270dcf291c0608cc70d4f29849208dc7944cf7846e381a51fc05508351e0615a82c91eb518361de8f8c818b06a4915403180621e0c2f68f0b27624f2a018cf0b19ee00c410e85ed00c703144bd403199ee3c2c03180310f0215c438887030d160bbc18780610c1a17b48c08101147d46065608a8d88462ada51fc2ef0346046c3ad879d06b20bbc0d19135238a1744586460d84f21834546835902021cf23c0d1810bda3c2c96f87110062018c7858cf7230217b43c08a3f0a7a3c940309306a737091c1268e0ea60f0c340d18adb23472b7c8c68afc95b70c34211936915b6091c081873c947f14f479280690a8a150c25e80fd22c24b7c030872d061a1ff43498247049a082c0568e0e8f0314f42f68f250152019c03085710e221334265878125be28fc186870b0e062b04080938d06860d841af8b0d234627b251fc30d0e32108c51f8ab713ae04041af938ca303018c03381a319ee09e47858061006215cc29e8aaf0e5a0c3498383b91546040c8c0938d048e4db2983c30d0e5a14fc29e85ef0156019c13c80610e3228fc35c89c6a4e306a48e04cf79e1633dc018518d82060ea48c6811a99ef15c4381871124e22a1c34582ef19ee2a02938c96115020c3467bc5d119ee478e54489bd23ab14041b1826ea34714743754a3f835228fc060500b8212115a77aceeb1dea0efc7824f0b85064e9a3c0c1c90f0208324a9c7a126611e063c085908753040c1d440639e16018c4a993b31e164f2c0314f85830e0bb27abc10125f53c2e141895300c617b41428ebe9d7313ac272813123c50ea61d486530951399675e8e809cb33ae47ab4cc9841e07245f0c313042928fe2a2854324e1284e1ad89ae92a700c44a9806292d7475478545c58b1e17124a9c573041e072c2f690e91bb1018e0318783a346282c9da827d147d16361e683c71f09018e29e80310a7e17bc107806312a602ac2b9870b017e365c3c180c301124a2c20a817d035212ac27682830c1a09e41ac858c92a702fc031853f0a7a17bc018870b22ca09241198247041e085405585730a7e14f43c180c300be05f40d481df05b20d041b7939b26ee0f346d2474992a609fc4b040638062083c10a8573274e14fc29e85ef15021ccc4b082ef01561e0c061805f0352077c4de830f00c64efc35c82cb87960f3c85f421d850609e44b5417789620662062c4231329015e01e839e806314f40bb85ed0a8a015c3a48031049608cc12480c5043a3c941658e591cd10b2e105859100d2019c05485450a8614fc38c870b0e2e02e403c8c2d2312192c097819917c2035419e831327c2284a10ec20f04d633220bbc0c502ee00c42a280570e92091c12582330a7e14f42f79307043a09247278e69015603040d483c91caa399416593d8843b01a403380ab0a8a150c29f853d0e321c2c38180b922ca400480d83c90786402c80c900f0aea4f7c10e83b900ba1b9c32591b5238204bc1bb53078a8a015c0188233049614fc6649165017d33269838dae818b151402b80310466092c3a4853d018a17b410a8f25041a09ac80d83c3201d0316381854500ae00c412482330496091c3a4853d0e220854033820d03be33247278e291cca031408784cb098a18f43454cc98a7e02e4664916520314e668b98110a70b026c8af4f23866206620bbc283006315143a4870b0e0600c403093a712c205dc17781a31e460c3c5258101270a)))) (q (q (q (ReplayFast.packedGroup 6 0xea62f185bd07523c2c4ca43a99fae02a45228f0b0b7a178c2f585ed020a00c43888b0b1246475c14081a30e5a0c3451583a914722adca0a84a727590ea6186872d03462b7c57e91a3075201843e8939d0f4227b41af8386956f178c5858af3061a1cb40d185e70bd617b4388940728122b0252dc01901624922522cf0b0b7a178c082803116162c34390836105020c340d18a2b070e1e74253c7cd0bc617b456f8b0b0bce17ac38883a915fa501c2538ac092f7092c1248df890531a5c41447458a1a466a2dec5bd0bc617b4785842312f516f62f185ed15ca178c2f681051e161d1421185bd156d1d165228f0b1fae00c42f185e70bd617b40828711084623dc8eb8745280e018479284cb15b5291678585e30bda4ec40824a398c2e18dc266810c914708e47954897a602390a449c70b0e061ba41fe86ea8feb092c1198e968d6b484c0b986b48e8b02a406180bf02fe500a35ac0e5240116f617f81a50e56129c1ac879d2269129e08086550b79081e277849e820b1d1444b8a390bbe17842ee80310e061c44103810512be228c0d18635281e1a2c1d98a7706060c3c0818a49094e046c03091f4820b00c43a28897040e177c2f085dd0e061c44082868b0c6a224a082c8970bbe178451c8745040e00c4177830f14b6503c31a8a45275e1ccc29285d524ce195c08287f50f3a1f9c89a92050d6a4f8a933c42314b929162118a4494b7177c2f085dd1127108c449420780621d1444b8a390e061c4452d937d0d22257c26285df0bc21774103830324cd4df64af82ef061e499e5368a490346039c08081170eb61e7497792d31509296e44b85e12766178452d830324cd081e3888207232a043c87492ab097d499e2f086031a32173c9f14a399472499c9f64a39912e17849338a38a5d71b8432448b38a32131244bd267274e25849e48a811166292c17c87332466225a459c73325d60c0c91688b2a5d71ccc0d4830311654b4600e83b6947328e479051f5a50e37628f1c0d12691471e0cf91c6a3b70fec3014d1989fa4efa538c305275528ce2a4854f0bdd284e071835b0ecb06743b28386936f03940d183630a0647143b2c79d0f3e1d6c3b18a328297052c3b291da936b040432a93748e8b4e9c3a2896112be178421189568e8b4e9c3a28a87150617842118a6490bb1ccc18191f490130c0c8ea4745a74e20243a292d315011d16404874525a64e9c42e488f8c32479242ec1a9245a45ba3a2c72b034a20249d380310e161c0c1828745112e26d444783431426040442e86370dd613bc90c87e70eb61e3408b82ad25f5217642e89b6911f1cac01891350f3a20449d786270c6e19d432a888e936f223c8fe81011a32216a4dad3a70e56225c2f081a50e161c0c4da8a710686284c0808655022e4dd43ad86270fce1bac2779218912f26f4a1e8a4a8e8b0c143958809274e499c01888b3112e26dc79483430bba1c2c9be874510bb0d6c42e49b78e161c0c13784ef136e0dbc93149b7a26a1e743e6826f09de26dc3a28a7587320e542e783fe8e8b1c6438587170e2247f43a281b5036e508a4dbc70b0e2218dc1498625085a1114220931714ea13d44db4897a4ce4e9c3958305006222cc2ef85e10bba1c2c07a89b514e20d0c794937d112e191c316943a9e530d6c1a289b094e326d40d291350f3a1e7c3ad8763022e04640b98061017e02240a393e8916726f41ad8d1904de040c27784f509fe29e453e942d14dd20269d388b315022a14977879b10121e74408835d061a1cb479448b3860a478c0d4942514e20c4c45980310e164b441b893a304de13bc279942f286a06dc2ab864305514b469d3942b0bba06a4933870b06ba09bc27784f325a24bac9a8942f286950f60808d18a86b06a40935425a3c606a45389425116722c44598126a84b4e9c53891e3285606a493380310e161c44a1293a304de13bc279942f024e06a40d99434a84b17740d4870b025650941a1935104de13bc27992d1285e0d0414991fca85706a445388ab024d478e9d391e30bc24f842f091d527d14df614990af86764df419e4a71a85630d4189864514e242baa1cc133045950ae9d3943924ce00c4a1550af899a42baa15c70b0bba50f40d48a710c8a0c142ef85e1287e0d0c1b8812b288250ac14992d10681510695b8a5b8846296aa1fd4252746133486c543d94e2191407a89b5287713347845439951229bc186835d256d4ebe3858703275d504e39280e30a02504aa1bc18f0185223e447888d23f9049e04e851b017e03049b8812702ce01049905435836e0bb404e9433831e03029d7c5cf275d50c638587110526508ea1182eca85f0e6c1cc84e5113d50b6385843f16c213942c083db235d50ae45888b30ab13ca679485b50c052a6e18692ef0c562a6a8fac35b23e950a61a28a36a84b1774385812b25d60cf40da822d0526509208ac0610229509e22084baa84b00948fe53d98a064f628e4c121069e4722908d2112431508e0c38340a84318dc373541f888a0f6c2724be5834a2f9233bc58f0ced507602280f0a83716842e9540982025022a0cc1b3036e0b9aa0bc5ab22c9505638587030a321baaa09c19d24321f9c3f2875b0ec228ce5198116a82309fc51d51f5834a038c90984ff23f205cc8fa4c8d8bd23232a04c6552811503e38893fea81b26f41b18a88a817) (ReplayFast.packedGroup 6 0x1464377541584ea0282a04c7390c0d501e2cd824b184d267e4cf827f13514eb60a081451d3d487690e8e38943b0e5c9d64a099412288c2798a1ca80b0d2c4f850a389fe13c44f34d87945e13ec4d34a0989fe361a0f6c1ed14113bfe77f909d077a428a3e5c4f10f95454e7149152a74b16ac9d245678b6a159aa01c661284d4fb632f94049eaf0bfc7ab444f8cc2113a596c56916594ce63349338a77316249dc52598d524962967c36d259d4aa695792a89f833f040f28f4a82ab160c0aa53e9897e132a9f1c1e91f754eb62c08558a2ab004c00d806aa2a7454c9d69155047a38ea00ec015003a01aa9efd0d5079242f29eec05521d13efe7a3906703d23efa9ebc9dd15e613d457753cda3ba1002892c3bd0792431a82cd06d0786416208dc11b23b20e0a831c581082a3c920edc05303b53afe75f89fe9b7b44942328f12904336f44109062a7634ec482153bfa77e3ac42348ea0a77f11b42359054a7633cfc0f48fbc83b3160c0ec41ed84fa0a1455441e783da079a4a1c94f04fe250a9d2c58327494ebe4a0830d14014eb68a9823f22a94eae6e293a7879e42aa9cac9a706be27f29c2d03520520f346d8531580ca046a5e8cbd1084a10a450c4da19c963dec11e8ffa9b0f13c44d241ed83da36846c3509f9d8a3b542318ecaa1330fe437341db8b06076a25ac4b509d94246848846f08ca429a848d09f08ce42626ddcfe3047e41a26cfd06b08de3aa20f3c1e71b76367c6c541e783ce424478b41e783fe079c7e0504b9b7607f46c54dbda0c6119c237904a9b3f07fc0f48d9e940b09e45024da39b7a362c11f8da2a0a3415c6dc83c720cd2826515827f14113f9e7f3904304763d2a6dad05107920f3c6da50519b760f2c8285049948a1f3406191c100b136de8248dbb1b6e0efc6da5049a62a0f1c1e69048a6fb0d249be52679f3e27f2777ceef0796360a6e5cdcb1b4e0f246d64dcb879e499a165c2cb1ba60f246e5528384d625a2807c1b7201d468631191a0a21315bc04645678ace44227f4cfe9270944de7a58fe7047e41ca7efcfdd047e3d027a1cf43047e3f7a82dd28320a20ef482d4fe9a26e3fa411d8f4ca70b3f6c822823f1e7d4df60908b90a457133484bd22b09953bfe1e483c3212d26d617f89b49ddb3bfc2318eeca62f415c83383bf20994bee71a90671e8e3f8c971c56301194ade398838a90432084753528387860f24824527595820be44ca526787964022683c0e51a0d294e52989cb068e26ea7f9c3db0835294e1af834914a539068558ff31c82426c7b485610119495604b9384811b08f404652499f1650e48f2493d834e068c0cf893c8887133422184ca96171a6409093d70d892b9657292e3161548b62b88b24a44f4bec909c1730645480631484fd256147d640f8b60838f01340e351c78a06489a538c4f514e128e617f8a38819f010406780f2a26717ec2fc9132a01f403c01551a381a250728d0c0dd08ad466e28684590939463628c8646a2631c2c3819420932f0c144cb512d8e161c449ef50c5885210944bc500f8e321c5c06a937e8cdf04cc3374fcb8e620e1a785c2e904160bb274bc7330d71390e26686929bc317e48984daf8f020f0c72c4d758b020eea56dc61905392ade055841a9563110c25d4aad955a0f3c1e18de0955b379c1e29114955717ec2fc912c954b25c43494aa38b5608c254cd145041d2a5e2c083b2952705fc9ca45ef8a7a17ba548d0d5218a0f1c6e84a8f868a0d6c1ae89ce948b05fca1b49c5938a27b22f7c53f0bdd271613f89c4828f067c1ad91c724ea051a4e1c70b0e2215543128449005526de1ad834513991fb638c870b0e2e1c0c3f6407780ee01d40cc41778e321c5c135826d02ed129e38c8717094e4f948d0405980b20eda4b4c5ab0459259e7e582330496406c80783c71b5d231e04081988fdb479c0ef43a9849640020a4c10502920ea410e810502920ea44b485e104f2108c4b347cd82fa4a0a3a2c3cd1ae9052608282790291052e28684e48293052c1d48f0b0292271c0d4922d152a108c55441498292052c78583a90e8a2ac40ce88c7118a2abc082870b0a322aa43c1872b061a0d7c1c3826f0f3a13d43e68aa7254a1fb407d817d031204c432580c28fdb10b421f93171545052678583a902962abc082830d02911d1678583a902962abc554830d23a9052e96983a90296178454b842315551ad60bf94328297052c2f083a90e8a1ad49ee47458bbe17841d48711138a230454988c303460c340d4809d024e030405f84cd1e4a063c030918d097a2a8235ac14b0bc20ea408280310e161d14186836104de13bc27986b5136e1fb48fe49b7884622da3f6c70b04de13cc27786b50bc2155ca1a842313851d162f083a9020a0c341b092b708462a420a5c3a90fda06740828aad061a0d7c9e6879d0f321e244db8a9d0f2600c446088c323fa067408280e30c56052c1678aa504661d1492a8a8e936f0c344db47ed8bc20ea43f6842315311fb6395819d020a140490c87ed0f424f3251cc0e3033a1c8431589b481fb03f417648318a4a20c4424414b8d2e13ec091814a8e8b04dc3a248bf8a1a4c8a3e8c39b2646247a2dec5bd1cd51ad61cd839909ca22fa2dec2391d0505265548a9f0e560522253c5ab045505260d284ff0d6a03948fc9213049a1f940b987610291)) (q (ReplayFast.packedGroup 6 0x2b72284c7dd0f62149c29284371a5e31ec5d64451851e149c2928d510a121eec5c187c5086e34dc1f58d5d08a2122c2398bc71a8a0504a1f805c88a300b422847c58a123544016828f0f661d1c02e8d4508e611423ddc0471aa20a3c016916709162f1c1648c128ab7011c8b34509805a116c228c3a7079e2d121eac5a50ab101ce295852700e6167c1ea43a597d601743e3877316922c4c5b4402d851e14f40168573074a358c1e183cf1a3a2d146a8935d1a8a15cc6098d63074211446ae83f907d62e0c69b84370f6e1dcc6358c7688a3149c292845f00ba1f0c3ee8507059204e407a8bc6874b114460685730a8214fc2ad83a1074a14241f58d590a0a3504164934517811426699859b07a21ecc3d687470fbe1ffc3e28cd10a1235043dd8d59080a1adc3e0917508da08fc5e08c5123e248a461647bb98322e1a284c5270a52183c282805d087a356423380c726f62f02228c55b0a4e14a41e183cf0bea1144284860f074a14141d08b6d166634bc5fb8d0507f22dc412b82c90f762eb43a38981087a078406380f3027200025b6c3d10b761ecc3a3862f00b914262fa853f0ab614f42848bcb189a0f442dd87ad0d6e1ffc60091a707f22db458b935d16f131365998d2b26ba34122ddc59b07a245ac2dd4c019676344467f935a979717d46938d090b360f445e587ad083a1ffc8d391a50b762dcc11f86b707f245946264451879e0f0c631845097e311cc68444518a7a14242a083a107d61142284cb2117e230049ae8bfa88a314245e583db08a12f2e1d98f25166e12ac59a4509965e34345e58d0888a3142459b8b3509561142284d35b19fe142469d91f105922eda284c6b70bea149c29284ab0f761f7c28482c9027203d45d84cff9a7e12ac6a44c638bea0f3c1e185450a8614f429385290c1e0e9428283eb1676344402a8f250f760f7c3a38c6300552ef628282c91a92122c5de4cc58a5614a42928ad915fe17849944c63818e10f25c3c2c9170d306616482c5178205846684b87a41e2f025a4cc6b18c51f1612a87c4962b0fcc6704b13858a0b241598cc5174a32243ecc15d234500b6016828e886f14ac29384368f83149c2928b8680bb149c294860f086900b62a285430ab614f429385230a521f041e583c9077a2d0458a8d4b1a2e3c9402e805526b612ac6a084630c1e10d43a387a701560e7c8c3802d006e2f045bf807716911f0667a83c319b60f3c5958ceb0a7a4d6c2558ce70c1e3c9402a805d0a56149405587d918c617ec58987c10f731ee42154b138a4e14a421e8435018e032422d92f317491f6658985450a86148c0d4819924da01045d282c917d5141629385290c1e117c2828d5b0869141629385250d6e117c282407b80f600aa048c0410c1e149c2948257006a1f643b587710f7e1d4421a843d08b60024063919d01211f6602087d9165901de05c807697970b245d4847726952e1e35b8504969300ac05c917280eb01d403d917087a314ac293859b07a11f660f0806a886f01c41e9428f851e50ec67f428fa87a2d245e580430fb235b41478b871aaa10dc29e8d69078617d4691935b0956351c60c87470f7510de3ec8d6d0a56149c8b383ef08b611cc69c8d470b360f448b68436983310dc23083f91ac10a3e5a48bcb00861f646b6852b0a4e14a4a0391671ad214f460c83c30bea095c6918d5526b612ac6a380c90f761d1c21b843d08c214e46b0930307d61ffc1478d388f7714ac29287bb0855501e5a48bcb280e1eeca1c543f9ab6141aa1ccb491796010c3ec8d6d0a561494a20540788b6149c29287470fbe10dc6a384791ac231ee0a08506886f149c29480c9086d1f6629585270a4a15cc1fd9167170e0fdc1f6845b1ac234e40a080710a0e0f4c3d687d8969335a45a4943b19fe0124a21916696932d2469c943b19fe14ac2938573183235b42cd83d10f5a1ffca038c7a96935114a1f944707b6355429585251ada35a42fa8adf099a1ce4a1c83c30bfe2d249ee8d22a88f50fc6b685270a4a35a42fa860316055116a1d8cff2887122c6aa5441885617e463d543fa8760fb467f543da8722d22a1dc3c91ad150e61e78d6887af166c1eb53f38c6618e4646500986fa197c38e50058bc650227dfc05f1f7d3ade32e868a80b7016c0ef4e759cea0b241598eb69b4f401480483c71b4d36567298e57077e398a2c6cd950b1a4fca7dfc589076d36566cc8d93077e365278fcf1f1f7d50de33284bca58b0cbc9624e759cea0ad47aa54358c3a0a6aa19d433121218b449854338c5e18ac483542f8c3e186c38e541f8c2a184c38e4cb58d4a507a35fc6a306811a5e34b84f70d7d32ce65a8cb3033150b632d86590ab14f8e32e84c10d1147668ec92b6a40f1cd437351978c66309283cd19720f10dce0b3808906e53f0632e84bc8d730c0c35c4db99b72419c1e6904c9e2f4f8c0fecfc103fa07c478b50d18b4a0fa285dc5850e3936f694582770bda2a5a3e9d32b0056481c029827684cf36f43e982669f9b078c0fa8fcc9663128459884989b9f42ec86883cd1b9d441e1cc83950aa2150c2e983fe9b7b36f48834d9f9b3e4132968c54d25a150ae9d193b0a84f152402c53bfa77e413c838846f1d55509629e85470ba54f8e81a93e31e79508e1ae872719164bba909c5a30ba50b563ce87990f1a1e4c90982d4a843) (ReplayFast.packedGroup 6 0x14a4292803700fe2bec56e802d09562ada016c14b012200b4147845b1a82118c23380ce82a7106420d8711031e12fa03fc153006e00b429485250ad601fc1cd86c50f4e2c0449385088f4f054c01b87a70a2611523d3c07f0296116c9aa46c58a5214948b88419031212ac0d78b0080ff15ac0a98037005a14943628479072e01fc8b885050312249c35084ec80ff00dc38584ed175e054c2b586c508f20ec4222814b012200b414785250a26249c03f46c5888a14a42928513160115ae0a5862f051d01fe098813502fa0e5c22d802b013646fc03083a700fe33d222ac41908361c2c949444589ca139c385929882a714ac292828f0296054c22a4231826e490a0a9c14b012200b4147851308b6054a0a5c0370a5614a429284450ad6052c56c8ad515c610fc2878bc4829714a429282310ad6111401b802d0a4a1a94260814a8d4b24044818af50a0a1a84646844b0c0b144c272414b805a00dc2b584450a4a13349dd814b22e210640c4839709ce14142878926829715ac9dd84cd006e1c2c0a5456b806e024429585270a52149457d8add15da13043029171029231c2222c28f0a4e1494222856b15da13043158b048c0b1494293852b01562b722b5c445051e14ac292856b15aa13043158ae08ad700b401b84450a4a15ac8b8841903120e5c255850509ce16ee28689008ad700dc222870b0ad610fc0a5456b8e161c440168037088a1be437a85251202240c646844b225a13945d784ed0c4a02ac1d884ef13b605f409a81370512403c56592e901360d5c3c991bf103a0e9c36285b5080514262258c8c888b14a4292823195d214a429280370a562b6420e8aa10a4e2bec048802d088a45c420c80af01660ee42a3850d24522b341188c51043229da222c5290a4a24342958ad90a4e2bec487870b191a11140a54505883245c425583af031205642764479a25a10620acc6a50d52156202ec5e122e100de29585290a4a05641ed8ad902b20f6c01b8091005a0a3c6ac81530122116c21f805d1a81054e295852502a62b520acc037012235640ac8083099a116c02e8d41095611cc238cd17077a33d202ec091051e141402e8d630e8e0fb41fa87a719ea2dfc2b5931e874b02ac20f4159806e020c048802d051e149c29284c115da054e6ac846908da033e67a933d1781020e29385290a4a2bea01bc5270a52149401b8afb0a5614a429283db15b100de01b83eb012233d203fc46f08c62ec40678b34806f01fc23c83a502b200dc04183e90312061c1cc802d051e11c420f84af075e054c243850882a7149429389150316148c57685bb08de118c0a98bb082b311e41cc802d051e14ac29385230a4a05fc0c08183122a2b7403f8471083e12bc1d7860515da11bc2318bb102b216ea302c52508f2149c1e580910982263c58283070df605c40bc86f522fd16ee29091c3099911c63888415097d01fe04884ab077a345a01bc4790a56149c2928add006e12ac03f81950e32107a03fc479006e11c425684ab07320a3c29385230a4a066403f891515da11bc29183bd07962ea459780d3250900de01b847901220a3c2dd84631a8116ee24385270a4a2bb201bc28f0ad60fcc2dd846300ba1d1c3d39187073e00dc5a745bb851e2ec41648bfa8a1302441478d411782118c02e874716b1141e1e58b4088f30a3c29585250a260f6c2868ad508ab18bc5714451802232ea1d2c3e107490f4e39b8604874b14ac293852507ba2b72048c47907a60e941e4809116d22c542fa852b0a4a0f443dc87ae812311e41e9845508a20a3c1d283c917d60f241e78b2b00aa0b245d2848701221eda23cc3d308a20a3c0168483074e459c02483cf163a0b2459043d388a211e41d2828f07a6141c2398d3f177a301a283c47907a600b41d387ba87a70f3c016828f07a6116c23683a70a110f4e14783a50bea14ac29283d288f31154228828f074a0f242fa855f19de141435b8ce70b7633841e785071655115622a8451051e0e941e4802d07860f3c66d8d11165e14145f883a688ab11441e4802d07860f3c66d8b2f09060e9a228c28f074a0f242288ceb08aa35242828d3a88ab11441d2802d051e0f3c59b8d3b074e0fac22d8d2b00ba45b41e84451851e0e941e48ceb0bea00b42958525079e2cdc1d3845b08f235241e9c7c10f721f6a1d2c3d3074a0f2467d43a587a60a3c228845507fa0fd41e48cef07860f3c66d8b2b0f8a0e9467384ab26ba305c2c08981815645c23e2c45b08be1ede9aa8ce688ab0f4c22a83c916d2338421b87c50f6d1f761e18cda88ab0f2414783d308a211545b483c319b61f743efc3cf16551f762838ce700ba1f1c3e2c77316922faa283c5270a5214942558c1707b62bea22ac3f1079233bc236845f174a339c1e183cf19b62cac22a854926b911461e983c919d50f4e016828f0a4e149422883fb07ee0fb41e98b791a9234ac21b87b30e8e1f7c1e78b37074e116c283805d028234ec23f8bb687a700b41e9845b074e0a3c3dd846d079e14223ddc3cf16750f4e016828f07a60e9c3dd83cf162d1eee1d387bb086e0f3c59947bb874e1ecc3ef83cf16760e9c29385250a0e0504284d33d16390f4e2938525091611cc1e987c300ba2dcc69f8d27176210dc0a087b30fbe141a1e9c52b0a4e14943d8850916e20f4c039806d16b64b54607841d2452))) (q (q (ReplayFast.packedGroup 6 0x2c1c5828a3913c9033e29385230a4a2bb469d8b37074e4a146758465176d032e030814b07de2a4a048c07f00e600b4340809109121332048c5270a4a00b437d817102f21bd41c58061160a189c339898e80ff00b430b80730e061bfc1ed8419012245c2039c02d0df205c42928073096601fc27780ef0a82185430b8613032210740a98445175e08c40678091097645c424286a50bc2276c5658af306ae032c2fd85f5249d064601680ef00e61bec29386f50a4a0f6c20f8aec81df01fc2598073005a1494322828f0322121448080ef191a0f6c28240ef8a4a01cc016807f03221214322857122f22bcc1ed802d0ae215d427786270df205d40b885250a2a144c20189db15ea02241b480ee832313742598645051e01fc03985230a4a16ec0c8428f87360e641cb8478832332342b5828f02b215641f29171032a064438e464580fe01cc222c02d0a4e1494576848f090a12d203fc4b300e600b437d85270dea1494222891715da2454322807f075e107c35484dd006d1aa601684b30a4a149c22286f50df601cc576862702e205e424484c1131e2c141c580610ce70c1c8be441f8c6e18d45838b051536263a03fc52700e614942228aed096600b431386fb02e205e437a90a1157e107c31a8617160a01fc4c782f509120ec48be441f8966111429380730a4a2bb43398645122a245c0168c8d083e063c1ee85590cca4c3ca1b4673805a15d42384645888a149c039852515da00b431386fb02e205e437a86450c6a2c144c7830726ea45f4071806118222792322c4450c8a14942938915122e32344c04645805a15d43394445896601cc016852507b6111422a839b0c2e10fc1d784ab1202191494d86a902b21e9c339c57107fd191601685e50f4e12d2283c3db253512ce25980730a4a14a457485270a4a14a457d83db0a4e14942948afb005a111423a847d096912ce294852500e62ba4293850d15f50f561ed83fe87a3185430b927681df4a5c8e9407381de19ac22d802d0c8a149c292852900e62bec01685130a4e14942948afb0d42116c1ed8eb90c2e1112077c0730a5214944c5807315fe149c292852915f600b41e889e301ce03bc580915d199e2c3c1ea40ef8a521494039802d15fe0f444f1852715f612cc1a88acd0d5a03ba259c6b10a521494039802d15fe039c1e889e30a4e2bec22d84b30c92185407744b3805a14a429285750ae2331457e84b319f62f1c66a8ccf02c2351422e8d5c896717e42fa8c7087ab14a4292890d121e149c57d85230d424fcc804871d157619f41798b9a87a3039409c85290a4a2434487852715f6116c37c852302ea05c437a83d116021a849f980f506062c3c5cd867d0e390f46313836907a101ce055807287630f2c1e28cda87171ee42838cf4835f0e2c564867283231c24259809080e706bc8ac8191035e3fcc255802d00e610542228513239501ce0d7870b0322116c7f984ab082a13b40988135046211145d785ed0bc217941d883970d8a00b431386f902ea05c437a85250a260f5401587b726861e9c02480cb00e60f3c4ca8fb516390f56493884d10de0f5447047b7872e00ac01686850a4a10dc3db84030ae2287430c8073232a49d23dbc03f0f6e287406587b987921f7a3dbc0311b691ebe17f917c87a3140c1e843d58a060d5c1e8d295238d06be22d81af07a245c41ea841a8f4f15d48b380150ab10f561cb85e10bca00b42938525122a2c0c50e85750ae2100c1ff809d14f6279429093f30dc62c141b2858f19a10f460d786c50322116c01683d507a212ac23846c58bd20ebc20f447188e20f243ee43d188b606440d784cd005a149c2928685131e0f4420f83af07aa0c0c21bccb90792329a1e8c5e9082a0f545b08eff05e62afa0d7c191005a149c29185250c3206bc9de8685232a263c55f82f3162232e4a0f83c3082a32aa0d7c191083a45c42f085270a4a01cc58140cb805a185c30c860b035d01ce01686170c32182c0d785f5079217ec1e786c507a2322403980ca87a3185c2a0845b2686459c1fb8b3500922cec2308b1c8197149c2948ce119ce2da4065843d22da10da039c5270a520f441fd8ce119ce3114065843d22da01ca362ccfb26862d121e8d2d718ed06be29385291a6632646a080cb087a1f0c3d883d100e610dc6b18c5125ae2dfa0c8c02d0a4e14a40d781910bca17b4362860b0c32185c03f84151a5634ec64880cb087a1f0c3d88073086e312c8b28b788d8b1c442f2845b005a402c25a857522ce005450e419188b600b42919171083e06441d784b507ab0e642ba9167002a00da13dc3990ae20f520d7c1af22b10646a0f86170c26064425d41af89ba00b413d86170e224ff42f285e9035e156226ec02d0aea12d667583c91a9509ee388807f0976105406741af8e1606bc0c383db096a106a0d7c0150bda17842f287190e161c4422d802d0a4a12f425d841522ce03bc49088c110de06bc8e084dd026e0ffc47088a10ba60d4c13d86e118b906be2ab845b005a05f40d786488ad715242a683af051d1426098802a882f19941f0c159082e15641f084e4889734341e28b36882f112c330810c851f323420c841f07ca063ca1b8558829733ac1e58b36819f061c0c78c6709d902460c4841709d901fe25c84b7031e1c4420f402d805a02446a5403787ba1562016c52b0a4e) (ReplayFast.packedGroup 6 0x231c78e81ef1f19231e0fc81e31fa522fe3ef8f1903de3db2426c7370c0d209e8cd84a08fbf07e47e647dd8c2e09ea3edc7010f8b1c4430347c1981e08ac03e827687cf0f9c8b847bb840607d47d347b9815209da02ec0ab00b91ede3d38c248f5f169c61647a7a7e618e48e14751813e4f8a12cc34304b2091c9c3425984b23d341298e3a8e9f19a496f46fba04a0ac47584417882e3e4223dc47b0c2e136422b46f985660b141648eb48deb1bd415882c321011bd677282ab1d811b060e482768d4b194c33b464589f64072037d1f52329000e3228d4f17fe01bc5bb8c37189200bc634823f0ad2078c12e85f9000501be63486451a9e2ffc12b80350d8200bc1bd837f03c62cb43b587710ff61d440378c4926ce4d5c694464597fe1a94665837b266e19146a946c18d4a332c1bd813906dd1aa624a80f480df097403746a58d521a945da82ad187a323a354c6a5176a0b1c6a946a597fe0dec1be92b50556323a339c2a7196519161bd837d05920acc5da92b5191d185624884508c275054a0f45c38a5e497a26ac73709a916ee05480c48b6710fc45f456b8c3a0a82295c10f0cd2465417681c9063104c6098844709cd148e8b980f68a273e942368faa8a131c9c09184fb1721141633184dd86320baa26ac5e30e9d12d615a8f4e8967076430340fb86a203ea257c22900fa231a23cd091213d11c68d08b60889704640d19280888b42fc1e190b8886f4e640cc441f8802434420444179cea42141588ef087cb1ce4187869087c30df4083937f0763197c17443238ad216cc596431d94960be44b0428d8646318413f837b06fe0c74115854f06fa08a401082a1190e0ec467c8c3716ce09448ee8cdf0722166401781ad0e321c1c67986010afa309c2ae8a4b14aa0a343ff432386fe31841d88cf9063a30dc5b3825106fa28d41bd822b0a9e08a401082a1190e0a2c51b431d876233e4630837b06fa0dfc6218323047228dc51a831d256a0f9218ec31d19860df41bf8a3506f628dc5d183e107cb0a2c64343e18e1e0dec383837d06fe46ac61e8ce519fa0dc41b784670dce147451d431d86fe0dec51b870f0e0e0d0c1a5831d1486321c61e86e8876331841bd837f07622f3c6218323046a50a21e8c021002203c21d8ccc317d2170c67e8b3f06f60df495a9372864700bc12e8c42851f4eb46f681431c5d064624f84c482f330240508179064633c41c58d1310a62cf4615876f233e0a3c1f78d31234a06421c5c3c301410c8e19181af16790c8e05083bf12f90bd62148a62851f314c5be41af879a02820bcc179189e08cc636419187f6357a0bcc717032e14bc298817918da09245be92d704ee0fec9048cf1077a344a0bccd5f049631b20bac727060a47143ce93c70f3505c631d8c2482af183c21d414b929e038c4d440fb85ea0a2c32a869901f6203c9ed40fb8f161e4c91340efa77202d47df40cf8a02068495840cb89ee135204fc63d0c6a1562041c37f0bd61c7203fd1fd0c0d01ee0d091b080e704d42844037807e01ea016c07f0a521494295803715b200b431386fb02e205e437a8fbf010612d403984c112f22b841c5806122fa0bbc17f9339156901ce04184b5005a01cc34084cc80e700dc03f80830a4a14ac1c58f250a924f742948ad9096a12bc25580730a4e2b740168523013e190435085130e3a062c07d409f80fe00dc04185250a5612d47df852915b200b43429339086e25e41798ab4810701cc0419167074e011c05f40838a4a00dc295807311ea23cc2948ad90a4e2b740168489091e10fc1d183e1255219940c392c880ff01cc2958525006e23d4479852915b2149c56e802d00fe12d422583a717be123c20b92f480ff149401b852b0a522b6401686270df605c40bc86f512f201fc57084cd091242841d887af156901fe29280370a5601fc4ea80730a522b6401684c115aa11c4072934322ce01245d483c5163901fe01b852b0a4e149456e8515006e14ac293852515ba04b4479852915b200b403f808309120e8c9544083806e14ac293852515ba01cc03f812d22ce01248b1407f813a00b401b852b0a4e149456e83d100e623d4479852915b2148c204807f158e1ab4944808325d605aa041c6ad25120dec1e892590ab2199404186490da61c748eb927880ff14a4292852b006e2b64479802d0a4e2b741e8807311ea49642ac8665025a1be40ba81710dea01fc992808387a204b437081570c86192404f84c1255101fe2da862702d647ec1a186e112f22b8c360881d104e1e4c3d08323070e0a2417782f905d22ad2039c02d0aea14f401b84711e4a0e2a01bc08309ba01cc01b807f005a4a7436a850d0c91024639c87370c81020e01b8073005a1a0494e86d5239500de2928527006e020c183898e810700dc03985270a4a02440658b070e6e020c58140cb806e033c40b87a102e24cc2048c037019e01cc29381710a4a032c0488b0281971cdc0658b06819f00b431386fb0dea19d2065c953102d024601b866b00e600b42f8858f0e761b4c6b14083805a189c37d81710dea17d42fc81ae806f01cc041807f0e0600b42938525122e2454582868109ba02ac362803722e101fe03f802d0c2e155c2aa854100e61c1c38187010a4e14a42928afb012212ec8c2818702fe063c0848abf131e45c41ef91610196033c31b8635013e)) (q (ReplayFast.packedGroup 6 0xef488747dd872a0e5c3ee4af5858a0b0c7844ae9872a005c8418c731dd52b36014801726f52aee1cb839512d50f9632f83e4954315bc0df41c78afe071a51cc395073643e48808f0908ca448a504c7df1e2d26fe0128551045a49a24cdc605004a0e5428f809d083d1ede2e783950732266a3c0c39707321eda20bc4171cb20efc3c0499b8a320ffa4c4c76123911be61ca8399013a147c20346f58df21bd2420c84b04622102434c8d116c2243a397c869124a1cbc49548698e521cac491486190c22d84434497d87320e6c5e248a5914a140c2808902914b219c27e88708c5f03a431793d88c0b0e641cd86a10c0910862f68397073202d421047dda22643f41df91268f7715542a1839507361904266912121fa118c89547b78bc210623d3c12d255d1d464668b6111f91cfe1628f588e774ebc4c546cda7363dea250c6b9138103be54591d5137d02460778603012203bc564837f10a6128445f873926661c72250c09101de12842c487d48a2701549e544a181223c94956915b15f646dc2d3820325e208bc08784a1064e0c6417444a181223c948db92ad22b6080c0778ac926564bc42898f25236e169c97884a1045d144e2d3822f072e46541498aa089433c9495691b900aa4f2c9b893330679080e94592ad182d03be048805514124a2c8ad8091040646e4295820301de1a148dc805500d6010c020847b8f020f2420b40ef84063efc04880ef254d088611082c50de908861108e85055e39ba110c2ad058e3d7a077d28b22b6043c57d84bb23723efc02a839710a606cc0778155279645542c491b7044e0dfc9b880c122e206a418c87b706f20cf437f84df0ea2281a101cfbf00aa02440d980ef251605548ad91b715f64f2c035804300824554087858904060dfc8ca84a1238206a48b885b1044212ec40f92ab064e11ec34993af27364f7a23dc68f0c7a11ec3ee8aab147108860aa80ef1f7e4a2c8ad810f01220dfc25091c122e206a48ca8055072e214c8db8afb00d6010c02091550b12080c2558221254e0dfc149833323e61c7439d84c10d0215dc1f88989050610a44fe4221a32a06cc11084cd0a260a4c19991f313361c72289c4310a32127a250c05527964dc2171d2ad21d209da101c09106fe214c1cb8abb036603bc7df928b0b1205548ad91b715f6043c10184bb05c61edc295831922e2188c56691f285c70b8c55d928b22b6043c57d820309763efc02a93cb00d6010c8aa8091236e05542c480ef018206a48b8922f081211ec2908577280647ca171cabb1f7e055407783370a260a140488abb22b62bec1018055279601ac021804122aa214c7df9233072e06cc07785892516456c08784bb05c612840aa837f26e245c42ca86ff0e761a3c8dc8379067a25f49ef45958e3a137c5034513850a0e5c0488abb036603bc2c4928b22b6043c57d820309760b8c02a806b008601040aa837f10a6309423c84a10f76144c57b859521563e9c8dc8ebc88f31b64366871c866f0fc48b842e38c2e099e2b886f084070a1410142218e6a1e9c75b420381222aec7df815501de0e5c429858922b62bec945810f00aa4f2c0358041008612ac11084c1254e46dc1bf822704060664171833717760ec2101c1a922e2080c1d882ef0d0a1a1c38e873f0d4614844528ae91f0e07e4133420383660b6419382930666156438e87350d0215dc1f888a508f2080c0fa82671c263dfc7d6814513b911e623c8ae995f247544ee422195764a2c2558fbf00aa01ac021804122b62bec04891b702aa16240d9837f10a60e5c2668221044e14ac14983330ab21c7439d899b8c7e127c36c857684432aec945915b012214ac55d915b05b2015403580430082455457a899b04422ba40fc83c91ec52bd655d915b05b20154035804122aa0c2c2ca8ae99da23db4164843121692b363dd86929577024402a8a09a55a43a43dc4a07a85e115a282cafb05d5024656693b9158e180c57f92f125aa4ee45668ac715ea052455d805500d6010c020801d22aa4f2c1cb80ab00ba48942d286b50c0e06a439b8091140e141457e4a07942a0c5c70d8ae881231cdc29e85490d8a132c90b83f108b22cc40488a09140e43e48954affa5e24b549dc8acd15ea0154035804300824f2c60b8ac702924dc4303873706324ce450a8e1b1c82262c266851b22c52bf69f5855895f71614334935a95772aec9ea93b495eb2b349dc83190fbd2ba65068a15131609f4570c9ad23aa28f256cc7350d161a4431d84c4917f161432e935a8fbf1f7c79c88be95a3015497c4a07940e27ea566c78315971ce43038ac98bc24f7220bce75082d21fe443827f10fd168e2d085a30e392b1e558878295774f544fe4ab182921ee2550c5cd0ab1298e7848e7d05663aea52ac26924d6303a378d1d70ab2169c37842e385c63c8a51cca2b1442253c68389a8946f49b40d48199018202548af4513a3fe07e42898e7c946b0fc42504a1d8b42169c91149e38a4210024e6c281050628aa4c7cf7b0492392a4c5c9fd133a4754501497d92fa27341b18ad092fb0d24a0249798a7e34820e2c2f1038925be32e8ab087cf02bc1f349538c6618e42ac4221861228c20e2c30312dd001e11c825d0b3a07140038220924f197c17649218cba12ea486c73900fd240613b8d770062506a479c4931a851f062d387c0918f) (ReplayFast.packedGroup 6 0xe6c5b08699003e0d54103401f81fe130c00f44978362045c1a9c3510d32081e0d39200836301ec494807b040d04f609e807b022e24a40d0872b01fe24242b384ff125104f609c80ff114a03fc09e8845027a0d5c07f8117061a09bc481413d86ae045c31487210d321b0c41287631046204409092c3227606c433a407b8c0a01ea047c11701fe0e5c1cd862e80f7045c047813d122e152c39583950732173c20186f907fe022443684ef02420d4c03d413d811e045c09e88690b9e1a6c293873706360e541cc83ff080613bc28f80890e5a176424b875e827b04f42f9811701fe29c443345f38b9e1be209ec5cf063603fc012855109e204f428f822f099a007c80b8fa5047e44a209ec4f1022e173c34d85270e6e04f4430872b240a1f8c24bd2390fe504f62788117034204f424b408f822e03fc1cb839b011e241449189190f9613c44888b6111a60bec13783471155023e0478917084e175e57f88f08acf47e409ec9890fc9023e34d808f0a4e1cbc08b80ff120618b409e408f8e5e045c07f8aff0ace175c47687cb09e2232c17d920517321f9c2f9808e8acf1cbc21385668c5f194c32a87508acf2bfc08b80ff11da1f2c46586551062266c432454b81fe152a08bc925022e24ac2138aff11f1152e266801e822f249407f890707320e6c08b82310c0a239c49886990e4a152c28a887303420d5c090862e8a97249408b8605126203fc48384fd0f75045e48d854b124a045c07f890709e21eea2a5ca75022f03fc2aa85430a96147c32380ff120e045c2b38a38837710340dd456781fe13322a5c0ff1236148449880ff124a241c27883950732027420185b5115e0b363928361240a45dc96041bb872a0e5c77b84631dcd045e07f8029002e03ca07fc117124a045c07f839707322adc47c84270f6e24aa091c1df041d045e0918397073606ec08b839902a616da0ddc1bb0246244408b8aff084e23ba091c7b701fd045e0dd80ff072e0e6c434890f16c2234442782ff022e1cbc4918421024621c4166875d102a19da166c84f033a0e5c1cd8b6125222342091c8d1059a245c29388690aaa00a414e92cf11c61a6c14586fd0f223d5a08bc1a30732017447a82ff02020b3448b8527022e1e2c98281c10faa230c051874b0246049443889bf11c5045e4348757022e159c47180e3068a152a2b3c56701c621c22b3c51d06da159a2dbc423085223da287c8f5084a248a24bc72b10910b36287897c83770b340dd8307872a0e6404e8400837706ec07f82cd106e213c4be8a7110950b3628c80fe837703fc28c93811576018400f8307072a0e6c24b84990c4e06ec07081190eb21e1c1ac82cc8acf1cdc35192628a97068c3968307072a0e6c1c38d1b0f3a1e7c07088110fd219d4313849f09de1474902887081ff03fc288c207125108f670d823c871b3f6479e823f206d081e5808429125903fe41d872722760d742a185550c8603fc42892ef0f3e1fa410388730a22249448d84f32409081e0148395002e0e6c09c8a1301e2081a167c103227103fe07f81b127b6205c3d09135109d06c62aa85430aa2152c1cb839b0ca619544238b61107d03fe3158727071a0e541cd92ef03462a6c3ce879902ea1bdc32786510caa1d6c3c487930b6e159ca1184ef093e038489c82cf059a05cc07f81ab047e14ec1928785036120ee39385550a8615442a5883b112a226c54d423d9fb23cf411e8e2c960b02a43604b0188461e0447d490b8616475209ec8690842163c09e45118a221e9a434c3970736194c32a88688a5314a4293890a95ff0e5c1cc8ab690830e641cd884091970e5c1cd88cb16c223ba44dc6530caa226a430c3970736194c32a886095fb2b3400f40cf819e4ac40d288368bb321c45e188e28843175c2ec88f50842230a574c8f31e8d2b3680c8dbb1e8d23ce4798e2504923f8a479c233047a38d2338c18d0e3906f601e856f15fd06ee00f8395072e2b340dd82ab037a0ac41598b010ce22ba44798ef495d300a400b8ae91e1119c656682b10ce20e541cc839b1dd6126477c8efd1e06134422e8afc8ce3007c56681bb055606f415882b3160200a400b839b01e2057458286711cbe09248304b05802e00a4078815d003e0e6472d824920bd19c600b802901e2007c56681bb055606f415882b3160205741ca86711ca609248264671803e2b340dd82ab037a0ac41598b01002e00a4078815d01ee116c1cf87a50f7e19c4730824920c92c060148395002e0e641cd90bd219e43648668edd01ee116c24990d315ff2d1c3384ae982c203c2566c397072a1f72479c49315990b9e32f82e681f304ac19c401f803e0ef400f839701f11ea61de80f98792445200fc3951f121ea400f80f922020aac15890bd11e63baa07cc395003e0acc7c4401f872a3e243d49083003e44041648eeb058a42f40b08ae8803f0e543d480f91dd63e2455d85550052007c2a18017053a2bfc59282bd21360c3c0354aff872a3e243d486e3058642f207cc5550052150c00b849301f2192257bc56f16a91ea61ca83970f521f767c483bd1f251ea63ee8029072a005c1cc839b0f5243bc87a84d115ee2bf424c80f10f4e227a57ec8ff12fa1e9c452890895ef0e6c1ca90f50052005c22d846101ee3baa3d4cabb002e007c03581e1072e0e6c2b7803d037e1dc43d4839f08ba))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3c173431fa08e3f4412e900283cb05340db81b3036a3fac80f825d1f8904960a6887b04fa04942ab85450aa606cc2a688b111220d443938fbd18ba3cfc0f283850f3e1e6418f81a31159104e1d2841e863f05340db81b3036a3ef47ed901f0386098412f831f111a4cbc0bd80fd8c9a03f2208c8e909e62372092c12511120ea446a81b7036a0ce40958875029a070c13e81b306b63ef2092c35d029a104409281c310f510461d4888c824b06cc78d81b71f8a06d419c812b06761a540678124881f13cc43743d38a0213ec48a4125829a4d8443d889d10b60bdc27d82b302490ea60db81b3036a0cec19c87091f0905367eb814c87371afc1b74399813a0dba1cbc1b7036a4cd21a8c34b11210c96192885b06922242192c34706be218a166c5b522a50536460832510be05341a88f9f09ea10a421188bd118a486c45b414d859a053444581b5050638a42e788c4859b0b34192d233116e108c46042cd9182222c42f88c9064a0dd406788bd09f60e5c2da82cc872f222c0a681b522a50c1e0678374829b0e5c1a888c10e6605343b0879b060e0e1a0a6c09d1182217c044832506a205321cbc1a3107905360a688bd019e0dba192c351111606d41a983251fd20e5c11983a8872f06d41cac8a31f010d4e0da835306aa0dae70282371e550d5611982491c390d4e0da92da864b0d4444581b70a8a154c0da8089064a23142e98731050649247ed901f1e7e22d418f809d10be0c1c158814686a30d644454325864a027442f4325911606d41fe85cf1192230428090411efa08cc7fe4307860620f217dc1b31f79033e09b80ce840f0a441a041bb867a0ce42d79164836313047e0416f8cf61a0438e41538e221c0c344413d8cb6162a092c72719160e1208bd143208d03fe27c850309fe2c1a07dc28f240503ce2f09408819f06dc0da86ad0681032e50f89a323aa288a016c1a323b244e200bc02d002e032c1ca83970f024014a04905b020a09e445c84231185032e491839707322adc2db402d872e0e642128429156e23d2014c70b0dd500961e6900c803f197c175401795fe005c012801f0b9e143a00fc02515fe007c287402595fe009400f85b6804b005c2e785b6803f03fc0128551003e178c266822d15f9007e1e98017803e045c07f839507320e6c00b88db121208c439088ff120600a4433852108020224984836b113100a61cd8399046223fc2798395013a100c2da82cd1131005e2aa854301fe190407d802d0196033c1de846501fe00a400b839701e63bda067c0fb072e032c2aa854301fe19041cd83bd2221032e01680fb01fe00a400b83970736118c23783bd01e63bca016c30701fe50cc06785550a8603fc3208117072e0e641cd802d2246444420684c70946054c065402d8a2a03ec06785550a8603fc320811708ca00b42eb842f027900b62778395072e0e642068ef702be058420190cb0b6a00b448f8361113d00b620784d30a2200b43908697104a20743f487f3240a21a207dc0fb024a145407f94330aaa150c07f8641072a0e6c87d8399072e43b42eb842f022e04f609e8781019723ec46588f50196210a09ecaff0b6e23d2092c0fb019e15542a180ff0c820e541cb839907361e9c092910321da43ec26888f10f02441a07dc0cf0aaa150c07f8641022e0e541cb8399073603ec09e816f036218a443b87d109f243dc873842f081a244c0a988fa83630e541cd910321f6134443685030fa105be2aa854301fe190400f8117072a23ac46f862909ee440a09ec5550a8603fc320801f022e0e541cb8399073608c422a88eb11b218a487640fb819e15542a180ff0c82045c1ca8397073603ec87d90e30c52103457f88fa81f715542a180ff0c82007c1ca839707320e6c07d90ed0a4208c457f88d881f7033c2aa854301fe190400f81170052005c1cb8399073618a423388eb0462247c217891302a623ec07981ba819f15542a180ff0c820e541cc80cf286643ca067c5550a8603fc3208399073603ec092911b08ba033c28a85550a8603fc3208399024a03ec1cd911b08ba033c2328efb02be0e5c886911d072a100c2da802d022e03fc1cb83990736131c5b08153027a1c840d88869122e05bc47a41b1822e1c840d8883f119e069434b91770a6506c608b8721005a007c32a80cb108621040b7c41110521a5a065c655019504f6494885911ae1cac0d289b4824b03fca1940fb872e0e641cd80fb08c60ef488540fb8aaa150c07f86410052005c1cc839b223611940798efa819f0e541cc839b21e24464231911e811f195417d867480f71c24375401f83621a6409e811701fe007c4388867114a18a41a880ce803f06c407f808f0f4e007c481891709ee01ea00fc08f0f4e06c408b80ff092e23fc279801f01f62332065c2ff17c9023e2778117036203fc28a801f0196240c04788cc819713bc28a811703620d4c03d408f86960bec137407b8362045c00f80fb11a1007e08b81b10e421a6407f839707362d84294801f011e240c47f88fd024a2bfc476807b0f2a1e7c3fb85db11760d2c89a830b064a0bbc4418217251901ee3f487cf0f2e486426b816f081a12a200fc39707362d84294811703621c8434c85550a8603fc03d8641073218a400f890f10d2245c065842f0f2e446c88887f70826108447a87811245007e0d88117072e) (ReplayFast.packedGroup 6 0xb540ae8453085e314c5ba428b851613c429685310846297a145c52d14d6195c53984ef030a063441982d5068614bc5348a6d0e660db4528869b034e0a2c52384ef0e2e1c340c987050e26038416782e90512142c85286e70f26173c3cc8a6f226a0e2413f830114764a3c4fd42cf8a5e29a417791350f3a1d6c16789588caf13cc536442f8a5e14b453b8a7b085e29b21c3c52d0a62202c56942d5831a13bc992428b8cae0bc414582d5070d1a6669684d11a791a5e64982b118051a5634a8bcd171a0acc5cb469596ae32841588c1a8cef157c2b18c1a8ceb146431d91f6823f009c08081c11cca047a338c5c70b9a129a337c5c90ba2175a330c1a30e5a22a203bc03f00ee00aa25bc4b7021212e2118c1370d5a301419e865302da08c232dc2c91d6519463a783128a2b3ac474d82b31cd90dce0c5818306e504b628a812d0ca119660d4809d0a3617640b34653810a16c41164651835220ca327cf83056a3d4a059c0b30055193604e86bc8c974ee4321c41d1f7d12de25b92b30cc20a72320d32307e608c2317c7110e061a2a316c04901a611fc07b46298b0242ea00bc0171219187e00b86f08c27005c51b4267802e099a302c01712a5027e00b809e806f005c01b4159802e0562039c01700e501fe00b807e8be7005c3e945db802e49ba2ecc01724d9175e00b942c8b6f005c922457b802e4fca2b3c017201d156600b92548aaf005c3374129802e04a22aac0171919049e00b81268aa3005c926454b802e4c9a2a1c017264114ce00b92e48a53005c8c44527802e475a292c01724e5144600b92848a1f005c8fe4509802e2032275c0172385135e00b91b489a7005c34f44c3802e457a25ac01722c112a600b864a8057005c01544a7802e156224bd371010d116630f84db08b111562108e8308421f8470a44218d6e14d2208c24904963952207c4b51e750f9e0f081b3003a079a08dc1a302350f4e97081e100390ea618b8a1504790e160c5867086d306dc0d98926837b11740de4115822a21fa19bc0ab066d08861a1822086af0d8c2844353805e184a1a8c7290d4905de0bb81e4833f19640cf4345a6a20052067c557019d081e0978206864b00f45504321898225ba18fc5e30d810bee35084ea85cf19648cb42d18a1a32d2130c0792589097e2f283e684bb0d5c58542198aae270a0f2c5ab094d06862a4940e833f15249ff417b8606284a092c3692825047e186938c81fb185c2bd40cf8cc6204a013c2f92575005606780150e6e03f42e791a90a3e008c2a99233013a0fa42024015833e047c07e8015004e05ec453888d024a228491087990f264c9409692b91139009e07e851f019d005607e809d034206dc0d981e1023e03f40678027036a005428f914b02d60bb438087090dd603dc24a848d1ff6392c85e91091ef506860d0811f029a06cc9b093b110f506860cf811f029a096c0da8a0b24c1067e0db81b5019e3e2c448817b81fa027408f8352824b09fc0a641219c3208ec700411f836e06d40678f8b068a0d64448411584fa053207ec115036e06d40678f8b029a06cc08f81251122216c4508121034205ec0f28fbd0642098412f828b01fa22320bdc1b7036a033c7c5832481fb14940db81b30e6648843cf879902f603f43f94125823e04540db81b5019e3e2c0a6821911c2053410c81b51fd206dc0678f8b0b9e10a4472411f822a047c11a823304b9047e0a680cf020a09fc42688a6822b06dc0da80cf1f160c947f58f2b004e005415880f10709033e168811f019e049408a814d033e218c28088e085a3053408a82d1033f08640da819f1fb60b4e13c814c85a3033c08f84ef11c210440969324823f04540a681b504f20bec0a68115019e047c13c82d1033e0494820851511c223740d38bf8823f067c08a814d036a08647fe82d3023e4002169c1b5022a067c0a682191e56092c17d42d1819e067c08a814d036a0b44431827924c10b46067819f024a04540a68279246a1e643c992571f3e238208fc3fd06a5033e0db81b5067204ac0678125023e0f4c169411f836e06d419c812b022a0b44044814d04f20494393811f06761a540cf8b9105ce0bee2da8fe885cf493c0d1883485a7103c43542d1833e0d4c08a419f824a0d8408a4125822a06dc0da8125068e0d7c47480f910e9049608a814d04f206d40928889033e070c46a83a924c223a20cfc115029a09e417d4125822a05342ab81b70a8a06d409288e904323fac795828b0566235480182e70c85049608a814d04f206d47ed812505de04540a68279036e06d419c812b10ea067c1c1879f019e247429383a911aa047c43a819f029a009c0d9801510aa03c408080e302f6097c7444125822a053413c81b7036a0b4410c88e9019e0ce41d4812b123a047c46a88750a4e067c17881250f3e0e0a168c1b7036606d47dc8feb1fe20b4446a82e7125e0c3442a4125829a06dc0d981b505e241dc7e48ff105a6097c0bd4115836e06d4458811506a20d8c19c812b10b5045609288b108aa04542ab85450c86108418f411585de06cc187888d107204041ae92ef0346079412e879d05621d6c08a820e88ab2fd4092425d829a06cc0da825d1e7d0c7e0a681b3036a0c7a210c1e5029a06dc0d981b522860acc12ecf2b04ba3c6a1c2c14d036606d474f8e9104ba3a22173c1b70366)) (q (ReplayFast.packedGroup 6 0x2e2c34b403b851200e40068179007601345ce869517162ee2089c00f25450136006817902c210cc02682b3105e355a075c00d07fa05e2026c00d02f205840068179105e300a01dc03b02ae2f9a01dcba10072328c6b58ccc8073505417781930e260704175803900760c941778713032607041758039180600ee177846b001a05e401d86e3197e14b42428521170204e40b182bd054e2d4c5fe8bdd006618643248b51053615d460a832717da2f5423280ea807700ec60d82c1171900ee15e84f880730bbc389819303820bac38280390d1600340bc897705de1c4c0c981c105d600e4382868d05de1c4c0c981c105d625c201cc2ef001a05e48a684331af62f741518be6801b064c389828b04ea0034109800d03e614bc2658460801b00341cf8560801b003401c82f3051601342448039014250540f8800d1702044c22d867700761e943ba81c7057a2fcc4298b22809b003413a82cf0ece028201cc275007232a405083cd164e0efc216403984ea0a2c382852f0e26195c217400d84ea0a2c0cb8193030a06341ec8453001a1224659400d84ea114c145845b070e02841ec941503d206f41588c8101c2158c296852f16de32c4064846b0e26064c0e082eb0c320a6c1938c41072600e40d78b27035632a402b88530f4a1eac65687750ee601345eb81bf043600320dec45304ea1c4c0c983d9282a070417580a1070e158c0d585790516116c2978b8118a61254667914d16c632a46588c81071e015c0de86110f4a1da4657445384ea1c4c0c983d9282a07041758387051619cc5c0848d08a50f661c383d9057a0f641c38b8118a60afc15b82a5171232843ec8cd687b30e1c13a8cc118a62d8c1ec8b810bfe0acc64045ff84ea330416287d919450f66145827507b213bc07085ff093e363464043d9870e09d41ec8b810cf20b24660467987b22e04339c2bd070d0f663398853070e0a2c245842f057e0f62339c275070e06bc59382bf1695195e2448d0287b30e2c69243878cae06bc5918bed0ce60e1c1ec4673a686300a32bc0a1035e2c8c42983bf17e517fe13a82a7056a3302216c853195906be0d78b8103e614bc26581af170210b4230c275032e064c0c2818d1966300c15f8d56885b09d414581930e26084ea0a848d03820bac23041f384ea0a2c382871326d61a2a0d7c27505161c1438980e103e606bc1098c550d15084e07081f3035e36340c2819304ea065c297818d099619cc64941af851615840d78ce9091234f20f9c06104ea0384050828b0e0a1c4c2168561282a07cc10984d10bfe195c34883cd091232a433bc2bd17d9195e050852f099634541e38d0e8bff0a2c0d78ce309121a62109c275282a070429682131295158613a828b09de1c1429787130d16132c24d44f9857e2f3224cc7ad0f7e200a235c46b09322e7415b8ba089330af41618ca288d72f8c5c682b917cd118613a8197032606140c68cb31806114e8a682a5192510be13a818d032e064c0c28cb2859f065c0c98185031a0b3a192c2bd17710b5602080f082af055c66b82ab194109d605082d5038209d216ac0a1064a0a2c16a848916850b5616a83250a5e10bc34284ca885f038414584ef0932363434b42d5864a0a2c5c0848d092a353467683cd05aa2ce21ebc4d113d50eb627989a48757169c37085d282af0acc1628c8480130f5c0048156873f363434a43879836028427787170e1a1c1429683fb0dce17fc60a86b70bea027466e4325814219dc38b819704ee0c941d58387073e0eb41eccc5316a50eb61d68c5316d50eb6050828b08b6015c3d5877318d62c621c3c1970e2e09dc192898d070e2f6415982c50592316c62f87d917010e1e05081970e2e09dc19283ab070e4b5c2fd809d1936311c1198cd2870f13bc1ff86790bf6027464d8387182a08cc62b43ab8142263461d83fb0e0a1c3427786e70756065c0c285fb018602744298c9b070e0f0c68f43878e0a1c3427786e70a5a092c35b8b09070d0eae2988c790bea1adc66c439f98a62d7a1c3c4ef0e1a1c143738c150bee1adc4f84325814219dc63e8c1b064a34044c683870713314c5c4438787f635bc899824b013a326a192c1f90516116c02b803d0f561dcc63583d9064a2e2462c824b25ae35ba01dc56100760e7a145c3ad1906028414583679a9a0b564298d0e859f32cc59c811317710a2e16a8b8107120d9c167828b0e2e21341c3438986ce0a2c49c43878a62038c7da89db084e274216ac7a305a90d9e16a83870aea0d9c23089e0870f201c1b3c2d5185e0a2c1b38ce908d603d45d9436785aa30bc2ba8367267a2eca1b3c2d5185e26641d542d58e0a1c3427782cf05aa1b9a167c28b06ce0b3c3a143678a5a03fc1b384f109ee27ba1b3c52d01fe27ac27e89e485ab0a2c29682d5070e0d9c1c4842f01fe13fc2e78b02885f14b421189e4871313c427b84f913de173c4f6436786ce13e4296853113a613fc56e438785aa14b4298838709f213fc2128adc870f0b54145842506cf14b429889d509e2274a16ac28b0a620b3c3a185cf05aa276c4e8842713b90b5614582cf0e86173c16a84f5070d0b5614582cf0e86173c5798531084a2b52167c28b0a5a0b3c4ec89da859f14b428084fb15d90a2e277818d030a20cc16a828b02ba0eb45bd836718050a2e14584ef030a0634419428b8516) (ReplayFast.packedGroup 6 0x7dc6e94679920209dc2e881490a4e18cc44946578bae06ba2c1c6d305450d56123823306aa0fec7fb83c926ed0daea0d85830c0a224a11cc2a3094d08d632b836b0472093c7d98235079e366a11cc6571efe1a7c11ac65706d64e1c11c8235049e3cdc8b28547282e194c7d989811e4a0f0c7cb42398cae0dac9c38f8104723cac8b28547282e194c7bf89811e4a19e2352c235049e3cda1b5c36b25ae195c1fd86a50d7608d41e48f348d770dac96b865707f61a94315c3c91efd0f5e33c8f7e86d7195c34d80bf0cae0dac329862b049a382c2d3822b25aa01f400880c103521b0c1e48e070d9a15cc8b383f72686173c239848b1c2249e470b8e0d1bd6050c35d83d68d87195c12685fb06d64b5403e80c10352194c70580110792381c366857322ce0fdc3eb8473091638449058e0d1bd6050c361462b8cae0dac3298f770b4e08ac96a807d002203040d486f107920f0c7b986cd1eea15cc8b383f7268611cc2458ac90b9e3df493c8f831ef239cca04893b09a2038c4f4862b13d51bc632b85fb06d64b5403e80c10352194c7bb8e0507923dcc3668573074e0fdc3eb847309163df49058f791ce60504361c4d113cd0dae1b58235049a37fa360c28114091a967b982351e591a7e1e78d908d373dfc1268e128247509409146578cae092c123869b0ca64b5ca0b916521be26042a383cf0786375479290c88d37195c1258233048e40041fd8fff07923fda32bc2470492393405f824b048e092472783c91c8e195c2b983a72686122c72882c91be11a6616c93628d2f36441e68f7e8ce700fc02986728d2b0b047c14673a2ca01e42a38673045119e61e18f748cef06fc0ef4673802a00ac0ef812f052206ea32bd39b131d193e068802a8b5b0df4175818f0216291435a803f0715005e2e68016881f16b4207404f809e28fa314c6291c2a157470946298ac615a4734461d835204ac0b3461b857a0b047a746139c224bdc7a4461188522a32304c0d5022117fe81f82c720d516b616486fa8b473d0c82e459b912e4c0481b457f849215fa210cb2d235a10822ccc5390b3210ec26783e88aff00d48cc857e8b2b17e4210457f806a462a2bcc097005515ae8359031057e3d1a1c8ce6d057e3ac20d6d02b1f7640dc0d6857f20720e44819453b8a762b9c2148ae28acb0b2486c456184360a7229dc42508462c32298c42513a914be2d683e889c7138c1c2452d8cea06ba294cf471d520ac48104391a05a40bc004c5650b360e44268860f0fe214ec3d8874700110f8e03983e3010d148e16182c51d61144653182c90562422a27cd1d5150513ae097802a895f416c9ee8db4892b41246db4107820e037a240c3f500b911e699f833a88d706a40fd44698dea193c739446588ca10a421283a5143111965158423074a286a231c327103d118606e862317251176020819688a7114c22e8f0108d23ba222ec45d08be3bc2229ceed1e1d10de2f09171083a4f92219c08102f110be1358aa2885b02e405b814f02f101de388858513020eda006c00d00ed0f86006862882df00340b743d9801a50d21d5c00d14a90e7e00685a2873b00342ca4393801a281a1c7c00d08f10e2e00686128713003421b4387801a148a1bbc00d095d0d9e006856a810700340414325801a0f82167c00d23990a8e006941e80b7003402d428b801a4022144c00d25f909d60068de28437003430e4213801a4b620fdc00d25d907ce006852881af003406b41f1801a14420e3c00d105906fe00691e6837b00343f541af801a13aa0ccc00d1001065e0068608832700348b94185801a1c720bcc00d0331055e17781fb0402412a093c1a9024d053e006814f0c1103ae20e927e814300340d986c70da617248f384a6809b152430d82ed1e1648ea01dc03f187d00e601a8c38801b0134006817916ba4cb41c58b5d030a00e442980a101d6055c1e6803a82af00340bc852f0a62055a0c2cb5d001a05e4297853117e6214c0508b23079a2fb40abd1bd090614f438d403980722eac1648d2481d700e45a582c9163d00ee01c8d0105922e9a01cc04d007200340bc8b8b014203ac0ab804d001a05e43718039171600ec24785750c92186464940eb809a00e40068179171603ac006817919da057e247933a81d702840268039001a05e45c5839d06cd015e2b883aa809b0134006817900ae12142498ccd0902300a02bc04d007200ec006817900ae03ac6298b811ad6324c8f18b7a81d7013401c82c310ae333202bc04d0072215c601404d809a306c66b82c31aae00ec6508bcd01a200340bc848726920e22026c057007632145f382c917420344006817918a601345b24057807600340bc82c5058e2f745c680d118a62d4c026c15f283900e601c8be30072013466080a10abe15e4296852f007632045b78cb10c1e0e4c00681790356314c0c98b63195203ac23183f3197a015c0c28cae832700340bc8c5307f22d8a0c6c021045d061669a87a482c70c9c1bb404d807200ec640800d02f2064c29787130a621864050941503820bac8a6829d003611ac371804d0a7a15d41dd8ca9077e32b2026c619001a05e43828713164a19242428690807700ec15782ad0556306c00681791702314c2498c1d16a500ee144803b126e00ec158803917c6013401d415796720f34676404d81c20a2400681790d2a))) (q (q (ReplayFast.packedGroup 6 0x53410587b90062149c38587110152019c034837f0952159c06b86250d0a454237ec25b029a082c3dc80310a4e179c2f58711255a18cc01d837906de18143868c24881b1704101840d0c67096c0a6803b0b22488c0e681c923061c2c01885270c5e18643199340881b170410181670b760dfc05c803b04c201e412d814d0dfa08340e6826b06f20dbc113860508191bf61bf80a904b6053425480d700ce01a401d820b0f720de438880310bd6179c29385670c0a1892101c5c102ce05243dc81cd0392460c1018971112d080e0a487b9039217040e691832446019c054825b029a0dfc05c80790dfa176c10189711dfd1bf62e081490f7207240e69183244601a401d897106de089c38e45c1841e059c38d826b042a02a41bf803b0b82332437e938b06f20dbc8a886a30d3d1bf604e82610dfa0de238dd1b71f7e259a37ec73506fe09ac1aa90988b83083c0e582150152059c12d814d06fe00ec38b871b077e4a2c2e0929f04c2332434f83550cba30941bc81a90bb517066fa85c1079a10449e791ba877f163412583be84a325ec6f582511d0510362bb865686ab19f43418184849f089c32b416784b605340b383550e2608340e6837f081a28742e8824e881b059c10681cd04b605341aa803b143a10342b983fb0ba60fb436786db083a1bf47df93690492398c1e18e56881b00ec12d814d02ce0d5410681cd081a072438986cf0db625c41bf80a904b6053477f82030b86174430f471da44602a405c929f1dfe1b341014713842600ea320cd9504921f720b3c40d02ce10341058ab0881b083c0e58215199249f41bf803b0e3619043898717007610341b84717a36e3efc38b440d8e360dfc01d832f0d3e10341248d968e271b3c36d87128e3709ac2f690e90e2f163411980248e271a7c0c2865d251625aa382c5d10de909ce3e08272842716ec1bc416780ce01a4054825b029a0dfc01d820b061e4ab425887b91202164438887030062149c37286e1184a1c14386836f0352059c10980f727c60e22386c06700d2096c0a68225064e12a410c844f09891c163dc870b0e22019c03480a904b605341bf80ad017212a42b380d70c491bf6054825b029a0dfc2e8861f0b86132a37dcf35046e384a37cc8f31c1e08dc79946f78dca0de237ac25b029a0dfc2d3826b049d1b3612d814d06fe08bc25a86cc8de30cb40408c0e8d9b0cb40bc46a58d9e1b6c0c2469f8cfe1a1c0c2469b830606540614679830e155c1bb462b89061012043c4a90a86021a222d12508890f0600a8557067d0efe88290eb1bbe0efc6f240259b4e0f040128da887830efc1e08dac8b630fec1fa89810b61110e22193e88c0318ac3008dd28c5718041e290c68c030f0c1e78dcc89c3175c345440d9cc61d1472943d7a2e216c21cac079037608a21aac5eb0d350a0639b86010062052428786330c5d093e32b85d2849b070401781790986016a123c7350dd108d600d85f2807708d41aa92ad0c5600ec054827727ba0f5c01d824706aa08d4054827700621f542f5824d072a01e48c0862b00964f04956870b09c24f7412782811f2e10347cd4355848e08d4126803b06aa093c7bf83c9078619e21aacfb307920f0c7c783551f2d19e67b983551ee918ae123803b0c56093c34f8f7e8c57366c1e78fb2848f093411a82470cf10dae2958be103b9091e12682350d4a091c8e780b90d75091e352824d07f600ec11a836b048e18ac7b943ab8e121bfc3454247a53e00fc2f9805306fe005405480b9143a488c1d580d527960734105824720f51b0e3618d93079e3e32361c3c907963662352c24d07f608d4320c3f5083a16c67df8dd889c316c41f4864109c216c48ee864125560cf21cac03b0d4a0e5233cc0a90cf10dae00a8031029216841b546bb8bc64a7c01f85f306fe1ebc1d5812f01aa4b9c19e42818502286a34dc7110e0600c40a485a128361814345464180f216c48ee864107d1093611a80a9017e00ec9c3869b049a0f241e18e071c12015435d82e2849b00ec34d824d046a02a405f938707923dcc1f6841d07863dd4134c0551f7e0b8a133c35f06c226aa123c37f0ae2099c2c185d280971c2c00a803f0172019c2ab8567067900ee1258247007608d412d90df03f2158c13492ad1f9e15f40548277029219ac02587750ff217ec2cb404b80962f5c6ea93dd219109a6123803b0496437c11990010492393c11a826904d60f2486083c321923efc321c3ef22e10d561f78642807708d401d83550fa910de84a82c91d850d5601d82350bc6181c37f8355086e091c1fd82cb00f21ebc1bf8015007e014c015812f067a035405c83aa886f10dc11a87d500751aee1f68642886f00ec12382491c9a0d542d383c90786391c72483ed086e3efa01dc23501521b0c01d8679802a19e201dc6c306aa01e43d782350b4e091c00a803b039a072c36686f10f9a1aea378c0790f5e0dfc00a80b90aae12a41d580d523c91b3611a824706aa1b0c01d83fb059601e400a81cb013600ac3eb857101520dfc05c81f30756035437a403b87f600ec16546c3846a02a41248247002a3934361890104ee1c0c38580310292149c31986eb07ee0f2472346c3848e092472682350d86072472680bf0bf6082c0e28e3e8d870d5411a826b03f202fc04884648d77479404d85d100560a5c25341f783f2) (ReplayFast.packedGroup 6 0x194c201840509064542006c00d04921542125cbf5004a042c106824d049500369a682d304920094033810b0b820034128436b932a038c4f6400d804a02dc05c803f0112042c189838b021e0dac610800c8b8302dc05c803f0cf201e40bc84c30625163625d8559812e12d22a8c10b004a2fd4106824d248e092a126c1c1005e02dc05c803f0cf2459403c824c8a5b155c25a817885c31ab49e2424982920094085803b00ce0b841248bf50a5a1b6c36785510ae62c6c2e48185049e154e33b820c8aa3092401d852d0db61b3c170802500ce08340e0802f02920614012810b041a06fc0ef82e5232a2bec3904249807614b436786db05c20524189837d030a19a426384cb036a1be2119c6fd04660924710452d895a509401282e100d200ec1bc852d0ae6049c8b3452d804a48cc7928641024e133220bd36d0c1a3e521b5c03b06860a0c13c836a85c30fec085802500ce052401d821d05c20e0436d86cf041a331c1818185037e3bfc57d81de85c30fec0128069029200ec19686db0dc21b3c189837d030a2bec17082dd085a105a125c24b1fea08cc7b7424b84961de2295c57112f2174a263c5d10b92093a256c5530a8a174a23cc111095a1542197c71d0466092470f422b865e08aa229c6fb04660924713440787be45c2012c0bf013a0094301803b194a00921e3cca50c050efe148854286eb4f042fc85fb0466406a1b5caa9138e2a9c4bf8aae84a3132c5664025804a02fa0b3c70706f61c3c3594025865a042c50580250f9a083c10a836b04a20b640e881c1005e00ec0b389670d7e41240d4836e82cf011c10a830f0292083c16c810b0076194c13091651302059c29f8fbf0dae459c5e9848b155900960858a0b065a083c10a836b061e05240128fbf0156042c361807524fe08cc6e5425184a200ea1b5c1c1005e06cc0859363004a011c1fd896722ca505c2a3853f22ce14b41894025821616341df823325ae0092126c54704990cb61c0803a84a31b3c36d816680b706fc02d4237843a0a0c7da4167838200bc16f830f029206120aac6d10b81042e0b381550122042c12d814d0076488c2c887030e1600c40a485eb0bce014c0de852703420dd43028993172a264420b41558216059c911859102aa094438b83fb08a6092411b86fb0dfa0f1c6c4425182161c6a100c24f03090776384832b05d106861b8829308f1003e00c800e82973d447b8410b8296042c301414b84a2059c054810b0076052c1b6809d0a3e47749c5840725f2014c52d414b80760dbc01d8327044e0cbc0ee814b02ce094408586b50342197c9fa842e8343096c0a683190a560ba48a88701049e487c263414b83ba00ec128832f065a089c19380a90216096c0a6837f0ab205e405c814b0e224fd20a5c1670152096c0a6827725960754217831906d60ba41008701049e487c07a84c71556052c0d0442f8e6a0a2a0eec1670076094419780a902160c441ba827703ba02fc0de88970e6a28520eec16701360944054831106ea09dc61f81dc86eb17ac31941dd82ce094401d831104022734044832f02160dfc1a1915b1bb20fe41f7922903ba1cd40df870c83bb0c444b881dc84a3059c054810b007609448ee8375013a4e2c04892f122aa08bc97f842f0be6151c2a7804323d61904203851b23d22d8426245c3809245a2128c03b065a089419381670152042c12d814d06fe170c04e81a9271605e40e3809100d614cc97c8df50082190420b8251098a4f0c087859b038a0af415385f71eb9170e1bc803a83bb453c51389a912fe28c2085c7130076059c054810b06da027460792f12715042e01d836f044a0c9c38981670ba21b8436786db0b4e096c0a6837f03ba175c34481850d1609ac2f6852706220bb43a78625021615642618a931aea1d54020841683bb173c2e8803b0dc21b3c36d825b029a0dfc0a48ac7030a06fc12784a703ba170c08984cb0a211c86265864083bb06fc0ee44b782da12da38eccf71e591bf670482371e5d114e6b982330df6451c6b8423581ce114a0b3c16709aa1c4a007c00f04691b762e18665094d1446531851127f23eaa355c54f045d199e06283788cc713348a846598e021ce478583128c67096c0a681490bce181431744d98d56129a252c4d90949170636e81848b7b146420344b19bee08dc74a440d87c20eda127c6670cc6129a101c7f50b790686783824b1cf9059e10185c102ce093c0d0820d0392225c6fa85fb0389068603380690152096c0a6837f0076082c95684b10f7200c40a4852722ce0c3c37e81a103520e2432c424f840617040b3803b049e18cc206820d039a0274386c26104b605341bc836f0e6a089c1fc86050dcd103604e86fc849f1704034816702921ee40e681c9230602740a4929f244602e4054803b06de089c36684cb15562b14856824b1ed1080e2e081670076080c319840d049e1c341128085080e147c1b8470d881a093c0d485c104b60534094816700ce01a4054837f09ae454429984c4849f059c20685c1040618cc386820d04d6073401d9151049e08941b7424f84b605341bf92c502de15dc1bc824f06dd104620893d28e1b059c20685c1040618cc03380a904b605341bf803b04160c3c25887b90e221c2c01885eb0bce149c37e81a902f21c34010822502220dc414c8605184a12b4312470d84b6)) (q (ReplayFast.packedGroup 6 0x4bc49b893330c06084c0ea8227046643441f88261277613a2109c6030b9e01fc109923a875301fc35a86030b9e0ea401d837888230dec0bc403b8c0606a42dd803a87cb13c44f543c7878e0f3c1e5909c878f370c1e48dc684871a2c9a18690847f08fc6c482431b2108fe11f82551b490e5e61f839687630ec488b83cf1bc90ec61e183c51bd10e663159166872f4bc41c6c4c309b909e60068278871301248b38491080909461af8250868f0c144a8427984f2414a197c00d1b4507fe79f904303fe36ca128c34706c2273a03fc60300fe0944197437587f636d2197c07f017d05de1fd84ae80ff01fc0bb800d28122b241ac8283a08608ae1e1903c80ff05dc006807f0c060fec141820b0faa4b5c7f3822b07923f7411d8f40850701fc30183fb001a08341fa805d1f7e416a12cc6bb0ce508ae1e4903a80ff01a40338177002a003411b8b1b26e204842d38259266608ac10587d525aa494c9f28021067a0e2c078829300fe4b1c1ac832c845705dc11b812104b21ad400a822b041a07240e89253052619c212cc31304b1048600682830242094c1208f2682430034090432d9e7e411c1648e9e85a7419c1e4904c84b305dc4b882588507003496d4259801a409c71682531e7908de00682591e7e38bc12b904482ef0a0405f81770c0608dc03493332812177c2d093eb0b9e0dc41bc834503ca03120bbc603046e1ad4a0481770352329211bc237050302741e34279801a3f7a125c00d071908de11b82792666092c2e78379024e0e5c1b84279899a098203fc7370b9601fa130c00d15d1092e11b9152848b00347ec9037048a38b211bc603046e4b5c3ea824b04a30fec126c00d1b69092e96b81cd015201e42d3800d00d202e41fd86cd26b6416a11bc0bf0c0608dc2d3820b0faa4c1c35a83130cb21f141764237817e08dc05484d5018206a41bc423780ce180c10682338b4e194c02e93070d6a08ac11381de84571f6c17442279f7e00342c3805b043b419c1e1905683bb02e40ee4207970a18c2101c1010f1e4c120fdc3270536153c61641f3844e0c9c12782ec83cb129c920854283bb02dc0c984a882cf0d0435384d882230294299410b99ba140427989e6804b1ee438887030d190036006810b1416009400680911056003408586c108464f5201dd2d50de22f3c05281788063175c344400d8076003408880310292059a088c00d00620524426800d0c0600ec1bc810b0352030405292d50df200c40a4800d007604440b3c6070e6e0e02088c03102920034426800d0c0600ec1bc8031022206a491287010dfe1ad426684cb01824a2405290d1024e4b4402d4111801a00c40a4860680b7133484b8dfd080100c6006803b0e72016c01886030c0e07cc0a9403180b6003408882e70b9e38a499481b50062143a088c10b001a0094033805b00760f941bc81a9244a059c7149329036a1c4401885df02a607944b4850f0042185c086811082cf003401d810b004a0de40d48acb02ce066696a80a50181016e0068603001a173c02d867f0d0a0c3c0068739004a019c085803b06e20de40d48199013a07720ccc19906f606d4115822d064e4f940c2802103f600c423c41dd801a0094565816788a60f0c119405b801a1ce40128067021600ec5fa820d0406016c370828080b700345fa810b004a019c39c820d040619ec01d837106f2155c0cc81a9013a059c0e0802f04564f9402d81bf03f6043c04f84c482cf38a48e88016801b077410e810b001a0094034806702ce00ec35a820d1c5237d412883c90822459c29e853f03be4c1c1d841dd801a0874012806900ce059c106810b007608dca1281df038200bc16986b507620de41b8838b03ba0c9c1038542846f1b6c3708202843b042c0068025007601a40b3821d1c52194c115915116360944201869f0062459a10ec00d061e059c10e82ef00762c6c35a82370d0619f4124c6e10ae20e7c2e942378506009401d82490cba3f04612942506f208d69198f24843b0034187802500d2059c17782830d0e19fc3428b1b073e08742608248843b4dc40858975043a06a406093e508a60f24197421d82160874141803b01ea0de411b847b0dca1b3c0b6930709d208d49eb84b084074834345865f03bd07ce370838082cf059c085800d004a00ec0f982028493042c10e8abd004a0184085803b068609e439e8aa88407059c5fa810b001a009405b80b900ce0834125824d06ea025c25483250fda4d8c93a83a5084609e454a41f380ce0e0436d86e10d9e18bc345828b0e2a154a0b3c2490216003401280b70172019c0b3803b00064064130941703e64d1c19383550a21059e124800d061e009401d86850d0e0b4c0b3832d073202dc05c83890d4642620b3c00d0d0a092401280b70172019c01f803b0982135c0b3838704060dcc1b742038076009403380b9016e135c124803f021614b41b68079046e080a26bc37918fe0dce04a85da849300ec00683810dc2092461285d10b9209e40a685d684930fec006830f004a00ec05b80b900ce00fc342867f0d0e0b4c124838906e20dbc37286cf012a05741b981850ace11ea1c4c06706f6155c0bc83890c1211ea124c0b70172019c01f824906e20dbc372809502ba0dcc26b4249816e02e401f837b012e14b2006c249001a0944331422b8b5e08aa128c10b1c52) (ReplayFast.packedGroup 6 0x5c03480cf0042098404b83b70d6a4dc478592ab227e12fc92984cb010e0fb411940ef81e6009c01d89411406280418680ef13f9066e0ba8017033608540ba819b01e64d8c0d9806703be14f4415803b002e293477f8205024e0e9a0cdc60303ae07640bbc5b1017d05d600b820d0fb603cc00b8027007621ec4a08a031402068c18689fd131616b44fa8f11034103ce39c801700761f6c30381050bc212bc39c8243250d03be01d8027084647544fc92331339029e36e8184802f180c2e780a7002e4014054831f0625005e00b80a70c06082c05f83fb26661f3401d92d701de45141a0934127460b2a077c0170c06082c05f83fb0076502407981e4814f009c01d89fd014e4b4c50140a78076009c17791d5133a06a417b8f2081470384207405d843e257a00bd2d3002e083c05392e1002f1f54051819b030606a405c86030b6a017400b85cf00c20bbc01d80ef01b6087a077ca8302ea2a1206dc38101de05d4250405d8c06173c99986030076171c053806700d2085c02e8a8301b6257a02ec03b05de087c0bb805d0ca60de41e080ef049a47545278a590692047a126c9af138226c41a5811e843f25948ea8934842f4ccc30182ef00761ce40799409081a177c0828379068a11ec2578975013e054c0bb905909160a3c4dd40a785de009c01d898a8147180c2e780a7002e028c30185b500764ecc1858217150a068c0ba421780760c2c9d981a50c0616d401d93e102eb0d740ba41a1824e27ea051c24d2449005e301830f0b9e009c01d87d513e61ce430385e113f2028c08285d5128221f443d88790cd6180c99985f114064bbc1ae87990efa09941318217002e182c0d094311e7e410c4fb85630afa087c3f7424d8902180a053c0a7062508169d9812b02ef108c53391d5136504ae54180db94920e6c08f40a78c061f54095806900ce018401d80f3281204140bb85df0bba4ccc9b880c1014a4f949f580a72666180c2e783450056005c22783710076041439c82ef004e4bec34284c50432049c95a847b01f6036c4dd412b862a1ce401d86030256181c17b83fb03cb0414257412ba66600ec58d9371244a071c18a87390c0e01ac20681050086416a053c1e5036e0d0204cc32b0535009e969802680b707a47434027804e00ec0958204804f029c10285e303c24bc400e80270e22076c126805a812b025404c802a849b00fc1c64205840a180c05f83fb1bb20784102824d017e180c1fa864a849b08140f3422f86560b3a102c1e10fb608bc02d803f279630fc02a858a80b7078401380a70fb608bc97885470d6a0e5c61f8589008620ac119805b040a0fa2117c03b014e09340f086032666009c9788375072e48ec61f91cf143a010c020803f045e4dc419e82d9245a0c5c0488efe872f0784053831914110dd60f080a707ce1f6c0138397007e1ad426e923b0152070a18bd141204e186c74f40a78c06173c05341c386f211ac1b840a7814e1ce4303803b025704143018375017d029e39c8607007604140138603242a4ccc0f092f1003a076c96a801728620684a154027804e078405383170e6e078426a84b31411029e0f0812b014d039e1648e9c814f07841888a08804f07840738317014e00ec0e1802708f212449fb84cd099607843ea915b1056473c30187db26224bc461f8c0f0136010c2d986b51bfa107a248c27d03c22834520890b1359009e07380a700760e6c013447b8076180c303810507ee12ba073c1e102561f54053803b0386039c23ccb4d0076070c053837b06f2409a095c739242a12ca073c27d15c22832053c0e7068606a40f080c5013a0624053812b017d0f4e8aa81f085ef489441585132479039e1e9803b0386039c13784ef05ee031404e83712291039e4af8a49150a29b40d181010e4e039c68d42f783c209bc27780c5013a029c30e91e1017d070e18482f712a9009e01d895f1506292401381c103861f5451e43d387a6049a1d4c70b0dd901368d0804d08ad0e6e7cc8a8487031cb43938a8a86c725941b1893486f70d741ad89c081b7463c3ce875b0846255c06d8a5c86af37441e790d4861729942118a8284b30e6c1bc4251899619a4915424d86160c244b141bf805e06fa03fc9bb06ae29ea01dc6030b9e0dec30183fb049a0dec01d80150c06003401f933304b20fec03f809d012e094482d833f00aa13aa12cc37b017200ec30192d704b21f521bdc0bf06b201fa115c33d044a149203fc03b001a410c115800d0076410c03f83c915a240ea129d3e3098211f44904169802a05a40b580410bb101ce03984e684834c4c4d1423b85961b0c11d8dca825f0cfc09785610675084e1be84c3005605e406c82ec82cb36840b28e250476383a0b2c24104a63cca095d1e102c900ee01d812a822309d4088412b8c06173c1d4403b8c0617342e385cf04261ce403f803b0702007497884e106f20dc404e81a902560dec0e391d10a662d421c0c739242a180c2e385cf27ca199a01dc6030b9e0e0401d411b8202046a01dc2130e72485430185cf00fe4ccc30386b503b60de41b88345062200eca18801688a7253417c8a10850313fc27e89aa84270a0410980be82af055c98843a9870202fa130c3df00b908ce3d490e5078643fa113c6650b15084e14086030b9e084c9198378842701fc1d4831900fe1ad43ed84dd00a6)))) (q (q (q (ReplayFast.packedGroup 6 0x45549b886b503ca013404880cb88ca032c91992dd133e07b474b89428197018c8f6812d06461ae42fe87331455013608a80f3002e016c18c831106fa4bc41ed86b526e247040d4865f003a45540f280cb0d0a036c23292dd0bd248ec0de804d098906f632f86b505da0df49b891c1035202ac82d83ed07d60e84614855503860a4c547828281b70c64342868722aa0c441be801715a20cac83180db023328842148a1e81b70c441be83190d3e2b44342868722aa1304945935b263a2dbc167822f0666127c351812109de0dec93340cb843a0c441be86b526e204548e081a90632197c00e92f122aa0794079805b05de2b4406d8391184a367c06540db81e6418c568811506320c441be92f107b60f74055865f003a45549b886b503ca116c0b881d706aa027c35786c50b120c6c598931d07e2036a08ac3110632197c00e92f122aa4dc435a81e500b60bbc97880f3002e018408a84650b52046208ad2f101e6005c0308055076e151c08c40db8666076202dc01700b606f418883190cbe005c08a92f10d6a4dc48aa81e501e6018411980db0d0e0034031838d050a04b419186b90e662a0206dc091074a4b740ed80da83e30214035c10524461e0a02dc3190622197c1be801d25e245549b886b503ca07c4568805b0d0a087202dc6b526e2010c035827522aa00742a18c3f15a203cc00b805b074a4b742f283ed07d630a49e881c322a6125a02dc063064611ac071805b1cd907c6079831906220df4978865f003a45549b886b503ca005c0f882fb238206a41ed836b07220e9496e857b03b6148417684090c322d421c8c6830d0a197c1be906306aa0a8c1ce918525164d6c176853d08621a8c324436b87ba02ac342863d0c6a027c2aa86c5074a4a2c78f42fb8d061a1432f837d00c60bec1b5905a871b14bc8f6828a86d701548748c17073a248217dc1270646038c754404da5ba013425f41f186320c4432f801d25e245549b886b503ca135208cc3e9025a24f4191835b07061e743ad811900c74314031411981c604620f2c37d03e1075e0a986b5093a28d40eb83a507ba15dc05192ab075e0e5a0ebc1e503ae3f042a38f2483eb186c1c8419b858e3d3a079c0f30122109c00b819b05de0d1c0fa8043268630fc31787df08c907f604f862e83eb03cc0cd8091082e07d455b8017001a3afa0cdc19b01e6005c0de84028337005c079819b037b010c1c6400f820a003c3c1419b884e005c07980911dfe0c6433f8ab7163610040de84ef03360c8c0fe85fd02f643120cdcb1b022a06a40cd80c1068602a413781ec83fb0c8c1ad826f06d62c344ca87270ec9069608c81a5242106f6082838e81e7109c00b80f305de0d1c2178ad100864d0c61f862f03fa1192079d15516364dc435a84d701e61ad49b88b1b22aa109c00b842f15a2010c1cc9343156e01ac2a0827501ce0c440de84c516c2115c17d8379046e125e1bd8282837b120c0de442f880603ce21380f3003a2b4455b8573074e049c24583f72686005c0ded059064611ac1e18e3102823a8a073cf3d01ce40e2079c49709661cd425d82ef094218bc1d5842f037a17242e881fd01e6138225dc6b526e22c6c25d84d9a2aa135e8f0827505a912ee24b84b3084e12ec26ac1e3079211ae2358f4a89771a143708f3d1d3a0b0c81341f1932607c417644b3884e125c35a93711636005c82d8055096212ac26084b31302470438581a909da278a259d05b284a0eda258cc1726b612962f4898089431b7c2004497863203bc1a3c30106060d1a248c42f0621109e23c847b0086005c1c64349835e1a9400a41f1808207c463941c5838a0d242138452890318e40d7447b88f208ce048823288f30b4c568821c80b707a402d8fc288df16bc2d5835488d73ab4164907488b31b7c29540a38146145220fcee11efe0b24870440f8e6a13821f3c7350dd508061be820087a7398409f8f0284fb09f4142899e877b0cc49c182a0873740d41e1902a872f4fc4413438d820a0e321c9d0ff1e0a11bc897438d8f06003c035432ba77e0cac41043818e121bfc34443758e221c2c312855486bb194c8a9434b880612942044349928e0be450743418ae60e9a0f8c1a903e10cae9ae83e109561162191c9d70a6227b208acfd702290c862a085d2863f149c13b431789be136c200427d933e09f44e3425d833a0394281825c862b00342d140a18ba20282186c30d0cc10c2e7eb861e860b003489b42f786b23ca2147c35906f5023e396808e850f00347f442659fae1422131c00d050d0266310809884c3042419041bf838206fa126c25706450416006810480b70b2402d8eac843f0b0c1628ed4842f0a5c19e4205801a39b475782571bd907960eb854f104d078e82a8f4105923a820ecd069209a3f8c8c88e3483af100c1f4850d081106860158543092d066e0d49371017e1af497883d2806b00d463a4177a83216da0bac3050606261a095c0d902f103ce178888081df40d41e4902881b7105c0fc81e3118e0ef47ea40cf8532113c14d4087896a12ea01dc0d70725009e18293a0802f4b4c013803b002e1f542dd8087019e072439d40cf802e1f542f1860302ee00ec00b85bb010e2934013898b00ba180c2da893d00c2036c0954087a00a005e00b80ef042a180c0ba81b3033603bc0e886710b8e4fac0e787db01e6) (ReplayFast.packedGroup 6 0x12b43eb816688db003424a815b08da44ca275c2d90195127616d849d02f1138e521827f1511138653d84fb15090ed61da820e89bf17ec6f044bb801a12ea26dc01709b505ee0bd826f13890cf619e87090702206a26ec00d002e1d2225bc00d096d136e006810514de1ee4a0844d98e061c2c37442398aea1a0c237823889af0f841dc43bb8e9e4c741dd435f802a15dc1af44c3820a028a035c01700d511c6238919489774e5c4de44b7a82229ba15dc3f5112645c202fc1b300be00aa140c28105762672259c25906710bee37382fb0ddd1286540858f1505127604083310d5607d224bc367097d12568518a8080ff01fc542447b8c76508223cc2b70fad04ce38486ff026511a61788ac3139213ec55f445f958210962128ab4884f0de41b785190d46481a1dec17901aa0ef21cfc9b9084d03ce1be80f2871b063c06f80ae86d7074c5a8434da56612da090c2b702410aae1558e9a86670724956405180a20e32026ce9f009a3cfa15cc39f06650a061b2834d134107be140836b145d020e30285d70105062e0df81de81ef03dc9a282b8829f062c0a7400783de001a1dec08107790c7e7eb831e886f0d649d142278bd2089a136c5ab04d910ce0db864e8863005c453442f802e221a216c69b09290e2e1be838a845708ac19f41f3836a07ca004c45f0011012e05b804a85470114216414f82fa053a08dc2f9023507964ef81e50545109e5428a7b09f626ea20bd2290d424a94607434f8bde0b1e014941a85770d3c4fb42b9819a12fa15bc5a72492494a0c6c18d0309036614e829b01b2477a136c26d27c90abe1578f3a843f072499c420184020adc10f86951ce5087e15d82b91d090806100821f1ee20b1c73843678e020d9a15bc2bd056e0afc77243e987d22bd49fd8e7c882319dc107440d9dbe3df416490dc880f0df416e839e87d33b742b28f7a87cb45c420d85e907710f662b1857e879b02bc2aa9170876b451401d43b39dae0b24861410b8852042a0f1c3c903c50eb601580af080d0e762c0935a827b04f41a44037815e00dc20d41eb841e0c6205ad363236e07aa058cdbd016202d41da4265a11a0f2484241eb84ca3efc29e81ea8527093c1498f8523c90a061408240873706d40e6826b0cad0ab6156804d1e750e5e945918526c50e1616f831284cb46dc7df8265284e09c219acdd721c20f3486140b385b60b7419a838502f102be05780b280531c0c014407b8e0201ea113c3af044d0e460088b8e871b3dcc83e82b321850cd60bc833503e90e2626182ec8483090450f42a393de13dc4f2412f825e0a6c51983d8825f0cfc097818914660a8a1bdc37b07120abc39f4389a1160aac7d5437ba1b241fc1598f7a86cf1c243888715014d032e065829c86670f84253418d8b5e0ccc0c6836686d7140c4d3435f89a61ba203ec07d08650a9e20482a708050cae1af832a86c3131420684be86770ebc262432b86c224fa194c95f12c624d44bf895c86430c0c4cb42fb8d460dba175c50107590b3e31b863f094d0b0e6e482c91af9071618081c4854f0f6c290427d9f7e09f2151c0d505390a0e04d857884fb4ce41d9924b0b0a0baa13dc27b1bce0f246ed427b879e0f2c87f42758712100a128d2cb005508ce2868506838b0c0c0e2422fa756055c00b8303129a10a44a7422181524f92100c4371ec107d606a829e83e3155420c41ed86760cf411284ea83cb03fc27e83e483a7153c19041c78a3210220d6c06301c60c8a08ac35b064503ce1098021022a05e2028c051058a0aac84240519f220abc7aa403b844211a200ec6d30d8e0802007c0170076003c00e403b807600749e5805518ca0f0c637403b83e200740d681e52796015400b803f187e00ec5048479268618bc232403b803a02e49e581c7035a079423c803f187e005c05b805500a21a1c33f809d07de106c01d84c507f20fec8aa83230622074c1ad80f3050500ee26084bf074e00ec2a085ef03da46020f8c01d002e003e00793ca83db13049af41ad802e00749e5800f084e07941f79343003a0fe41fd93cb00a2015401f8c3f099a094418c845b08e628540d641e5803a4f2c02a8017001e416a0edc5f520dd07662fa8eae83af1c54383868883371f5c35291e48257066c73640d581aa04aa0e2c2f1128906f6237809e826715c41cf86c70ba504561768133086103ce1948ddd038644c4167403b89c600ea073cadb0c32032e06c80d508220a6a026c2c30562407a00fc7350d150076065804d003a1ad456881bd003d032e35a93711636039c00e804315a20134079801700c207c426c8c3f0fbe032a073c01d15a201340738115037b0e941a3812d8e221c0c121411581ce1ad400e804d003f010c00b8c3f003d039e00e8ad1009a0e6a02dc1f501cd0076026801700c22c6c9b886b5003a024402d91c125ba0e940d481ed04fa076c3ef89430e661ae202dc01701b60074048804d1dfd007658d86b526e206f48e081a908f60134079812d068e007426c905b20c60f6c02d84c5075e07d434082a307ba045413d840880b701548aa834709820ee494585490a0a016c14e82bd054e3cea0dec6b5009a005c096905b1f7e007e00f8346825b01340774115813e181429040db8606018a00fca09003e071202dcea107923ab2026c2ef01e6005c03083190622197c02d801d25e2)) (q (ReplayFast.packedGroup 6 0x6d40428f090056031c1c883a70a7a4d6c9ae84a31e0210f427b8438872314e422d84731e02166421d840b09e610aa1c6c3cf1e250e261c68391071237ec7788eb11e263a142b186030afe0fb477d43918712476c778438d9e2607e4742438987923c4a0fcc1f91d610a8e0f0800e8543305c107426582d60692131c48d012508d625a8496843726e4270414f808a06240a74211801a184c71b825720dd081e24580f481ef122c1d3853d173e1314020823501ed00f601e856f040d06ce20c826d083504de108822e826b04dc09a82a082c701fc10a40b3843602ca0aec163040104e607193908003000479840cd8bea14d2000c0cd0002404c1e49006819b04e46d54001800240549a1901080033f8400080cc82730f3c80940cd858a3fe2000cf3100020b2474940019e62033409c800d1e620574711856d001e0784000413982723cc4066c04305920acc7498c731fd902d6024848b24f5001e2b8921328360d542954005a11a06cc8468391210a001402183cf1b8100167af80051f8e42340f48563193e0f3c6e0908b204a0034132908f000e04745968ec11c7a45ec06682a2800f42341e78dc115a23d7c002820d04ca423c81285fb001a3f1c2be81e90ac61dac3b7876d0ff61dd48cf8741000e46942cb8fef211219ac0da808506262bec1c44005871a3704007908d000a422405a81b38786421a05ac38d1b82082c84690250726423c2fb80531ebe07e42b1800d0366327c2c483b9232a4d8c05a825b010a098c3bf876d18d6047471e81dd1d8100161c9908f1ebe409484681f9001a46941e187ff100a421c3d687731f7e307c205800487273d7c812908d03f2158c1c8908507f638f41f6857f21110e461e4908c871b0f3c846426584ca0fec71e83ed21124234812800f03c20f647af437b8416003a1b8cb2d049a1db429b9378865b130425840cf903e2d84067412b865a148c095435f820a003c05f83f507f601ac96b80a907ae1ee21a7c09d03c50c762938aa2854300ac0e782a0860f083400742f984fa2d8217ac685259905960b282e081971c1c38786ea816702cc06542e182d60f4c0d2424182da4c8c95f402f838200bc0d984808477040c98a41a5834a26ea0fdc0f51d51069600b823a80bb082c08287b9001a0184177801700ba0ed43998461034903e61fe86b507ee082c033806905de0c4c0fd824101ea0e442198d430b7648cc28f92d501f20eec21b84448483005c22c83f709de005c26682411b3e0e4c00685fb07d24f9c540424189b60b4a0fdc01708b20ff41fb851b0a321bdc147824103f60f2420f42a9802e018c57283230e5a1ae213fc22d04b1090624384930a3609fc020824084ff46cc03f424198e60dea0f1c00f017d075e23b9344832712540c2409580ce01a432e830f016e02e404a846b014609040b680cb0a821634260855b03c5025632e8095098230c204ac1d7070230940c98197068a0252120c1b7029a10c413f80a284334c1c05141ef84020aa4639927b0a364c920aac1550989074e00b831c8377005c03182f90c22005c03182f9084a49d20b3c42305e9042e085846882c30c1c00a41518e060ea2091c1ef0481044e28f816a81a706241c6407fa5c201fc069830f037605440b0801701ea044c2e88519058e02fc1fa8981069e083a089c113002e048a0b0c5bb017e083c08983f507f6073420e866c82a34b8403f80d303760c3c0a885c90ba2058436d86cf022610420b0c5bb017e1f34107836f0fb20e6c35f4151802e074c1bc837122ae0274608816102a216ec9ce816708020294868865305c106ee05f80d300fe011404e80f101ea09842139421051e083c945860082ab02a43dc8219063d04462148a5281a7034c05f410795262f6c0d481112715034e069809d02aa083c3e683fb0626500416c92d703760d3c05582bb020d0d3e1fe8017069e16c20aac15506f1034e05f807f0626083ca00809d01ea011463987cd01a60d7ca1083950376041a1afc37904b214641af40d3808a027407880d301ea122c1cb8aac892b16bc116446d85b20962230c0170976038c26e43d388c229fc1e944619dba392c0a090d2876b00349c98a80876709fc218435f8ca60ffa173c015184a0e04337824680ff01fc05f41ad802e06b211dc4291379041e165823b274501fe04e807f05ce0c3c083820f11260b7c1af93631bb10d7e39a8017039a488c382835e85cf041c1da42df87f60fe437741fb87663dca083c07f020e0dbc3518735061e083c0df82df03f611841738153053a488c9b74461820e0c3c16f81fb041e01fc1b786a30e6a1a7c0828461016a36da230c3fb21310b7e083807f06de1a8c39a820f03661f3435f807925061a7c0c2866f0dce06361fc827a82f701e493f410780fe083c0aa8107228a14420aac7cd041e0dbc18991450d7e072496b4107841e06cc3e6834300fe0bbc00b831305b2073c0e482df06de096435180792506194c0c2815523de1c7c04d83ff0056041c23980a309ba12dc236817a80ff0de424a807f051e083c5228461228a24840a9827b07de26049048a9080ff12b433f8687061e0a3c1bc8495041e0b2c3e6816d051e02241fd83ef07f2139c03f86990c0101fe147818d04d60414143840d137201fa256ca990929076e2fd81da892b0de401d418d831a488a0b3d4250ae6) (ReplayFast.packedGroup 6 0x20c2b983ed07f6103c050841d0d6a09a4915408380c6006400e85a7036a020c00780a9020a09dc1bd81c9039a019c034800d06fe06d41c786a5003e13345268eff04d24d7420e92a7093e0214351843303d9020e2e880a080c7020c2e880190106007403181b506fe02a43d7807907f6035c52287cd07fa0fd404d841d02aa12bc3dc4155836a169c05087af0d4600641bf801d04d63efc352819b07ce08ac265816d092d04261bf801d02c5035e00780b90aae12a40ee83fd02f2042406b819080c7006405f8155044a4a9c03141558032020c00e85d103c606d405f84a9181e019c03486b526e202a41bf85a70142031c13484430736057414b844f02a9031e351837f0bda031c35282170615020e00c87d70ae6020c054816907fa0fc405f841d04d2416a0b4d06d0792413a08dc09506f64ab2041c7d70ae613bc041810b8f5e4f32041c7d70ae6006402b84ef010648bc91483f501b7025405f4083815236d482d800f00ce09a4171833306f6042c0774019a5ae00643eb86530ae6020c200405d801a069410d805c814f1bdc1478444810700643eb85730ca6494c96b8057017e078c04180f9061e1bdc14782310a420cb4222408380ae007441786f7040100662d38bcf045a494c00c86a3014e020c26580db02d21b6c9839195023505a606d80a70ba2169c11692f124a6008400c81b5056e0c1c89f84a703a20a7206dc083014e174426585a7045a4bc410580db0023169c11692f104160084008865324a606d41898293079a025206dd3070ca1020e2e885a7045a494c041801d0d460f9c0108057014e0b549838bcf036a103c261869e814f007404185a7045a015c1e880a701b62f3c0b140db8f06016a053c01d24a61a8c5e785a700fe1e0c18c821907cd02861b385d70995020e4598519179e169c11686e500ae00742288083071e041409540838db2169c0da87110cca029a02bc5bb25ae06a40cc401d8ae21f5c02b85710b4e06d4369801d094e186404181c106a609ac23c4083814215c40da85a7003a0b3c1d384a70c321814007806700ae2f3c15b858301520b8c08284cd262d00762b885490da61b1c0df815d0142015c2d381b5179e020c1f08479045a008456d92cd003a42842aa80da814315c43eb8057036a028405f92d70f5e1f344478526814315c43eb8bcf0b0602840da85a7003a015c3dc847902cf08b4010829c82bb02a418f40838dbe18ec0da85710e6a169c36380830c0a4b5c2eb8bcf08f208b432983e1082e46840108adb16c22b6418781e2826b15cc1f685551301046e33b8306814f174426980a6812b04340788017001e019c1058063022a0034087905b095e0edc3dc854722ca025208aca612791043e13c83c9060902561ae840280c70434007820b00ce03c406d801700c6018409a905b05a60edca12810f061e1a141c6811b06860d6408a80950352147c0b4410f821a003c105813501e201840874135802e003408287b902ce0ed2087d05b05a64b440ae410d81e204340dd819f1dfd043600780db04fa043408781b108e24ce402982f90cba0ba406e862325660da41be80f1002e01a49f684a9026a150c04b83e306960c5c9d285a7260e05bc0f7410d81b60184086866904fa5064959815d849a1332086c0f100c206ec00b806302e2003407740f181b603c41d3853d1e4a04340ae84cd1c864acc0dd415d83ae043407883a70a7a3c942a2933b0086036c32e801f075612fc0ef82e9267211c406e8053187e150c2548097254a0f8c1c5861502b9077e00b80db0cba043412180f10e3e0e9c29e806300c2003c183806703be16ec35c832283af03c41d3854500860e2406d410d81e20e9c2a2804301b60e2406d80f126760e9c29e8f25021a2e7c25c834d0c5a1442086c0f1074e14f4792933b0086036c1c184bd097e075c007830f02da36ba078c2a90086036c00780f117ea0e24086819f9f7e0c1a0b8cae5071a0c342c7916f094104360d8838281e3003c154804301b60c5418782610982067c14e817101e215341a2810d17be0e02078c261024e0e24078837904a61a0c01d43158552036c030824d036a4d9496883830d6a0fec18a83c306090e36308845e823f047c52543898ab21ad2154c0db0cd2197418980db0cba0184154800f17ea049a1c1d22b0979093609382a881b7036c030801700c609341c6838307110e360d192370eb61e743ab87c902061cf43fe8fcb0de64edc56f4389802e04521c1c017001e16ec033824d002e018c081809d035201840d192370eb61e74998853b0a3e05a41a183830e7a0ed2126cc9d0852325206dc01701b507e66c183c91b0107a676b83c91dc1031e956858925b900ae7ad8f091e260e346c2802b1bf60fec78a85f5018e09341fc8f0f1df6010c0fc83a70a7a15141e18ef726ba3c0403984d103d1093602a83c31ded07e623980c71df600ac6fd83f91e1e3c04268838d1b0a010c78983c31dee01540fc84e700e613940c492d10e1645620fccf13005637ec1fd8f150bea07a61c48eb1001a29f2063c02b07de37ea015c38d1b0a3a140218f13005607840f48c3f1d1500ae0158efb1e263a142b1857f1d6100ae1f68f1500560fac787402b9e263a140fc8f130bea0e346c28e8504ae010c59683c3049a1dac3b8876f1dee14e42ce87bf0f7a467c02a8e990a6a))) (q (q (ReplayFast.packedGroup 6 0x1405d802482eb02849c54025804a08540498db90aea156c05f4025804a02a41bd806705c64cec0499316804b009499d80ee804b0bbc6ce8174800b011400280bb03220bbc0128174832302fc05680bf002e0dec81a8095236e00442cd90370bea29ba05dc017032100160228017000a02ec0c8c00d02ab29bc2148a6c817702ec0e4807f02aa3efc0dd8db1078a40aa0aac175083a0fbc9c240bb80fe0552002c14d008a0014056d2ad0129001605c80ad015216ec034819106f6025c25480d502ea0012056c0a903921ee40568711017505d618182f112d9009610f81c902ea1314012419786b60d640d2415581521ee40aa82708177019c0348212808b005c54f8429153901060cb8041008a02ea0dcc1b90411079611b82e082974fbc75441439c2e05047d840058296050c01582b10009050e159865a81af3a3c7678ecb1bde050c76440038006035a005c0030015077e001927080fb000c03e407f800601fa0eec00309ad075e001849c8167000c05941078006041a0eac003047106f600181bc83a3000c15c41c380060ef2097c003025d00fe001803e836b000c0fa40d580060352050c003014104ce00181328367000c23741b180060d220d7c003049106ae00186a4833f000c1aa419b800611720ccc00307c105be001816e832f000c1c3419580060dda0c9c003238106460018288830f000c0d741858006065a0c1c003030905e6001817882e3176432640ff83ca4c3407f8af10a022bb20b4c48924a1059e15f802a82c7149c9114155802e17b49d2820c828f1304238413d81c6502c35c817300c220640a340fb846e03ec13240fd800612ac07e413583c2003c0f34121a5ba194c0d9410ba516098402f40919d3e07a400b80911dc600342fc8ee1079e15746bf8edd001e4d0c0f0810b1be204841f581351db5048601580911dc63b7c377938e821700ac0488ee307f20b7c9c78ede81233b8476e81e902163a7c090809103c20fb476d83fb1be24d0c015855f026b15fc7394121879e35fa085c3c31db101260248c72803b000c00e40078006001a065c04b07b62f2202cc00d00b202dc6c583cf1e95016606582210a7e151c05480a5045206d400680b70156063c0c08189085a156c02c804720a20ec42a1848b08e6095406f83270c0103de2b4856320e5032e05b832f079e0c1203dc215041e1a6412c4051800609b40c94003800606540c180c101861c643218094807b03dc103400380060f241464003807a2fbc64b80511816000c13182a5196d01466058d67007a2fbc1598c96807b302c5df803d1ace30f41588c96807b302c1648bbe8077042c0d240298a321cd4375830f0d3a1a8c14d807b0052032c37793e303c2116c00a85d10076082c09e82730542260409a83f5024201441e48af71efd00ee18787350dd60e0434e86a3053619ac358845b0076122c23b833500a2373c34b860f0079054e1b38086828b11f4985410b82163b8c6fc81451e19050e2cf82230ef62ca209fc48505e9046e00b894e8217042c0a1813f1ccd042e727814121b5033677783cf03f1026623a84cc80b72bec176402d86de25cc016805b001a0c0c813402d92e6272c1778017159e003404c8a17061e2acc08080e3005902661b7805b0372003479f405b86ca272a005c30f01321a7a004ce6d03560e9c2418eab0eaa3a9c22d93430056016c4c88ead1d0e0a8c2be800b1bda0fbc1fd8ea500123aba005ce870afa15b430780cd1d5e0fb4752800b0b3e004474640cd8d6e2cb412b876f233e0332084c7550a7a4d7207cc51d0a2e468206bc18702fe063c06a82db23be0a62063c1b50639029e187800e8023005c008403f973e0d8201bc03f006d02860d48372810b0bfc101408386860ab2040c32b06c5015e04e8c11074a2b44204404b87b62602013c63b240d007603e822c803346b408e401180ae009c00c801d0022012c04081050ad50206042806393020252025c00f0d1e4b546078d9d064e25c483c402780ae003c008801d00ae169c1108069004e0fc404a80eb010207ba013c027003a015c3eb806900ce0b1c03d80950b4e08840da82bb13020eb49b88653018e4772018c00d05c1004601387d700ae006400e803105ce003c10580f9058e1ee40084031801e169c0da86db0062046c96b93070d6a0c4c1278f0a804f169c1108027018a17441bc4027803215cc2a08057003a009c007820b010603e4031810b25ae01e402587b88107169c187815307021ee43e08167215d018e9b8800f0d6a082c2b981b501f20c4c0858401067a021414884a8804f15cc013405780c6015c2d38221018605fc0e185d103520dbc050808304d607ca02bc0630b4e088402b80a1979e006400e80a1021208ba050c07f0621018e96b80be80af015c061817d00c602fa041c01904ee07540e486f5063208ba031c1b5098e17445e7801d25ae1ebc03c809b1126066c148825080af00643eb857304f5009e3478693004e0034169401980ae018c00c837f003a058c1af405780c6041400c808300ae00743eb8573014e028496e40a786fe02a406b800f04d2029a06bc1b50f5e01e406b40a7814e06d40858401044a43442549323089a111c26240a18106006400780a904ee0dec0348057003a06d413492a70aae0de40f7408380c60064054801d0b4e06d4082827706f6) (ReplayFast.packedGroup 6 0xf47d4807b1e9a03840848fa10192119c2418faf00fa03c42c0854d0212003c02a8043075e0eb44c083ef26e21ad401280df0016132a03ec60f001a01541db935b094613049e0843902921f1c3e189810ea6467c1f7845480f700f402a8fa902123e842338f4d002e0e9c29e83b724664f047da8984807b3a0c01e8fa880e7076c83640599da6016485b406f89220c62035c2672711006e0198141003501661648f6e80833b4474e804107923b12020c0591afa0a8c02c8d7d1da2003c5fa80411da60fec0088def1d1e4b8c7384041801e019c00b80430bf600341e18ecd1d8e0424765804107f20fbc76780731d92134453e40419d9a4d0c015855d0bf637bc02083a71ce20dc43358e4280833b342418ecf008220143b98b2d1ce101661e78ed080af003400b8783001e016402b806b13fe0c24006806f273e0692037c733027901ae00b842900ad016600b800d12820a144b04053832204aa028c2c5055d01260248013058501266c7925b1af1011e0089222808300342ca403f813a041a01dc0f503520102013c139126603a44a44025801a05ac01d401b89321d349ab4013857a059a001c013036e0194001853d0c7218fc2b88313228a0c6407a801d05ba0b6c0338069003603cc05c8093046e0b849f786d50d920094754401b80d203d400b81b7015602ec2a18f25046e0a4406793ef09920244754815b136d000e009801b004e18643518d6502ba0a7c010925d050e0a6c28581b709a61b240018053002e007405c8047044e0452013c619002600fc39a914502ba0c6436a871f0036000c032802700c201a405c8c73046e03ec0d286b909b9009e013803f8036004c376803f027e006c001801300ca18640078069017231cc11b918d00ca18ec03d819e807f04fc0c680be804f1cd400ed14503d5006e001817f02fa004c30c81b70da61b1c00880d9067e0b7416c84070a16207c0e8849700221b7c02380b90091000e00980170c3206dc01f801d0dbe1b4c3638011003604bc00182dd05b2101c0e8802702f20cfc285881f092e011c05b8049841e4f0c1fd827a808f02fc05384cb02c9009e0088189036a011c061401d8c32004c00e80e7036a0b6c35181790662009c023c3c1001d009e061801d8312011c01380650026186400e80d923be0b64285804900a218ec18793ef026a0a0404840518c32071c32340498c320624009801d23be142c06c82d9008e014c05d8318803b063c0138619007e194c00e81b30626012404d861900a1011e0138619007e004c1438653008e016411081b300a316f4323404783ae039a013c619007e004c0138287046e011c02c804901cd00fe0ae80a909d5009e30c803f004e295c18981c300fa1cd433e8050804f00fc013804700930b6c0db8195077e075a013c03f05b601f416e8065009206940eb80510e6a009a01fc013002e00fc1fc83ef02a2260408a405380ca18ec342830f27de01ac754403f80ca004c0d2861901b20124013863b014e4fbc5ed809123be0bda013c0130c32191c247848907a5006e0db8555015602ca009c6cb0dc21b5c371803f00a6009c31c8013051601bc5668065003501ee082814a80df1864193813b0042031a00dc10527de07ea009c0530c72019437186cb0dc2009c01f86190dae453452b8c23053a05b449083270026006c0ee9167159a4fbc77a4053807e1864029806f0c8e0c4c552406f8c32014c14e801b18460c9c01f86d70d9606dc31f83130106058c0c54053807e014c0a682dd05ca020a029c053007e041410e405380a61b8c30c86e1036e2a5c2aa84150aea0ffa029c669029a00fc9599185103e1b8c30c80dd00a6115c91490630c8e15d40828db880a700fc8c286190dae1b2c95981990cd205340db86e101f2118c6ee863f0a961554792827d00f60c6201fc6cb0dae00fc02986d70dc6005c01f86e10d9618640db81b90aaa149c06b80270d0a131413e806f2672051c0df91af2451035e26584cd21420664792827d1f7e07aa029c28b02a900fe02986e30dc200fc2448408807f1334611934f0c320a7402986e1064e00fc122802106da0c6c371824102da4534365802702de4fbc0d180d6807f1b5c3718619053a006c0b68a570dc21b2c0db8971004e18e40b78555007d014e30c8c23064e0db43718241229a1b5c37086cb068606dc044934f023e25c40e2863902c6014a08fd34f0496047c013816f27de041474e411f8496069400b832901c63a7476985f900d6047c54341b98c7e18e426641a780ca0dba0d1c619036e10248f685750aa9014e106821500a6062a0c8cc230099060e8118f4d05623aba0aac4cb0cd2053636b86cb030504de10a820f033e0e1207cc0f9257a207a041c307026d01360268083055639b2089c00d0255036e33a863b003d03060a6800d076502ee05b820e813302fc06080ab0129019604e923301b5015e00689fd050a2a02022c685013100960828182800b00140128a1f002e10a45104025802e001401280bb008a261454f8af306121ccc8c780650f3a2e64225875b084613bc07082fd04762b5c55c8aeb0bda012c3348aef09e613d457c89dd013a015c0d58112808b02ec18080448177069c0d18982808b01142148982808b005c0028025256e1e743bb804500ca164c0dc4045802e0552012c00d14de0a144fd4005808a)) (q (ReplayFast.packedGroup 6 0x2e405b80850336008c05181af009900169b88011017e02549188065010a082c2c8806900ce00a42e8857106f20a3c028800500a501460958433022d00a604280bf04164dc40088095246201942c886b500520414a0d85a100b60c4c03a827f09660054028803d0af6411a03ac10500d206dc0018c73095215540958297034d016e38882ed036e12a414a855480534dc400880bf012a48c40328085041601a435a8037066e26041f685a50ba600a4189805b15f6000c63981ab00ea0592014c0850e6a024c45f8689014206c40d58029067502861a1808f0dd5024e099819e811f0bdc351828e810b078c1fd8057001e36d201fc085007e2882042ca2b0236217403289a8807f046c5158733060610bc007813d007e26a2023cdd9012a416c08283a4800b0014023404b8bee0034025403180ca2a04399803114f22584081940b034900c64b08065150202140188a88810b0694540808510ba29ba042ca81034a038c1818197010a13bc27a8a7d0d4216cc21f836f09d202440be8189029e066c05e404b95022584181808500ca069427a8a7d020a012c8b7408584de01940cb40838a1a0f52040c9fd002e10a44ff405180a2450a03ecd0b084d01ee245834080eb132c266849f277612ac209407380823db416490b480db0f6c09882d10aaa0f3411983a302b250941ff405d945a005c2148a30805f00bc00f404f826e0532023c00d09c500ee26f807280730a3c1bc8018806f0e9404a40358cbe05da018c303024a06942148d190062005c53740318862049a002c6b1006200d4002801701820c0c68c8127096d00d63588017000a0ed2018c00d034a1ac400b800510120ed2012c00500ae04143dc81cd24463f5c012803100fe33240d9860480630174012c00500ca04143dc837b127a00340d28037038202a402b8b05008e009406d93ef0076013c01c4025802e0034526802501c6021403a4025801a453c4b0400580ae00d4012807f0c4e0014006806d020a00dc3dc81c1002e00c403aca8708522a0a012c035000a0034036810500ae2c1461a80370f72072c0e080a91fae005c0068021099605d40d280250b8a13e45454035820a1ee41bd8057000a00340368b05186a00dc023803500c2003461a8101002e1284214810d0e7a48cca064035801a00d4859406d800a04143dc8057160a011c00b800d12c201b41bd8a4d229d01b6002800d017e022401b89630caa005c4b0810500ae1ee40e581c101522c147eb8a4d00da02844ad931b0f16203c1a8406d92ca069404092a10f3a1e7c3c6876305ae05cc98c895e800b0014029c00d12be005c2148960800b001402b81050f7207349118fd700a601b40de807e80db014c02ec21500ad014e0028057020a1ee4034837b021a26041d283df02150016054803b04b6001402b8037020a1ee40e6922301523f5c0068053273a069407280cd00ba075403f405d85e60102029c25b000a015c08287b901522c14023800d06f6014c06281a480a700340728041009f056c0e940438aae12d40bc4037820a015c582800d002e292c2148a4880634c143c5880f011d008e0db8022803302540368015003200c4029805d0742010c1f783f90aaa013c01b849b0892110405783e4806f0fbc0278711008611fc1ba858d01a20e7401b405d80a600c400c806d002a11cc1d08375001e008e05c80970045014e00c83ef130100c600c803100da010c00a934326a62f7c2ba848f07de013c03e84a526b61634388801500ea0eb4043815304c249944bc401980da0e8400c804301060fac0368093091605ac01893430dde11cc1ed83dd07be005411a83af00f60e7c206401980da024c9a184730916020c1f5801900620f6c1ef801500ba15541ba84a9052a0a5c082805280bb0e940b586ef2516083402e80fa803301b4049848b01060fac01880188127003c04180a526a60fac04940a581060fac0f08031046e44f486b8e4b21a643642108f7a812700c40f24083808600c4036839904ea1014048848f130204142ff4031812a00c49a183f70ae6020c2f082c681070fb44c0403187ee0fb41fd8573002e02540189353058e2602018c031207d01f60f8841b0c2e1864069407b9e4a02ac11b828707de025c075406d80da4cec089806d008625d400b8091002a003c89e806714de25840728171034901b607a809d001e1ad400a81290352064c07840558aea051201ec111136d00e69f780f5008100d601a84cd004100d60078bf5002e049c0d2828f06f2409c84985f7004b2a048ea8a88804712a405b80d480434e9c6e28017206204148c9909b00420fbc4c080f08043078c85590310bf600349d38dc500861a4c5fa9167024e03c40558105150206948b8804b07d629f427a90a88033015c07d400b80aa010c0108023006a0094005800f006a3804052820b00aa0b8c71d8019059a08dc062840501e2185412f8ded260e0ac4715400b8046008402a804300160fb4012c0110341002e007806d03c200e400580251e9603c420583df1e8a30cc8d24039814a003c062820b00aa0b8c8a9835d046e03c4202825f0c2a4c1c102818304ae3cec15a815f1e9d0066036800b001e07843148e391c0200d471980a5080a031430a91a5003237b201ac3df01e1009601c8b2c8017003c0f0800b1c7603dc01a400b80163edc9a18fa88017) (ReplayFast.packedGroup 6 0x3280050002003c003807f00120de43658003012e1f3410782592506013a002c005001e0004003807f04c61aa400940058012003c000800700fe001400883f9002a1a0c006800a802b003c000801d0022003c0048001000e083c3e68a45002a01fc02a831301be073c1414011801e00240008007041e1f345228097013601fc023801300be1a14008801d01bd00460078001000e01fc0228012801b0a3c04786ec800f003c18c800100ae001c0068011051e07fa008c011001a00043e6801f01ea005c0d68090802f003c00282f700a2000c8f24011801a0004522800f06220da40028017051e023c0288011033d005e02b8007000207fa008c57b09b10036007836f06f21a8c037831100021f340048007012e04d4941846c800f0044004800f012e001400080ab000e02041f983f901d60cbc1e58278800f00340008a45000e003c00280f506220c6401383690cbe1cd4024802305f5003600f8007800e005c01f8429145d001e35880070246006427781610022003c002801700da0e840414007800e24f4358806b001201e400b803f0e461ac4044801b002210a405580eb004a0f6c5124007802e00fc39186b100120224006801b127a10a49ca804117f24df45128007142d002e000805b0015007e0078005009a0c62007c00f0002085200cc03314520bac512400f800202fc00b8019007e003c214894c801f0d3c00c8021001e4e5400f400f8032004444280970136005c000822f09961314007846513024a2c1f7803508a60f1a00fc01900420044055888513fa005c01f834f003606740448001045e1b14015865d0982046400f8041145e1c8c12e8645005a289435683db247e3fca00fc01f037200a2015c019002e00fc0158057068e40d2012c0410c8a28ba010c019002e10a401f401b8852269a00cc00102ad004600b8bd0801f17942f481fc8017364400b8025001600446ea804b1b65002e165800b24fa3752005cda5047e1674005800f004a158c2fa85bf100a1dcc08e93530121002e6eb800b06ad003e0fb8db28017006416482b3012202d46df4009817e00060068001000a002400580950042003c9b886b503be0de407d815f2752004a007c0950156002c004800f00ce01a400d816917be0fbc04b809d08360f9403b8379002a021a00dc00d00020254007820b255a02ac0bd80b9001600240028017008e0b4c08780fd0d0a03b401880cb003600ea010c0090002098c9a98013801a0b4a005c00b0002002400680130d0a0b4a009c00100160024001800f04160034189874f09960b4a005c0010012000c006800f00d24d4c0b4852880130004002802100120fe41f7800b1852018a005c0210012027401c4009813200840068001001e078400280170352002c8a98031034a00bc1d092fb0916120c004803b0282004c90e402f802e0004002800b22a600c40d4800d01ea4fbc0ec846a80170004007820b001a02549568181004249fc0058120804300bc0008005006e100c010803d0302026201ec017000200148a9803126e2003c0338069018a02541ef843304b244f419c803c806f003c03480b9016e02740c2402f801a1352010c001000a100c007820b015a194a000c095015600840078001002e2fd4062802f0e221c0c317857b0bca17a4121809f00a500be04a803700860c1c4c083df000222fc05580c5001e008403480170b1200bc085933b00a70dac1534043812a26041ef8001006e22fc0559159018a0084007806903c2003400b801f060e042c07f85211c6e41b48388f490abe02347f280110076084401840218002003c03480b9016e025c5fa84a9012a0c94021802126c60c1a021c09500a60002010c0ab254e010c05840018042000400680ee80030004010c017064210a43da4001801a005c00083fb016e40dc81a83070bea00c41e1824b205601e41f780eb1f7d00060069035002e00849a18001099a122c02c85f5006208f4008859a80a30144147405b879e009600690428003003c0f0806100010036012800c80a70e94096804680034d0c000400d801a005c0188429076901461a1808f048d013603e847a80931bb40478090808327f42dc8a2e8067133c6c382eb09ea26aa015c58f0b26017200dc09d073d004e2fa8e3a80030014024807b006601040248033059201ec000804d006601ec01585730eaa001400982bd214d004e03d802b07ee001400982bd2161004e03d802b0ae60e9c22d80050036003400990388067000403d85730eaa0e9c22d804d00e20fdc1fd80531f6200ac7d1814300660142029c3ed0ae60e9c22d875500f60fdc0298e7f1cf63a0430784d100b61ecc3a38435094612c41e18e7680b701ec1fb8e7f0ae61d5473d84d126b20044735405387ee001402982c11ed5014e01980710ae60e9c22d8755000a05041608f6700a3032424c874d011501361fd8005009a380c6f582c11c2d01361fd8005009a004c722404d800a0b24020c0130081000603d83ed07f6000472e8e0b059237ca000c07b07da00440028051009a0002028cf651cf20b047ce404d800a4b8c00980728093001402485730b8500a62bd81868037032400d40238af60532003c3791809001600b8085004601fc00283fb002202743e680070dc2477c17b82ca804700141fa8095130204143818711013a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30798 : (runProg 6 (evenMask 217) (s30798,get4 s30798 0) p30798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h36 h40 h44 h72 h76 h82 h86 h88 h90 h96 h100 h102 h104 h112 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s30798 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3813,Z7442,(R u1 Z4 1)⟩,⟨Z987,(R Z5206 u86 86),Z987,Z987⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z6215 u44 44) u82 82),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z6903 u82 82) u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z237 65),Z4202,Z7587,(R u65 Z237 65)⟩,⟨(R u32 Z1193 32),(R (R Z5412 u86 86) u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2172,Z6404,Z2172,Z2172⟩,⟨Z3109,(R (R Z7050 u82 82) u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z518 15),(R Z4658 u112 112),(R Z7762 u44 44),(R u15 Z518 15)⟩,⟨(R u32 (R u26 Z1405 26) 32),(R Z5859 u112 112),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2364,Z6568,Z2364,Z2364⟩,⟨(R u127 Z3249 127),Z7162,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5037 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u32 Z1617 32),(R Z6092 u116 116),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2632 113),Z6738,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3547,(R Z7246 u82 82),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R (R Z7496 u44 44) u88 88),(R u65 Z28 65)⟩,⟨Z1046,Z5295,Z1046,Z1046⟩,⟨Z2029,Z6244,Z2029,Z2029⟩,⟨(R u113 Z2956 113),Z6937,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4298 u86 86) u112 112),(R Z7655 u44 44),(R u15 Z315 15)⟩,⟨Z1287,(R Z5495 u112 112),Z1287,Z1287⟩,⟨Z2188,Z6448,Z2188,Z2188⟩,⟨(R u127 Z3153 127),(R Z7085 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4710 u112 112),(R Z7833 u44 44),(R u15 Z621 15)⟩,⟨Z1465,(R Z5963 u82 82),Z1465,Z1465⟩,⟨(R Z2397 u112 112),Z6598,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3265 63),(R (R Z7185 u82 82) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z762 15),Z5061,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1755 102),Z6128,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2727 113),(R Z6776 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3619,(R Z7281 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4076 u76 76),(R Z7518 u88 88),(R u65 Z63 65)⟩,⟨Z1084,(R Z5325 u86 86),Z1084,Z1084⟩,⟨Z2112,Z6304,Z2112,Z2112⟩,⟨Z3012,(R Z6977 u44 44),Z3012,Z3012⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),(R Z4354 u112 112),Z7695,(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨(R u26 Z1304 26),(R Z5647 u112 112),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2271,Z6492,Z2271,Z2271⟩,⟨Z3199,Z7106,Z3199,Z3199⟩⟩,⟨⟨Z689,(R (R Z4921 u76 76) u86 86),Z689,Z689⟩,⟨Z1499,(R Z6019 u116 116),Z1499,Z1499⟩,⟨(R u113 Z2527 113),(R Z6663 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,(R (R Z7205 u82 82) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z917,(R Z5087 u86 86),Z917,Z917⟩,⟨(R u36 Z1822 36),(R Z6159 u116 116),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2777 u38 38),Z6817,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3699,(R (R Z7317 u88 88) u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z141,Z4140,(R (R Z7552 u44 44) u88 88),Z141⟩,⟨Z1142,(R (R Z5393 u86 86) u112 112),Z1142,Z1142⟩,⟨Z2143,(R Z6362 u88 88),Z2143,Z2143⟩,⟨(R u127 Z3056 127),(R Z7027 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z459,(R Z4498 u112 112),(R Z7731 u116 116),Z459⟩,⟨Z1377,(R Z5833 u112 112),Z1377,Z1377⟩,⟨Z2339,Z6539,Z2339,Z2339⟩,⟨Z3221,(R Z7125 u116 116),Z3221,Z3221⟩⟩,⟨⟨Z716,(R (R Z4949 u76 76) u86 86),Z716,Z716⟩,⟨(R u32 Z1515 32),Z6050,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2544 49),Z6699,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,(R Z7227 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z970,Z5178,Z970,Z970⟩,⟨(R u102 Z1905 102),(R Z6187 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2840 127),(R Z6851 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3756,(R Z7403 u88 88),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3847,(R Z7450 u116 116),(R u1 Z12 1)⟩,⟨Z996,(R Z5218 u112 112),Z996,Z996⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6220 u82 82),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6908 u82 82),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z247,Z4250,Z7611,Z247⟩,⟨Z1235,(R Z5416 u86 86),Z1235,Z1235⟩,⟨Z2176,Z6411,Z2176,Z2176⟩,⟨(R Z3118 u116 116),Z7057,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z551 79),Z4672,Z7768,(R u79 Z551 79)⟩,⟨(R u32 Z1411 32),Z5867,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R Z2372 u38 38),Z6579,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3253 127),(R Z7166 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5041 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z6100,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 Z2636 113),(R Z6749 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3566,(R (R Z7252 u44 44) u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R Z7502 u88 88),(R u65 Z32 65)⟩,⟨(R Z1070 u86 86),Z5306,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 (R u36 Z2047 36) 40),Z6252,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨Z2977,Z6944,Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z4303 u86 86),(R Z7678 u44 44),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u26 Z1292 26),(R Z5503 u112 112),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2214 u44 44),Z6456,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3164 127),(R (R Z7090 u44 44) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4720 u112 112),(R Z7844 u44 44),(R u79 Z646 79)⟩,⟨Z1479,Z5990,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6610 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),(R Z7190 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z5070,(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨(R u36 Z1770 36),Z6135,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2738 113),Z6784,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3639,(R (R Z7285 u44 44) u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4100 u76 76),(R Z7522 u88 88),(R u65 Z70 65)⟩,⟨Z1088,(R (R Z5348 u86 86) u112 112),Z1088,Z1088⟩,⟨Z2119,(R Z6330 u44 44),Z2119,Z2119⟩,⟨(R Z3016 u90 90),Z6983,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u1 Z415 1),Z4366,Z7703,(R u1 Z415 1)⟩,⟨(R u26 Z1308 26),Z5688,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6500,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3209,Z7110,Z3209,Z3209⟩⟩,⟨⟨Z693,(R Z4930 u76 76),Z693,Z693⟩,⟨(R u32 Z1503 32),Z6027,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2531 113),(R Z6675 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,(R (R Z7211 u82 82) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z948,(R Z5123 u112 112),Z948,Z948⟩,⟨(R u40 (R u36 Z1830 36) 40),Z6166,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u102 Z2787 102),Z6828,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3716,Z7332,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4168,(R (R Z7559 u44 44) u88 88),(R u72 Z179 72)⟩,⟨Z1167,(R Z5397 u86 86),Z1167,Z1167⟩,⟨Z2153,(R (R Z6382 u44 44) u88 88),Z2153,Z2153⟩,⟨(R u127 Z3063 127),(R Z7034 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4510,(R Z7738 u116 116),(R u26 Z478 26)⟩,⟨Z1390,(R Z5839 u112 112),Z1390,Z1390⟩,⟨Z2344,Z6548,Z2344,Z2344⟩,⟨Z3225,Z7131,Z3225,Z3225⟩⟩,⟨⟨Z721,(R (R Z4962 u76 76) u112 112),Z721,Z721⟩,⟨(R u26 Z1519 26),Z6063,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2548 49),(R Z6707 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3465,(R (R Z7233 u44 44) u82 82),Z3465,Z3465⟩⟩,⟨⟨Z974,Z5185,Z974,Z974⟩,⟨Z1923,(R Z6194 u82 82),Z1923,Z1923⟩,⟨(R u127 Z2849 127),(R Z6881 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3762,(R Z7409 u88 88),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R Z7463 u44 44),(R u65 Z20 65)⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z5243 u112 112),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨(R u40 Z1983 40),(R Z6226 u82 82),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u49 Z2932 49),(R Z6913 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4266 u86 86),(R Z7638 u44 44),(R Z272 u38 38)⟩,⟨Z1273,Z5481,Z1273,Z1273⟩,⟨Z2180,(R Z6431 u44 44),Z2180,Z2180⟩,⟨(R Z3122 u116 116),Z7071,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R Z562 u76 76),Z4684,Z7786,(R Z562 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5907,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2381,Z6587,Z2381,Z2381⟩,⟨(R u127 Z3257 127),(R Z7170 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z5049 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6110,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2665,(R Z6753 u82 82),Z2665,Z2665⟩,⟨Z3579,(R Z7256 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R (R Z7507 u44 44) u88 88),(R u1 Z38 1)⟩,⟨Z1075,Z5310,Z1075,Z1075⟩,⟨Z2095,Z6272,Z2095,Z2095⟩,⟨Z2986,(R Z6950 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z343 79),(R Z4310 u86 86),Z7684,(R u79 Z343 79)⟩,⟨(R u26 Z1296 26),Z5507,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2224,Z6472,Z2224,Z2224⟩,⟨Z3177,(R Z7094 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),Z4732,(R Z7849 u116 116),(R u79 Z657 79)⟩,⟨Z1490,Z5996,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6616,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7194 u82 82),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5076 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1809,Z6147,Z1809,Z1809⟩,⟨(R u113 Z2745 113),(R Z6794 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3665,(R Z7289 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4116 u76 76),(R (R Z7528 u88 88) u116 116),(R u65 Z116 65)⟩,⟨Z1092,(R Z5356 u86 86),Z1092,Z1092⟩,⟨Z2130,(R Z6339 u116 116),Z2130,Z2130⟩,⟨(R u63 Z3023 63),Z6991,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4456 u112 112),(R Z7720 u116 116),(R u65 Z440 65)⟩,⟨Z1343,Z5706,Z1343,Z1343⟩,⟨Z2300,(R Z6523 u116 116),Z2300,Z2300⟩,⟨Z3213,(R Z7115 u116 116),Z3213,Z3213⟩⟩,⟨⟨Z703,(R Z4935 u76 76),Z703,Z703⟩,⟨(R u26 Z1507 26),(R Z6034 u82 82),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2535 113),(R Z6683 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,(R Z7215 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z952,Z5165,Z952,Z952⟩,⟨(R Z1892 u38 38),(R Z6172 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2796 102),(R Z6834 u44 44),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3724,Z7352,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4176 u112 112),(R Z7563 u88 88),(R u1 Z201 1)⟩,⟨(R Z1176 u88 88),(R Z5401 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2163,(R (R Z6391 u88 88) u116 116),Z2163,Z2163⟩,⟨(R Z3092 u44 44),(R Z7041 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4632,Z7744,(R (R Z506 u76 76) u90 90)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5846,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2349,Z6556,Z2349,Z2349⟩,⟨Z3229,Z7136,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z730 15),(R Z4989 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z6071,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2572 113),(R Z6714 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3495,(R Z7237 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z979,Z5191,Z979,Z979⟩,⟨(R u102 Z1958 102),(R Z6199 u82 82),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2859,Z6890,Z2859,Z2859⟩,⟨Z3767,Z7423,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R Z7481 u44 44),(R u65 Z24 65)⟩,⟨Z1025,(R Z5288 u112 112),Z1025,Z1025⟩,⟨(R Z2024 u104 104),(R Z6231 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2947 113),(R Z6932 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4288 u86 86),Z7646,(R u72 Z284 72)⟩,⟨(R Z1282 u90 90),Z5487,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2184,(R Z6439 u116 116),Z2184,Z2184⟩,⟨(R u63 Z3128 63),Z7081,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4700,Z7804,(R Z589 u44 44)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5956,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u102 Z2391 102),(R Z6592 u116 116),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3261 127),(R Z7176 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5053 u76 76) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6122,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R (R Z6761 u82 82) u116 116),Z2700,Z2700⟩,⟨Z3614,(R Z7264 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4058 u76 76) u86 86),(R Z7511 u88 88),(R u1 Z43 1)⟩,⟨Z1080,(R Z5319 u86 86),Z1080,Z1080⟩,⟨Z2107,Z6290,Z2107,Z2107⟩,⟨Z3002,(R (R Z6956 u88 88) u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u72 Z390 72),Z4340,Z7688,(R u72 Z390 72)⟩,⟨(R u26 Z1300 26),Z5635,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2237,(R Z6483 u116 116),Z2237,Z2237⟩,⟨Z3195,Z7098,Z3195,Z3195⟩⟩,⟨⟨Z671,(R Z4914 u76 76),Z671,Z671⟩,⟨Z1494,(R Z6012 u44 44),Z1494,Z1494⟩,⟨(R u49 Z2518 49),Z6627,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),(R Z7201 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u26 Z875 26),(R Z5083 u86 86),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1815 u100 100),(R Z6152 u44 44),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2768,(R (R Z6801 u44 44) u88 88),Z2768,Z2768⟩,⟨Z3690,Z7296,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4120 u76 76),(R Z7535 u88 88),(R u65 Z127 65)⟩,⟨Z1096,(R Z5362 u86 86),Z1096,Z1096⟩,⟨Z2135,Z6348,Z2135,Z2135⟩,⟨(R u127 Z3045 127),Z7007,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4484,(R Z7726 u44 44),(R u65 Z449 65)⟩,⟨Z1369,(R Z5824 u112 112),Z1369,Z1369⟩,⟨Z2326,Z6534,Z2326,Z2326⟩,⟨Z3217,Z7119,Z3217,Z3217⟩⟩,⟨⟨Z710,(R (R Z4945 u76 76) u86 86),Z710,Z710⟩,⟨(R u32 (R u26 Z1511 26) 32),Z6042,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u113 Z2540 113),(R Z6691 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3433,(R (R Z7222 u44 44) u82 82),Z3433,Z3433⟩⟩,⟨⟨Z965,Z5173,Z965,Z965⟩,⟨Z1897,(R (R Z6180 u82 82) u88 88),Z1897,Z1897⟩,⟨(R u63 Z2815 63),Z6839,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3742,(R Z7399 u88 88),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4189 u86 86),(R Z7573 u44 44),(R u65 Z226 65)⟩,⟨(R u32 Z1184 32),(R Z5405 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2167,(R Z6396 u88 88),Z2167,Z2167⟩,⟨(R Z3097 u44 44),(R Z7045 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z510 u90 90),Z4644,(R Z7756 u116 116),(R Z510 u90 90)⟩,⟨(R u32 Z1400 32),Z5851,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2355,Z6562,Z2355,Z2355⟩,⟨(R u63 Z3239 63),(R Z7147 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5032 u76 76) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z6083 u44 44),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨Z2594,(R Z6731 u82 82),Z2594,Z2594⟩,⟨Z3517,(R Z7242 u82 82),Z3517,Z3517⟩⟩,⟨⟨Z983,(R Z5200 u86 86),Z983,Z983⟩,⟨(R u102 Z1968 102),(R Z6210 u82 82),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u40 Z2875 40),Z6899,(R u40 Z2875 40),(R u40 Z2875 40)⟩,⟨Z3793,Z7436,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,Z7443,(R u1 Z6 1)⟩,⟨Z988,(R Z5207 u86 86),Z988,Z988⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z6216 u44 44) u82 82),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6905 u82 82),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z238 65),Z4228,(R Z7592 u44 44),(R u65 Z238 65)⟩,⟨(R u32 Z1197 32),(R (R Z5413 u86 86) u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2173,Z6406,Z2173,Z2173⟩,⟨Z3110,(R Z7051 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z519 15),(R Z4660 u112 112),Z7765,(R u15 Z519 15)⟩,⟨(R u32 (R u26 Z1406 26) 32),(R Z5863 u112 112),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨Z2367,Z6570,Z2367,Z2367⟩,⟨(R u127 Z3250 127),(R Z7163 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5038 u76 76) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z6095,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u113 Z2633 113),(R Z6745 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3551,(R Z7247 u82 82),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R Z7499 u88 88),(R u65 Z29 65)⟩,⟨Z1048,Z5297,Z1048,Z1048⟩,⟨(R u40 (R u36 Z2035 36) 40),Z6246,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u113 Z2958 113),Z6938,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4300 u86 86) u112 112),(R Z7657 u116 116),(R u15 Z320 15)⟩,⟨(R u26 Z1289 26),Z5496,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2189,Z6452,Z2189,Z2189⟩,⟨(R u127 Z3154 127),(R Z7086 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4712 u112 112),(R Z7836 u44 44),(R u15 Z622 15)⟩,⟨(R Z1470 u31 31),(R Z5964 u82 82),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2401,Z6599,Z2401,Z2401⟩,⟨(R u63 Z3266 63),(R Z7186 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5066,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u102 Z1756 102),Z6130,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2731 113),(R Z6779 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3620,(R Z7282 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4092 u76 76),(R (R Z7519 u88 88) u116 116),(R u65 Z65 65)⟩,⟨Z1085,(R Z5326 u86 86),Z1085,Z1085⟩,⟨Z2113,Z6310,Z2113,Z2113⟩,⟨(R Z3013 u90 90),Z6980,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),(R Z4356 u112 112),Z7696,(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨(R u26 Z1305 26),(R Z5649 u112 112),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R (R Z2289 u100 100) u112 112),Z6494,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3200,Z7107,Z3200,Z3200⟩⟩,⟨⟨Z690,(R Z4922 u76 76),Z690,Z690⟩,⟨Z1500,(R Z6020 u116 116),Z1500,Z1500⟩,⟨(R u113 Z2528 113),(R Z6664 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3321,(R (R Z7206 u82 82) u88 88),Z3321,Z3321⟩⟩,⟨⟨Z922,Z5094,Z922,Z922⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z6160 u116 116),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R Z2778 u38 38),Z6819,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3701,(R Z7319 u88 88),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4142,(R Z7556 u88 88),(R u36 Z150 36)⟩,⟨(R Z1153 u31 31),(R Z5394 u86 86),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2144,(R Z6363 u88 88),Z2144,Z2144⟩,⟨(R u127 Z3057 127),(R (R Z7028 u44 44) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4500 u112 112),Z7735,(R u26 Z471 26)⟩,⟨Z1381,(R Z5834 u112 112),Z1381,Z1381⟩,⟨Z2340,Z6540,Z2340,Z2340⟩,⟨Z3222,Z7126,Z3222,Z3222⟩⟩,⟨⟨Z717,(R (R Z4950 u76 76) u86 86),Z717,Z717⟩,⟨(R u32 Z1516 32),Z6056,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2545 49),(R Z6703 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3456,(R Z7228 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z971,(R Z5179 u112 112),Z971,Z971⟩,⟨(R u102 Z1906 102),(R Z6188 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2841 127),(R Z6853 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3758,(R (R Z7406 u44 44) u88 88),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3848,Z7451,(R u1 Z15 1)⟩,⟨Z1004,Z5219,Z1004,Z1004⟩,⟨Z1977,(R (R Z6222 u82 82) u116 116),Z1977,Z1977⟩,⟨Z2912,(R Z6909 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4254 u86 86),(R Z7626 u44 44),(R (R Z269 u8 8) u38 38)⟩,⟨(R u26 Z1236 26),(R Z5417 u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2177,Z6414,Z2177,Z2177⟩,⟨(R Z3119 u116 116),Z7067,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z555 79),Z4676,Z7770,(R u79 Z555 79)⟩,⟨(R u32 Z1412 32),(R Z5869 u112 112),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2373 u38 38),Z6580,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3254 127),(R Z7167 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5043 u76 76) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z6102 u82 82),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R Z2645 u116 116),(R (R Z6750 u82 82) u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3572,(R Z7253 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R Z7503 u88 88),(R u65 Z34 65)⟩,⟨(R Z1071 u86 86),(R Z5307 u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 (R (R Z2054 u8 8) u38 38) 40),Z6256,(R u40 (R (R Z2054 u8 8) u38 38) 40),(R u40 (R (R Z2054 u8 8) u38 38) 40)⟩,⟨(R u26 Z2978 26),(R Z6946 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R Z4304 u86 86),(R (R Z7679 u44 44) u116 116),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u26 Z1293 26),(R Z5504 u112 112),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2217,Z6459,Z2217,Z2217⟩,⟨(R u127 Z3165 127),(R Z7091 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4724,(R Z7845 u44 44),(R u79 Z647 79)⟩,⟨Z1480,Z5991,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6611 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3270 63),(R Z7191 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5072,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1782,Z6136,Z1782,Z1782⟩,⟨(R u113 Z2739 113),Z6785,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3641,(R (R Z7286 u44 44) u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4104 u76 76),(R Z7525 u88 88),(R u1 Z91 1)⟩,⟨Z1089,(R Z5349 u86 86),Z1089,Z1089⟩,⟨Z2121,(R Z6331 u44 44),Z2121,Z2121⟩,⟨(R Z3017 u90 90),(R Z6987 u44 44),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u1 Z426 1),Z4440,Z7704,(R u1 Z426 1)⟩,⟨(R u26 Z1310 26),(R Z5689 u112 112),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6514 u44 44),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3210,Z7112,Z3210,Z3210⟩⟩,⟨⟨Z694,(R Z4932 u76 76),Z694,Z694⟩,⟨(R u32 Z1504 32),Z6028,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2532 113),(R (R Z6679 u44 44) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3327,(R (R (R Z7212 u82 82) u88 88) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z949,(R Z5134 u112 112),Z949,Z949⟩,⟨(R u40 (R u36 Z1831 36) 40),Z6167,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨Z2790,Z6829,Z2790,Z2790⟩,⟨Z3718,(R Z7338 u44 44),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4170,(R (R Z7560 u44 44) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1168,(R Z5398 u86 86),Z1168,Z1168⟩,⟨Z2154,(R (R Z6384 u44 44) u88 88),Z2154,Z2154⟩,⟨Z3071,(R Z7038 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z481,Z4512,Z7739,Z481⟩,⟨Z1392,Z5840,Z1392,Z1392⟩,⟨Z2345,(R Z6551 u44 44),Z2345,Z2345⟩,⟨Z3226,(R Z7132 u44 44),Z3226,Z3226⟩⟩,⟨⟨Z722,(R Z4963 u76 76),Z722,Z722⟩,⟨Z1520,Z6064,Z1520,Z1520⟩,⟨(R u49 Z2549 49),(R Z6708 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3488,(R Z7234 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z975,Z5186,Z975,Z975⟩,⟨(R u102 Z1955 102),(R Z6195 u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2850 127),(R Z6884 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3763,Z7412,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R Z7465 u116 116),(R u65 Z21 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5244,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1989,(R Z6227 u82 82),Z1989,Z1989⟩,⟨(R u113 Z2940 113),(R (R Z6914 u82 82) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),(R Z4282 u86 86),(R Z7640 u116 116),(R (R Z273 u8 8) u38 38)⟩,⟨Z1274,(R Z5484 u112 112),Z1274,Z1274⟩,⟨Z2181,(R Z6432 u44 44),Z2181,Z2181⟩,⟨(R Z3123 u116 116),Z7074,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z579,Z4692,(R Z7787 u44 44),Z579⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5915,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u102 Z2382 102),Z6588,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3258 127),(R Z7171 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5050 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6114 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u36 Z2666 36),(R Z6754 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3589,(R (R Z7260 u44 44) u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R Z7508 u88 88),(R u1 Z40 1)⟩,⟨Z1077,Z5311,Z1077,Z1077⟩,⟨Z2096,(R Z6276 u44 44),Z2096,Z2096⟩,⟨Z2992,(R Z6951 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z344 79),(R Z4312 u86 86),(R Z7685 u116 116),(R u79 Z344 79)⟩,⟨(R u26 Z1297 26),(R Z5594 u112 112),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2229,(R Z6474 u44 44),Z2229,Z2229⟩,⟨Z3182,Z7095,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z658 79),(R Z4904 u76 76),(R Z7852 u116 116),(R u79 Z658 79)⟩,⟨Z1491,Z5999,Z1491,Z1491⟩,⟨(R Z2477 u44 44),(R Z6619 u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7197 u44 44) u82 82),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5080 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1812 u100 100),Z6148,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2750,(R Z6795 u88 88),Z2750,Z2750⟩,⟨Z3666,(R (R Z7290 u82 82) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4117 u76 76),(R Z7529 u88 88),(R u65 Z117 65)⟩,⟨Z1093,(R (R Z5359 u86 86) u112 112),Z1093,Z1093⟩,⟨Z2131,(R Z6340 u116 116),Z2131,Z2131⟩,⟨(R u63 Z3024 63),(R Z6996 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4460,(R Z7723 u44 44),(R u65 Z441 65)⟩,⟨Z1355,Z5818,Z1355,Z1355⟩,⟨Z2312,(R Z6524 u116 116),Z2312,Z2312⟩,⟨Z3214,Z7116,Z3214,Z3214⟩⟩,⟨⟨Z704,(R (R Z4937 u76 76) u86 86),Z704,Z704⟩,⟨Z1508,(R Z6036 u82 82),Z1508,Z1508⟩,⟨(R u113 Z2536 113),(R Z6686 u44 44),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3380,(R Z7216 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z960,Z5167,Z960,Z960⟩,⟨(R Z1893 u38 38),(R Z6174 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2801 u86 86),(R Z6836 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3733,(R Z7359 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4184,(R (R Z7564 u88 88) u116 116),(R u1 Z213 1)⟩,⟨(R Z1177 u88 88),(R Z5402 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2164,(R (R Z6392 u88 88) u116 116),Z2164,Z2164⟩,⟨Z3093,(R Z7042 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R Z507 u76 76),(R Z4634 u112 112),Z7747,(R Z507 u76 76)⟩,⟨(R u26 Z1397 26),(R Z5847 u112 112),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2351,(R Z6558 u116 116),Z2351,Z2351⟩,⟨(R u63 Z3233 63),Z7139,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4998 u76 76) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6079,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2573 113),Z6716,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3496,(R Z7238 u82 82),Z3496,Z3496⟩⟩,⟨⟨Z980,(R Z5193 u86 86),Z980,Z980⟩,⟨(R u102 Z1959 102),(R Z6200 u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2866,Z6893,Z2866,Z2866⟩,⟨Z3769,(R Z7429 u44 44),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R Z7486 u116 116),(R u65 Z25 65)⟩,⟨Z1026,Z5289,Z1026,Z1026⟩,⟨(R Z2025 u104 104),(R Z6232 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2952 113),Z6934,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),(R Z4292 u86 86),(R Z7647 u44 44),(R u102 (R u72 Z286 72) 102)⟩,⟨(R Z1283 u90 90),Z5489,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2185,(R Z6440 u116 116),Z2185,Z2185⟩,⟨(R u63 Z3140 63),(R Z7082 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4704,Z7807,(R Z590 u44 44)⟩,⟨Z1447,Z5958,Z1447,Z1447⟩,⟨(R u102 Z2392 102),Z6594,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3262 127),(R Z7177 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z758,(R Z5054 u76 76),Z758,Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6123,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6762 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3615,(R Z7270 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4060 u76 76) u86 86),(R Z7512 u88 88),(R u1 Z44 1)⟩,⟨Z1081,(R Z5320 u86 86),Z1081,Z1081⟩,⟨Z2108,Z6292,Z2108,Z2108⟩,⟨Z3003,(R Z6957 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4344,Z7691,(R (R u72 Z400 72) u88 88)⟩,⟨(R u26 Z1301 26),(R Z5639 u112 112),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2238,(R Z6484 u116 116),Z2238,Z2238⟩,⟨Z3196,(R Z7102 u44 44),Z3196,Z3196⟩⟩,⟨⟨Z678,(R Z4916 u76 76),Z678,Z678⟩,⟨Z1495,Z6015,Z1495,Z1495⟩,⟨(R u49 Z2524 49),(R Z6655 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7202 u82 82) u88 88),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u26 Z881 26),(R (R Z5084 u86 86) u112 112),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1817,Z6154,Z1817,Z1817⟩,⟨(R Z2774 u38 38),(R (R Z6803 u88 88) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3692,(R Z7308 u88 88),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4126 u86 86),(R (R Z7536 u88 88) u116 116),(R u65 Z128 65)⟩,⟨Z1129,(R Z5390 u86 86),Z1129,Z1129⟩,⟨Z2136,(R Z6352 u88 88),Z2136,Z2136⟩,⟨(R u127 Z3049 127),(R Z7011 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4488,Z7728,(R u65 Z450 65)⟩,⟨Z1370,Z5825,Z1370,Z1370⟩,⟨Z2327,Z6535,Z2327,Z2327⟩,⟨Z3218,Z7120,Z3218,Z3218⟩⟩,⟨⟨Z711,(R (R Z4946 u76 76) u86 86),Z711,Z711⟩,⟨(R u32 (R u26 Z1512 26) 32),Z6043,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨Z2541,(R Z6692 u116 116),Z2541,Z2541⟩,⟨Z3434,(R (R Z7224 u82 82) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z966,(R Z5174 u112 112),Z966,Z966⟩,⟨(R u102 Z1899 102),(R Z6182 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2826 63),(R Z6843 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3743,(R Z7400 u88 88),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4190 u86 86),Z7577,(R u65 Z227 65)⟩,⟨Z1186,(R (R Z5408 u86 86) u112 112),Z1186,Z1186⟩,⟨Z2168,(R Z6399 u88 88),Z2168,Z2168⟩,⟨Z3100,(R Z7047 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4648,Z7758,(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 Z1401 32),(R Z5853 u112 112),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2358,Z6563,Z2358,Z2358⟩,⟨(R u63 Z3242 63),Z7151,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5033 u76 76),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6084 u44 44),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),Z6735,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3524,(R (R Z7243 u44 44) u82 82),Z3524,Z3524⟩⟩,⟨⟨Z984,(R Z5201 u86 86),Z984,Z984⟩,⟨(R u102 Z1969 102),(R Z6211 u82 82),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u40 Z2878 40),Z6900,(R u40 Z2878 40),(R u40 Z2878 40)⟩,⟨Z3794,(R Z7439 u44 44),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3817,Z7444,(R u1 Z7 1)⟩,⟨Z989,Z5214,Z989,Z989⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6218 u82 82),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6906 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4238 u112 112),Z7596,(R u65 Z239 65)⟩,⟨(R u32 Z1200 32),(R (R Z5414 u86 86) u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2174,Z6408,Z2174,Z2174⟩,⟨Z3113,(R Z7052 u82 82),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z531 15),Z4664,(R Z7766 u116 116),(R u15 Z531 15)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R Z5864 u112 112),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R Z2369 u38 38),Z6571,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3251 127),(R (R Z7164 u44 44) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5039 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z6098,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u113 Z2634 113),Z6747,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3559,(R Z7248 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R Z7500 u88 88),(R u65 Z30 65)⟩,⟨Z1063,(R Z5303 u112 112),Z1063,Z1063⟩,⟨(R u40 (R u36 Z2036 36) 40),Z6248,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨Z2961,(R Z6941 u44 44),Z2961,Z2961⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4301 u86 86),(R Z7662 u44 44),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u26 Z1290 26),(R Z5499 u112 112),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2204,Z6454,Z2204,Z2204⟩,⟨(R u127 Z3162 127),(R Z7087 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4716 u112 112),(R Z7841 u116 116),(R u15 Z634 15)⟩,⟨(R Z1471 u31 31),Z5968,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6600,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7187 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z765 15),Z5068,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1757 102),Z6131,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2732 113),Z6782,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3632,(R (R Z7283 u44 44) u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4096 u76 76),(R Z7520 u88 88),(R u65 Z66 65)⟩,⟨Z1086,(R Z5344 u86 86),Z1086,Z1086⟩,⟨Z2115,Z6311,Z2115,Z2115⟩,⟨(R Z3014 u90 90),Z6981,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),Z4358,(R Z7700 u44 44),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨(R u26 Z1306 26),Z5650,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6495,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3201,Z7108,Z3201,Z3201⟩⟩,⟨⟨Z691,(R Z4924 u76 76),Z691,Z691⟩,⟨(R u32 (R u26 Z1501 26) 32),Z6023,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u113 Z2529 113),Z6667,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3322,(R (R Z7207 u82 82) u88 88),Z3322,Z3322⟩⟩,⟨⟨Z940,(R Z5098 u112 112),Z940,Z940⟩,⟨(R u40 (R u36 Z1825 36) 40),Z6162,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R Z2779 u38 38),(R Z6824 u44 44),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3703,Z7321,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4160,(R (R Z7557 u44 44) u88 88),(R u36 Z161 36)⟩,⟨(R Z1154 u31 31),(R Z5395 u86 86),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2145,(R Z6366 u88 88),Z2145,Z2145⟩,⟨(R u127 Z3061 127),(R Z7029 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z472,Z4502,(R Z7736 u44 44),Z472⟩,⟨Z1382,Z5835,Z1382,Z1382⟩,⟨Z2342,Z6546,Z2342,Z2342⟩,⟨Z3223,Z7127,Z3223,Z3223⟩⟩,⟨⟨Z718,(R (R Z4951 u76 76) u86 86),Z718,Z718⟩,⟨(R u26 Z1517 26),Z6060,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2546 49),(R Z6704 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,(R Z7230 u82 82),Z3458,Z3458⟩⟩,⟨⟨Z972,(R Z5183 u112 112),Z972,Z972⟩,⟨Z1911,(R Z6190 u82 82),Z1911,Z1911⟩,⟨(R u127 Z2846 127),Z6854,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3759,(R Z7407 u88 88),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R Z7458 u116 116),(R u1 Z18 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5221,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u40 Z1978 40),(R (R Z6223 u82 82) u116 116),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2917 49),(R Z6911 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4262 u86 86),(R Z7631 u116 116),(R (R Z270 u8 8) u38 38)⟩,⟨Z1248,Z5440,Z1248,Z1248⟩,⟨Z2178,Z6416,Z2178,Z2178⟩,⟨Z3120,(R Z7068 u88 88),Z3120,Z3120⟩⟩,⟨⟨(R u79 Z556 79),(R Z4678 u112 112),Z7775,(R u79 Z556 79)⟩,⟨(R u32 Z1413 32),(R Z5870 u112 112),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u102 Z2379 102),(R Z6583 u44 44),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3255 127),Z7168,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z5044 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1659,(R Z6104 u82 82),Z1659,Z1659⟩,⟨(R u36 Z2655 36),(R Z6751 u82 82),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3575,(R (R Z7254 u82 82) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3882,(R Z7504 u88 88),Z35⟩,⟨(R Z1072 u86 86),(R Z5308 u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2083,Z6260,Z2083,Z2083⟩,⟨(R u26 Z2981 26),(R Z6947 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4306 u86 86),(R Z7680 u44 44),(R u79 Z340 79)⟩,⟨(R u26 Z1294 26),(R Z5505 u112 112),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2219,Z6460,Z2219,Z2219⟩,⟨(R u127 Z3166 127),(R (R Z7092 u88 88) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4728,(R (R Z7846 u44 44) u116 116),(R u79 Z648 79)⟩,⟨Z1481,Z5994,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6612 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7192 u82 82),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5073 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1783,Z6139,Z1783,Z1783⟩,⟨(R u113 Z2743 113),(R Z6790 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3661,(R (R Z7287 u82 82) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4106 u76 76) u112 112),(R (R Z7526 u44 44) u88 88),(R u1 Z104 1)⟩,⟨Z1090,(R Z5350 u86 86),Z1090,Z1090⟩,⟨Z2122,Z6335,Z2122,Z2122⟩,⟨Z3018,(R Z6989 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),Z4444,(R Z7707 u44 44),(R u65 Z434 65)⟩,⟨(R u26 Z1311 26),(R Z5694 u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6516 u44 44),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3211,(R Z7113 u44 44),Z3211,Z3211⟩⟩,⟨⟨Z695,(R (R Z4933 u76 76) u112 112),Z695,Z695⟩,⟨(R u26 Z1505 26),Z6030,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2533 113),(R (R Z6680 u44 44) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,(R (R Z7213 u82 82) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z950,Z5135,Z950,Z950⟩,⟨(R u36 Z1834 36),Z6168,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u102 Z2791 102),Z6830,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3719,(R Z7340 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z194,Z4172,(R (R Z7561 u88 88) u116 116),Z194⟩,⟨Z1171,(R (R Z5399 u86 86) u112 112),Z1171,Z1171⟩,⟨Z2155,(R Z6388 u88 88),Z2155,Z2155⟩,⟨Z3073,(R (R Z7039 u82 82) u88 88),Z3073,Z3073⟩⟩,⟨⟨Z492,Z4624,Z7740,Z492⟩,⟨Z1393,(R Z5843 u112 112),Z1393,Z1393⟩,⟨Z2347,(R Z6552 u44 44),Z2347,Z2347⟩,⟨Z3227,Z7133,Z3227,Z3227⟩⟩,⟨⟨Z723,(R Z4984 u76 76),Z723,Z723⟩,⟨Z1536,Z6067,Z1536,Z1536⟩,⟨(R u49 Z2550 49),Z6711,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3489,(R (R Z7235 u82 82) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z976,(R Z5187 u112 112),Z976,Z976⟩,⟨(R u102 Z1956 102),(R Z6196 u82 82),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2852 127),(R Z6887 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3764,Z7415,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,Z7467,(R u65 Z22 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5245,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2015,(R Z6228 u82 82),Z2015,Z2015⟩,⟨(R u113 Z2943 113),(R Z6915 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4284 u86 86),Z7642,(R u72 Z275 72)⟩,⟨Z1277,Z5485,Z1277,Z1277⟩,⟨Z2182,Z6434,Z2182,Z2182⟩,⟨Z3124,Z7078,Z3124,Z3124⟩⟩,⟨⟨Z586,(R Z4694 u112 112),(R (R Z7788 u44 44) u116 116),Z586⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5943 u116 116),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u102 Z2383 102),(R Z6590 u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3259 127),Z7172,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5051 u76 76) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6118,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u36 Z2667 36),(R Z6755 u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3595,(R (R Z7262 u82 82) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4050 u76 76),(R (R Z7509 u88 88) u116 116),(R u1 Z41 1)⟩,⟨Z1078,(R Z5314 u86 86),Z1078,Z1078⟩,⟨Z2104,(R Z6282 u116 116),Z2104,Z2104⟩,⟨Z2994,(R (R Z6954 u44 44) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z346 79),Z4322,(R Z7686 u116 116),(R u79 Z346 79)⟩,⟨(R u26 Z1298 26),(R Z5628 u112 112),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2230,(R Z6476 u44 44),Z2230,Z2230⟩,⟨Z3187,Z7096,Z3187,Z3187⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4905 u76 76) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1492,Z6007,Z1492,Z1492⟩,⟨(R u49 Z2510 49),(R Z6620 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3291 127),(R (R Z7199 u82 82) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5081 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1813 u100 100),(R Z6150 u44 44),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2753,(R Z6796 u88 88),Z2753,Z2753⟩,⟨Z3668,(R (R Z7291 u82 82) u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4118 u76 76),(R Z7530 u88 88),(R u65 Z118 65)⟩,⟨Z1094,(R Z5360 u86 86),Z1094,Z1094⟩,⟨Z2133,Z6342,Z2133,Z2133⟩,⟨(R u63 Z3025 63),Z6999,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4466,(R (R Z7724 u44 44) u116 116),(R u65 Z446 65)⟩,⟨(R Z1364 u31 31),(R Z5819 u112 112),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2318,Z6527,Z2318,Z2318⟩,⟨Z3215,Z7117,Z3215,Z3215⟩⟩,⟨⟨Z705,(R (R Z4939 u76 76) u86 86),Z705,Z705⟩,⟨Z1509,Z6038,Z1509,Z1509⟩,⟨(R u113 Z2537 113),(R Z6687 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,(R Z7217 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z961,(R Z5168 u112 112),Z961,Z961⟩,⟨(R Z1894 u38 38),(R Z6176 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2806,Z6837,Z2806,Z2806⟩,⟨Z3735,(R Z7367 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4186,(R (R Z7565 u88 88) u116 116),(R u65 Z221 65)⟩,⟨(R Z1179 u88 88),(R Z5403 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2165,(R Z6394 u88 88),Z2165,Z2165⟩,⟨(R Z3094 u44 44),(R Z7043 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4636 u112 112),(R Z7754 u44 44),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1398 26),(R Z5849 u112 112),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2352,(R Z6559 u116 116),Z2352,Z2352⟩,⟨(R u63 Z3235 63),(R Z7140 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z5030 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6080,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2575 113),(R Z6726 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3498,(R Z7239 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z981,(R Z5195 u86 86),Z981,Z981⟩,⟨(R u102 Z1960 102),(R Z6202 u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u40 Z2871 40),(R Z6896 u44 44),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3771,Z7432,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,Z7488,(R u65 Z26 65)⟩,⟨Z1037,Z5293,Z1037,Z1037⟩,⟨(R Z2027 u104 104),Z6234,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2953 113),Z6935,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),(R Z4294 u86 86),(R Z7649 u116 116),(R u102 (R u72 Z288 72) 102)⟩,⟨(R Z1285 u90 90),(R Z5490 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2186,Z6442,Z2186,Z2186⟩,⟨(R u127 Z3151 127),(R Z7083 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4706,(R Z7811 u44 44),(R Z591 u44 44)⟩,⟨Z1452,Z5959,Z1452,Z1452⟩,⟨Z2393,Z6595,Z2393,Z2393⟩,⟨(R u127 Z3263 127),(R Z7178 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z5057 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1712,Z6124,Z1712,Z1712⟩,⟨(R u49 Z2707 49),(R Z6763 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3616,(R Z7271 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4062 u76 76),(R Z7513 u88 88),(R u1 Z45 1)⟩,⟨Z1082,(R (R Z5323 u86 86) u112 112),Z1082,Z1082⟩,⟨Z2109,(R Z6294 u88 88),Z2109,Z2109⟩,⟨Z3005,Z6970,Z3005,Z3005⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z4350,(R Z7692 u44 44),(R (R u72 Z401 72) u104 104)⟩,⟨(R u26 Z1302 26),Z5640,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2240,Z6488,Z2240,Z2240⟩,⟨Z3197,(R Z7104 u116 116),Z3197,Z3197⟩⟩,⟨⟨Z684,(R (R Z4917 u76 76) u112 112),Z684,Z684⟩,⟨Z1496,Z6016,Z1496,Z1496⟩,⟨(R u113 Z2525 113),(R Z6656 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,(R (R Z7203 u82 82) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u26 Z882 26),(R Z5085 u86 86),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z6155,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨Z2775,(R Z6804 u88 88),Z2775,Z2775⟩,⟨Z3694,(R Z7309 u88 88),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4128 u86 86),(R Z7537 u88 88),(R u65 Z129 65)⟩,⟨Z1130,(R Z5391 u86 86),Z1130,Z1130⟩,⟨Z2141,(R Z6359 u88 88),Z2141,Z2141⟩,⟨(R u127 Z3050 127),Z7015,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4494,Z7729,(R u65 Z452 65)⟩,⟨Z1371,(R Z5828 u112 112),Z1371,Z1371⟩,⟨Z2328,Z6536,Z2328,Z2328⟩,⟨Z3219,(R Z7123 u44 44),Z3219,Z3219⟩⟩,⟨⟨Z714,(R (R Z4947 u76 76) u86 86),Z714,Z714⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z6046 u88 88),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u49 Z2542 49),Z6695,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3437,(R Z7225 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z967,Z5175,Z967,Z967⟩,⟨(R u102 Z1900 102),(R Z6184 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2834 127),(R Z6845 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3745,(R Z7401 u88 88),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4191 u86 86),Z7578,(R u65 Z232 65)⟩,⟨(R u32 Z1187 32),(R Z5409 u86 86),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2170,(R Z6400 u88 88),Z2170,Z2170⟩,⟨Z3101,(R (R Z7048 u44 44) u82 82),Z3101,Z3101⟩⟩,⟨⟨Z512,Z4652,(R Z7759 u44 44),Z512⟩,⟨Z1402,(R Z5857 u112 112),Z1402,Z1402⟩,⟨Z2360,Z6566,Z2360,Z2360⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7158 u44 44),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5034 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6088,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),Z6736,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,(R Z7244 u82 82),Z3536,Z3536⟩⟩,⟨⟨Z985,(R (R Z5204 u86 86) u112 112),Z985,Z985⟩,⟨(R u102 Z1970 102),(R Z6212 u82 82),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u40 Z2879 40),(R Z6901 u82 82),(R u40 Z2879 40),(R u40 Z2879 40)⟩,⟨Z3800,Z7440,Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3823,Z7445,(R u1 Z8 1)⟩,⟨Z990,Z5215,Z990,Z990⟩,⟨(R u102 Z1975 102),(R Z6219 u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6907 u82 82),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z244,Z4242,Z7604,Z244⟩,⟨(R Z1205 u8 8),(R Z5415 u86 86),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2175,Z6410,Z2175,Z2175⟩,⟨Z3116,(R Z7054 u88 88),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z550 79),Z4668,(R Z7767 u116 116),(R u79 Z550 79)⟩,⟨(R u26 Z1410 26),(R Z5865 u112 112),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2370 u38 38),Z6572,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3252 127),(R Z7165 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5040 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6099,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2635 113),(R Z6748 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3564,(R Z7251 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R Z7501 u88 88),(R u65 Z31 65)⟩,⟨Z1064,Z5304,Z1064,Z1064⟩,⟨(R u40 Z2038 40),Z6250,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2965,(R Z6943 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z4302 u86 86),Z7677,(R u79 (R u72 Z331 72) 79)⟩,⟨(R u26 Z1291 26),Z5500,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2212 u44 44),Z6455,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3163 127),(R Z7089 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4718 u112 112),(R (R Z7843 u44 44) u116 116),(R u79 Z645 79)⟩,⟨Z1478,Z5984,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6607,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7188 u82 82) u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5069 u112 112),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1762 u100 100),Z6132,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2733 113),Z6783,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3637,(R (R (R Z7284 u44 44) u82 82) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4098 u76 76),(R Z7521 u88 88),(R u65 Z68 65)⟩,⟨Z1087,(R Z5345 u86 86),Z1087,Z1087⟩,⟨Z2116,Z6312,Z2116,Z2116⟩,⟨(R Z3015 u90 90),Z6982,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z406,Z4360,(R Z7702 u116 116),Z406⟩,⟨(R u26 Z1307 26),(R Z5683 u112 112),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6498,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3208,Z7109,Z3208,Z3208⟩⟩,⟨⟨Z692,(R Z4929 u76 76),Z692,Z692⟩,⟨(R u32 Z1502 32),Z6026,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2530 113),Z6671,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R (R (R Z7210 u44 44) u82 82) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z941,Z5099,Z941,Z941⟩,⟨(R u36 Z1828 36),Z6163,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u102 Z2782 102),(R Z6826 u116 116),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3706,Z7331,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4164,(R (R (R Z7558 u44 44) u88 88) u116 116),(R u72 Z173 72)⟩,⟨(R Z1155 u31 31),(R Z5396 u86 86),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2146,(R Z6368 u88 88),Z2146,Z2146⟩,⟨(R u127 Z3062 127),Z7032,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4508,Z7737,(R u26 Z475 26)⟩,⟨Z1389,Z5836,Z1389,Z1389⟩,⟨Z2343,Z6547,Z2343,Z2343⟩,⟨Z3224,Z7128,Z3224,Z3224⟩⟩,⟨⟨Z719,(R Z4958 u76 76),Z719,Z719⟩,⟨(R u26 Z1518 26),Z6062,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2547 49),(R Z6706 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,(R Z7232 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z973,Z5184,Z973,Z973⟩,⟨Z1913,(R Z6192 u82 82),Z1913,Z1913⟩,⟨(R u127 Z2847 127),(R (R Z6875 u44 44) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3760,(R (R Z7408 u88 88) u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,Z7459,(R u65 Z19 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5239,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u40 Z1980 40),(R (R Z6224 u82 82) u116 116),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u49 Z2920 49),(R (R Z6912 u44 44) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4264 u86 86),Z7632,(R (R Z271 u8 8) u38 38)⟩,⟨Z1261,(R Z5450 u112 112),Z1261,Z1261⟩,⟨Z2179,(R Z6430 u44 44),Z2179,Z2179⟩,⟨(R Z3121 u116 116),Z7070,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4680 u112 112),(R Z7782 u44 44),(R u79 Z557 79)⟩,⟨Z1429,Z5883,Z1429,Z1429⟩,⟨Z2380,(R Z6584 u44 44),Z2380,Z2380⟩,⟨(R u127 Z3256 127),Z7169,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5047 u76 76) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6106,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2664 36),(R Z6752 u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3578,(R Z7255 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R Z7506 u88 88),(R u1 Z37 1)⟩,⟨(R Z1074 u86 86),(R Z5309 u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2084,Z6262,Z2084,Z2084⟩,⟨(R u26 Z2984 26),(R Z6948 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4308 u86 86),(R Z7681 u44 44),(R u79 Z341 79)⟩,⟨(R u26 Z1295 26),Z5506,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2223,Z6464,Z2223,Z2223⟩,⟨Z3175,(R Z7093 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),Z4730,(R (R Z7847 u44 44) u116 116),(R u79 Z656 79)⟩,⟨Z1482,Z5995,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6615,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),(R Z7193 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5075 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1808,Z6146,Z1808,Z1808⟩,⟨(R u113 Z2744 113),Z6791,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3663,(R Z7288 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4108 u76 76) u112 112),(R Z7527 u88 88),(R u65 Z115 65)⟩,⟨Z1091,(R Z5351 u86 86),Z1091,Z1091⟩,⟨Z2125,Z6336,Z2125,Z2125⟩,⟨(R u63 Z3019 63),Z6990,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4452,(R Z7718 u44 44),(R u65 Z437 65)⟩,⟨(R u26 Z1314 26),(R Z5702 u112 112),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2295,(R Z6522 u116 116),Z2295,Z2295⟩,⟨Z3212,Z7114,Z3212,Z3212⟩⟩,⟨⟨Z702,(R Z4934 u76 76),Z702,Z702⟩,⟨(R u26 Z1506 26),Z6031,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2534 113),(R Z6682 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,(R (R Z7214 u82 82) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z951,Z5137,Z951,Z951⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z6170 u82 82),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u102 Z2793 102),Z6833,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3722,Z7351,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4174 u112 112),(R Z7562 u88 88),(R u1 Z200 1)⟩,⟨Z1174,(R Z5400 u86 86),Z1174,Z1174⟩,⟨Z2156,(R (R Z6390 u88 88) u116 116),Z2156,Z2156⟩,⟨Z3086,(R Z7040 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z503,Z4628,(R Z7743 u44 44),Z503⟩,⟨Z1394,Z5844,Z1394,Z1394⟩,⟨Z2348,Z6555,Z2348,Z2348⟩,⟨Z3228,(R Z7134 u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z727 15),(R Z4988 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z6068,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2551 49),Z6712,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3491,(R Z7236 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z977,(R Z5189 u112 112),Z977,Z977⟩,⟨(R u102 Z1957 102),(R Z6198 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2855,Z6889,Z2855,Z2855⟩,⟨Z3765,Z7422,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R Z7479 u44 44),(R u65 Z23 65)⟩,⟨Z1023,(R Z5254 u112 112),Z1023,Z1023⟩,⟨Z2016,(R Z6230 u82 82),Z2016,Z2016⟩,⟨(R u113 Z2946 113),(R Z6916 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),(R Z4286 u86 86),Z7643,(R u102 (R u72 Z277 72) 102)⟩,⟨Z1280,Z5486,Z1280,Z1280⟩,⟨Z2183,(R Z6438 u116 116),Z2183,Z2183⟩,⟨(R u63 Z3127 63),Z7080,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4696 u112 112),(R Z7794 u116 116),(R Z588 u44 44)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5955,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2384,(R Z6591 u116 116),Z2384,Z2384⟩,⟨(R u127 Z3260 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5052 u76 76) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6120,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2669,(R (R Z6759 u44 44) u82 82),Z2669,Z2669⟩,⟨Z3613,(R Z7263 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4052 u76 76),(R Z7510 u88 88),(R u1 Z42 1)⟩,⟨Z1079,(R Z5315 u86 86),Z1079,Z1079⟩,⟨Z2105,Z6286,Z2105,Z2105⟩,⟨Z2997,(R Z6955 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u72 Z380 72),Z4338,Z7687,(R u72 Z380 72)⟩,⟨(R u26 Z1299 26),Z5629,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2236,(R Z6482 u116 116),Z2236,Z2236⟩,⟨Z3194,Z7097,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z660 79),(R Z4913 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1493,(R Z6011 u44 44),Z1493,Z1493⟩,⟨(R u49 Z2514 49),Z6623,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3292 127),(R Z7200 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5082 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1814 u100 100),(R Z6151 u44 44),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2762,(R Z6797 u88 88),Z2762,Z2762⟩,⟨Z3670,(R Z7292 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4119 u76 76),(R (R Z7534 u44 44) u88 88),(R u65 Z126 65)⟩,⟨Z1095,(R Z5361 u86 86),Z1095,Z1095⟩,⟨Z2134,Z6344,Z2134,Z2134⟩,⟨(R u63 Z3037 63),(R Z7004 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4468,(R Z7725 u44 44),(R u65 Z447 65)⟩,⟨(R Z1366 u31 31),Z5820,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2319,Z6532,Z2319,Z2319⟩,⟨Z3216,Z7118,Z3216,Z3216⟩⟩,⟨⟨Z709,(R (R Z4944 u76 76) u86 86),Z709,Z709⟩,⟨Z1510,Z6040,Z1510,Z1510⟩,⟨(R u113 Z2538 113),(R Z6688 u44 44),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3432,(R Z7218 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z964,Z5169,Z964,Z964⟩,⟨(R Z1896 u38 38),(R (R Z6178 u82 82) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2814 63),Z6838,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3739,(R (R Z7389 u44 44) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4188,Z7567,(R u65 Z225 65)⟩,⟨(R Z1180 u88 88),(R (R Z5404 u86 86) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2166,(R Z6395 u88 88),Z2166,Z2166⟩,⟨(R Z3096 u44 44),(R Z7044 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4640,Z7755,(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 Z1399 32),Z5850,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2354,(R Z6560 u116 116),Z2354,Z2354⟩,⟨(R u63 Z3237 63),Z7144,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5031 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6082 u44 44),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6729,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3510,(R Z7240 u82 82),Z3510,Z3510⟩⟩,⟨⟨Z982,(R Z5196 u86 86),Z982,Z982⟩,⟨(R u102 Z1967 102),(R Z6203 u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2872,Z6897,Z2872,Z2872⟩,⟨Z3773,Z7434,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R Z7490 u88 88),(R u65 Z27 65)⟩,⟨Z1038,(R Z5294 u112 112),Z1038,Z1038⟩,⟨(R Z2028 u104 104),Z6242,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2955 113),Z6936,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4296 u86 86),Z7651,(R u102 Z291 102)⟩,⟨(R Z1286 u90 90),Z5491,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2187,Z6446,Z2187,Z2187⟩,⟨(R u127 Z3152 127),(R Z7084 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,Z4708,Z7814,Z618⟩,⟨Z1464,Z5960,Z1464,Z1464⟩,⟨(R u102 Z2394 102),Z6596,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3264,(R (R Z7183 u44 44) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5058,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1737 u38 38),Z6126,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2719 49),(R Z6765 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3618,(R Z7279 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4072 u76 76),(R (R Z7517 u44 44) u88 88),(R u65 Z62 65)⟩,⟨Z1083,(R Z5324 u86 86),Z1083,Z1083⟩,⟨Z2110,Z6298,Z2110,Z2110⟩,⟨Z3008,Z6971,Z3008,Z3008⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4352,(R Z7694 u116 116),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u26 Z1303 26),(R Z5643 u112 112),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2241,Z6490,Z2241,Z2241⟩,⟨Z3198,Z7105,Z3198,Z3198⟩⟩,⟨⟨Z688,(R Z4920 u76 76),Z688,Z688⟩,⟨Z1497,(R Z6018 u116 116),Z1497,Z1497⟩,⟨(R u113 Z2526 113),Z6659,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,(R (R Z7204 u82 82) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z887,(R Z5086 u86 86),Z887,Z887⟩,⟨(R u36 Z1821 36),(R Z6158 u116 116),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2776 u38 38),Z6807,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3697,(R (R Z7315 u44 44) u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4130,(R (R Z7541 u44 44) u88 88),(R u65 Z130 65)⟩,⟨Z1141,(R Z5392 u86 86),Z1141,Z1141⟩,⟨Z2142,(R Z6360 u88 88),Z2142,Z2142⟩,⟨(R u127 Z3051 127),(R Z7022 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z455,Z4496,(R Z7730 u116 116),Z455⟩,⟨Z1376,(R Z5832 u112 112),Z1376,Z1376⟩,⟨Z2338,Z6538,Z2338,Z2338⟩,⟨Z3220,Z7124,Z3220,Z3220⟩⟩,⟨⟨Z715,(R (R (R Z4948 u76 76) u86 86) u112 112),Z715,Z715⟩,⟨(R u32 Z1514 32),(R Z6048 u88 88),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2543 49),Z6696,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3451,(R Z7226 u82 82),Z3451,Z3451⟩⟩,⟨⟨Z969,Z5177,Z969,Z969⟩,⟨(R u102 Z1901 102),(R Z6186 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2837 127),Z6846,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3746,(R Z7402 u88 88),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4194,(R Z7583 u44 44),(R u65 Z233 65)⟩,⟨(R u32 Z1191 32),(R Z5411 u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2171,Z6402,Z2171,Z2171⟩,⟨Z3107,(R Z7049 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z513 15),Z4656,(R (R Z7760 u44 44) u116 116),(R u15 Z513 15)⟩,⟨Z1404,(R Z5858 u112 112),Z1404,Z1404⟩,⟨Z2361,Z6567,Z2361,Z2361⟩,⟨(R u127 Z3248 127),Z7159,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5035 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6091 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),Z6737,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3546,(R (R Z7245 u82 82) u116 116),Z3546,Z3546⟩⟩,⟨⟨Z986,(R Z5205 u86 86),Z986,Z986⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z6214 u44 44) u82 82),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6902 u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3810,(R Z7441 u116 116),Z3810,Z3810⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30798 ok30798)
