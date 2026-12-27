import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s32380 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 8117477220718175928376) (lf 57349)) (node (lf 1237135) (lf 8855301938875533361192) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 122607492284464) (lf 581699) (lf 581699)) (node (lf 17181843664) (lf 990873288056274964) (lf 17181843664) (lf 17181843664))) (node (node (lf 9731907719) (lf 13087801408) (lf 120953527664732) (lf 9731907719)) (node (lf 12349415590) (lf 8855301948771138011194) (lf 12349415590) (lf 12349415590)) (node (lf 8781650092566125297862) (lf 7248535620) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 114852675792889672121417788) (lf 945837292588253204) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 82209907429036952849055752) (lf 100065222246416) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094107699) (lf 1004406080123928584) (lf 4094107699) (lf 4094107699)) (node (lf 104576584825608357357895706) (lf 936823494652755976) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178773) (lf 120953527566372) (lf 3178773) (lf 3178773))) (node (node (lf 3959644179) (lf 14630469656) (lf 3959644179) (lf 3959644179)) (node (lf 94902964506261946789871642) (lf 909808494965243924) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7047258181) (lf 909804095509135372) (lf 7047258181) (lf 7047258181)) (node (lf 3293509) (lf 945859281344233520) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597575) (lf 107214866432024) (lf 103361072889916) (lf 1597575)) (node (lf 303139) (lf 9298239969427482083368) (lf 303139) (lf 303139)) (node (lf 15503909063) (lf 122610311200816) (lf 15503909063) (lf 15503909063)) (node (lf 16980582629) (lf 891794094777827348) (lf 16980582629) (lf 16980582629))) (node (node (lf 13624270987) (lf 16107724912) (lf 13624270987) (lf 13624270987)) (node (lf 12617859212) (lf 119859653066816) (lf 12617859212) (lf 12617859212)) (node (lf 102158438020456222141603906) (lf 111057654505546) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 909407) (lf 93465736462372) (lf 909407) (lf 909407))) (node (node (lf 5570224147) (lf 116557896908816) (lf 5570224147) (lf 5570224147)) (node (lf 93694038668630720082395158) (lf 122604674187272) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389369947) (lf 74774038839304) (lf 8389369947) (lf 8389369947)) (node (lf 3440927) (lf 846767996390572070) (lf 3440927) (lf 3440927))) (node (node (lf 51129237020685) (lf 8855220867485170778140) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227823600260169882) (lf 14965669924) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 62129454243881) (lf 76972793659404) (lf 62129454243881) (lf 62129454243881)) (node (lf 3539279) (lf 990906273405468720) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4630683653) (lf 10940022812) (lf 108858899480644) (lf 4630683653)) (node (lf 127005875314855) (lf 9298023799943902789678) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053962173196812426) (lf 97863783407666) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712130743) (lf 7305739396888977145876) (lf 16712130743) (lf 16712130743))) (node (node (lf 702640716170477700) (lf 1116971880478343184) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664260774) (lf 119860995244116) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6241820755) (lf 120959097700444) (lf 6241820755) (lf 6241820755)) (node (lf 8658067577) (lf 97863783039012) (lf 8658067577) (lf 8658067577))) (node (node (lf 5704458261) (lf 10469212184) (lf 5704458261) (lf 5704458261)) (node (lf 4362543159) (lf 105012756250636) (lf 4362543159) (lf 4362543159)) (node (lf 138553297895580) (lf 846751503716155400) (lf 138553297895580) (lf 138553297895580)) (node (lf 3359023) (lf 945847188461338662) (lf 3359023) (lf 3359023))) (node (node (lf 121506840682645) (lf 116558702215196) (lf 121506840682645) (lf 121506840682645)) (node (lf 16980091067) (lf 122609505796132) (lf 16980091067) (lf 16980091067)) (node (lf 7584194667) (lf 846753703007846412) (lf 7584194667) (lf 7584194667)) (node (lf 3514795) (lf 846774593728774194) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 11677491246) (lf 990900776921169990) (lf 13355786375)) (node (lf 31338833174537) (lf 105565330604086) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315529741) (lf 103361341546556) (lf 7315529741) (lf 7315529741)) (node (lf 8255332411) (lf 909808493555908628) (lf 8255332411) (lf 8255332411))) (node (node (lf 13892706439) (lf 7822176171160722800656) (lf 13892706439) (lf 13892706439)) (node (lf 11216124826914795094032) (lf 12818677855) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804116164807) (lf 630578721870413832) (lf 135804116164807) (lf 135804116164807)) (node (lf 3219847) (lf 115454224400420) (lf 3219847) (lf 3219847))) (node (node (lf 12282159251) (lf 954863182198259736) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023577) (lf 105012756578316) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925349) (lf 6567707499954620760076) (lf 1925349) (lf 1925349)) (node (lf 3359035) (lf 990889780730806320) (lf 3359035) (lf 3359035))) (node (node (lf 270351) (lf 95668786282536) (lf 270351) (lf 270351)) (node (lf 96716463925156082222497824) (lf 105014501081126) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8855513644349823500462) (lf 8117504218126684389388) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3482023) (lf 7453331383668640809016) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 90119) (lf 3408255) (lf 936849884542795832) (lf 90119)) (node (lf 8191210140627507527822) (lf 113260972589096) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 12818350128) (lf 1663171) (lf 1663171)) (node (lf 2023667) (lf 6567788569145960087572) (lf 2023667) (lf 2023667))) (node (node (lf 11342520453) (lf 13826023502) (lf 11342520453) (lf 11342520453)) (node (lf 1400875) (lf 117660227125306) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 945864779774967878) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17249050845) (lf 81371109064724) (lf 17249050845) (lf 17249050845))) (node (node (lf 88520417976457) (lf 7822257235954015617040) (lf 88520417976457) (lf 88520417976457)) (node (lf 4094058517) (lf 891817738707189768) (lf 4094058517) (lf 4094058517)) (node (lf 138003542139035) (lf 747672308155727880) (lf 138003542139035) (lf 138003542139035)) (node (lf 3375385) (lf 828753594659766310) (lf 3375385) (lf 3375385))) (node (node (lf 10537361547) (lf 1117024657037197336) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648939) (lf 990896931314827284) (lf 103916399648939) (lf 103916399648939)) (node (lf 6778560549) (lf 76972793561100) (lf 6778560549) (lf 6778560549)) (node (lf 3227975) (lf 111055641018416) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 117660831105048) (lf 8117477222917199183932) (lf 1335443)) (node (lf 1368227) (lf 8855256906177794457646) (lf 1368227) (lf 1368227)) (node (lf 1704134) (lf 97861098790962) (lf 1704134) (lf 1704134)) (node (lf 1135043461781422292) (lf 990873288056373268) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 1155085) (lf 16913031292) (lf 1155085) (lf 1155085)) (node (lf 1540236) (lf 138551351017536) (lf 1540236) (lf 1540236)) (node (lf 102158438020456222074355730) (lf 122609103372362) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2105583) (lf 4563796004) (lf 2105583) (lf 2105583))) (node (node (lf 10403094675) (lf 8855401004873196158992) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 105012755988492) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820701) (lf 6936804508817045258248) (lf 6241820701) (lf 6241820701)) (node (lf 3195173) (lf 936839987327434790) (lf 3195173) (lf 3195173))) (node (node (lf 85837127663781805736280084) (lf 7822239228152575868956) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311931) (lf 105015708942372) (lf 68723839311931) (lf 68723839311931)) (node (lf 13282196222757368004648) (lf 801717706465624076) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3342675) (lf 115455700910128) (lf 3342675) (lf 3342675)))) (node (node (node (lf 10000375941) (lf 1135014318951071772) (lf 111057654333508) (lf 10000375941)) (node (lf 8486322024707362447522) (lf 117659421818926) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5436432397) (lf 122607895085112) (lf 5436432397) (lf 5436432397)) (node (lf 16577650871) (lf 8117396136133673811988) (lf 16577650871) (lf 16577650871))) (node (node (lf 3154255887) (lf 6715317483540607893520) (lf 3154255887) (lf 3154255887)) (node (lf 35737416622121) (lf 119861129461846) (lf 35737416622121) (lf 35737416622121)) (node (lf 46734814781461) (lf 12818677864) (lf 46734814781461) (lf 46734814781461)) (node (lf 8658034753) (lf 909828284765110308) (lf 8658034753) (lf 8658034753))) (node (node (lf 117108525670533) (lf 819747494782369816) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558553) (lf 1004411577950584844) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 990866690986770440) (lf 778319) (lf 778319)) (node (lf 3326257) (lf 936842186350526506) (lf 3326257) (lf 3326257))) (node (node (lf 103914386137229) (lf 117658213859356) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472861) (lf 120959097602084) (lf 139101174472861) (lf 139101174472861)) (node (lf 7584211023) (lf 945832893065232396) (lf 7584211023) (lf 7584211023)) (node (lf 3342691) (lf 945853783786160178) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355901063) (lf 878307492667850806) (lf 945866979670638666) (lf 13355901063)) (node (lf 26940786647049) (lf 113261912113206) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315628045) (lf 111063492804676) (lf 7315628045) (lf 7315628045)) (node (lf 16980599003) (lf 81370840334356) (lf 16980599003) (lf 16980599003))) (node (node (lf 26939175854093) (lf 9150341744470226436112) (lf 26939175854093) (lf 26939175854093)) (node (lf 7717969971) (lf 666607518017028104) (lf 7717969971) (lf 7717969971)) (node (lf 1108007568553951382) (lf 6789068426640514777096) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3350935) (lf 909835981346619428) (lf 3350935) (lf 3350935))) (node (node (lf 14429905047) (lf 864793387331960856) (lf 14429905047) (lf 14429905047)) (node (lf 136901614297257) (lf 81370236092436) (lf 136901614297257) (lf 136901614297257)) (node (lf 1925351) (lf 7305577262904345001996) (lf 1925351) (lf 1925351)) (node (lf 3522875) (lf 101159633616944) (lf 3522875) (lf 3522875))) (node (node (lf 778267) (lf 7084369471799921393704) (lf 778267) (lf 778267)) (node (lf 96718788228421268019740704) (lf 1004413778718703654) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 62129722695729) (lf 990868890815528972) (lf 62129722695729) (lf 62129722695729)) (node (lf 3539315) (lf 846777892263657528) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1106053) (lf 756694357259911184) (lf 990893080071340088) (lf 1106053)) (node (lf 4362346525) (lf 117659019165736) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504854511682) (lf 108858027065392) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577880275) (lf 747678908983590932) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885787659) (lf 14228676692) (lf 2885787659) (lf 2885787659)) (node (lf 11745452171) (lf 138550948364346) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434513) (lf 108864469794886) (lf 62127843434513) (lf 62127843434513)) (node (lf 1056891) (lf 91264028819492) (lf 1056891) (lf 1056891))) (node (node (lf 720655664502898824) (lf 7822284257551779889168) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825508373) (lf 945860934235734024) (lf 3825508373) (lf 3825508373)) (node (lf 138003407790235) (lf 801715503818473480) (lf 138003407790235) (lf 138003407790235)) (node (lf 3375389) (lf 936839987327270950) (lf 3375389) (lf 3375389))) (node (node (lf 14698111123) (lf 7822176177757792567324) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393259) (lf 105013293449236) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047274535) (lf 747674510937079820) (lf 7047274535) (lf 7047274535)) (node (lf 3162443) (lf 6979878960) (lf 3162443) (lf 3162443)))) (node (node (node (lf 872488965) (lf 136352529055768) (lf 936852083566051388) (lf 872488965)) (node (lf 1368103) (lf 102266258800686) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 891817741525762098) (lf 1663051) (lf 1663051)) (node (lf 138554707312852) (lf 7305712375291212873748) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 9887580933094851559428) (lf 756683904919994384) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 25841409253391) (lf 8043744299713359953998) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410819158163) (lf 114362027933776) (lf 120410819158163) (lf 120410819158163)) (node (lf 2056431) (lf 115454224236580) (lf 2056431) (lf 2056431))) (node (node (lf 14161207443) (lf 138548129792016) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 1004393985764278284) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766869) (lf 7748461248061741924360) (lf 139103053766869) (lf 139103053766869)) (node (lf 3162407) (lf 91266713419814) (lf 3162407) (lf 3162407))) (node (node (lf 86322065875085) (lf 7896044218846057807900) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362575901) (lf 14965833764) (lf 4362575901) (lf 4362575901)) (node (lf 7315742763) (lf 7674674273965792755724) (lf 7315742763) (lf 7315742763)) (node (lf 3359067) (lf 7248609328) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1543577607) (lf 954855490918711336) (lf 114356457701444) (lf 1543577607)) (node (lf 1384489) (lf 136351119769646) (lf 1384489) (lf 1384489)) (node (lf 7315628107) (lf 105015709335608) (lf 7315628107) (lf 7315628107)) (node (lf 8121032761) (lf 7305757411287486660628) (lf 8121032761) (lf 8121032761))) (node (node (lf 5301985295) (lf 7895909104260166680592) (lf 5301985295) (lf 5301985295)) (node (lf 62126769446959) (lf 131956025983066) (lf 62126769446959) (lf 62126769446959)) (node (lf 51132995510293) (lf 630578717038575624) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249050817) (lf 101162317971492) (lf 17249050817) (lf 17249050817))) (node (node (lf 116558232961156) (lf 1080956277062172696) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362543145) (lf 936825694683004940) (lf 4362543145) (lf 4362543145)) (node (lf 843877) (lf 909801898767892488) (lf 843877) (lf 843877)) (node (lf 3506485) (lf 909820588183814186) (lf 3506485) (lf 3506485))) (node (node (lf 6936696433977169445004) (lf 136349911810076) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516155) (lf 12818677796) (lf 516155) (lf 516155)) (node (lf 16175194343) (lf 7453376395475658784780) (lf 16175194343) (lf 16175194343)) (node (lf 3309929) (lf 909824988243640370) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13745036271623) (lf 13087719478) (lf 945870277937086544) (lf 13745036271623)) (node (lf 57727112224777) (lf 119858981978166) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929432590) (lf 115455096930372) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250203) (lf 7748542319452104507412) (lf 16846250203) (lf 16846250203))) (node (node (lf 44531361882121) (lf 7084333429808762830864) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816619585683) (lf 122604673597448) (lf 102816619585683) (lf 102816619585683)) (node (lf 5839167513) (lf 666607518621007880) (lf 5839167513) (lf 5839167513)) (node (lf 3260681) (lf 111057654333476) (lf 3260681) (lf 3260681))) (node (node (lf 1677893641) (lf 1080969471201902616) (lf 1677893641) (lf 1677893641)) (node (lf 136352328261814) (lf 801722103908155412) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990891) (lf 8117234002149041668108) (lf 1990891) (lf 1990891)) (node (lf 3440961) (lf 945857082320945200) (lf 3440961) (lf 3440961))) (node (node (lf 1319063) (lf 9150404808059149271080) (lf 1319063) (lf 1319063)) (node (lf 141300197695649) (lf 1004423674323501094) (lf 141300197695649) (lf 141300197695649)) (node (lf 111225898279995991999184944) (lf 801722100888141844) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3424633) (lf 945857082321043512) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597573) (lf 1080953530431176720) (lf 909830483788464188) (lf 1597573)) (node (lf 10805813393) (lf 131952670539816) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768159698950) (lf 114355585286192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16309182643) (lf 801722100888240148) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403029131) (lf 14631329882) (lf 10403029131) (lf 10403029131)) (node (lf 15771984011) (lf 8855392024062220468288) (lf 15771984011) (lf 15771984011)) (node (lf 16174948497) (lf 122608834936902) (lf 16174948497) (lf 16174948497)) (node (lf 1007735) (lf 93461709930532) (lf 1007735) (lf 1007735))) (node (node (lf 936836693155217544) (lf 9150449830861283524624) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1499191) (lf 105012488110088) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 909801896485978120) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490077) (lf 801731997700866086) (lf 3490077) (lf 3490077))) (node (node (lf 8043618171440365453450) (lf 9150341751067296202780) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7010609527555859234970) (lf 122606686879780) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16577781959) (lf 76970377740300) (lf 16577781959) (lf 16577781959)) (node (lf 3408207) (lf 990902974870536240) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1409392645) (lf 819744752848519196) (lf 990895279363031100) (lf 1409392645)) (node (lf 100617059377319) (lf 7896071250339426730030) (lf 100617059377319) (lf 100617059377319)) (node (lf 129206509461643) (lf 1004423675128807474) (lf 129206509461643) (lf 129206509461643)) (node (lf 7986667575) (lf 801722104512135188) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321394720901) (lf 864770297587499024) (lf 86321394720901) (lf 86321394720901)) (node (lf 96218744414351) (lf 136353267253326) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 990907373118521426) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1958111) (lf 828760191729549348) (lf 1958111) (lf 1958111))) (node (node (lf 7748434236364146507923) (lf 783712100156669976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1004400582834143244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553297944788) (lf 846751501300236296) (lf 138553297944788) (lf 138553297944788)) (node (lf 3424553) (lf 7748569350945473429542) (lf 3424553) (lf 3424553))) (node (node (lf 121506572230797) (lf 7896071240443822080028) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559227) (lf 111063492804644) (lf 12953559227) (lf 12953559227)) (node (lf 16846250187) (lf 846753700323491852) (lf 16846250187) (lf 16846250187)) (node (lf 3490139) (lf 828760195219259442) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79187223900077411688054791) (lf 1080956280485314600) (lf 120953527566404) (lf 79187223900077411688054791)) (node (lf 57727112241189) (lf 9298276001523035996206) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315529797) (lf 103360468910140) (lf 7315529797) (lf 7315529797)) (node (lf 140754200477880) (lf 8117414150532183326740) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 13892722831) (lf 9297861653864642740240) (lf 13892722831) (lf 13892722831)) (node (lf 62125695639569) (lf 138554572243056) (lf 62125695639569) (lf 62125695639569)) (node (lf 14832803989) (lf 630578719186059272) (lf 14832803989) (lf 14832803989)) (node (lf 1157563659344281792) (lf 103361341259812) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 3691192343) (lf 11677319192) (lf 3691192343) (lf 3691192343)) (node (lf 8120639529) (lf 1004423672578670604) (lf 8120639529) (lf 8120639529)) (node (lf 843843) (lf 74774039298056) (lf 843843) (lf 843843)) (node (lf 3424567) (lf 828760191729549360) (lf 3424567) (lf 3424567))) (node (node (lf 8117414155484147122316) (lf 6862972514117985091624) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564859) (lf 860288695038050342) (lf 1564859) (lf 1564859)) (node (lf 16040943791) (lf 8117477196528920117260) (lf 16040943791) (lf 16040943791)) (node (lf 3285391) (lf 990889781536456754) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740061028098481635332) (lf 13087752250) (lf 114356457898064) (lf 9740061028098481635332)) (node (lf 57728185999369) (lf 9150666024534118629430) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967751) (lf 12818645060) (lf 131405666967751) (lf 131405666967751)) (node (lf 2072701) (lf 8117504222524730900500) (lf 2072701) (lf 2072701))) (node (node (lf 82209907356971112272592904) (lf 8855220860888101011472) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1089973376620322978) (lf 860285394489851912) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 189121772027928) (lf 828737101985251336) (lf 189121772027928) (lf 189121772027928)) (node (lf 3375377) (lf 114356457701412) (lf 3375377) (lf 3375377))) (node (node (lf 84626873552489231146975240) (lf 14227767320) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1531963) (lf 105013293121556) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 76969035464716) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 103358656905264) (lf 3547567) (lf 3547567))) (node (node (lf 1269911) (lf 9297996775047603634216) (lf 1269911) (lf 1269911)) (node (lf 1153027620231151776) (lf 105014769516586) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 17181843694) (lf 891794094777729044) (lf 17181843694) (lf 17181843694)) (node (lf 3375485) (lf 7453376419664914595896) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 909828286778523704) (lf 90117)) (node (lf 1564823) (lf 9150449844055423057960) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 105015708942384) (lf 614467) (lf 614467)) (node (lf 1990771) (lf 81370840072212) (lf 1990771) (lf 1990771))) (node (node (lf 11342520455) (lf 1080969474624847936) (lf 11342520455) (lf 11342520455)) (node (lf 11342758024) (lf 113262180548666) (lf 11342758024) (lf 11342758024)) (node (lf 8191291231262545068174) (lf 14966161476) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 14020102025498287898684) (lf 945837292856688660) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 79724190736521) (lf 8855256889685120040976) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825623077) (lf 105012487815176) (lf 3825623077) (lf 3825623077)) (node (lf 121510733439179) (lf 990866690986508296) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195157) (lf 7248609316) (lf 3195157) (lf 3195157))) (node (node (lf 3959644171) (lf 16107044888) (lf 3959644171) (lf 3959644171)) (node (lf 94905178124558541550665770) (lf 1004413777510744084) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7047258149) (lf 936825693676011532) (lf 7047258149) (lf 7047258149)) (node (lf 3342661) (lf 103361072824368) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204363) (lf 107215269134360) (lf 103361341325372) (lf 1204363)) (node (lf 319523) (lf 7084369475098456277038) (lf 319523) (lf 319523)) (node (lf 14430036103) (lf 12818645040) (lf 14430036103) (lf 14430036103)) (node (lf 16980582613) (lf 909808493555744788) (lf 16980582613) (lf 16980582613))) (node (node (lf 11476885643) (lf 16644333688) (lf 11476885643) (lf 11476885643)) (node (lf 1540266) (lf 8855419045659984740416) (lf 1540266) (lf 1540266)) (node (lf 102157552558725185994768402) (lf 122609103339594) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 115457138689183988937637950) (lf 97859890708516) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5570256915) (lf 8855391997673941401616) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123407855638) (lf 860268902083624972) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869853) (lf 801715505026449416) (lf 6241869853) (lf 6241869853)) (node (lf 3490079) (lf 846767996659007526) (lf 3490079) (lf 3490079))) (node (node (lf 51131384569877) (lf 9150368772665060474908) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 105015306240036) (lf 1548349) (lf 1548349)) (node (lf 66528037642281) (lf 76973062094860) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162451) (lf 114356189265968) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4630814725) (lf 10469531676) (lf 936859778536783940) (lf 4630814725)) (node (lf 100617059360903) (lf 113261375242286) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 122607492759602) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880279) (lf 7453313349478921994260) (lf 16577880279) (lf 16577880279))) (node (node (lf 1171471) (lf 1134986279256260624) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 131955623329876) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5704933445) (lf 120953259155548) (lf 5704933445) (lf 5704933445)) (node (lf 8658067569) (lf 846777889042399268) (lf 8658067569) (lf 8658067569))) (node (node (lf 5704491029) (lf 1080949679992307736) (lf 5704491029) (lf 5704491029)) (node (lf 3825655849) (lf 76972189843468) (lf 3825655849) (lf 3825655849)) (node (lf 1826911) (lf 846751503984590856) (lf 1826911) (lf 1826911)) (node (lf 3506479) (lf 990883184735125542) (lf 3506479) (lf 3506479))) (node (node (lf 103914654638221) (lf 8855392004271011168284) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021021) (lf 115461539381284) (lf 139100906021021) (lf 139100906021021)) (node (lf 8389533805) (lf 891789696731480076) (lf 8389533805) (lf 8389533805)) (node (lf 3162467) (lf 891810587452407858) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208351879) (lf 13087653934) (lf 8117504252211544850506) (lf 11208351879)) (node (lf 57728185999399) (lf 8855301946572114755638) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315628101) (lf 108864469516356) (lf 7315628101) (lf 7315628101)) (node (lf 8255135803) (lf 936830091722784788) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892968591) (lf 7895963147455695224848) (lf 13892968591) (lf 13892968591)) (node (lf 1466419) (lf 860264503768612872) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 666607514057605128) (lf 118211661586583) (lf 118211661586583)) (node (lf 3285391) (lf 120952453627940) (lf 3285391) (lf 3285391))) (node (node (lf 14429642899) (lf 12214255640) (lf 14429642899) (lf 14429642899)) (node (lf 66524279021593) (lf 76973062479884) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990885) (lf 6789068428839538032652) (lf 1990885) (lf 1990885)) (node (lf 3391803) (lf 97863514603568) (lf 3391803) (lf 3391803))) (node (node (lf 778273) (lf 8855220874082240544808) (lf 778273) (lf 778273)) (node (lf 96718788228421268288241712) (lf 91265841004582) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1974385) (lf 936825695286984716) (lf 1974385) (lf 1974385)) (node (lf 3506545) (lf 7748479288848530505784) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 155655) (lf 3441023) (lf 936849884811231288) (lf 155655)) (node (lf 1318945) (lf 116559507521576) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 6375899184) (lf 1728707) (lf 1728707)) (node (lf 2056435) (lf 747678906567671828) (lf 2056435) (lf 2056435))) (node (node (lf 11342585993) (lf 1080977171206242382) (lf 11342585993) (lf 11342585993)) (node (lf 10994736874783047434250) (lf 119859250413626) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1712209) (lf 1004418178912763974) (lf 1712209) (lf 1712209)) (node (lf 17249050813) (lf 91262686642212) (lf 17249050813) (lf 17249050813))) (node (node (lf 114908697043081) (lf 7896044212248988041232) (lf 114908697043081) (lf 114908697043081)) (node (lf 3422855189) (lf 1004411577682149384) (lf 3422855189) (lf 3422855189)) (node (lf 138003407855819) (lf 6789149491433807593480) (lf 138003407855819) (lf 138003407855819)) (node (lf 3424537) (lf 846767993437683750) (lf 3424537) (lf 3424537))) (node (node (lf 12550643867) (lf 6420223628153316507676) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648923) (lf 990873288258060308) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892455) (lf 76973061996556) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 114354578554928) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 119859854393368) (lf 909830485801779260) (lf 1597587)) (node (lf 1400995) (lf 9150404811357684154414) (lf 1400995) (lf 1400995)) (node (lf 1622152) (lf 105015306387506) (lf 1622152) (lf 1622152)) (node (lf 138555110080740) (lf 81370840170516) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 1140957195) (lf 1135039060579942512) (lf 1140957195) (lf 1140957195)) (node (lf 1433647) (lf 9150666030031676768320) (lf 1433647) (lf 1433647)) (node (lf 120410953392339) (lf 945870277333106768) (lf 120410953392339) (lf 120410953392339)) (node (lf 2105567) (lf 108856349163556) (lf 2105567) (lf 2105567))) (node (node (lf 12013707411) (lf 119856431841296) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 76972189581324) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718556701) (lf 828737102790721544) (lf 68725718556701) (lf 68725718556701)) (node (lf 3227941) (lf 945847186716393510) (lf 3227941) (lf 3227941))) (node (node (lf 85837127663781805736280076) (lf 100066027552796) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124061) (lf 105015977410596) (lf 4094124061) (lf 4094124061)) (node (lf 13282196226605860044840) (lf 828739301813977100) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3178841) (lf 115455969345584) (lf 3178841) (lf 3178841)))) (node (node (node (lf 81373256810629) (lf 783718705078321192) (lf 111057922768964) (lf 81373256810629)) (node (lf 8486285992611741450374) (lf 8855401021365870575662) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241738821) (lf 891817741928415288) (lf 6241738821) (lf 6241738821)) (node (lf 9150697582724241866934) (lf 828743702276407316) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301739535) (lf 6862891436130552741904) (lf 5301739535) (lf 5301739535)) (node (lf 26941189333009) (lf 131955757547606) (lf 26941189333009) (lf 26941189333009)) (node (lf 6241820741) (lf 7248609375) (lf 6241820741) (lf 6241820741)) (node (lf 8657969217) (lf 936849882931986468) (lf 8657969217) (lf 8657969217))) (node (node (lf 85771907383428) (lf 864783491727163416) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023607) (lf 909832137485139980) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827035) (lf 74773770567688) (lf 1827035) (lf 1827035)) (node (lf 3375413) (lf 801734196724121642) (lf 3375413) (lf 3375413))) (node (node (lf 121506572181645) (lf 8855401011470265925660) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091037) (lf 122610311200804) (lf 16980091037) (lf 16980091037)) (node (lf 7584210991) (lf 990868890010025996) (lf 7584210991) (lf 7584210991)) (node (lf 3178857) (lf 990889780730953778) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13356032135) (lf 927848737836482614) (lf 990902975675990090) (lf 13356032135)) (node (lf 57727649128485) (lf 8855364996966898057270) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 111057050353732) (lf 1695823) (lf 1695823)) (node (lf 16980598971) (lf 81371108769812) (lf 16980598971) (lf 16980598971))) (node (node (lf 26939175854089) (lf 9297915697060171284496) (lf 26939175854089) (lf 26939175854089)) (node (lf 3959840787) (lf 1004384089891045384) (lf 3959840787) (lf 3959840787)) (node (lf 1108007568553853078) (lf 6936642379230459625480) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3457287) (lf 936859778536783908) (lf 3457287) (lf 3457287))) (node (node (lf 963870385950048390) (lf 12482723864) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184553) (lf 860278798225293332) (lf 136902151184553) (lf 136902151184553)) (node (lf 1990887) (lf 7453151215494289850380) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 891813885987192880) (lf 3350935) (lf 3350935))) (node (node (lf 778263) (lf 7896026211044618059816) (lf 778263) (lf 778263)) (node (lf 106115557171361) (lf 1004417077253636134) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129722499121) (lf 990868891083964428) (lf 62129722499121) (lf 62129722499121)) (node (lf 3252619) (lf 891813885987291192) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 864780748316999696) (lf 990893080339775544) (lf 1138821)) (node (lf 2214797329) (lf 8855401018067335692328) (lf 2214797329) (lf 2214797329)) (node (lf 12027664488512300269574) (lf 122608834625584) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577880243) (lf 747678909252026388) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885902347) (lf 981902379597906006) (lf 2885902347) (lf 2885902347)) (node (lf 15772016811) (lf 113262583201856) (lf 15772016811) (lf 15772016811)) (node (lf 7583965201) (lf 108858631249990) (lf 7583965201) (lf 7583965201)) (node (lf 1056887) (lf 936839987327189028) (lf 1056887) (lf 1056887))) (node (node (lf 936828446616682632) (lf 7896071233846752313360) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4093943829) (lf 945830694914506760) (lf 4093943829) (lf 4093943829)) (node (lf 9224371956933029675210) (lf 828737101985349640) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391773) (lf 990883183661023270) (lf 3391773) (lf 3391773))) (node (node (lf 12550627467) (lf 7895963154052764991516) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393243) (lf 81371108990996) (lf 138001394393243) (lf 138001394393243)) (node (lf 6912794663) (lf 765688907030675468) (lf 6912794663) (lf 6912794663)) (node (lf 3244363) (lf 7248314416) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 138551552344088) (lf 936852083834486844) (lf 1409359877)) (node (lf 30239724216359) (lf 8855274920576303972398) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107553867) (lf 1004411580500721714) (lf 6107553867) (lf 6107553867)) (node (lf 138555109966036) (lf 7453286327881157722132) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 86321394720907) (lf 783705503086870544) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049810471) (lf 117661569302606) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410953375891) (lf 114356189388880) (lf 120410953375891) (lf 120410953375891)) (node (lf 2056383) (lf 120952453464100) (lf 2056383) (lf 2056383))) (node (node (lf 12013756563) (lf 9150666003643397701648) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 105012756086796) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733455517) (lf 8117396129536604045320) (lf 121510733455517) (lf 121510733455517)) (node (lf 3211559) (lf 7453376409769309945894) (lf 3211559) (lf 3211559))) (node (node (lf 103914386186389) (lf 102265050841116) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389140541) (lf 108864469516324) (lf 8389140541) (lf 8389140541)) (node (lf 7181262891) (lf 7748461250260765179916) (lf 7181262891) (lf 7181262891)) (node (lf 3391835) (lf 6936804531906789441586) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617319431) (lf 963877533915988008) (lf 990907372917112900) (lf 2617319431)) (node (lf 26940786663461) (lf 138550143057966) (lf 26940786663461) (lf 26940786663461)) (node (lf 6241738765) (lf 101162049855544) (lf 6241738765) (lf 6241738765)) (node (lf 13872528070710259417144) (lf 7453331363877431509012) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9731956875) (lf 85771570872336) (lf 9731956875) (lf 9731956875)) (node (lf 62125695688721) (lf 136354072559706) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832804051) (lf 630578717843881992) (lf 14832804051) (lf 14832804051)) (node (lf 17249018097) (lf 103358656905252) (lf 17249018097) (lf 17249018097))) (node (node (lf 954848892909928580) (lf 1116985074618007576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362543129) (lf 945832893937762316) (lf 4362543129) (lf 4362543129)) (node (lf 876645) (lf 936823496263729160) (lf 876645) (lf 876645)) (node (lf 3522869) (lf 936842186350690346) (lf 3522869) (lf 3522869))) (node (node (lf 8117288054694580748428) (lf 138548935098396) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516151) (lf 14966161444) (lf 516151) (lf 516151)) (node (lf 16175194319) (lf 891789699281633292) (lf 16175194319) (lf 16175194319)) (node (lf 3342697) (lf 8117504239017405317170) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13745036271621) (lf 1116999922186387510) (lf 945870278205522000) (lf 13745036271621)) (node (lf 31339370061833) (lf 131953610063926) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912858300615) (lf 122609640030276) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846250171) (lf 8117477200926966628372) (lf 16846250171) (lf 16846250171))) (node (node (lf 44533509398541) (lf 7822203192758487072784) (lf 44533509398541) (lf 44533509398541)) (node (lf 133603213631667) (lf 1004393985495842824) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120885273) (lf 666607518889443336) (lf 8120885273) (lf 8120885273)) (node (lf 3293449) (lf 111057922768932) (lf 3293449) (lf 3293449))) (node (node (lf 3825410069) (lf 1116998268757737496) (lf 3825410069) (lf 3825410069)) (node (lf 136351858475176) (lf 828743701672427540) (lf 136351858475176) (lf 136351858475176)) (node (lf 1925315) (lf 666609717644263436) (lf 1925315) (lf 1925315)) (node (lf 3473729) (lf 990893079265738800) (lf 3473729) (lf 3473729))) (node (node (lf 1319055) (lf 7084387486198430908456) (lf 1319055) (lf 1319055)) (node (lf 869299194305118368) (lf 91266445205542) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 111225898279995991998988336) (lf 828743699055018004) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3449251) (lf 990893079265837112) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 107212852920344) (lf 936852081955340348) (lf 1138823)) (node (lf 12953329821) (lf 136350717116456) (lf 12953329821) (lf 12953329821)) (node (lf 14430101703) (lf 115461539381296) (lf 14430101703) (lf 14430101703)) (node (lf 16980582643) (lf 828743699055116308) (lf 16980582643) (lf 16980582643))) (node (node (lf 11476770955) (lf 1117012567442522202) (lf 11476770955) (lf 11476770955)) (node (lf 129204361715851) (lf 9298113881832055013440) (lf 129204361715851) (lf 129204361715851)) (node (lf 131955422773392) (lf 990902975072010314) (lf 131955422773392) (lf 131955422773392)) (node (lf 1007727) (lf 93463052107812) (lf 1007727) (lf 1007727))) (node (node (lf 1204243) (lf 9298023783451228373008) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 74773770788872) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 936823494652854280) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522845) (lf 828753595465138214) (lf 3522845) (lf 3522845))) (node (node (lf 1286173) (lf 9297915703657241051164) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029098) (lf 105014769303588) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577781927) (lf 909804095509233676) (lf 16577781927) (lf 16577781927)) (node (lf 3440975) (lf 111057654333488) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2483134469) (lf 878301993364799516) (lf 103361341620284) (lf 2483134469)) (node (lf 96218610196615) (lf 105564793733166) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053962173398212802) (lf 105015306682418) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16712130803) (lf 801722104780570644) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731940485) (lf 954842291477086224) (lf 9731940485) (lf 9731940485)) (node (lf 131403384971431) (lf 138552290541646) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206032956583854226) (lf 115455701016658) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1958079) (lf 846774590507466788) (lf 1958079) (lf 1958079))) (node (node (lf 1220629) (lf 819740897712504856) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 860288693293219852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510666338460) (lf 7453331357280361742344) (lf 121510666338460) (lf 121510666338460)) (node (lf 3162411) (lf 8117504232420335550502) (lf 3162411) (lf 3162411))) (node (node (lf 121508719730843) (lf 105563585773596) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557187741) (lf 122609103093796) (lf 106115557187741) (lf 106115557187741)) (node (lf 16846250155) (lf 7305757406889440149516) (lf 16846250155) (lf 16846250155)) (node (lf 3539291) (lf 846774591044419634) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9597689991) (lf 1134999476013858856) (lf 7248609348) (lf 9597689991)) (node (lf 31339370061863) (lf 7822257256844736544822) (lf 31339370061863) (lf 31339370061863)) (node (lf 5436383245) (lf 122608163520572) (lf 5436383245) (lf 5436383245)) (node (lf 2056315) (lf 846758100785922068) (lf 2056315) (lf 2056315))) (node (node (lf 11745222795) (lf 6420223621556246741008) (lf 11745222795) (lf 11745222795)) (node (lf 62126769446929) (lf 138555109113976) (lf 62126769446929) (lf 62126769446929)) (node (lf 120960574963860) (lf 7453115184498247565320) (lf 120960574963860) (lf 120960574963860)) (node (lf 3162371) (lf 108856349327396) (lf 3162371) (lf 3162371))) (node (node (lf 5838675991) (lf 1080959575597105176) (lf 5838675991) (lf 5838675991)) (node (lf 8120639513) (lf 105012756545548) (lf 8120639513) (lf 8120639513)) (node (lf 942187) (lf 666609713080860684) (lf 942187) (lf 942187)) (node (lf 3473719) (lf 846774590507466800) (lf 3473719) (lf 3473719))) (node (node (lf 8117414157133615890572) (lf 7084333443002902364200) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564855) (lf 1004403883113906214) (lf 1564855) (lf 1564855)) (node (lf 16040911055) (lf 909804097522712588) (lf 16040911055) (lf 16040911055)) (node (lf 3375473) (lf 990889781804892210) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9740061028098951421958) (lf 1135014320964337722) (lf 990907373722501202) (lf 9740061028098951421958)) (node (lf 89462576903014139050622984) (lf 7822284280641524072506) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 114912858267791) (lf 6980100164) (lf 114912858267791) (lf 114912858267791)) (node (lf 14020102025499227553884) (lf 936830093333495828) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 82209907429028706310520840) (lf 9150368766067990708240) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1089971177395601554) (lf 801715506838388744) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 189124053745688) (lf 846751500763168776) (lf 189124053745688) (lf 189124053745688)) (node (lf 3457297) (lf 990907372917112868) (lf 3457297) (lf 3457297))) (node (node (lf 1269787) (lf 1117009263874179096) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 81370236354580) (lf 32439015923739) (lf 32439015923739)) (node (lf 8929278100447367282850) (lf 828739301008506892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178821) (lf 891816085010481200) (lf 3178821) (lf 3178821))) (node (node (lf 1269903) (lf 7822284270745919422504) (lf 1269903) (lf 1269903)) (node (lf 1153027620231119008) (lf 93464864260138) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175186128) (lf 909808493555646484) (lf 16175186128) (lf 16175186128)) (node (lf 3391869) (lf 891813888537444408) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 909828287046959160) (lf 155653)) (node (lf 1564815) (lf 9298023796645367906344) (lf 1564815) (lf 1564815)) (node (lf 680003) (lf 122607894986800) (lf 680003) (lf 680003)) (node (lf 7718199347) (lf 81371108507668) (lf 7718199347) (lf 7718199347))) (node (node (lf 92918464454789) (lf 1116999922857476160) (lf 92918464454789) (lf 92918464454789)) (node (lf 101166412513416) (lf 116560715481146) (lf 101166412513416) (lf 101166412513416)) (node (lf 8781650092566125297806) (lf 1004413780866187334) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980599005) (lf 990873288862040084) (lf 16980599005) (lf 16980599005))) (node (node (lf 114908697059469) (lf 9150404794865009737744) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825623061) (lf 74773166587912) (lf 3825623061) (lf 3825623061)) (node (lf 138003542139083) (lf 74773770305544) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293461) (lf 765703200681836582) (lf 3293461) (lf 3293461))) (node (node (lf 6107389979) (lf 16643981336) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 936830092729516052) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 945832893064970252) (lf 7315693637) (lf 7315693637)) (node (lf 3162439) (lf 103361341259824) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 113262784528408) (lf 7453376421863937851452) (lf 1335435)) (node (lf 352291) (lf 7822239238048180518958) (lf 352291) (lf 352291)) (node (lf 8486466157489704943750) (lf 12818677808) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16711983317) (lf 936830091722620948) (lf 16711983317) (lf 16711983317))) (node (node (lf 13624369291) (lf 16644595832) (lf 13624369291) (lf 13624369291)) (node (lf 1392780) (lf 131954281152576) (lf 1392780) (lf 1392780)) (node (lf 102158438002440724053245970) (lf 111063493083210) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2105595) (lf 101158828245028) (lf 2105595) (lf 2105595))) (node (node (lf 5570453523) (lf 9298113855443775946768) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 666609717040283660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 801715507442368520) (lf 68725718605853) (lf 68725718605853)) (node (lf 3522847) (lf 891803990382641190) (lf 3522847) (lf 3522847))) (node (node (lf 85835946946058649289785356) (lf 9297942725255005323292) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362575931) (lf 97862910623780) (lf 4362575931) (lf 4362575931)) (node (lf 13282196226605860044900) (lf 6789203536828359393292) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195219) (lf 114356457701424) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9463472261) (lf 13087506460) (lf 945866977925742660) (lf 9463472261)) (node (lf 127005875364007) (lf 116559910174766) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436432453) (lf 105015709040696) (lf 5436432453) (lf 5436432453)) (node (lf 16577781975) (lf 7674674278363839266836) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973579) (lf 6198808649475800924176) (lf 1140973579) (lf 1140973579)) (node (lf 1071961176664227982) (lf 136353669906516) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704933397) (lf 120953527591004) (lf 5704933397) (lf 5704933397)) (node (lf 8658067521) (lf 101159633616932) (lf 8658067521) (lf 8658067521))) (node (node (lf 83418980732527781374738436) (lf 1116978477548142616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825655833) (lf 122604942295052) (lf 3825655833) (lf 3825655833)) (node (lf 778331) (lf 909801896486141960) (lf 778331) (lf 778331)) (node (lf 3211569) (lf 91266713714726) (lf 3211569) (lf 3211569))) (node (node (lf 121506840682637) (lf 9150539909450900865052) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953559197) (lf 115455096930340) (lf 12953559197) (lf 12953559197)) (node (lf 13429788193594314408036) (lf 909804095509397516) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195235) (lf 909824986230325298) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13355835527) (lf 1080959579020197934) (lf 936859780147445834) (lf 13355835527)) (node (lf 57727112241161) (lf 9150449851752004452406) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241689613) (lf 108858027065412) (lf 6241689613) (lf 6241689613)) (node (lf 16980599027) (lf 945837291111743508) (lf 16980599027) (lf 16980599027))) (node (node (lf 7600842263877932630150) (lf 92368640737296) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959873587) (lf 630578720997998600) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568553951430) (lf 666607514862911496) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293443) (lf 6979878948) (lf 3293443) (lf 3293443))) (node (node (lf 12282159239) (lf 1080963973643681816) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719529) (lf 122604942622732) (lf 106115288719529) (lf 106115288719529)) (node (lf 1876163) (lf 6936642381429482881036) (lf 1876163) (lf 1876163)) (node (lf 3440955) (lf 97863783039024) (lf 3440955) (lf 3440955))) (node (node (lf 221207) (lf 9150368779262130241576) (lf 221207) (lf 221207)) (node (lf 96718788228421268288241696) (lf 122606687125542) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129856946281) (lf 936825695555420172) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539313) (lf 8117414170323392626744) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 155659) (lf 3506559) (lf 8117513249515194957880) (lf 155659)) (node (lf 2214830105) (lf 8855392010868080934952) (lf 2214830105) (lf 2214830105)) (node (lf 11953940565910645915652) (lf 14965833776) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990867) (lf 7305658332095684329492) (lf 1990867) (lf 1990867))) (node (node (lf 756683911430455428) (lf 1135020368882270286) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10994736881380117200906) (lf 131953878499386) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7583965263) (lf 990900776048754758) (lf 7583965263) (lf 7583965263)) (node (lf 16980353213) (lf 828753594659684388) (lf 16980353213) (lf 16980353213))) (node (node (lf 114909770817677) (lf 102264245534736) (lf 114909770817677) (lf 114909770817677)) (node (lf 4094107685) (lf 909832137216704520) (lf 4094107685) (lf 4094107685)) (node (lf 120410684874907) (lf 6936723444023752441864) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473689) (lf 91264028901414) (lf 3473689) (lf 3473689))) (node (node (lf 14698127515) (lf 7084306414808068325404) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393267) (lf 105013293416468) (lf 138001394393267) (lf 138001394393267)) (node (lf 7449944167) (lf 747674507178983436) (lf 7449944167) (lf 7449944167)) (node (lf 3293511) (lf 115454224400432) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 1335320) (lf 909830486070214716) (lf 7158066364012550996100)) (node (lf 1466531) (lf 7084387489496965791790) (lf 1466531) (lf 1466531)) (node (lf 13960265864) (lf 97862910771250) (lf 13960265864) (lf 13960265864)) (node (lf 138555110080724) (lf 81371108605972) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 1140957189) (lf 1135043458626453624) (lf 1140957189) (lf 1140957189)) (node (lf 26941189349415) (lf 9298239982621621616704) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605092925651) (lf 990906273606893648) (lf 133605092925651) (lf 133605092925651)) (node (lf 2105535) (lf 111055640854564) (lf 2105535) (lf 2105535))) (node (node (lf 14161191059) (lf 131951059927056) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 122604942032908) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369885) (lf 7453313342881852227592) (lf 8389369885) (lf 8389369885)) (node (lf 3309861) (lf 990883183661187110) (lf 3309861) (lf 3309861))) (node (node (lf 85837127663780156267462668) (lf 8855256896282189807644) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107771) (lf 12818350116) (lf 8389107771) (lf 8389107771)) (node (lf 13282196226605860028456) (lf 7305739392490930634764) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3211609) (lf 120953259130928) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1105927) (lf 819747502097350696) (lf 990906273405468740) (lf 1105927)) (node (lf 8486322021408760414342) (lf 119858445107246) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315480645) (lf 1004411580903374904) (lf 7315480645) (lf 7315480645)) (node (lf 2039929) (lf 828743702544842772) (lf 2039929) (lf 2039929))) (node (node (lf 5301723147) (lf 7084252365015470014480) (lf 5301723147) (lf 5301723147)) (node (lf 62125695688745) (lf 136353804124246) (lf 62125695688745) (lf 62125695688745)) (node (lf 6241820693) (lf 14966161512) (lf 6241820693) (lf 6241820693)) (node (lf 17249050873) (lf 990893079265738788) (lf 17249050873) (lf 17249050873))) (node (node (lf 954848892909928580) (lf 954855485616750616) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136297) (lf 909804096918732812) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827031) (lf 74774039003144) (lf 1827031) (lf 1827031)) (node (lf 3391797) (lf 7674647268860702900266) (lf 3391797) (lf 3391797))) (node (node (lf 121508719730837) (lf 119857237147676) (lf 121508719730837) (lf 121508719730837)) (node (lf 1135012671898730652) (lf 12818645028) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7449731119) (lf 76972793823244) (lf 7449731119) (lf 7449731119)) (node (lf 3211625) (lf 97863514751026) (lf 3211625) (lf 3211625)))) (node (node (node (lf 7305658333200028598407) (lf 963877534855512118) (lf 990902975944425546) (lf 7305658333200028598407)) (node (lf 31338833158153) (lf 116560447045686) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929465414) (lf 122609103093828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846315739) (lf 7453376399873705295892) (lf 16846315739) (lf 16846315739))) (node (node (lf 18143082815497) (lf 6715398548333900709904) (lf 18143082815497) (lf 18143082815497)) (node (lf 7718002739) (lf 105012487553032) (lf 7718002739) (lf 7718002739)) (node (lf 9076798001593970114710) (lf 666607516205088776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178761) (lf 945866977925742628) (lf 3178761) (lf 3178761))) (node (node (lf 1677910025) (lf 954868679756480536) (lf 1677910025) (lf 1677910025)) (node (lf 105565532897448) (lf 747678908379611156) (lf 105565532897448) (lf 105565532897448)) (node (lf 1892547) (lf 7674512144379207122956) (lf 1892547) (lf 1892547)) (node (lf 3375425) (lf 909828284765110320) (lf 3375425) (lf 3375425))) (node (node (lf 86441664369572614215221262) (lf 100066832859176) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 141300197728441) (lf 1004418176765280294) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129454063665) (lf 76973062553612) (lf 62129454063665) (lf 62129454063665)) (node (lf 3375481) (lf 909828284765208632) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204357) (lf 10939924496) (lf 101162318364728) (lf 1204357)) (node (lf 4362346521) (lf 9298122875837170237480) (lf 4362346521) (lf 4362346521)) (node (lf 12027736546106338197510) (lf 111063492804656) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846315731) (lf 765693305077186580) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033517067) (lf 14362632278) (lf 5033517067) (lf 5033517067)) (node (lf 12550758539) (lf 8855365002464456196160) (lf 12550758539) (lf 12550758539)) (node (lf 16174948559) (lf 108864469827654) (lf 16174948559) (lf 16174948559)) (node (lf 1056879) (lf 91266444738596) (lf 1056879) (lf 1056879))) (node (node (lf 936836693155233932) (lf 105562780467216) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1387141674337452068) (lf 990896930509520904) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 8191345281055680184474) (lf 846751500763267080) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3440925) (lf 91266444820518) (lf 3440925) (lf 3440925))) (node (node (lf 14698111115) (lf 92369446043676) (lf 14698111115) (lf 14698111115)) (node (lf 102816351084699) (lf 122605479493652) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911047) (lf 801717702841729036) (lf 16040911047) (lf 16040911047)) (node (lf 3260747) (lf 108858899480624) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483101701) (lf 756694358065217564) (lf 945859282820808764) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 9150422825756193669166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 936846585403932722) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147479) (lf 7748434233061047418900) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940491) (lf 819734300642705424) (lf 9731940491) (lf 9731940491)) (node (lf 91277957943850287122169870) (lf 119860592590926) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929206034056162730178) (lf 114356457824336) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023663) (lf 6979715108) (lf 2023663) (lf 2023663))) (node (node (lf 14161240211) (lf 9298239956233342550032) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 860285394758287372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766813) (lf 828737105206640648) (lf 139103053766813) (lf 139103053766813)) (node (lf 3309863) (lf 7674755353052736733222) (lf 3309863) (lf 3309863))) (node (node (lf 121506572230805) (lf 8855274910680699322396) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311901) (lf 108858027065380) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040943819) (lf 8117396131735627300876) (lf 16040943819) (lf 16040943819)) (node (lf 3440987) (lf 7453313365971596410930) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4764803079) (lf 11275624488) (lf 115455969345604) (lf 4764803079)) (node (lf 31338833174565) (lf 9150666020136072118318) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315480589) (lf 105015709368376) (lf 7315480589) (lf 7315480589)) (node (lf 16712130745) (lf 7674692292762348781588) (lf 16712130745) (lf 16712130745))) (node (node (lf 9731956871) (lf 8855139796094808195088) (lf 9731956871) (lf 9731956871)) (node (lf 35737416572945) (lf 138553095848026) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510330785941) (lf 6789032397843495747592) (lf 121510330785941) (lf 121510330785941)) (node (lf 17249018049) (lf 990895278289027108) (lf 17249018049) (lf 17249018049))) (node (node (lf 116558702747780) (lf 1134999473395925016) (lf 116558702747780) (lf 116558702747780)) (node (lf 8120705081) (lf 1004418175020449804) (lf 8120705081) (lf 8120705081)) (node (lf 942181) (lf 990866691792273416) (lf 942181) (lf 942181)) (node (lf 3359031) (lf 93465468239914) (lf 3359031) (lf 3359031))) (node (node (lf 8117414157133615939732) (lf 9150666010240467468316) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516143) (lf 860285396503117862) (lf 516143) (lf 516143)) (node (lf 16175194287) (lf 7674755338759085572108) (lf 16175194287) (lf 16175194287)) (node (lf 3244397) (lf 936846586007912498) (lf 3244397) (lf 3244397)))) (node (node (node (lf 22541666230281) (lf 1135014320695902262) (lf 990906274210873424) (lf 22541666230281)) (node (lf 57728186064937) (lf 136351656640566) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405666967755) (lf 120952655151172) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846119099) (lf 909808495569223700) (lf 16846119099) (lf 16846119099))) (node (node (lf 44533509398537) (lf 7895990169053459496976) (lf 44533509398537) (lf 44533509398537)) (node (lf 133603213598867) (lf 860280996443275272) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120868889) (lf 747672307484622856) (lf 8120868889) (lf 8120868889)) (node (lf 3326217) (lf 990906273405468708) (lf 3326217) (lf 3326217))) (node (node (lf 2214797321) (lf 13825064984) (lf 2214797321) (lf 2214797321)) (node (lf 1116998273120780456) (lf 860290892853379092) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1925283) (lf 666609717912698892) (lf 1925283) (lf 1925283)) (node (lf 3506497) (lf 101162049536048) (lf 3506497) (lf 3506497))) (node (node (lf 1564833) (lf 102265856147496) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151800) (lf 122606687453222) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 111225898279995991730552880) (lf 846758097832935444) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3187075) (lf 101162049634360) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 92369915805720) (lf 945859281344299068) (lf 1204359)) (node (lf 12953329809) (lf 138549740404776) (lf 12953329809) (lf 12953329809)) (node (lf 15503843527) (lf 122609640030256) (lf 15503843527) (lf 15503843527)) (node (lf 16712098005) (lf 846758097833033748) (lf 16712098005) (lf 16712098005))) (node (node (lf 13624254603) (lf 1135026965952036954) (lf 13624254603) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 117660629778496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 1004423676739420234) (lf 1728595) (lf 1728595)) (node (lf 1007711) (lf 936842186350477348) (lf 1007711) (lf 1007711))) (node (node (lf 3422724115) (lf 7822347307946563190800) (lf 3422724115) (lf 3422724115)) (node (lf 30239992635415) (lf 105012488142856) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 990866690986606600) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 828753597881057318) (lf 3359007) (lf 3359007))) (node (node (lf 15944730714125) (lf 7084333436405832597532) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 4228251684) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15503777959) (lf 936825693676109836) (lf 15503777959) (lf 15503777959)) (node (lf 3457359) (lf 111057922768944) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630618117) (lf 963877533110681628) (lf 909835981346619460) (lf 4630618117)) (node (lf 127005338443943) (lf 8855301942174068244526) (lf 127005338443943) (lf 127005338443943)) (node (lf 981897982089117834) (lf 97863514972210) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130791) (lf 6936804515414115024916) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537279629) (lf 9663873040) (lf 10537279629) (lf 10537279629)) (node (lf 131403384971407) (lf 9150666037728258162766) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206034056095482002) (lf 115455969452114) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445859000902036996286) (lf 97861098684452) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1946361877) (lf 837755296490422296) (lf 1946361877) (lf 1946361877)) (node (lf 9076653868811560468630) (lf 1004403881369075724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135028616763703452) (lf 7674692286165279014920) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3195179) (lf 936839988938145830) (lf 3195179) (lf 3195179))) (node (node (lf 88521223348365) (lf 8855301932278463594524) (lf 88521223348365) (lf 88521223348365)) (node (lf 139101174472891) (lf 114362027737124) (lf 139101174472891) (lf 139101174472891)) (node (lf 15772246187) (lf 7453331359479384997900) (lf 15772246187) (lf 15772246187)) (node (lf 3277149) (lf 7748479285549995622450) (lf 3277149) (lf 3277149)))) (node (node (node (lf 10134560903) (lf 963877534318641198) (lf 8117477228414757322822) (lf 10134560903)) (node (lf 26940786663433) (lf 102266795671606) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315628113) (lf 1004411581171810364) (lf 7315628113) (lf 7315628113)) (node (lf 8389615707) (lf 846758101054357524) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892706443) (lf 6862945479326081286160) (lf 13892706443) (lf 13892706443)) (node (lf 11215908654132681310224) (lf 105013293342740) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1761367) (lf 7674476113383164837896) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 111055641018404) (lf 3187075) (lf 3187075))) (node (node (lf 3691175955) (lf 1116988373152940056) (lf 3691175955) (lf 3691175955)) (node (lf 35737953443865) (lf 76972794044428) (lf 35737953443865) (lf 35737953443865)) (node (lf 106994141370981130044981282) (lf 6124985642184786214924) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506487) (lf 97861098684464) (lf 3506487) (lf 3506487))) (node (node (lf 270363) (lf 7822203205952626606120) (lf 270363) (lf 270363)) (node (lf 1564847) (lf 860290894061338662) (lf 1564847) (lf 1564847)) (node (lf 16040911023) (lf 909804097791148044) (lf 16040911023) (lf 16040911023)) (node (lf 3408241) (lf 97863783481394) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9740061028098951421956) (lf 12886237248) (lf 990907373990936658) (lf 9740061028098951421956)) (node (lf 101716168335497) (lf 7896071256936496496698) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532717255) (lf 14966128708) (lf 131405532717255) (lf 131405532717255)) (node (lf 14020102025499227553852) (lf 936830093601931284) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 82209907429036952849072140) (lf 9297942718657935556624) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1089973376418857106) (lf 1004400582565707784) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1794139) (lf 74771354386440) (lf 1794139) (lf 1794139)) (node (lf 3490065) (lf 115455969345572) (lf 3490065) (lf 3490065))) (node (node (lf 3959660571) (lf 1135023662652096536) (lf 3959660571) (lf 3959660571)) (node (lf 67623924949035) (lf 122605479165972) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876069) (lf 76970377641996) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 909830483788398640) (lf 3195205) (lf 3195205))) (node (node (lf 1564827) (lf 7896071247040891846696) (lf 1564827) (lf 1564827)) (node (lf 1597507) (lf 1004411579963850794) (lf 1597507) (lf 1597507)) (node (lf 140753663541456) (lf 936830091722522644) (lf 140753663541456) (lf 140753663541456)) (node (lf 3416479) (lf 7674755362948341383224) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 8117504242315940200504) (lf 286725)) (node (lf 1826959) (lf 7822347321140702724136) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 4563918896) (lf 1630403) (lf 1630403)) (node (lf 13651140118578511626290) (lf 747678905225494548) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 9731907717) (lf 13825761358) (lf 9731907717) (lf 9731907717)) (node (lf 12349415560) (lf 9298113878533520130106) (lf 12349415560) (lf 12349415560)) (node (lf 8781650092566125265038) (lf 1004417079401119814) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980598973) (lf 990873289130475540) (lf 16980598973) (lf 16980598973))) (node (node (lf 114908697059465) (lf 7084387473004291375120) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094058533) (lf 122604673859592) (lf 4094058533) (lf 4094058533)) (node (lf 121510733373595) (lf 74774038741000) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326229) (lf 801731996492890150) (lf 3326229) (lf 3326229))) (node (node (lf 10537361555) (lf 16912449560) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 945837291984273428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693605) (lf 990868890009763852) (lf 7315693605) (lf 7315693605)) (node (lf 3211591) (lf 108856349327408) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 117658683621400) (lf 7748542341442337062972) (lf 1597579)) (node (lf 417827) (lf 100067235512366) (lf 417827) (lf 417827)) (node (lf 14027382921) (lf 860290894866645042) (lf 14027382921) (lf 14027382921)) (node (lf 16980418773) (lf 945837291111579668) (lf 16980418773) (lf 16980418773))) (node (node (lf 13624500363) (lf 16912769148) (lf 13624500363) (lf 13624500363)) (node (lf 12617859212) (lf 136352327729216) (lf 12617859212) (lf 12617859212)) (node (lf 102158438020455122562727954) (lf 111057922941002) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2105591) (lf 103358119936036) (lf 2105591) (lf 2105591))) (node (node (lf 10134659219) (lf 117657408552976) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 1004384090159480844) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369941) (lf 801715507710803976) (lf 8389369941) (lf 8389369941)) (node (lf 3178789) (lf 909818389160558630) (lf 3178789) (lf 3178789))) (node (node (lf 85837127537679366701088780) (lf 7084369465202851627036) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738222026781) (lf 122607492284452) (lf 35738222026781) (lf 35738222026781)) (node (lf 13282160193960349040680) (lf 801717704049704972) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3277139) (lf 990907372917112880) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10000343173) (lf 1116999920441557020) (lf 990902974870536260) (lf 10000343173)) (node (lf 6715398561535624495238) (lf 8855392014166615818286) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7315529803) (lf 101161445654584) (lf 7315529803) (lf 7315529803)) (node (lf 16577781943) (lf 7748461254658811691028) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140973575) (lf 6420169578360718196752) (lf 1140973575) (lf 1140973575)) (node (lf 8781505959233624260750) (lf 138552693194836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995625029) (lf 122610311331932) (lf 51132995625029) (lf 51132995625029)) (node (lf 8658034801) (lf 891813885987192868) (lf 8658034801) (lf 8658034801))) (node (node (lf 117108525670547) (lf 783718697226534936) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639543) (lf 891789698409218060) (lf 8120639543) (lf 8120639543)) (node (lf 778327) (lf 936823494653018120) (lf 778327) (lf 778327)) (node (lf 3244337) (lf 93463052156970) (lf 3244337) (lf 3244337))) (node (node (lf 121508719763613) (lf 9298113862040845713436) (lf 121508719763613) (lf 121508719763613)) (node (lf 16980123837) (lf 122609640030244) (lf 16980123837) (lf 16980123837)) (node (lf 1957999) (lf 936825693676273676) (lf 1957999) (lf 1957999)) (node (lf 3309923) (lf 936846584397201458) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208417415) (lf 878304194132918326) (lf 936859780415881290) (lf 11208417415)) (node (lf 31339370061861) (lf 9298023804341949300790) (lf 31339370061861) (lf 31339370061861)) (node (lf 7315431437) (lf 122608834625604) (lf 7315431437) (lf 7315431437)) (node (lf 16980599019) (lf 990873288056537108) (lf 16980599019) (lf 16980599019))) (node (node (lf 1187857) (lf 8855193839290336739344) (lf 1187857) (lf 1187857)) (node (lf 3691405331) (lf 1004379691844468744) (lf 3691405331) (lf 3691405331)) (node (lf 999917328870719638) (lf 6567707497755597504520) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326211) (lf 7248314404) (lf 3326211) (lf 3326211))) (node (node (lf 14429642887) (lf 1116992771199516696) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184567) (lf 105013292859412) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876131) (lf 666609715228344332) (lf 1876131) (lf 1876131)) (node (lf 3506491) (lf 846777889042399280) (lf 3506491) (lf 3506491))) (node (node (lf 221199) (lf 9297942731852075089960) (lf 221199) (lf 221199)) (node (lf 96718788228421268288176160) (lf 1004411579695415334) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 62129722695761) (lf 945832894810177548) (lf 62129722695761) (lf 62129722695761)) (node (lf 3424627) (lf 846777891995222072) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 945857084065988664) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 9150539916047970631720) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 108864469516336) (lf 1630279) (lf 1630279)) (node (lf 1990835) (lf 7674593213570546450452) (lf 1990835) (lf 1990835))) (node (node (lf 1138699) (lf 14228414548) (lf 1138699) (lf 1138699)) (node (lf 12550791339) (lf 136351925076026) (lf 12550791339) (lf 12550791339)) (node (lf 5436465169) (lf 1004423676470984774) (lf 5436465169) (lf 5436465169)) (node (lf 1153060609606779068) (lf 846767993437601828) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 114909770817673) (lf 8855274904083629555728) (lf 114909770817673) (lf 114909770817673)) (node (lf 4094107669) (lf 936823495659749384) (lf 4094107669) (lf 4094107669)) (node (lf 138003407855771) (lf 747672311913824264) (lf 138003407855771) (lf 138003407855771)) (node (lf 3490073) (lf 891803990382477350) (lf 3490073) (lf 3490073))) (node (node (lf 12550627475) (lf 7600815248872875294748) (lf 12550627475) (lf 12550627475)) (node (lf 103916399583387) (lf 81370840555540) (lf 103916399583387) (lf 103916399583387)) (node (lf 7047274567) (lf 747674508521160716) (lf 7047274567) (lf 7047274567)) (node (lf 3342663) (lf 120952453627952) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 1597464) (lf 8117504244514963456060) (lf 1089541)) (node (lf 10773348921001831055364) (lf 7822257252446690033710) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1704072) (lf 122607492431922) (lf 1704072) (lf 1704072)) (node (lf 136355684057300) (lf 801722102096216084) (lf 136355684057300) (lf 136355684057300))) (node (node (lf 1946296333) (lf 702640708586242064) (lf 1946296333) (lf 1946296333)) (node (lf 26941189316623) (lf 116562057658446) (lf 26941189316623) (lf 26941189316623)) (node (lf 118211795902611) (lf 1004423677142073424) (lf 118211795902611) (lf 118211795902611)) (node (lf 2056439) (lf 114354578391076) (lf 2056439) (lf 2056439))) (node (node (lf 12013723795) (lf 136349106503696) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 860278797688422412) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839492372788973043740) (lf 7674674271766769500168) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3326245) (lf 91266444984358) (lf 3326245) (lf 3326245))) (node (node (lf 85837127663781805736230924) (lf 7822257242551085383708) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 6375899172) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742795) (lf 7453313345080875483148) (lf 7315742795) (lf 7315742795)) (node (lf 3277145) (lf 120953527566384) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1006706695) (lf 864783498371137576) (lf 114356189265988) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 131953073193006) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5033730061) (lf 1004418177973239864) (lf 5033730061) (lf 5033730061)) (node (lf 8658034793) (lf 846758098370002964) (lf 8658034793) (lf 8658034793))) (node (node (lf 5301723143) (lf 7822122127965194256400) (lf 5301723143) (lf 5301723143)) (node (lf 35737416622097) (lf 138552827412566) (lf 35737416622097) (lf 35737416622097)) (node (lf 5704818709) (lf 5460866824533992112136) (lf 5704818709) (lf 5704818709)) (node (lf 17249050865) (lf 101162049536036) (lf 17249050865) (lf 17249050865))) (node (node (lf 116558702747794) (lf 11274616856) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524279136281) (lf 1004413776973873164) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827023) (lf 909801898499457032) (lf 1827023) (lf 1827023)) (node (lf 3424565) (lf 891806189405896746) (lf 3424565) (lf 3424565))) (node (node (lf 121508719730829) (lf 131951865233436) (lf 121508719730829) (lf 121508719730829)) (node (lf 532543) (lf 6980100132) (lf 532543) (lf 532543)) (node (lf 16175194347) (lf 76973062258700) (lf 16175194347) (lf 16175194347)) (node (lf 3228009) (lf 97863783186482) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1122313) (lf 12215148598) (lf 111057923014730) (lf 1122313)) (node (lf 57728185999397) (lf 117659958689846) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465358) (lf 114355585286212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315707) (lf 7674755343157132083220) (lf 16846315707) (lf 16846315707))) (node (node (lf 26939175837705) (lf 6862972500923845558288) (lf 26939175837705) (lf 26939175837705)) (node (lf 63225878470707) (lf 74773166325768) (lf 63225878470707) (lf 63225878470707)) (node (lf 8120885333) (lf 8117233999950018412552) (lf 8120885333) (lf 8120885333)) (node (lf 3211529) (lf 990902974870536228) (lf 3211529) (lf 3211529))) (node (node (lf 2214797333) (lf 12885426200) (lf 2214797333) (lf 2214797333)) (node (lf 1116998273120780456) (lf 860285395295158292) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1892515) (lf 7748299120674179547148) (lf 1892515) (lf 1892515)) (node (lf 3408193) (lf 936849882931986480) (lf 3408193) (lf 3408193))) (node (node (lf 1319067) (lf 8855256902879259574312) (lf 1319067) (lf 1319067)) (node (lf 141300197728417) (lf 990896932522786854) (lf 141300197728417) (lf 141300197728417)) (node (lf 111225898279995991999184976) (lf 81367081975828) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3408249) (lf 936849882932084792) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335429) (lf 13087408144) (lf 891816085010546748) (lf 1335429)) (node (lf 4362346513) (lf 119858042454056) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504384708614) (lf 122609103093808) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846315699) (lf 765693307761541140) (lf 16846315699) (lf 16846315699))) (node (node (lf 9597722763) (lf 14362894422) (lf 9597722763) (lf 9597722763)) (node (lf 15772115115) (lf 116561118134336) (lf 15772115115) (lf 15772115115)) (node (lf 14027448465) (lf 108858899685446) (lf 14027448465) (lf 14027448465)) (node (lf 1056863) (lf 91266713174052) (lf 1056863) (lf 1056863))) (node (node (lf 936836693155233928) (lf 8855301925681393827856) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1387141674337452052) (lf 1004423672310235144) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 9224371956933029675162) (lf 74771354484744) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3473693) (lf 91266713255974) (lf 3473693) (lf 3473693))) (node (node (lf 14698373275) (lf 8855193845887406506012) (lf 14698373275) (lf 14698373275)) (node (lf 138001260044443) (lf 105014500835364) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040911015) (lf 828739301008605196) (lf 16040911015) (lf 16040911015)) (node (lf 3359055) (lf 936859778536783920) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630585349) (lf 878294296783290396) (lf 990895279094595644) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 7822284274044454305838) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 990896933328093234) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147447) (lf 8117369114535909539860) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537246859) (lf 837748699420622864) (lf 10537246859) (lf 10537246859)) (node (lf 91277957943850287122137102) (lf 131955220676686) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8043744303020015894674) (lf 990907379560972370) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023615) (lf 7248150564) (lf 2023615) (lf 2023615))) (node (node (lf 14161436819) (lf 756690501989793816) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 801717705861644300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053717661) (lf 828737105475076104) (lf 139103053717661) (lf 139103053717661)) (node (lf 3326247) (lf 909818391442309158) (lf 3326247) (lf 3326247))) (node (node (lf 103914386186381) (lf 7822284264148849655836) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107741) (lf 122608834625572) (lf 8389107741) (lf 8389107741)) (node (lf 16040943787) (lf 828739304498331660) (lf 16040943787) (lf 16040943787)) (node (lf 3473755) (lf 828760194950823986) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4765048839) (lf 13087604776) (lf 120953259130948) (lf 4765048839)) (node (lf 22542605918217) (lf 9298239972726016966702) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241787973) (lf 105015977476156) (lf 6241787973) (lf 6241787973)) (node (lf 17249018041) (lf 7748479269057321205780) (lf 17249018041) (lf 17249018041))) (node (node (lf 11745239183) (lf 9150287701274697891856) (lf 11745239183) (lf 11745239183)) (node (lf 62126769446953) (lf 136355548954736) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916693) (lf 6936606350433440595976) (lf 14295916693) (lf 14295916693)) (node (lf 17248952513) (lf 103361072824356) (lf 17248952513) (lf 17248952513))) (node (node (lf 1237015) (lf 864786790262095896) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 990868890211549196) (lf 3825541145) (lf 3825541145)) (node (lf 876647) (lf 990866692060708872) (lf 876647) (lf 876647)) (node (lf 3408183) (lf 93465736675370) (lf 3408183) (lf 3408183))) (node (node (lf 8117414157133615939724) (lf 9298239962830412316700) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1581247) (lf 1004400584578973734) (lf 1581247) (lf 1581247)) (node (lf 16040943823) (lf 7748542315054057996300) (lf 16040943823) (lf 16040943823)) (node (lf 3342701) (lf 936846586276347954) (lf 3342701) (lf 3342701)))) (node (node (node (lf 9740061023700435124228) (lf 12483584058) (lf 990906274479308880) (lf 9740061023700435124228)) (node (lf 57727649128457) (lf 138550679928886) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912858300559) (lf 122610311200836) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298289549712696230074) (lf 909808495837659156) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 82208726765350394861289480) (lf 95667175669776) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 837769598262853778) (lf 74773166424072) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 189124053745748) (lf 74770012209160) (lf 189124053745748) (lf 189124053745748)) (node (lf 3293453) (lf 114356189265956) (lf 3293453) (lf 3293453))) (node (node (lf 3825410057) (lf 1080977167783411736) (lf 3825410057) (lf 3825410057)) (node (lf 136352328261800) (lf 1004406080929234964) (lf 136352328261800) (lf 136352328261800)) (node (lf 1990851) (lf 747674506507878412) (lf 1990851) (lf 1990851)) (node (lf 3522881) (lf 101162317971504) (lf 3522881) (lf 3522881))) (node (node (lf 1826977) (lf 8855274917277769089064) (lf 1826977) (lf 1826977)) (node (lf 9445602264933595545760) (lf 860288695306485802) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140753663541456) (lf 81368424153108) (lf 140753663541456) (lf 140753663541456)) (node (lf 3219847) (lf 101162318069816) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 107214597963800) (lf 990895278289092668) (lf 1335431)) (node (lf 105563922071696) (lf 9150666016837537234984) (lf 105563922071696) (lf 105563922071696)) (node (lf 13893165191) (lf 120959097602096) (lf 13893165191) (lf 13893165191)) (node (lf 16980533461) (lf 81368424251412) (lf 16980533461) (lf 16980533461))) (node (node (lf 11476787339) (lf 16107462768) (lf 11476787339) (lf 11476787339)) (node (lf 12684976269) (lf 8855401031261475225664) (lf 12684976269) (lf 12684976269)) (node (lf 63227623530515) (lf 111063493050442) (lf 63227623530515) (lf 63227623530515)) (node (lf 974943) (lf 93465468026916) (lf 974943) (lf 974943))) (node (node (lf 5570207763) (lf 113259361976336) (lf 5570207763) (lf 5570207763)) (node (lf 65424633258023) (lf 74774039224328) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605909) (lf 74773770403848) (lf 68725718605909) (lf 68725718605909)) (node (lf 3408159) (lf 846767993974652966) (lf 3408159) (lf 3408159))) (node (node (lf 33537050976269) (lf 95667980976156) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150619963546) (lf 12818186276) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1108016365720617126) (lf 990868890009862156) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490127) (lf 945870276460675120) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2483200005) (lf 981891931620196380) (lf 990900775847247940) (lf 2483200005)) (node (lf 100616656707719) (lf 9150449847353957941294) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053955576127045770) (lf 105015306715186) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712130775) (lf 828743699860488212) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537246853) (lf 1080943082922508304) (lf 10537246853) (lf 10537246853)) (node (lf 855780147877691534) (lf 117661971955796) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 122609640243282) (lf 1744981) (lf 1744981)) (node (lf 2105473) (lf 97863514603556) (lf 2105473) (lf 2105473))) (node (node (lf 46731190542357) (lf 864776894657298456) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 1004406080392364044) (lf 1515577) (lf 1515577)) (node (lf 138553297944732) (lf 8117414143935113560072) (lf 138553297944732) (lf 138553297944732)) (node (lf 3326251) (lf 936839989206581286) (lf 3326251) (lf 3326251))) (node (node (lf 103914654638229) (lf 113260167282716) (lf 103914654638229) (lf 103914654638229)) (node (lf 12685107357) (lf 114355585286180) (lf 12685107357) (lf 12685107357)) (node (lf 1126030764498567338) (lf 7748479264659274694668) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3318163) (lf 846774593460338738) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 11678277678) (lf 909835983628353606) (lf 11208302727)) (node (lf 57727649128487) (lf 7822284278442500816950) (lf 57727649128487) (lf 57727649128487)) (node (lf 6241787917) (lf 1004418178241675324) (lf 6241787917) (lf 6241787917)) (node (lf 8389615675) (lf 891794094777991188) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745222791) (lf 7084306408210998558736) (lf 11745222791) (lf 11745222791)) (node (lf 11216124835161333678120) (lf 12818571332) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5839151175) (lf 630578721601978376) (lf 5839151175) (lf 5839151175)) (node (lf 3195139) (lf 114354578554916) (lf 3195139) (lf 3195139))) (node (node (lf 5838921751) (lf 864791188308672536) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023593) (lf 122604942589964) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892581) (lf 666609713886167052) (lf 1892581) (lf 1892581)) (node (lf 3522871) (lf 936846584397054000) (lf 3522871) (lf 3522871))) (node (node (lf 270359) (lf 7895990182247599030312) (lf 270359) (lf 270359)) (node (lf 1581121) (lf 1004406082137194534) (lf 1581121) (lf 1581121)) (node (lf 16040714415) (lf 7748569336651822268428) (lf 16040714415) (lf 16040714415)) (node (lf 3457393) (lf 846777889579302968) (lf 3457393) (lf 3457393)))) (node (node (node (lf 92918464454791) (lf 12885450816) (lf 115455969525842) (lf 92918464454791)) (node (lf 101166412513416) (lf 105565599039546) (lf 101166412513416) (lf 101166412513416)) (node (lf 113813078204559) (lf 12818677828) (lf 113813078204559) (lf 113813078204559)) (node (lf 14020102025499227422780) (lf 8117513229723985657876) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 82209907429036952849072136) (lf 7084369458605781860368) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8929061901273685835922) (lf 860288693024784392) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104575551798932480008470554) (lf 909801896485879816) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3522833) (lf 120953259130916) (lf 3522833) (lf 3522833))) (node (node (lf 6107144219) (lf 14362001432) (lf 6107144219) (lf 6107144219)) (node (lf 67623924883483) (lf 891794096455729172) (lf 67623924883483) (lf 67623924883483)) (node (lf 7315726437) (lf 891789696731217932) (lf 7315726437) (lf 7315726437)) (node (lf 3260741) (lf 936852081955274800) (lf 3260741) (lf 3260741))) (node (node (lf 1826971) (lf 105564391079976) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 105015306240048) (lf 565315) (lf 565315)) (node (lf 140753663541456) (lf 945837291111481364) (lf 140753663541456) (lf 140753663541456)) (node (lf 3441021) (lf 7748542339243313807416) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p32380 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ee204843a92e708b44b944838a9e120a240c54f0901121e2a78486866f0f6c19b433b87b60cea19ec3db067912d620584b487430f641d0439b87b20e6a1ccc3d907310936114824c849308a4124424f8452093a17bc22d05ed0bee11682fa897b102c25e44b7881612da123c229048d13b62a684ec89d7153427544e98a9a13a219ac3db06690ce61ed83388c67036c31942ff845a0bfa17cc22d05f10bf611682fc853b08ac14e4425880e109221fc409087d110620484408977102c25d44e58a9a1392273c54d09cd0fd61eb83f487ef0f5c1fb43f387ae0fca28dc54b0a35145e2a585168a2b152c28a45198a9614628c2c4072309457e205915ea253086c89450c78a9a431a875c22d21d543361ed90cca33f011c8b3814aa33b0114046470b8fe61c2a8cdc1e703490b0e123824d0b2e0b0a8ccd0a50855465e0968152a32b0afc06f80d701191c7e38f81eca327010420651918ad618aa39cc7f30e711d663f98758a31f018c104518d8baa17e28c5c18b03a1462610d83f8a30f017c035842aa30b01ac2ce8424a307037c06d802c881b0ffc20650918326424225cc40b097146061ee80d7218145fe10883a722fb05f40d4471b8ef21c6a8bdc66b073513be27a84ef12fd45e62e885cf0af51fc63f987f0a2ef017c023808c8973186425c51758a9a191421084ea897304dc25c5173885610bc2398424a2e310242de857a873b0f641ce516f8b6202442ae828b0f921cfe3b5873ea2db04b425d516b803200840465169a2ba45828b3c01d0119459626084cb1dc1458e354868ea2c3017c126515f8a96153425a515d8b36165c35e515b851e0e6a8acc2d3147d455e205812d09714556335839ca1df1b3c87751538da20fda8a8c40b0971453e3e886f38f7e1bca8a6c0c9056d0e7e1ec839ea2970f64335839ea2931b0433f5147843202f408a42c587ba0b128a2c3d704360fca8a1c5810b5145062ee85d90af544fe1128091051944ee217842b08f210926eccdd92276372c2268deaa277376489d844b1b9d44f62c0840ca27711446eccddd1bb2118c6e251398d5e1a9432c51378d8619fa89ac453089e4162899c225012a0a323c0c7bf0f011c163df87048e0f1e0c3b58706a26315a42b58676a14b1674852512f8da21a3a15ac5cb07aa0b4c06482b4a25b1b0c32e85c30a421a042f987dd8ff61ff43ee512b81ae0452894c3c9224f1b441fc51258d8a0f92891c21d07f1448605e80b7210e018c016511f8e761c9a88ed10b0d9a1af288dc4070a9e15342124119812a0a2a089c11903e6044a88cc1711c3d23c616682d711e1445e09b84bc86470f4c19151158dde1df2889c40700ca038c21250f5880e153c87a8beaa2230c9c852510f813a10f2886c54d215a00b40c382088e83201c3a047138ffa1c4a885c6670cca15ea884ceaf1e22095c68d51078b6a1782125c2290495441604e843ea14b08a48524f979f4a11347cb43fb87ae1b541b383faa1f3375482890f9208537566ea844f089a37926ead06708ce3752881c5b9087e10ec012866d0af544061eb83faa1ff079c07e50fd8cd214d434750fb82fe140287cc455089a371a85cc54f01c642e287bc09d0881121620382c5090a43d60358424a1e743cc82884651bc943ce23184691b8d37866f0907708ce4132878c663030a0e12877c5cf0d7943b62a583d90cea1af2875c619026e0bea874c0d703b7087408841d983b207bc0ed50e78b26015c20b50e584ae438e11790e180ee437e39486ef8fee1bba86ec0490295436e08580c0a1b304ac86bc04921ab07240a550d384e208ba868c6dd0ef5433e135822e8fab1fac3ea50cd8c9205a419c50cb83960532864c6170cea0bf2863c64902d213a2862c5d30bf9430e0f981f1058a1ad419d50c18baa0b120aac6690a2d053e0aa8015029d42fe20490be8c0342ec0a545fb8bf61aa430050bf8b7a029c21f50bd8aae169a85dc129024e082285cc5df090942de1ee82c2a16b153c2ef8488a10f06c40de80b70412049c11480c1005a06c40de9086a13f01a40164791845a427a39bc54f09091ba637487368f1b1efc3c647858fea1e4236ec6dd0f09001e00380010b2208d2859c7850fea1f2a39dc7f50e7542c600380030b620a2a857c4511f1d1e9e2d885af1ea11b8e37187a68f9b163c20a46e18dc21f323c3c6e10f0d1cce3fb8732857f0f7415f473d8e661fdc39e47318fea1cc237dc7e10df542b60b18167005942ae0b2816100590fe61eb83f8a15319a40c68516a14f032416780fea14b01ac1264a658ec2201c3fc43e7879e0f9a4b9c12b05f5021603f8085005918ce35686a905220b0a316c6330ac618b21acc35906aa0d041a889f086b30d64532834314050d661a3835913d1259e4b3897306b60d1c4af497392ce29941a2897292cf0d541a0835312cd428e26084cb1fe142862f685eb2029427e095860f05f542760f881f903ad426e84d900508ce3fb284dc455089e3fda84cc4672031425e11480210ada093a84ac1f303f6075a849c32706e108be110822e85e708a42b582f3049d424635686a5052a0e7a847c6ad0d4a062c1ce48ef85a20b6c477508da11a17ac2f38f82a11b3e142f6903aa117422c7b285ed1fb9422e2f585e71ec54226031908780ce0822842c2d105b623ea841c04902a539fe26184cb1cfd) (ReplayFast.packedGroup 6 0x49ee0df90baa41f0f0c90751b38cc646ca93cc18b22a949de307862ea4eb085c15a86cb0e821db41f45273841e1b0c05791eea1ff083c37e871921fd486e0c5921aa4e3057c31c81ed0eba0c8a075c4ab09d103a60be83d1041e03ac0d280e901de1bac937c70b02f103ae38a87110e161b9c0758178a4c349840c882f6a4db014c11b524f8bbe493a935c2bf04020cf2930d0eb24c20be2934c1e502f1499e09e820d03511a0632e8680a4cb0b4c2f9470f8e1e1d72921d2430351498e29689d0a4c3185c28b525f85ca43c292ec2e5070949660af9258a4b705a427552598a8e0f4431c82e50646495e3af86a2a4ab0b1411d824306e5494e8c182c4a4a3102c2048514a49f038c162524d8c720c8a925c01d0295492638e87a0a48f0644104523b86ca440435386a9247549168db81aaa4871c643b351b982fa197c8dc81aaa48346dc33f523f852242da91ec3d10ec21b9c1c2815705c60ce291dc239058a080419d52398956431a8f1c3b923c548de147912581c6449291ac6e10ef948ce359868e8cdf0f643375231808e43cc016522fa1e60232916c1fb022d48ae38981aaa45304ac0a84f979f2e3e2a913c561244b15c4317521d852a487289ed13d08dd488e20d8428a4431c643ba51e7a3b210328f1d1e7051e0fe40f781f323c5487e35891bca43b0bc40164189830e0624042521b851e452a90cc0b922190e1e0be8386a42f061c0c4802c870f0ebc1c35215843a449a909c18d03ad484619882faa41f062c8a5520d830e051c0ea520b8d4e1abc34752099b3e36642258d9a85430a3c15052078d9e17e2902c44f1f25480e32186bca40310cc8ffc5cd08dd19be337839d0c27184c35e51fd843647ee36b83f8a3f316a48fbc6e10e5147960c591e4a3eb47d423284531f1147d67c7844f1f3147ce2dd829ca3e319cc1cf51ef8b8643ba8f6c741056a0a2415350ef8192172c87751eb82fa0e9c0d5513da27a03f28f4c6cf2319479e14786a50d520e7c0fd91bca3cb0a3c8f1d1bd0d620e7a1c3c65f070d478636283e70d02477e3ec876ea3bb476c353918ca3b708e419d8201218147663978782a3af1d0437c45018cc610cc28051d5852616fa8e9d0ab067547460688470a39f19d428d51cd817602d401651cba1560cd28e4c51b0a3212ac2a051c7859e03248e151c5809203028e1c3e722e603f28e0c66f031e0bd41d051bf81ae46f614790b6a3771f942f951b98d0246de38d8802a36b122c2fd48f191e206aa8d9c1850a0146c614e82a4a35f035c8a351ad80be092a87fd0ff035546ae0c68518a353065c33a8518a34f04fc0d451a58422468e36583e6a3431a0434d85f2a2e71bf43ba516f81ae42da8b4c0cb08dd17d63ef85f4a2b711646cc47e58eee1f928a6c0af035d44f63cb86f8a26b175485b51258bbe42da890c5cd056d1bfe07f86ff0be9440e371877ea1f7099475a50f59eee3da42338d96a1e7016c02e82088f9307b43e450ef81fa17cc37fc6ff0fc9439600d808ca19f106c27550c3893217ea853c5d50581378609b861905f923c60548112901f0124890448587ba1212406c40922e5202e112916e858708a41614809845245a2403c03521c920168798de08ffb115489a47fb806e44f23fbc66721dd1fd61ea914c8fe70f748ad47eb85b223c23f4c3cf22491f862a690f4823316cc08c47cd8a8a43ea3e0c1f521851efe20087cc8f73102488144358b06433a1f4c3cf07d10a36112828c851708941454403880610d23bcc217214d10462008410882f100420b432587a60c9211bc223046d08d61118234856f0f5415b432187a60c821c1c3d107050f961e783e487c70f3c1f143e1879e0f82252c4050949104e2008412882b100420a441988021062250c405094112a620284a88947101425144ff8a8a13fa280c5450a0111be2a4846e8e3b1de438e47778ef21dda3b4c7790ed11d7e3bc875e8ea71de43a946ff8ef21bfa0f6c7c103d91c663e087188f3f1f043cf476b8f821ee237ec7c10df91c3e3e0870e801f1dac00747498ed61d22397c76b0e5d1bd63b586f48dcb1efc37246f78f7e1bda02cc7e100b11f7e3f087de8f3b1f843ce47c38fe61f0a3a7c7f30e9d1f663fe87fa8f671ff43d947638ffa1d8a3a6c7fd0e991f1640387c48dcf201c37347b1900e1ec23cbc8070f2d1d8640387608eab201c3aa47bd8fb21ef23d7c7d90f5d1e4e3f587928e8f1fac3a347ad8fee1eb23a2c7f70e891c963fa87248db71fd436d47a38fea1e8a351c80f0d451f9e40486a28f93203435147c790161a8a3e2c8050d45181e3f486068f871f9c303455d8f8a1572392c7c30ab91c8e3e4855c8e431f1c2ae41ed8e4607b238ec72503d91bae39081ec8dcf1c740f640598dd60162007c6e7001d1b96372800e8dbf1b7c00746db8db6003a1c0c3d107010e161e88384870f0f441c3446d8a9211b2238c54908e1129e20284a69cff133c73f517b87b245ea0aac54b02a9454e1eb9152a2c71ac48b15161845245828b8c22b22e145561ec9154a2db102c8b651118b3a4442899c5b3226544ae10e912aa21f102488751178c32445a87bc40921ed432611690c8a1e30f44878510588124412873c40121cd43061ee90c0a15314d485442c187ba0b02163c3dd058d12262a784888a27152c28944438812110a21ec4090879)) (q (ReplayFast.packedGroup 6 0x1484548490997560f641ee83d7145e29ec1d889af017a24241678b9e94b7012425f84c309962f0c5e4812d21950ba602483d907b6181417482ed1786135c0968a5b02a6132c0e58bc897a32eb459483d907ae31541e681cf17a131563468bd19792118c5e84a258a0610f218dcb290636315451283d907ae132c1e681cf1791315662a8ba2944b2e8c5128c5586022eaa512c4cb0d1a2f2218dcba3165231545b3860306360f641ed83dd07ae0c045d581c9079a0a7c5cd8b9f055a288c51283550c4628aa374c6e90f0531561828ba2988b1cc411a4c3b802a008c06044a5881a440c2524c318bda169a611c58f0b4d307e16982db12ad306e3069150982b18342bd4c0f8086479c1174bb9806e103488a8076965f19348a146038c062cbc2c1858117592cbe63c85891799180e3018b2e8dd71d643754b1d839a053258cc2db05a628da586c05500f12be62b8862a95c7183409684d722a11efe008801d02a1180e30187bf25de0f6c1ee8ae3161a2c645d18c3f00862be41238251045e09442c787290dc2169c2f48bfe95f3010c02f8af904e244f41174b1987b20f6c1ee8b1585f20bdc2b58b11803a093a571c3d907b62b8a586c3d907b64b446154b09853a0a8a571d2d118611efe1ec83db25a230ea301c2e30c0631e43df8ae316312c0e0a983cb0c612bd604d829c95c74bbc6488055179a010c66483db07ba308c134822f0e4e1cb436e86f300ee039c0778463089a2d6c6608c9f013a4c24571824f00220304576c1cf05452b8e2b4858b220a11ac20a47bf99920f6c1ee90970452080c0fe805f049e15a422c846308ce11346588cc116b6327c022809d021643dc01680c10a06072c09c4603981e2bb43018b03259e09f41818c448c07180c58e92cf04fa0c0c62a4603889a2c2498486030b622bd4967827d06062fda301c44d16121efc301860515c52c260218bb9161a4b3c1288c1495c70f6c1ee8ae304a2091c12492cf003615a458884410a06118c58a4ae380860f6c1ee8b09162208bc3968781081a118c23384bf162a4c3c5714b0980862ee41ed83dd00be093c2b4822f0e521b842d385e91836118c2338c1f17de2cca3dfc44d00860ffc5dc82270aba1c8c3c3872f0f7e094411747bfa5de0f6c1ee824704924b3c026801b0ad22c24586843f08d61efa5dcd2ef07b60f742c5858f049e017c5844aed981e4bbc1ed83dd175a2bb45d98bd1259e017c2c78251173e093c2f4856b0b4e1f2c631844d1771318e1ff822726122e6c2d893110e49303e11392ef07b20f6c1ee8c0f04a209c41238249175a2ecc5e8804d003615a42b5858b07fe0a745cd85b1089a2ee421f846b0f7e1e1c988855c981f4bbc9858c631766325402192ef045e1cb439486f30f021b8420693130bd2303a989c3db07ba169c2d6858b049e013427a8078a6174c0c5d68bd1089a2ee42c78401044e4c245cd85b126161c8430193118c0a2f0c1ed83dd08c6119c5e48b2909a64c3e281809d0976110400e930d8ad2093a985c0370b1e01543c686f30f02105c03c84f1081944f601b845908ce113489e53038b1e015401a9302a27b163c02a87270e5a1ca436e86f30dc21efc03c80770b4e084c06585e90bca44f2984c3d907ba4c1e2de80a7053930561178729182a1b84982c5e90b4d4c0e11787270e5a1ca436e86f30dc2105c03c84f30b514c068fb85a6a5ff16c439252fd8dc61e2a97dc4f3124d4be603c86ef8dde4bde394822ea5eb0c2c61d52f38e5a08ba978c17100f14bbe1ed83dd25db1674035824ea5d7006c06052d588e642fa89fc58f08212fbe28190f697c31f542e24b9795560d3c5314b2f965e2e5a5eec4d90396053a5ecc02302a12f562d8913e96d715fc2f485ac965f4b4c5ea830b060e2dac5ee8bd9165e0f641eb92d5029d2cbe0e681c917de2cbc2328be097b32f641ed83d706e14ba60e59082a5cf163c02a8416a5cb1ab435b8658a5c7163c8a152e18c0a049425252df808e4b7626b92db825a05425ecc28117b14b66306916ca5af0f6c1eb836c97b32e5c9698bd507b60f5c1818bd8a5ab188c1e64bd986da2f62969c3d907b64b4630782f8a59f0f6c1ee92cd80be091a932c5cb24c94b2e1e8865f0f8918e61d4815f0c720b941a083230fd24b263aa876ca3871b2c10b82db23854b1e8ec822ea58b010c01f8e14a58708ac11482c0a5831b4c2fc46138c2e184a91fc02d230648fa95fc61f0c4e450295ed0b7058a0a4c11e857aa3ff03448ff52bb893610ba95cc6a70d6a17e295bc4950bf54ad6207842aa13f0824944909ea567065c33a8516a563034c06a802ca55f45cc1f452ad82fa197c1c252ab878a0fe2954c21d253b0dac94e52a78eb21d92952c52d23714a8e7d88d5904d23c0a950c26d1d694a7e2c4840ca53b1b5488051b9875e46e294dd29b04ea099c781529b9d6e09bc7d85299a5324a6c76782691ee94a6e13b82711d494a666898d3504d633e294bd0ad09d54a5631b834f0ca54a4e1a78159064b18dc192529189a6146a947c4f309ea2afa946c16904114a2e0b484eca0db37643fe904708ce41b2944c1350262082289bc4ab09c9147e32e851f226d4a1e10a83b30d8a0d4c1f25285925e123c55c528387b2062c104528183160e7a908c2f3242149fe56b892f09222ae293ec5df01c6121a926c15f2499) (ReplayFast.packedGroup 6 0x1e3421a8581008210343be86e1169e13cc26f8b4925c52d3e0b98b0b1732017c103878d086a1604020840d0efa1b843bf87af0f061cbc3bd86dd081e15642a6854b0a9e104456484f7085207dc56585a70932094404684330026011421e8b4f17764d1c60b41f78d5615340fb85a3142209f40458c0522024bec16d8a9c97334ad421a4b958c1e2de2103c435081e10ac5ca820717612e5621a8b2726a631cc26f8c830d721aac2a68c0d0bf217a45654b7d8c1e18aa5a4cbc704d63072598c00108192c2e5f28b0b17d211345fa4b0b98fa4c84598420786160c441898be518b63124617827d0c1e1ae4103805f064e091c17c8389216d2bce2468a088f1b131425f915f099e31ca25bc78d0e5910d621a854d0a9e2e6221acbf1161610145ca8af3006a10d425b8beb0ff61e0c39790d2886b2e54579827106222f6c2a6854f02e20c2c5eb83130c1e10d48c28283129d10d65ef8b9515e600d4138858317ce304c5f68327261e15a417c8b4916fa0de41c48c8517fa10d4645d11f22652fc62a6854b0816445c5eb935306162c9a5f5c54d0a9e4cba25bd32116922c9c2a6854b0a9e12fc25b8b0b17d6461463384c7189a323a5f5cb27097e12dc58593211692152c5f284c7189a2fc25efc54d0a9e2f7a5cacbeb18ce2e542b4932116922df4642844d1931321e0218583099e103462ec7830e5e10d25f5c54f0a9a46142138beb17ca11645fa4b95a63e2edc5ca8bd726b62f6c98f8be719160c345938c5d0a7a319c6478463193130ce022809b21b52e5698f8b9517b60c0c5db4b95a63e2f9c13e91ad176e0c2c5f3827d0d72081c9908b2716922e5485b8c87263232642238c848ab3162c2c8858f0ab22bcc98f8be726724c845938b4918662f5c9aa8bdb04fa2e542144c338b1616442c7855915e64c7c99c8b2726b62f6c61984d926624cac231933aa6b74c7c9ad53398b22163c2ac8af30b162f9c99c8c8b86160c445eb8c8b17b515662ac827126714d561819338a5e719444c24bed8d72081c5f38c5d064e0bec17c801d071242dc12745598aa24ce401a92f317da15643c087fb26612f5e2a6854f17ad30ce2c7859126422c9c5a4933906060c34619935518b94d6e5f38c8b84fa017c5cf4bdf98ba46145ef4c4d839614ea5f6c58f0b2212fc8af8b0b09864cc25ebcc33230a2f5a585c54d0a9e2fb48c28c8a95e715342a78b0b230a2bca5edc54d0a9e31348c28bda969315342a78b48a6b309f48b0535784b209c457953398a9a153c99c535582560724841535389ae12da5cac10b22ed2c9e5938b9498630c9c17c4b838b0609ac6184b7d8a96153c04e8442964f4c845938b7d0a96153c887844d17054bfe112857f25fd4d46269915ea46b48d48a141538046054a99dc54d0a9e16442c7933aa69f008c0a5534d864e091a403c053100d4d2e18b874f0ec94d0e980822ea6434c8498c80a905494c869a1932119514d0e22a9342a69304ac0a55347807610d28fcd1f9045d4c9e993877ca68b011c8b38150a687119c63653418b22014c1328234a1a7160c869533f8b0608ba99ec54d0a9e0154029933b993246145fa453d839a152c26c853ca67316442c78b99973246145db53378d1a18c2924d24908dd4cd63cf846ea667160413885a8a66315342a785910b1e4cbe5f2918518cd4cb68c2842aa65715342a785910b1e4ca65f89185191d4c9e37085a4a64b183c991c12b05f94c862278c82999b0c9c3c84bab8c1e2eaa63ec54b0a9e443a5afcc7d16be333220ac0570b26105298fc06122354c762a6854b0a9e10f421d80230ae212f298dc6790c554c662a5854f014e16f4221453d8d1a14f2651c60f05f92d7e5af844d194517d616d85f4a3bf477c33e53178a9a152c94f53159282260429289868e0f1c1c0a2531389f21eb43be4b5f8a96153c8878b5f08ce33322fac6cb0b92085c24883e90bea1dca988d1df0cfd4c3e01880ef0ddf1bbc03e530b86320dca984c4bf09862d5425bc54d0a9612da8afc60d22bd12de09684b6a53f102c88b431b8b4e0c6c03b4b4996924614598528b889611945a752098cea065c1cf51f5a3ea4822936c2290501479e3698658a2db48d42d3513d84ee4c12179c32705e60bea84bd2fb125d332602b823499631f9c64ac7630709324635a85f698c70efc2a04c55877e0bf2289c6690a2530fe2b4824a986f16f42204c27a3ee08ba5e8c539031a15025e4c5390a822f0e0c6851a97570e2417e4ba3a18e0bea5cfc32704992e462c8926c9713163c2d446df8e661b7a5bcc32705f52dd6324928a96df1094030842e96cf1624021822e966b094c1174b2987b20f5c0e68a5a9647140c8b64a6780864a7a517c2e925a6299c5918307145d2c8e5b78313184d299e17492d314ce2cd41858b2294cf0ba45ba92d314ce2d9c5948b8908c62e425bac2e925a630ac1858b7896c311345b04b6797220c2c61f44a7824a129a594c30b08c630da533c3d907ae073c52dc68d0799129e30284a6945f0c2c5ba4909860e30aa18dc2d304690ba69698ba317a20ba45b3830917550ba69698bad16520c6c5e88bab17522e8c35986ad07b60f5c52d82e9075a0b941d28a5f14ce136434742e9975a296c174890909ae13645e18bc9024a2eb430183d907b60f5c1b6837104a219343118bcd0b22450c3e587a3094e))) (q (q (ReplayFast.packedGroup 6 0x431c1ba4e119c22094c70153f3884a10aa9f8c22b04524caa6fdcdf71bf6113470253ef8c1a18ba9f6c68d0c594fae25684e4a2bf457c1399298a7d303941044e6f886639ba9e4c4eb279213929f3c51b03f213b24c8c141132138261198e08a7cb19740bf867f236e06a29f1cc3915414f86218851aa7bf1d6419153dd84d6094c6874f3da7ba3bdc1298f3ca7bb09ac12f8e9284bb09dc12e82691d294f6e51382e514610c863aa8320a7b3008c00e80e486431d8419082ad07054f5e0b4833ca7ab09a470149c3827a05044e15257a4ae31f24f5c15902b627aa9e9c23905014f4610988e4a79f04f44a253cd86c20d2453c53cb843220a29e4c16309754f1e3cb8471081e323a6a5cee504d2352a9e1d3c304ee09ac68053c582b231f29e1cef704d2354a3f7c7d90fdd4f06141823906e20a1a9dfd35518454ef61ca82088ddf00d437753bb8556093a9dccc8f083617829dbd0ab06724ed60998208a13742fc6d7d09b1b6e36ac2268dae9ab308e41b84cdf9ab2353c22a8cdea767164c20c53b1832e063c25d53af82d20cea622cc450e4d4eb61e1868e97c32f843954cc98b2633229bfd06f1bda113c82d52f782664dfa3a2c74525ed4eae10883b50fd133ce679830b1a4d3f767ee830b1d114ea609e81789a4b349467853a58d0606b60d681dd035d1a0e36187150e321fc440091490d061a649d253a7807e08ba692c30b1a494e962f48652a747461488982be84b709d412d8e94920b24141ad834711692416482834511814e869d0835b068e25929d0ca79068a2622850d0a1201617a4804539f86c625c29cec06704994e6e9cd8d3504be342a9cdc27704ba3c729cccde106794e5e7738d8b089e3bca9cac951143e13cc509539389a613a29c8d3191dce116c6c5538f895e00b29c6d38115ad4e2e0cb83a09ddf3bbc7798ee708963c029c4c06b04954e1e67a825f1a094db6033936ca70b118c6be53838e9a1d5a9afc0db26bd4b26364821525914e064c184f515854dfe1c582fca6fb1d3c38a52598cbe49629bdc5e920a14de69bc85ed0bd63a229bcce7d0bd239ea9bbc6a90d6a19629bac42709d54dce31b81590f914dc602f805d06794dbe8c3824c8dd31ba48c9473d8e7a08d29b6c32d04994d9e9b685eb26cd4db678185ed1df14dae2268cfea6d3115423753678bd23bda964d29325920f929b2c6dd082d4d8e0198cfca6c307340a7535f81360afa9aec5910b4d4d6e1008110a6ab453c03b5353843a440299dc5df09354ce624b8116a66303bc6ba532f88ea42fa777ceef1dc6114476e4eef889a118c777532b81ae0afa6dec2bb0bc136e66de844d1b714c7698e8edd08aa35f298ec467089a360298cc45908c235f298bcedf08ce360a6e0c44f1b814c3e0f781fb02214c2619492d9825e0bea95ec21903a14ad623a9104a55b0864088431b80a61dec3c1877d0e621bd4370831aa5570b4c2d3480f8452203a242d113090948fe961923ea4e3450495e52558a8e49c206fc0df24a943be16990eea54316d4220528b84d24c3a89ec57f227948460339210a4e7124c93951c7842e471a404d2cf10112f7e2778bdea4eb00ec11751938b02464a92dc2db24e948060689200a3cb0efc8f24501830a1402923c6d7220130160b28c04a1a700d48694b9184ca2e4291ac3af2559486e1e0921a8ff70ffc3fd4119844a046290ac4d725b142a62a590a8a3eb123c06582170fd245cc07c51eb802e00648bc515fa532099c13a8d04a22f02442d8828aa053133c2064c998a061102647c64924b5321610d92aa987314cc61c4c7d8c6e0c8a627c28f2411312604d8097216d30e62558c16983b008c00a810d038a030260bc18d0a2d304e0328208980b08fc19d4c01a5322ff6139827925412fd610c80d504112fc62c8823497db184c17e48298a9e03641044827904e20a42bd4beb8422085c10a88ae97d32fa4231844d20512fa680f8451203127162a38acc928b25140a089c492db2fa40a1813d12d92fa649f8141136d2f9e109892e97cb2944064892e97bf26142788acc97b70b9418b4bd78b7a029c29a844097770f1c90a4b998bae15ea5aac0cb092217242384b49814a141c2204b0b8a96491a252c21b07ed081e10891ea83ef2c2c0fb8b2726a64c841038581086a2d2459c8b55165a4c24302812509be010c2524b3d89be4b82585c1f7164e4c841038b0b0f220c9c5a485810ab22cb459e9309008609bc328923508192d2621a840f085210ac08586b90d56153c2d2c5f9093507de0fb82070f1a1604020840d0efe1ebc27c85a526a207dc5cc82070f1a10d42c08041081a1df43708b0b0ab2137c5a491430ca2313c13e894e8b4b07dc3c6813b0b4a2eec2a6854b169f183425e45a583ee081c3c68581008210343be86e1027600ac2d28b4f262e2eee26d8978969f2d3c61c830b17952d3e2c08b4f08c62f4a5a7c559061609ac9828c428b4b04ec2a6854b174225e418584db222e30020fbcb0b1732081c3c684350b020104206877d0dc2103c2a6854b169e4d4430684bd002a05cc0fb84290b4a042c98e91f483ef017c2c08559011a09448a185a709e607da2d2c2070f1a15342c08041081a1df4370855917761694279849915952eee5cc810b040e1e345a793510b02010420687830e5e17a45b29347263a4a2c5e54b4f840e) (ReplayFast.packedGroup 6 0xcb4141548f8d761ae4a1593e8a8d3500c497543b850e0a8c04d9468a80b0dc4a0253a5a50e04f4296943a9cdf500c35494cd1cde523c35494c1280652f435a8c3b21ba52549d283c707f207c427994cb1596433ca61c48f156d523ea0194bd29865304a01948ea86f5054a1b862e9cdf500c3548e6f299b32148ac4e6fa8061aa4a5e93a529820f1c1fc81f11cde523a8bac2d3148939bea4a86b518764374a6589cf28be4e0409e80eb219e45d4a3f849b156e441c73754cb8d6a0b4ca44899f027a532aa47c6a9078e0fe40f894950d6a24b4469813d18764374a4794cb89d6106c24d9378a98f0dc4a2c4b199632531c54c54c5842a083446653a5a74a500ca4a53a5a80652f4a62835b0152084c35886b5274a273c9c08ad928be04f41db941115a203ac89b81f90b2a106c88391c8a74b0b4c4cf8a53027a4e92a64ca41059e295aa63c2cf148d5316a0194bd298702a4a4a892d11a624c409e835b274b14b49d254bfa97e2442a60d40322b14e961db93a4a97f248c16888f2a97b527c49754bb831a14cc28c54b98b9e1ac435482a30d1e2bd40cb853b0c3e189c8f554b79c7a3ecc1858ec2a96b02dca5a818b036e515415154b585060cb405b86bb0d7251a410481c3054552ce2269064a933526448d54a1875a2a02a2cc2870502017ca134a2394460b6ca504c33a84e0a0c61982a2a31f1aec35c9459231e093a515c2d3145552c6863948ea95f30ec86e54ad85a2231aa55c41b191d292e2798a4aa95304dc25d48c1918224641ad88b891830d4c1aa88c09447288c53154a785a62672520caad05a629029d9c057276523b647f88ed1205288e1698a22a94b0f1c89754a387660ec446c481390320b4440954a1859e28a2476c2d111d9527e528949d85a62b5aa4cc8fd05a224d2a47d0972929292e525949d11e945668ac948e9497292c16982cf153d45668ac82db2931292e51c82db1495523ea47892ca93b244c1688928a93725bca4bc2cf12b1523652882cf154d456655282cf149d4216a46908515560b3c52a5085a10a4562a46d48d1265307e4c4895d05a62302459d497183e22e416888b2a9330b4c51d549792e222fc167895aa92b25644c182d31179524ea4982cf1349524e1d888d2a92313d4490548f91ee0b4448a548da10a2462a45c2a307f2026c0f79460a91313cc524548798764bac060816b285552166f0932509b5107e00b8025018101b620f806ca90744040f8833aa5d70044975548198760bf2a3fc92b15a20b4c52653e78d621ad49f3434b90460d2c40f52cb9282258c4ba898712d618dc2a486c1259550764d58a77283a29c2a3ec6c115512216442834910e50c8609e865f0641500e04594029fb33a1477f830b1fb15076106941ca8f73fa42f48fe6a8f31b2c1f2547781465152a3ac6b50672509c14054738d920f92a38c9bb14fe0ebc5545263a4c62b6aa01d403085d51be56b945f1305500e8618497286e5054a01946d177618aa965c52d2595517e2798acaa807125ca1b9403282a1aec35886b90d521ad4141822922ba15ec2db82a5017602d494b90ad28bd51b6a12944b09e650b2a35c595084940ce81985e9206151a6a3083270505519e2278e6aa8cb0b445295463a8c6146aa18c60f05f525eea188a81075626f24a2c97b1289518e28c84b10a815186358829f073a5152a2fc06b0452165420386bb0d721ad424b85e1230a16dc27482a5020a043494491cca27b163c89e545d80aa516e01a90e2a79b25941a58970972f4f345cb545980ce509aa2bc4af09d151562db829ca86b50d44dd5453843202f4088535b83e24d6aa28c0d502ca01b2a1bc55f286d513e00f801b002208fc855806ca79f509c141497ba79e050c4bd544b9306512c4b7544d8e9a1dbaa25c2d112b1512655489bb12de50745505297a7ee4a5aa23c3a515220edc4d95445827a490aa21c2a505520efc14e544192de08344dd543f84560a92a16d42d149144ee89d8595085550f61d89417287748840d75439873a0a72a1ad435139d50de2b085e0a86b0b444cf543384220ec4a0b9221034950c61d883a51369500e2b69402934b0ec41d989a4a84f1aec35886b90d52509aa17c5b5087d509656b8aa705a22942a02d425280950b656582d1153950ae35d86b92853026404b8208a84f457412754258b2e0a12a11c143128148b60f7922ca84316d4882541f825a052a9c7c40b271d507609e9410a81707c4a05533981b2022c99c54118cba14940bf9410a4af056492b541b89ea2a5a4d4c13d028226a2434c4f31421208e411834f10d149ae1158229045a49aa5b7cb6f085150663cf8774a82f08441d883e4864305645ed82e506421d2aa0ac56b0ae217823d9c5490a02198c3d954138a3642fc1d05411835246de8db914888a706a40d2845f08a647faa07c52d22fd503619c833702ca092aa05c201022950261d580e8895b12b4274540783de0fe2a02c24f0509500e2b985e0a803106c27253ff81160a129fec229045a0cda9dcc16927714fee6f090c6a77345d49dc52cba596197c1d787f90cfd1ece3d987e6a48748d41d7817d2485438601a90e121a52e662ed8b98a7f31dc43a783169b8340b46e09022a52b3a0c2618e6a8fdf1fbc94a53f78816101c272523b82d20cf4863822d081618642bd47c186ca48ec11c87c0a7eb)) (q (ReplayFast.packedGroup 6 0x50445598ab524d229a41b283f5220243341dc81ef05c637848d38a82a4d3084c09e83b728222ad42798ab30d521ad427a8a2b155e2a0c07583b9279d2b3610985d313a22ae4934848f159949a609e86b10d521ad419f834507ea440453a83b903de07c4547833905c63784921851d0a4a145c5694acd8ba62ae42a486a9076e04f410986b524d20d941fa9101077207c4547833902fa197ca0482e31bc20e140ad92430ece2b34292879f1fc22b4a934c5d31572152409e8a7502b250245f58a8ea4c7174c56d89d315760d6c2a49263027a0d6c35886a90d6a29dc0ac940915220ee41fc81ef03e20e7487584f309d22b3a931cabb0a92274c354813d0d6a0d941fa9101077207c45488339281237840ad90c7159d0c8607a88c30ba6500c358892f1262234c1ad813d076e0834a0884f31256249c931890106420ee40cb9209217e4722931c20d027a1aa4358836507ea440486683b903de0b8c6f0890d234f490c28e851697d70ee4154479b9bc22dd207ac8c30ba6500c3588beb29361ac4a0188c30ba62fac60f948d17ca03d4549848f2806230c2e986b117d652345f28c1f01ea084c1ad89bb027a13cc54e83b728922a4c38686b5283644dc255923901d601a47f08157280a1e6c037926e81eb0d6c109870d059e524ca1d9287133e290c3b8877509ea04f4385879f148a504452684ab1fc203cc07a926928653f862e3847108de103c21893e6992b015c11b4beb9182245449788bd1262234c5f594a328e613cc09e84f50ee21dd4493941112421d3c38c892b062e12ac171940f121a065ca094c1f95520b3c5294a79a60e0a9251ac3b32941230ea0186a9299a500c35886a90d6a230ca60836507ea44041d183b9078e082c0f781f106720b8c6f094b1292a28d44cf82d3139d28d6a4f8a35027a2a3456c92432822147428b947e946b0b4c1ad813d14a628c49a59234920b14ac8d348c3a806288c1d194c107720f1c4618905292a28d453982d3144d28d62e383d3069e18dc51a8a5913ae26d436082e50cbe4f143ab87590ec61f1c0f4838494b32a34515c13d02b20d3c5154a3585a6267c169813d069e28c49ed8bdb27064f12515c2e502fa50249e2869d134732543ab4905983e24145158a78920b52740ac8345146a268c52c82e5027a48d4a0487650d3e4f7a461c5c7120a24bc7f088bf116a22bc45b88c30d8e0f4c31b82e50cbe48d43b287630eb21f9c0f58c7c9fc32404482832192622434469832111ed288e0b682a891db288c4764c339fbe3fa42268fe082db1aa40b68c85280630cc737c96f292e22f2619d4030d5205b464292cb24c602dc05f8e6f0ba61ac461990ab274a0f2ca15868f038a06e4041948ea74b05b4a0186a9190a30cc73785cf0ba6441435885fb2856122c2138c8f27494b2e9658814a74b06bc97d943b274950ae0b68c3328b20f2ca1554599cde17ec245816d017e02dca0186a9190a498c61981af0b9e174c88286b125f64b2c8559459036e070c141823f291d51660b6942b186550ee1679488a8570a1ca5a81fb28754bee48a88f7123e24c494384f50eea24843cf9201297624aa965c87d059e217a931c81710c60b3c4404c3382da1aa464294c697cb1b24a3e470d81960324521470994c20b3c51341afa91a24ba0b6c1af02da39bc2e980a928061aa435a88bd12b225d44a0820f01921524384836507ea0a1c1d183b9078e01bc2fd896b130e122c0be865f01f248f437c4709835e2614354816d1cde174ca0186b10b8e4bac619942725960ee41fc81ef073e026c14182af808a03020d7ce6f0b9e174c882940325d605b405486b118662f940d788d3133e26fc10980c9091e498c037804501f2030437c80990f2e48044e691c909e627220d7c16d17ca500c73786a918764bac97d81af06ca0fd488083b903e2328ca3a41af808a01bc2e985cf220a30cc09e86b1015206bc1068c330b9e174c88285fb0916030404c809b06b602a4358945905460e8c1dc83eb290e50ac8e48157283a05e431b87090e1a1d5437d8323252603e415793daa5f705b4143836528064beaa65c3b7282151a61db8a90a79f07c41fc5263a9724f3a0d7c20d126204f436083b70a5a504427981af1256249c38c91c91002065c33f8be78cbe24325f2d4031cde30cc4e88be7027a2f92619d2eb0d520f1c2fd83f506ca30ca5f2d4031cde174c94289d117ca24bc0548adb24c60edc0d787170df603e4037946929730d941435469a8062f940548e6f0ba64a14497926313a22b6c1db81af0e2e1bec07c806f25f74bac9e7416da8d225bca348e6f0bf64beca4694c702da109c64793a589e62a720b6d4691cde4e944dd813d25f652341ad85d31526032c2a494030bf6531c10f821309164bac05494bd2856523c060817b29720e8c1e081a514fe1c5ca0486fb02da03e2a34d2fb059e256497d82cf042e39bc2e785d3220a02a4358948d133e1b241aa813d287a50cc28e852302f61464526543d827a50f29d2d3a512de4e944dd93a528d214b455454699cde174c97d948d274a084c2e7910501521ac455483b7027a51240d784f30e322a7440091c92292065c32f8a7ea74b4beca0180a9042e0b3ca498959133e4e9452952fba80639bc46085d301524baca348915117a234c10f86c9027a531ca19817b291e05a497d54bd850e) (q (ReplayFast.packedGroup 6 0x34247f05029806640a2908c12f242149ce16992729b7b16dc6de52018b12480268fc1cb1a3d12b632184aca78b0d3c9e253af8c864faa8e8c5cd23a14e262c39274a56b19249d752798b3a4e22924c5b525690f0e1e19278a13f101c84f50878092421a8f7c549249144ee24991ee9e2b2a2489d42559e2a095475a53c784b23c229d2c5950af543e687c84498892116423084471b8936c69d28db108b211846d54db19b62119c7f753a5a0163fdc22d8db6804b177c2048025285d4e1e2238fec8ec7140c3b15383821610a225ec4e309794d2e451882d09e6225299ac2591e2d4c5608582a89bbb16d421d44499bba112422d904a9bbb373c2228ddc804b00948a0528f9e7a4a3a97dca1b142213cc4a7514d80be4532965c1f90a2d49be9378f8295e72bcc50c4a4785920b5c523528f9d5e3e8c12c8f10a4df3a9c12c8f0aa4d30d7c4c2526381ae0442836c597049117c62f88aa09a1341b416482d7149d208e4118aa69a0b34146844fe19fc227fa92cc95112960b444a345f38be62a8292bc4f1142136f62cb8dbca4ab344c7ba82651e1148f695187e59a4209c475b45f18fca17c274ad1a30be71f942f94d0f9af237bc0d08eb29a1708ac1514d0584ba4f749c34cf593ba27ec1688a0c84c309846858d0519ea098c67c4d0b9a1609bc12a8d0e9a17342c69a4261a47a09e4130826d1d2948f691e8e8d04ca3b3a91ec27104ae3c72900c5850b023c0a8dac5830b0e162482d51a7888a3cda8a6c59704953bae77c844d1dd5441e2268eac9a1709646854d1f809213548cb4d09a1f6347c6848cf6a1f7441c87d8e8aa20f09c412b8f149e43347c1378cf69d1f388c714844b1c3d342613882591a1134367478d4119f609646864e8f9e423b5c1328e8e9e43095c1388f20a1fb0b344ab506d954a0b3451d4fe194320b444f04e6f93fe26541d389f49c7b11f48834dd98c3252a2658c03f19d9307e1d3887897cb111c22c8f889447288ca204acd954e506c4b747e7842a20b21a5c34b0fcd1ece4388889108a21e444c86370a461eca550c6cb07d1208e54e84f312dd0d2e1a58361104517ce36585f28be31b2c2f84a8b82e238f2277d28f09de25e2544c4070855290614880b50549288e10a82111281268e147818b077e0e7a387c70f02f1230e14783c10545221620580190056052c26d483181d614fa3fec19128c51f9e44288308f330f2c87e47638b6a11d421d4751934631f2389c6bb0d7216dc14e9477013e0822351c3d10c6e0d1c17286a30ebe1da4386cc7d0e1307941c241afa9920b6c520416d9bb241b43fe846908ca412a07ac0f502da06bc229c3cb055106be07a86a9190a500c73788c3236a03d438481af0d52321460f8be51186114c2e986b10b8e1c3453f8a3b075a197c2798a9d0e261e643ec867f0a4e14849f18a968e27174c3548c8515261ac49008aa11872506a386c70d059e4a1c1d98a3114861dd43b7865f0f3e1f648a4867d08a211ba0d7c6a901ea3214a0181ae8e1303d43548c851186174ca0181af236a245435885c7126223dc48f92fb250e034421893350ee9114e07a816d077e0aa207ac0f508a60f1c5114471a2aa00ac17d4453a80639bc46185fb0916500c2e9845308e206bc38489bb059e267a384c35b0426171c09e871314fe1c34549817d075628ac2a480af01d21c240d2815b0e224f1c54e4713827a0d6c16786c9146205f4057943288a7230c2e99403118253140d7847111a6245409e86c90762505c3ba88f7123e243438c879f02fa114a238c0f502da0f041544321815e46e207ac8c30ba6500c35480f50642261445e894112ea261c4ac870d041e15241ea871307720fd48da833f08e11c4e4c38941076e1ac435485c70d6a25ac0be865f0e26258c1b29101247a07bc0f887f9067245246f0851d0a2e4c52389c65f0d8218dc17287e70ec648d2238c3d50a920edc36086b10d52171c1fa83f906ca07bc0f889630c6e11c44bf871321d60e744b5817d0cbe0b9465847138d6a13a2238c9630d62171c238839d24b225aa238c9630d62171c17190eb249a49543ae817f0f3e26049f0846e8643230c2e9832108e21c4c24789be8e27230c238832101ea498c0b685d30e1a2b3424791a688e305b446180f50642174c3869263159a1aa435a8471133e0f5438989ab06ca0fd488083b903e20ce46f084f3218e2722389c6a906b6174c4df85490d82173c2e386b50c6e13d427989c113921c4c0f883f9077226cc32f82e524ad1c4e075843b139a14fc290906c88e305b446180f50642174c3869263159a0d6c46180f50642498c0b685d30e1a2b3435485c70d6a469c09e83b709e61c4c1b283f522020ee40f8833905c6378418b87510e961e7c3b08471246a103c5ba8a888e27230c07a832124c605b42e9870d159a469c09e84f3076e152435a926907721c4ca0e8a6f14ba50240ab84e9095613d45364713842604f41db941109e61ac435a84f5145649bc5428a89151607e425585171fc214743cc8713229949a646180f50642498c0b685d30e1a2b348d3813d09e60edc35486b10d6a0fe40f781f124d20e74937941d14de03ac316526f842604f41db941109e613d45158a85151203ac54552698b8e1ad417190eb062e1d443a5879f0eaa11c49e2840f09da29ba8d3c2130d521ac409e83b709e6) (ReplayFast.packedGroup 6 0x17dc0098321244a10fa482c321138a4fba224c48b085e011422445f78a92131c1908aaf0a8a2ad42a38ab315be26fc2fb84b312ea0534a5045f7898e15242a28ab50a8e2acc4438889138a4314210866d06422abc56f85170a36150434485f7013a25fa2fbc549098e151455a848b285e17dca468ab68643131c2a4832112e91ffe0ca94c08643151c2a484c71566151455a84ab218a108c56f89bf1112221c0f18697091610bc3ff8195032e0644541802d008e021c02284db123e14742988abb120a0c823ffc5470a92131c5598545156a1ffc25684ab138a222444390c5084219b428b85310c551ffe2a484c70a8e2acc2a28ab50956431c5348ab9138a222444390c5084219b42118adf137e1a740f181eb0d2e122c0fc81630a2e146c28e8531085e2aec0379493120a19ec3ff870b2751524e022949295730cfc1a7834915722a4ca08c63f248b1b5432c50c5891610a256fcadf0ad6431256fd2450a92131c2a28ab515be14cc55789c51112221c336857b0c1a2f0c882890529914ce61e291faa48b131c2a48545156a2b7c29a8533138a488e2b88630a18b15242638545156a2b7c29a89c50a6618c2482c46112092c7e0b88b1e938b53142b084c7220a25fea4e8b63120b11645a1469fa48a19fa263c4c728221a7c2a38adf120a136429994bb139204f44bf49058a8e131c34f8adf0d122b3ca628abf2992170c56586d317bd23c610e83f28d3f1a7c2a2854715911a7ea0884c7a446131c56f44a586ce12922f8c1f3248d131e263848b2189131e2a384c7157e15145648533139214c4567851d112a225c34e869709162b2c2e184930cf6249c3ff88010fe21c64a62843711e228442f889c50c3a1894a098b99120917c634f86970a8e168c32985f1067e4d4c54e48f183d2078c2a3933901162a741da88f0a94304fca5d549d88c2116c640548da91a5322263d49d098e193425f862ca93b151c9118545159212fca4e94a10a6a27240a1814f29772e4c22c8b7aa94315142a38ac90cd21a3aa4ec68d15bd42a61e68541256531860cb86750739131e9118547098e25fa537ccbd09923202263d223138a15142a38ac9293a27240a084c7159e42a45718add14dd131e2a39223138a52744e484c707460ecc54e821b23f6448ca5d8aca898f151c91189c5028252744e4854709165284565948d19022e4c6308ae3039a32f42638cc4a93b151ca4e8a9d07ae04fc0cd84bf0d3a07a40f18697029e29bc9208ace94df151c44a88970a8a2b242a1866928c6516435e8a6f0caa0d145b9549d827e066c2a38895112e151456484bf0d3a150c0f481e30d2e4904567866928c6053c1a98add16e6195435e543d86a650f2920c3b70a5518a62b385790c512b7ea668ade95c323942498a18920b150ca6689050d7a141456fd49d18e9241656f845915c114ae29592411209533622b845d1901121e20d8486a993320426184cb197a140c662548d88b25232a62d4c5194e111464052238916488aa63c493123917c635081e306be17c2a62c44708b231aaa08c48b0d521a9ca0854c1832200b22f8c2d70be14d3e009934e890f139c27282010d6a121a910d22107c952fe0fd851aa977124c49351cf832e473a336c66d0ce215eaa5ac017005205320a9c01302a552c62e18c808bfb1b3c2fe54a983f213a22d9c5490a8e2aca04ac5490a8a02542d98402a94715242a285471592106c55a54a18a92151c55989c50ba64f6aa4fcd1f1725527622c8cc496471354591549b821220a2a4bc04521ee11fc04e8507041204240605493813a00b2a47c09b005952362f58c0aa90f151c0b884c509f251f43d187aaa27f15242a3913ea8ff1ebc27c547d8a8a151c08f84a2a8ef04b4016547580aa104a049c73b01260a340c086daa8e71b441fa4b358b122cd2a38c72f21a546ee06891baa673087499c54638c3618845cc545987b6190435e4c37814e30da844d089049d512632284eaa883184c17c543b9d0e39ac2258e768c23185430886bca857036c85b42dfa68e09ac395874705bd1d163a282de94cb197c1c38a652291182e30586090d79507687b86730b7a0e7aa0dc1470292460a890c0d12241505e2e682330fe9504e31e863b0af54abe10b92aea73319249cc54118836433c1008486a623085c03a82d5255f4abc07f42e785ce0c8a58cc2db1541278e36a935293b719a433286af0c4618849e48421221501f631f84ea80f701f4000807a91b7236c4f188e7059e2802131cb19297d0956988825504de098c74543e38b920f8a46fc5990d79236e46f82db05a2236a46fc9db05a6237aa07d2c3005a460c02f82c4a80b280c47482db143d3c7612982671e390b1e11482c6a807085c74a4b4f969e136a9fdc3ad076629ea9f5c21707cd46ee2e691ff23760ada9f3d2af01f94f1e30684b481f3085c07c917307c94c467ba93c71d493ea67d48f91099238aa3a8c3c52245077e1d986c526224a1a0eec1df03ba1d42384c7710eda1d643b0870906454f8e9fd90cca73305a464790c724f24e629f0cf691ee6118c7bb4f7fa11a3dfa9eec6b10d4a17e28ddc79f0e8507de0fb8b5e87c71b2c8dd83e2a7b71b4c2ff53bf80aa17a42bf8277277d265e4c5899705a2263208ec11f023a3f229d2c40727494f3e4c68a05075e27ca8a6d44728e13f8615d914c9a13))))) (q (q (q (ReplayFast.packedGroup 6 0x4312091c467024507ae23384611f8e024469184271f863f342c780ed1f92137c22a8fc5023a10fc235841102473d743c7872f08ce3f34090d3471d79047623380911a463f3422a8fc50ad216f47a580931e3246b415591170e761c9c75e93471eb9024e23380931f9903b623384611f8e05142fb8c2f08d23f2c22a8fc50a0641ec94490ee812710547ae4091828a119c2308fc70bee30bc2348fcb08aa3f1403780911f92140c83d9289085611cc21e843b014a15c425e82088123119c7e681eb08ce101424e80311f9a30a42308fc7185a11a47e584551f8a4b542398f4b0e12089404885b11e32099402981230aba1cec04986db222e0474090849f05660ac471784d91d7a281c87080ed23dd157639390d31d79048e02982650b2216c40488225080a00c42bf92ff1016157439086ed0f960ac439986e500ee01e42d48b91024603b437547098e1246120a2c46708c23f1c22a8fc50152051424a8763a17e0a920a2c4671eba3f3420a8f190bd215fc2348fcb08c23f1c10584551f8a1d8c12888e7084e4b546918f4b01de1f3c2d69381097e136475e8e2f02e205123e7c5b1012200c43e587d10f9e1cec37986f70faa2f5403d80b10b8a05c492148e784a23f347e18c230fa63af43979346882b119c2f4857f08c23f1c2348fcb08aa3f1412f85910b4e1f2c39d86dd18d23d2c05392d5082a3f0a3b1cf5d03e2461c3b18427021e3f0c47385031f92139c26f8929142602bc16a89cb04362a7a473cc3f002602323b1cfcd1eba348c215919901de09dc96a8473230a49e447390c70ec645ba20ad0e7082a137c2358a251f9143be2698fb283d73f0c0f58f5ca1c7453c2d44c3f888242bc61f41eb806207aa862c45508ce3f14230846b237642fc88b8f4a8a0b16e42828440a15f30dc892843ca0fb51fc3c5507b814211dc21e470589be3f0a0a2c57f0072434c138872d0dde1c1437980af00f2002c0a24fb38c1a37ae28184ba998f08e4162419d833a03da657d17301f51bae0ac86eb2789327610780af21dd31fe1d391a4835705f41d781aa98f341f42f3907a8f371e6c8664c778ac2488a48dc91b11d60b6c502491b85ae0b6448d4c69855a445a62bc503242931161e383f898570b947d94c2183ee182a604c54d24052fe61e280bd05512f2e16d84911d290e060be8380975b086c99c498982d21924866833d04720dda0f0cb9713110406023947681f703ec0f0810096b32d0416a82d712592d0654b8b17953a13c44b74adf930612344ba4699889a42ba1c2c69907092b7606480fc920b19e44824abb8cd644ba55cc3c728e528a602989c58b022ee24bfc6d5190924262af856b0c612416326862c90ff19349854059875a0162252c6d50949210e16c82330192172c3fa91d701fd1fe61b386410cb11fb62b4857105fa503222fc45f08ba373a3d6c7ad08b6119c83c47ada0b61184827475f88b217923adc1cd05511d2e2c485831fe91cf627182088e47116c2338ef886bf0d7c9cf42c784560b1a384d0c721491c0e647927925691c0636983690cb11b7e1ed8161276a19f632083388c0f45e42fc42358dbe08d22fbd2d31856302430385f718fe0f6435d86ad07b60f7463c85f90bd228cc1728a288c0f31fc1ec83dd260e31a430384551681181e14f92d318ae24245d645f78c060ab45fc45e5900a116c22b8dea8b1b42ec2a9c04702a1143e94a84cf098a41521c1c215042e22f20f4c1e917950c561a288ec83d703bc9df41e998ee07ac2f1850f162e16245af81e90ab24c0486941eb8a1e2c5c0f5858900860c542a78383195e126c0738c2104d2438a1c1c54b0a9e11141c1450f8b12010c18a854b0a9e2d7c0f48559045e1ca437085a70bc6143c8878caf088a3272287c54f0216126a1c1d10f19390c5663b8b5908ce331a0f5c54d0a9e014c02a932883d32d7c1358c20830702440c141e5832204e20c1c1830aa615440eec73d0515060e11781830e4e155c39d828a8307311411741818a1e142426d4059868e0b9431b865f0d821c242fb81dd0e961fb43fc87e917b60c54329867f0cfa04ec01f8221099a15fc28e81eb0eca48d487883850706079c0f281e902f606040c185b118fa1a8c3ad875f0bca16342e3827104b21c8c0a287010e061eb427c88430e4a1b6c30384df00b11c8e27988430e461e2c3c386e3120a1572421c84310fe086c3aac3c503a91c8e3aa87a90e46241625186068eab1cfc007828b00b2173420845c7807e4d0a0f5c65f0d820b941a385f70ff219f431b87ed0ca61c240ee87e90eb24f1463e81eb0d46171c2f2896f13061c3636b85f883bb0d1c17281dc8bef1d543b0870c8a870ef48aa452b8c7e1392263c6250c3a15ea190c3dd0bba1af20f1c219017a075a09fc9c5098e15242a28ab51112221c2a38ab3218a10843368adf137e0c8431f813f095603ac0fc8975027a145c26c94ba827f1524263832115be26fc34e81e903c61a5c557813f0c362aec9208974827f15242638aaf0a8e2acc190863f218a108456f89bf138a22244438545156a1a742a181e903c61a5c2bd8975027e053c56e8b8f0a562aec3fb8ab70bce2e4a295c52b07460ebc541829724110c862a38549098e2acc4e283210bee07e4317860d0c1213a22fbc9c5098e15242a28ab51112221c2a38ab3218a108433689050a36) (ReplayFast.packedGroup 6 0x48042fd938d097e2b5c6078ecb0ca23bda509c5fb1fde413c3288ad6940f109c31483ef04a2022449485fb28de106c25e49298bf64d9c8da85eb008608bc3968781081a12fc26584c317be133c20d93790bca49fc27a8ade8bcb17ac2f285e9142641d468f90708bcb41cc83c9077025a465c0e585e48bd717ac2f6937a8bd7413c2f5905a87df18a40308a07214a0fbc355c6d50ff10fbe8528629084e17ec03083ef0c920234355946e87df01842ce911b214a18a41eb83ef07ea44040f88339011a005402282a51fc20e245f643efa14a18a421385fb12521aac1f7816928dd0fbe3148929008a1aac15290a5067232441f782a899230fcc85284270bf60e246f090c728dd1aae023842726ce32648504629884e0f5c2038087011608749a986a70d521aac36a8c91045249e485280d7225645bc62493b70c51324604584270bf6272c0128c9126ce428497d816309d204b464cc31126f132460458a1898d305cc9bc4a4ba10a292c4594c5da10a22cc27a826298530d044b84b03954a0e0c5398ad90c722a3248cd40516060b6416b8918960724cc16a8aaa94c742941624a0d9246298c5064a9fa49e42fa531c2d51531291e16c82db13f50456314811493cb423481948e993ca0b4c4744a378c7e19241b94a07804a259600a808c9253018404648e78052008c00a91ca911725941a98a628b8b130c2658efb025a3802012c5c511161164012888b0bda17142c089cb00c2101c4738e970b22169c3e587d10e621e0422d8d8b0c523a841568007088a115c2068ef31e02130ca49809d1dfa15d464c48e7804a222c2e285811396010c62e840d088a115c25f84c311ce16446138b8291cf3cdc7a18fb31e81222e01285c50b02272c213888b1df2010c96385810bca103402284bf099e132c73e90cb20ed222e2c089cb084e17a44458e930b22169c3e5873b0e620a2c74e8629262d222e2f48581008608bc22684630e5a1ca43c086e1081a169c25f84c30b223ce479a8fb31e751f562cc863f084917962c08de5007a113c20690670bca12fc2618fb320e5171601284270b8a3cc482885910faa3d5c3148dcf1dce2e0c8fb93468fab00942e28f310b22109c82889cb055a3b9c8da8b830f961f4c398872f000e08ba314c22b00c2101c022948e8b8b171421387d504563b7c3148865888e3b723eac9cb004a17a42e28e910afe16442d387cb0e761cc474d828b855a16c45f88009051518a62138edf00c2101ca4993188b8b00942f4857f1396109c030840710ca222c11787270e561ca43d187d50dc216b42d3864d0aae16442e28f29088e117433c8f271e5a524c04e90ef0aea08b431484411e563c6425f84fd094d222e01f840700c2109c4e5802510ca01142f4857f11163ca4731859111ce169c01687cb01361cec7a982ad2161222e01f840700c2109c4e5802510ca01144458e0b11ce00b405b814a91cf011411590d50545222e2c88b830f961cc40038447055a222c11592c521ae0a8a445c04500c2101ca49802d01363d42432c57f10ca4d1c1178d8f1b8e00bc2c88b830f961cc40038447055a37144948d9290cb17a42bf87290dc2169c2c888e71e51009621387ad140e46d44e5842700c2101c0228a9f005a0094607822b0bf6413c82d88650bd64fc48928819091e222a012c22b0bf628dc1608025209e416c2f5889e804b15e42b38025148d28de25f85790ace08ac4328a47160611642678a371cf52c0e25f84c3099641fc6f5908090cb08ac2fd904f1e5e416c7aa85eb055a219254fc09d148e28f48274a47948e23cc222906e948f52cc83c4a3d91e6416a51bcb0305451eb63d68ded14271eb45098de291e711644794315862a22ca512c8bf068a0d6c1a989031266245c320924494271eb422c8dcc940f109c7728ef708b23c0a4e5c4271e7a1bdc22c88f8925308ac053802c8aa704b42a948f991f2097c1358e9691f33c0c1298f449017202c1b9837701620874414842491e7111c82448e788c2363a405c11d084a20a410e836d0ffb190419e47eb948e28dc1668a988faf1f5c16582c912211f5e51b82d511e51f3e3fe853e8e7f13649b04733808a42ec084808c8e43380c1848ebe8def1bdc748825f1dc91bde13582531e5d1b9612f8d888db71fac37286da8ddb07cc16246e585960b2448b46db91f20b5451e455d891e282225ed4c31259127e06c80d3087d12762358e8d04be3b3a235c26b1e39054e05b81528873175407a44158552101604d82a285630aac93c4225853642da0f5c6a7192105d621c8736828b174ca3541238c7e1962090c0d70589047631f84e881db124c93240b18c924f5a049c5031bb102461d682e524be4a9c926407781da1f5c2338ebd1eba024412893890e5a1bdc37987270e76161c23380931a4600c42308fc708aa3f1423480ef251601dc0b88175001201540588fc325aa3f347a585e90b622f5492185c481db119c048825101d9024e048825108ce11847e384271f863f342c780930fa603b639793891d79024e2bf82510b4e17a47ae4091828a119c2308fc70bee30bc22a8fc51f9a024469184271f86163c0768fc909be04740f580a10246105c208800b08d610ec27e80930f52128c25f84c50b1a38ba049c46708c23f1c0488d23084e3f0c7e6858f01da3f2426f81230822024c39f872f0242)) (q (ReplayFast.packedGroup 6 0x18451283d70b32086c565840708360394886459981e628941b584270bf6022c45f8599067e01bc4bb8ad7139e29cc09e81590e1e4f124bbc2e3084e17ec0798a2506d6022c2cc8115004a008ca37938d02c612b425784e90d4e1abc4bb862b0ac2292c1d183b9125a2b5c4e78a5914e5292e1fc82a303de50e24bbc3c712ed289621385fb0116456246ac8d5059e26824bbcc3b0551240e04580f3084e17ec481836b22b1240e26e84270bf651ba45fc213125916660798115004a109c2fd81910b32022c1b28369149516660798115090b272c21385fb143106460588175826e431a08ac27d24f103ce5038929084e17ec030840701e604540ba859904a202240458281032222cc84292ed219a431c09b8de106b600b485084f5082a0efc9a489cf027a37cc6078e3e832316641408427047212142cc828104720454079896702ea240c01185990116106c08a84270bf622fc857843f032212cc3388517271a14cc61d8db0917f05d4481816300461664140823925de022c044841b0a9a04540798a07084e17ec0308407117e29e41d182a901820a8c90b82b90412421c0e29381095e136a481c40700c216640448a07005a0a0411c8427082a0a441d182a5292622fc242c485214122fe2cc82810462022c0ba841b022a03cc21385fb14f24e844bb8a25120622fc964891692ef25dc53592c9152929e655e81e1126628962478fef2016239e2268ffc8b3305d420d85990e124294866813724f201846f088e7051e467415248e7940e018420380870c532904016459982ea0454079842713964ad42fd8359214228620bac11501e6281c2138061080e05d435a946b0bbe03d493c89cb004a00540118ab682eb04540798a07084e01842038175139600941408015004618a46148a2507b6474c47381610b320bc40998425249e526c53c4c298c5205d414089cb01e6109c2fd88db249e2c0e85f82c08c5305d40128023002a0a044e5811501e6281c21385fb00c2101c31484250b322ade8e98a258bf60d6485093948c53493c39b80d911b505d60ba84270c52289455b8ed11d8a11647654ab784d63fd4804845920292896213929b04ea099c77284591ded18a608a92fa82eb045421385fb02ea08e424290a128dd121608a80f312cd05d6045811501e6109c2fd8a4a822b045451284270bf6281c07991390112022c8ac8239090a02a412886290b3a101c037817513462adc1e58b590ff12ade4458b03083624b45528ad9076647d455b4b5985260a8a242c427022a0224045937701e6018420384850bf648fc8ac4485884e04541288089011618a451280f3140e17ec5ac8485026e04c433e8db11117222c1a28c28890b094431485fb22b2284c11881f70b3a4ddc20382392226121485b85bd0ff2284c89c85fb13462c0e5818aca96b305d408a45c58b8a3b8a56fd07f08b241c2314c92926ce42842f5831126f2303c25f84cb09860c34181814f02a227940e6812d025631e47e94115944a16740798a07084e101c93c8115008a011c04382a50526131c314841b16b22b7a624c8bf05aa25c25acc5fb16b12b7e2fd83ef143231a485043ef9162252c16d8950822b28948529279046207dc9bb842700c2023406b916f07de086436f8114944b01842138281004a0054512808d15be451a512c025002a0a041f7c0f3084e17ec0308a2507dd2b7e0128015050203cc21380610bf6289604680d71a110fbe1f78a07845200a401243efa6ee05d41f78a250b3a281a512d37702ea03cc21385fb058a3422509c1630239281e030911b26ee44e40799279214a516436691bd140e284c02283cd0551284e07983cd01820aa2503d377227251643668061080e021c01686df079a0424154473d8cb21b34318462980c2109493c90a50e12433409b828f19450fbe03084070026008c012923f24f1089630684ba82eb4ddc89c80f3084e101c045926d0502087c11892ef0b3a07dc11284c707de05d48c2863b0c5242dc2df92ed014a4a32314d2ef01460a6c31482088c77027c05085be87df0a042ce926d080e089426380f3011602242138061005a188c11881f725de087c9bb913907de42ec36f928925da136c85b85bd0f9d0fbe10083ef230a18fca2b43ef8bf6038c8ac4225850249b4045808901e6109c2fd8061080e18ec1008225005a030439e847f07dd1cf68c2863f09d212cc21e90f8844b0a0411280dd230918ee140823103ee087c9369377227218ec39e859d25de101c01686df25124bb485b90af0b7a064428b87f90a8118ee14093770e6e461411280c121f1089610f8281044a18ea39ec09d140d18ee203926d050216743fc8541046207dc977913908364ddc31d90f908760294050873d0a2d089611881f7043e089432c86a902ea461431d90f9140f029c152417581ba05d2112c59d0d6a190431f92ed22260892494d1b524023b9c2bf8ee48ff3186c310857a8c774bbc62494290c5305a497643efa1724562079c42700c2101c31483ef011249b4140859d223624a494e86d503e6086c1fa87f90cb24bb435a863f0c76121485b80a70b7a45c401684c70c42281c0a785fb018215046d887ad0ebe17b451280f31ace0c446be4a07843607c40f7814f07720a7c17c8139096a140c402492987de02241288629084e24a45038adf142532461e2914495bf) (ReplayFast.packedGroup 6 0x6a617f840708161b9c5ba912903511b9e894883a89db1f0441d887307a3086c94e42ff8aee159401591e305fa1d9c43841a989e620f20afc8811156205c28e8ca50aee00ac203840b041e36448f1815f05fe0bf44128dcf10d6219c2a480cb075a04f41e8817d0cbe06a438887190dce20040ab815b229221b4439863f09d920962bb85650ece21d217fc15f23c6205c652802b0aee0c6417f819b104a223443d85491b1120960ac820f0a3a0edc09e8345104a02bc0d648258e2a1c2c0bc806f1511057e40b8ca502be032c412415fa3c6205c0af881f1b9f15dc015856505fa1d9e5f8862a82bf32943b391e302be05f441047678a9220920afd1e307a6083c419882102be07b43b382e52469057e2bb85650ae615b4203840b02ae057c27388269b232204368918d0336009c00c80c11b213716203840b02b2056c4388b75112d36466528409093643e2624c3a324cd22ae40b8881189244a445548ad914a1b1c45048ab9156086c94e866291572eb46528857093622a445082d91b22170c7d246638aee159431543c984360f248a94185915621ec446889d115a20cc43a85c90d8e0f440c285490196198c10993729b2711348314c49804e00640608c489b23123c4444d8f8dae46326c4c2e5109200ac00c88330296056409e8345281238626c0c6d1077a501c8aa4d778da64632652c5df080e10240718488993307e40f881d498f318fc9fb4c69831a4942624c40902d930a607190b4982b423c8c44c0f99463784099815497e30d9c320833903e20fea581c55f0ad6181a30ac61509692be6852924e95bf1b5c1bb4abda63a4e5a55bc6690c4612ea556c015002606ec0cc4a9591ca29e616d89fe906320c42a04a6b843a0fea52cc6110975292e4f082cf13fd28f61df918a917f22fc50c4a2588ce113c6524a07943a27d44ca82e5041a14b4a22449d893a360401e8edc893b00ec0218dc488d716ec1c8829c84b711ac12d849c9397097c74f46e59396094c37249cb9b2209ac6bb484b90b2212c168884e92ef0d4c1a289e892cb328c19e4951880e108460a811c928750a49f448bf91ca0b4c4f046ed8dda0fe2432c589181d202e324923a87df0fbc16c82d711711eb649a82d515591cce16b89108e1f24b416a8aa486630cc49de47099386050c4a1462998922542224c64103031b3432c4115929e286c27a8a0a804b01842038a07022a060404380250c5103ce85c8708804b008c012818101160454079842708921674888936d0e1e079438490af21711c3e22480f30b3a018488d81150302035c04583dd140e101c944821d021208641bb848522de46f415482930ff20f32242c2bb05491126224818101161212012c1150302035c04583dd01e6281c0308025025a04ac09381290e1e0b142ca880a8e1f022c1ee8427080e167438490b9224a526c41485bd225608641bb84c7029d009608a818101ae022c04383dd01e6281c0308407004a052c2ce936d242e086488d82088893112408a8181084e1c3c25f91af029d1c3e2248061084e24a407981150302022c9b385eb01ae0f7460789cb04d644445af873321160c1c4f2870f0f591cce21393670bd624a4607826b0302022c07989cb222211247ea9079060e279439f846320e91c3e0e4873321b9112621393670302022c079870f26f2272c13591110616422c7ea4181822a03cc0c0844910ca01840468181089217b421380450f59219613e924f0b8f124c246891e8893109c0798115030211240308047011a09f492785fb0979112603085c704a206044328449011921964e58251140e01842038865230a1c2485f82a5292612cc8874865939616740799359084e17ec20d8acb125a0b545528367130613cc56b45c7830203cc21385fb0b8e09f457045c7830204544948427004a008c2e387e10bcb179477384451de5179622c88648b8f008c3f090f9187617942e38459088e11747309047039e0c4c80c45c78b8e111460784cf1ced171e79885c71cd517962f28a3c8fc3493ca178b028bcb11646078599899e3a220c0c115055603cc5038929084e0604128808904fa00942f287e1117e259482785991cf525964b28f291cc6171e2c885c692cb010c607822f0e521b842d384cf0b22383a45fcdfd1d263b7c77b84cf008216448b6840c8fc3008c2138061080e040449487e11dbe3be498b8c3b0396118c77a47e18fc21f2c3e987310e5e08bc00080431e522fc482747e18fc23ca49ae904e8fc3303c2618adf26ba3ce22f2c92926ce17ac3878c0f008612fc26584c3045e47642f2418180c2259445f811501e6281c2138061080e0094118859d0fc202348bb8013005e0aa4152818105260fac4bb87ad0c9a17ec51293671bfa3b7c26784c714192896494826b0e1e08bc8fb85ac92ef0aa41f583769207158457c4181a2ee4d64197936d04620f7415482a505260a3c15c8fe10412240c1b383c5078e0fb40cc86bd030218b2481c2a906ee195c3fc945918420f340c68676917f01848ce470f92524d9c2f593790b33133c607429b853617648b74115884e16649b385eb008603cc08a8025004600544e58a07125201842038c0f045e12fc26184cf09961cb49bc8781020217942f68ade8b3303cc08a89cb084e17ec50c84270bf6022ca4a8903011603cc08a80250046005450384270bf6))) (q (q (ReplayFast.packedGroup 6 0x2a40138019080e1934215842900de12a40858495018245ac0e28537253a220440b882f02be2224454835323e9081e203840b09ce4fdc353800f040e1ad4100817b080e102424480bd0b490d2e7b48f6d089a3dda103c49d27ee1abc204840b080e139c0fc851b16ea14fc1a5820702f50d2e2bb8470840f31e4013800f0032030424c88ad093a4fdc353912314462204203840b09ce07c45ba834b01521474103877507ca307c42242078e3221141038878893b4fdc35784090816101c27381f90a361a3429f43fd8eee2292010c6c5255d003e010800e819f0aa415283b9053903362e485cb111232944314021880e102c0668021019e11541fe8dc8819b101c20580cd0cfe113c6f384df1ba50ff626f8dc2819f101c204840b103d0086233844d00410336203840b20aa137c8204021880e10242058dd109be375a007c407112e4fdc35a84090816139c100848903f21abc28083d302ae31e45ba80210a3a0334456856d0ae620bc452820d03361024205851b05c60ff444c8889114205fc219848d0b92127400787b30f760e7438d8c48819b008444b881b0336101c9fb86b50812102c2738201091207e4357851b0a0231e428e853b097e20bc4528157081222644448433093a0334245848f2816205a066c17f0a8a08341e983fd001e1ed43db87bb0eb21e7438e929323fe032c11888632302205a007c17f044e1f3427f869b024a4b848f787a9019a033c007481b8ae615b62b6882e8ae731e42bb8565108a224429b862a89fb473c29f40d18daa0fe2010c0d10042225a252c6d52311008640d802109fa15cc422877702bf229445483b302be220443184a5108e086c94e91fb10e220bc40b88571142084c24980751085206e27e88450a6e200a33fc4070812102c83484df20bd13f627e867f0eef13cc417467f81a2225a2b9c5730eee19fa27ec0d109fa225c401c89109e220ba27ec0d1112e13f401084070816200c33f881b09be35fc18984d91ad1206e6c2831309b235ba401c81b1005207e82284df2079206e0cf85770056101c204840b103e137c26c8bc31bf20ec418682fb05fa220440d8e40903f13640cf8577005610242058bc31bfe0ec418682fb05fa2204723881ba39e0d9c44d48038ae61dde22784070816407426f90168e0b124c64e467f880e102c6dd84df1b7d198e05781a689fb13f40cd853f0c4622922b9c4070812102c81284df204d034663c88a50042101c20584e703e207e428e882f09ea224406884d903a11406203840b16ea21c21a5c33f0695034641784070816139c100840927ee1ad424481f90d5e146c5ba884510e22264444820d02fe0f4c9e285450dd61d7406580d10ed6205c4318501237e21e22b6cc7909ea2292010c02118f21a3433141858fb21d5a010c87b112200ac00c88730e0a009c2b9840908161a3433f80210ada0f7c0af83c50eee20fc0c288928eef0f7c0af80270ae610242058185105515b6401889880431c1434685770aca18ac41d833f0ae615b401088271066207c3bb809111020ee441040218e0a1a342bb85650c5619fc41d80210ada206c0af8881049e0dac1e2883f107a214c436885d027a382241fcb1d178520ee1b388811006226440dc7771151200e204840b239e14cc1e647778a3a19740ef882e8cff15dc2b2868d0c560cfc1d1851d0056102420582fb05fa0d9c8e78881115619fc4248833113a04f40bf831726fa499a33fc67f0cba20fc415813d27f24eaa33fc6c503be19fc40d88030eee4eaa382c5770aca15cc2b68705104e101c41d888d182a2a2462a844f1b5a0c446b44c55880e102473683111ff12a262038feb0622397a446c4090816137c544888d0812102c1888d6f1cca113c7384c15880e102476d8ee9089e35fa446c88d1dc12a26204840b1ffe36cc2278ff0915715dc0158c548e0b147434688970e0a14cc44c88a90cba077c1e288808e0b20ec544870511562f0e203840b1c6a137c71848ab881205cc4554a8995122c7609e88449513102c204857700560bf48e785650d1a18ac17d8641074614744228899115208349f291e70d862282455cda5089e3ed2382c40708161c147e4488d9b0a113c776487b897e15dc2b2933683ff07fc35e487589b20542439c1cd029520ee26c883a90d7190419b44a9839e436a1fbc5470a8a12a21a5c3f70695219e45485211131211e36a9122907700ac00c8b1c830700ec0c148378daa0fd2412cc8b045d1c5634684da8e03190438046e7a1a2103235cc2d310c509562c98c948353096c12a4185a39e46c20bdc4070851057e0af8185035222040bd821d07f215dc2b286d50c5505ee00c802b0296087406b83dd0aee00842b2856d08160e8c331929d07f6278c126833f26560b1414f86b50d7243a403793f702d618c410484db02f61474422882f041a04f493387150e1637140bc41a982be2eec440418582be2fe4440415f9102057c0d486e7108a0c6440b8ca50812102c8f19129190a1a9436a8bc3030a229402c887887770eec60a47679922321436a83728dff0f1415446e7975a2112276c6c709d906a60af8881035222aa276c0cb0922172416c85a30dfd06a60d4882e85ff0cbc12641a9902e0bfc0d484ed22d61d9c41283670dcd209600c802b0792052c41b807506ae33a467c83130d1a34a23b3d129108d) (ReplayFast.packedGroup 6 0x159c2fe862a80632054018848f110d0f4e058842484bb12ac2734233858e032468583a30eee470a018c41f1a160f1411988151a1600c41e588a68063215c68583a3058e08a443e88870d8a471c9f587750eda1bf43cf87410ef24744890803104ba08a4116886f0162225442a825507a61cd445186f309e62c3242bcd0b07460b1c43e88870d8a4fac3ba876d0dfa1d043bc885700de2154114828284670b1c1198815059e21f2581c4b1028e136a544c4ef17be2b12523c069182528ae05790fe941b065c33a92b309720e724edc86d03a5272e11881f722b9237e070802c91b702fc05b8760915b1a3430693b122a9190e2728c8f0c860bea455c1290362052a454d105239d1a0636185c30d0116b601b92e700aa1e3c36e86f50f9601e427a92e28b5716b42a885aa914b00cc97847f98b2a237a007c00f0ff122860078b02913b003c9294101801e0402263c00f098d226e00794928cdb003c3364607801e181a3ffc00f0ffd2266007940e912f003ca0d4893801e4862448c00f242d223e00789da911b003ca094889801e474a442c00f28c5220e007921c8313003c0c44881801e513a43dc00f173121e600792be90ef003c91f4875801e4ac2439c00f24e121c6007914090db003c918486b801e4732433c00f22f1203e007880e90c7003c88e4841801e443241cc00f221520b600790aa8ec3003c8564085801e0212016c00f005915ee007857a86471dc43b687590ec20c8a3fed0bf215e3774a154179878a052a0abc229035208a4128822d02ae0dcc058934a82af005c685801f0d1a00a4311815102ae05e43fe8eb3099a223a3fec22d04b20df61858f6282af08b41148f071d160c2c703401f9a1615e401485670452005c315863102ae007c1be8e07029613640e48f131e1a11946c6437d84523a2c116830b1e0d007e12882291a0a005c00f808d058e0b34861889e82af0b1c115815704a60ab44e54157802e342c014815702960724a1f4233878a342a0abc2c70466342c416815707d60fec0bc813d078a20e20bccdef04b238aa0abc2510452341400b801f011a097419f8d0b07460db41be87fd10fa055c1f087710e1605e4a1f80bd027a210219ac2c7055608b4114856f04560cd4a0681f90d5e0e8242fc63f23cd07fe0fe81fe8ffb08b411487fc90271b0c40944a9808a12a2425c04710e91bae375884a90bb180c610475f89161d7a173c043166905760ae82e690af0b2ca0b485380de3002424c09b28c1211e2ea8cc6908b085c58c4843827e2e1241fc13f183120f609f8c6e907704fc5874837827e32ca419c13f195920be09f8c34905704fc5df4827827e2d42410c13f1969207e09f8caa9037003c15582c72305205e1d58a2a90270b4c89d4803842a50f212ec25d21f51f9e2cb918e80db0384036434986924b223e4d12527451eee6ab81711d0d1ede16387b7059e0b4c44147b790260b1a3dacfcf00ee369a39bc0d90e6d1a5610b86f90df61d043b987f50d2a0b3c1f446eb858e0b2416688828d8f1dd41f046a38a4a499a248c3a5068230aa1e9c22d04520da4435437f8af2159c315437d8fce21f21bdc36b106d0c7e10d9212858f217c114822b26560b1a18ece05060a3b02163c31d10be0b1c3db849a863b217c16388870f6a21543db889f0b921524116822904564fc496182bf102a124435a86a90d62030c0fd81f324d60e84437887707a60c7443e83f9253a0e8c41688a304261b1c35182e51e9a0dfc375431d87a608b4114822b05b61b2c10b8f5f1e923c441bd837d063a0c7c3e447b7845208ac85347b590be08a411590a710be4fc412882290456005c44f881505b212448ca91088f67032c9574491902a217c1638491110d1ea62bc85670c61057e10b815e8f3b0d7498842c781c6177c163441f883e50fa3bbc0a9287d1d961e58d0a8eaf0f1c685474d842601d40bc43858daa1d42191c385064515de0cb85768e671ccc26184c51c7d1cce72384cf1fe11c760e5871b813a4712383c5910b0609642d446db8b12160475a4629808218a235cc8590b86216a33fc63d0b3d047e020811f0c531c1c20645a58422083c48a4577845a08ac33a83a08ae71b6c46d456d8a36145433485408acb366c7c484671f3914065068a470e6623821f7c3ef0c5113fe007861d0c4a49c224ec36b15711266320833a88e30ef4a39440b9f5e1a647cc440997d240b4811844b2071101e8598b88869f1b449a9402b843202f4931402781ae331a00cc3af22f9003e203840b004e139c007815718f22dd40158019105e229443884f5069e224426d813b0f221024454814b078621e41728c7d0eae1d345ed83a522522202204c02718f215dc2b2931a87fb4f7c3b242078da231120bdce7f1cce1314829415f8b922f2a013c027112d03362608e64804f003c01388851005009e1fe8803004e003c6348623105e2264454865d10ce077a013c97f1101003e1038897100611c40078027003220bc45084f3019a10240bd88170916030424d81cf0a6e14cc0af8ca51152226435c912c8813081c44b882f09e6229423888a1100610242e18623115110264178207112e003c05e8845041a200c054851d0812102c24c91cf0a6221e445486c32371126600780bd108a0834054851d0a7e2eec44086cb287911c6103889707fa081c44b8803001e)) (q (ReplayFast.packedGroup 6 0xcf2652c025085132764e5824c992b083c4724c8b865e1af22b3d0eb0acd215e42b896e98133024322857a99073f3c1858e6a98fb10842cf4c79885610bc24a918498e745bc354935298df47041d086730af531b61ee87f9222531a6431915098cf519c73b4c5f9ace35d42268d6a98b7425c45e4c558ffe1462626c2ab058e17742ec84c698931b3415582c70caa0c840074c458b721af2621c30b1f7130d632a86570d7930be011816a9857221c0df81b317d13086071849a9387270c3848978981b05dc606409f813e039260fc6ad0d7617e260cd3772581305698792bc85ff166c17f4c13899e33aa606c17319d52a2e5458d2898034bb4215456d8ada14ea5fec24d11222fd6416820897db07ec0f981d48c5307140dc820889df133c0b890290c521e0c00584ee97d305ac10442f585ea15ea5f2c88d0f6d2f4e244849a979709f48d64bc7864e4bb25e1c6d322721c045e0c9cb049d2efe0458286977304ac01648cf919e05040a188ae919f22ec09e88ce976f07ec1008138972f1ffc28b41e1972e4f340f04bb191ee0b2448a438f854a0e3c1544ba7a5664c1a5d0c76109cd277e16789de8c27184c17d4397872e0a7251cc2cb05aa28e25cccde123524a7a0c9c193031e00b25c2cf9716ef2f947ce84451f252d960b0813896bf10dc33894bf09112d462399184968b019c03182088c3304dc30c8b78967f134c9e3431b84ee164418d4b398362082259ac4d925d12cb6274816302a12c9e0238600964349e4976836921992c6621f843d0b72145a587c2bb28a92c1e10488910c01291e523817702e237ca523ccf902e6338a08fc11f148d2c0608f922e8d73047c35c47f9823e1fe24edc11f13b52bf608f94409287047c4a14a59823e2962198c11f06610c8608f83208b1b047c2c646df823e1b7a578c11f292d2bae08f8bec95cf047ca144611823e1842305c11f0c15244e08f9088914f047ca2c48a3823e2fd2309c11f0c25225608f909e910f047c93d486d823e4a0a431c11f2511205608f886c8cdf047c3374811823e43ca3fbc11f0fed202608f8808901f047c40747b7823e218a300c11f0c011e3608f90ba8d7b047c35e4209823e08223bcc33f17fa457c790469f82fa197c34f46e984220e9c910917e8ab30b2416589128a9f253c92b8a0a8a9b047c0d886008a97164c392453d8e521b8461144ef8dea229221ac3c506ed07de374825483d3095c117411f89de153c0f493510d1a152c08f853d16be07dc2ac8bc7176213240208581081a1dec3c1877d0dba1bd43708819176e10d498f855f0a9910d63bc8af1086a229229ec8a3174e047e3c681f716be1edc2a584ef0a9e07a429e9351114609642c18811023e2b9c0b89029222a2c6208fc2590b06119c40a8b210a1e4cf40b88bb9015e047a408cb07168a320c0b8938921be2c623c6c1f716be09643db854f03d24d443c68b4518e620442af931f1906319c9c484b7103120463c688a3185e1edc5a284ef0a9e07a45af81f704b2160c2ac868d16fa19342d487d30e5e4d1c606478d83ee2d7c12c854b0f1a21923dbc8a709dd152e44a84ef9146153c0f484ef0a961edc1898b2726421364425812b029e072c59c47b783ee2d7c2a58259161e317c44384c510ca316a2a5c54b17a515365be864d1021152e27781f7161e2f1c5af8bb10b02152c02084c5081a1dec36e8819176e109c22c8bc089df228c2a781e909de2c045788afd06262bac26c812b25d24c8457344ef96be07dc1328b2d09de152c09d8b350afe2f4a277cb2d16be07dc13285590b0613bc3db85a889df15342774b3596be10d42ac854d164e229427790e2965b2d7c0fb8265086a153c0f484bf09b22c9c45286f50f061fec5d8831318b52c762618864963300d4029825700f12c3e2a7935103d1228e4518309060e152e2a781e90a962c9c99084d9189a2cb2451c8a30616153c0f48b5f26a207dc5e384c510b62c3c578877900a6229437a87830ff62ec2587cbb7004a2e82586c7d30b51229e2a781e90d1a152c0e7853e9147221c44ac895164d227e008924a912b153c29e81e8910f2ddc2a781e909b2152c9908c4d167d21f645a8341117121be023934890b7137c40c92fd25c1216615482a5052e0f3242bc34514c120d6023814a902320442d4481989be439a40ac54d0a96310c94f8cbe9023097c12c8ba08ef308c49ab826515e1153e2a787790896114464147798ef232a23dbd4710fa510d6029805508691de6231845118d9153e2a5854f221e1de4641846916891de6231846516c91d763cf875c8ecb09bc1368cde8eaf21c444e43e3891a0f8a39ac01321c91ae6022922e8d470b3c16a89e08c8749e464745678c86058c273441f88d23e4a076c6c30b8603b2119c17f0d4500c668582c70af2159c11980310f6e1ae416982cb083e216235cc7b71a160b1c2bc856710320b34408841f878e18ac1b5926c80631ae401885d3083d08ce01882330ba6107c35cc0310bff174c24a93da8bfb174c24a85fe883f12542fe42338e6a107c35c815710b22044119884e8d731d5c20f873502ae204416388590b96216c68583a30d7249cca018835078a213a20fc7350af2159c20f862b04520a041b5889f102a08cc43e441f8eca107a3bbc53308811cd624580310e6a227c24988148e6b174c9ed85fd8af2) (q (ReplayFast.packedGroup 6 0x2ade36a8641156d40ce1c482fca05b16ec2db8c34a04f0e24651502586ae25e22e3d2d7186912f62e384bc9fff010c7ff501d8d36478280cd38d159a0b5c08a4bc3978630227f0c6b512691b9647c86f708ce1b9257ccaf9240a368a6c0cc611b020eec29f4af9889a3f824d0d42f087e10f43388c34933b2be493e49979342267416b89969fc311546cc42ff85fe3f8435e4ffd85263ff27e2c0a7054d33d6012873507de246494b8fc4962f33d425f8b170a9e0b5c80ac98309e22b2a54ac6bd024211aa387c70f152a24ce16c89328e1f1c3c50c4cf595862a5c16b854e8fd71fac67a4d5b807a356a7ffc03b007e359a79ac18b1e693b6e2f393351d6d295e61b8c61260d26864d089bc94ab13ac272816321dd1bae7da86ea936f00c40468edb0af524d639a8dff113215ca499c2d712290ea64d789c7075226da47dcfff1f2123a647d88e891fb24cc16682d911f924ce49a82cb14ad23ee49982cd05b223ea499ca55059624ca805c2cb149d287e16c946e91d323a450f500790e20b12800cd990072387a4d0c997059226824cec997059a26727ffcf0d04b23aa2161d2cf00be4b3406b82c29ffb09142bd4fc5a8be425c16c92fa9bff00548b34c638d6a0cf23e4d2790b3a1f225f5d0c30e6a0a9463186d70e1a46345f5945498c7430c2fd8495054a42fc2138735006205b46ff86d3114246342fc8b0328aa318c1544dff86ee36bc1ac8dff1f893efe7df8313060e38e27dfcfbf0616396a75ecebd1bee0c24769437d9c560df475a4ff98b023fe27e8cef11fa20c2c73a4ff9a64e10326c2d2b911112ade1b3948289ff3ed427f46658cca2ada581c5d11b0922b626988ac8d031484340489d8a662c0a34ac2cf0d2921ce961889c8c2f3ed4439438d8c2e0e325afc5d716bd3ed69f8803093970224041808b006200b24a8c231139508d64a8807c8447088c11a4f5f85b6500a198c3db06611c2625f870894cb0ebc5324883845a220a7aec1c503721ae2559c48f250a25d42798ab29e873d0c4e043619bfe0d8278cc2cf1319239e0728208888b111422c88e6888b4014222900a85eb063c17a4a0f941e3d7a4fdce0b06163c624eece1f1d520c2c7ae48e1a5f6316c16ac2d505963ed23ebc7d713f6238416789dc9aff08346bf4fd586a60d444a7426784ce2af27e7c4631f410ce619c93fd10593f266ff8fc29f6b255ca448a3e9edf0a941c4829c9b3b3dbc6d1915b1b393dbe7b78f8b08ce3e927b7c46108b63e4a6f5cdeb1edd283e7da845708ba3fda4a6c43b087a15a400d824a87130a941c482a886c3283c4fd836112993f1664792fa9f8727fc50d8361129d3ee62798ace91134ff444447158782378438a4fb5a0163fbc23190069bd73ddc22c8f6892d726144b58deb130d215e42b83530682258a7d9cf4313a6149c4e04f9987820a727cbc44d20010bd668582f5073d3db697d8115252e13a4211938e9ebf404c7f98459200d30960998208966730942338b329407063c65f484f926e0d4c4c6484d909a0d0442749e9940627a44f9805914093d3669584671a6d3d2e9cd92549e934ae432c4f459e8a0ec41d58a7e9e8b26ec1d289b29e8714a42968ac69e8327b450e8a1b00b227d279fc18f10d53cf61b583cc9357274c4d5805913653cee9fd8ac69e731b148ef87e88ea71d4c3d04f3794a6289c52880591461194e3608652803f007c42a42f5852e0bd41ce45098a1214fa6a8d2ed050533863b084e89097075c42592bc99b7354466d844d19c13546233844f1aa13cd6051829c9e5f136c4318b4e9e5b14fc26d4f2ba88e4f3a788c6d31e213c861348efe9e3b11ac1524f11996617e2783c63f03013bf693688a18d9e307c95c88a10fee003a77dc10f020e0822604cc090d793be636988a09de71b3c347438d871a0be2776c0a508793ba65a2824a817302cc05c802c9dc309441bb4aeb871a2baa76ec6690d793b6e02f867e87cf477c1f34d299fce3b0c1388d289d4308c412489cb8c06272a74fc0b124f22dd2321c6430161075e68581d703b2011c4484e9d9daa34fc13890369d3702cc05c88508c270e7c0c78613073521461ed882d005a0824099833c82af055c4284e9392ee253a5f4c81117d13a4650b852313291de63bc92989cf714b44ca4d5b8082356a6ffc3571bfd370e0b18dc298fb191463e4e779d5e38941888f6e9ce30f641044e6d9a16003a723c82d06e938c679f91a71e61383e211802c9c133ca42268f349bff49a44b74db99b72115484c4dfd9f0634541328f0a9bf33a9c7c182711a2937ae02c89629bcf01046f74d959b2a01dc7b24085821202126e9c21311a537461a28a749b9f086c9234dc58b7212226e1c4af09cd36fe4ac948914a10216081878d010924e60a08143127136ee04e84889b5b29146d2c95909ea29426cdc2bb04fd05d60ba90cc97871adc10184ea955b0a0402f8bc287270e4c2848aac97870a048f386b71785224e05988929b23260c09e89ce9b1b19d49c54d89831e082409783a09b0b173c2634c2f803630ba6bfc13d299535d68c3824e83eb07d410281109adf52e41274d6b8c1618bc2af864a9ad32d141234cc798020a0a588cb1105f532fe0868105041132761ee82c1216e018c64e4cb5a49e126a659c36d26ed310e7688c431c9932b636688a6995745840d44ca98572) (ReplayFast.packedGroup 6 0x2eec08783f90ea20a94838854102d9021e101872505fe23e436a90730246043c1fc8597044e021c372854e8b2f08c48b0859710ba2022043c8f920e6048c08782ff0e4a2be47da83d7020e089c012852b00fa218c02e8291010e00b2404d1611012157c6cf48f98e4a0bfc101812306da4ddc113802517d62c5c31f852b03021834318855f22c21d260908d088e4b0bfc1018123044e00945f58a6b191e2c5a17fc12305fe2fac11382032032021c1b993530d4e089c0128a89022a50fc0d492970e1f4b3414882c28407048c1019073092e0a9485f843b9b5e0a6e55e83110b81099e122829b098d080e133820307ae1c3c21d80231b4510ee8398227004a048c1018267021e1b54043849714d610ec04083d7020e2fa43118751287e1ffc4f8443b8daa0f5c31f852b226e134c21d816c8e1f41cc091849704ce043c10186d507f229ac1ef864d044e0aac57c8c4d217e04848b088090b160e3449480e70e1e0b74738874916191c3e738826b157919c681684c684cf048c043808117d6089c3759073020e043c1b682030c46099c6848c4d10ed099e1ed802310c6061c26d425b85224652101c25b0246080c83982ff092e089c97d81a904ce0b0a12dc123040641cc24b8227004a096c9a9834f19221a9c89b853f0a130a9485f816c84b741cc0918203092e096a17fd0730246125c1018227004a323c1528267a17e4bec1338dae84b73f2484d82a48407048c839849701020dcc1138025191e0ddc1eb92fb17764c5415286e507da0f1485f832d05fe05b42848efa8247089c5f582030ce21c9489c870f0d561b54091880904b6153a392c6710406089c5f5895f07de246427a85008ce3080c8398735044e00945f588f922724ddc33886ab0daa440440481f3058a41d45e9467191f2080c9bb864d097e37fc0188227004a2fac2b983ef126a0a94813802f0526131c2c587250ce2310c50f85e912ee286250fce4b1d9e0c2c7db49778bd209ac7fc8ec491f3080c1138beb12ee287c1138025191e4ebc55c82a9077223e24bbc2030062089c5f5857305520a941478293143e009464793af11f2189c34388790d162f0a47cc62b1e82157c655467186ae25da2e0cc5f18ce11542338e60840717045f58203196a089c47c854f1c4e1b5464286ab1faa19c411891610b2e21742af8630996b405456148f9840617041138beb162d080e2e08e2720e61cd4113802517d6323c295807d06da07c410186d507f2183415283b9078e40b414e86310abe458465a4671a10e23e42f48e108b8337fc8398e2717d6089c01287350b8219c2392c2450cfd19c6311861d0c4a00c424d887b0b8e1c942b986ff019e19c44f845c18c3a189432b865520e64b5c39a8227004a2fac2e050018b0647e22e0c031093621ec2e04483854a120c1544fd5878e0aa2738cfd11ce211342278dec9ce33f4482d84551b99389e5f58373044e00946478a1f98b6287c97d4d9584d62192113d073044e365439a443b8b6a10ea6e2c5c3158d368e82382a49b3f1a1c3184227844e41cc6cac2a5092e1ce259ec60f07120be257cc2c32655259696b85c708ea26820c3c3db105a2c2c10481870a7d0ffea18860f04f704cc0978e7105f1089e0188dff04f60f5c113804722ee20d4046821b00ba016c40a886d036645141fc86a70daa25941b9422784f6089c1ff8af90daa159420f908922c220242af856b0d0a18c257cc37312bf2ae431643ff9bfe089ca18827b07ae41cc213803117d60ffc36a86230c4a15944af81230cb2440424d888d043610dc4f8c53f169d257e312861d0caa26842da887b098e30d433f92cd0e4b30a4857850520d1170603e9137040212242da844087ff0dcc1ff45a186ae0d144f843ff9b2a43d418283031bdd0f8618983e086a33aac7588b3d1d45089e8398427191e09ec3558a8920e6109c647827b0d5641cc2138dff17d64beca37892920c6168481384bf200236544ee822707fe0d4420684d30ef61e8c4af8605167a1c942e08f9492bf3ac41858e26883f0d446cc841f1f1d0d461a8846308ca368a1a8cfaf08ce367a13dd07317d60d4413d9345093645dc213895f26ee159433f86250c3a26de8b882a492bf011c046805b268a00c496b86250c3a21ec4db8dc518691ce685f856484f709ec6ff902721ea1ce47ea89fe8e73365494d89dd060a142e2338d5e87c30c2c7ad427b86a20db43209073084e323c1ed833f1bfe00c45f5806f0aca126c23a82a5055230dc1d1895f1b2a195c61a90ed0a0a1a1c23585110a160f3492784db13b608c42a78b4104160f843b8873904f627741858d5f08ca38a24afc2a50b7a0c9c3f08f6e8acb2be42b2435186ee3f2487a434386ae0d441a1895ea12f28741d989fea11f3a9c4328f78a11b132c2678e28a117133c2618e26a1131f8483a47239dbe1c8c6c15087919e0b644e150858c1e18c283fc311060a3a8a221d0ef0a06134c0118c77088541e67b484cf1c3541d615285bd019d3b763688edca0e732946ce4c45988a18c2838c3b9260d3116a0a860a8b6b16d462245db8bb6131a834c50b09b5418e813837ca0bf01f408e8421098e089282ac4b3023940068008041007a357a829c4bf10c928f610c8a3c8e0f1c1c613c583184d411e81680ce8e2732b41b64483851e0f32240c483090249f40f982010e25)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14fa391c14710ed0d0e1a18e928abb1574472470f97c208ba222c4451fee4e1c7f7470388963e7236fc68d0a8119de2f385aa8c9747c42bd45f1a56a43042f883588b8f1af43fc864a8b4300dc0208ce889db01d410984ec869b0d344b1459b9f722b6a2cbc21515410d1e97d8703068d15e68048d2f04e23b2a1a3c57912a60d1c4a4457986b61682273d0c7214a1394273859b2739124636988a688fb1c0c12392790492059ca24445f84ce0bf21dac2fb21d6284a1d7d2b321d631821d3c9c1152e0e9c54243a986163eea1a7c4c5208a11546e4417b87662b1a066ce7f02f6133406641878cae182c0c3433588ce35c2113c22707522a6c1d78a7a858729fc1d68aa884b735cc1858da8837720143af81ba844f0ea41da83a7150d080e5598c5a8377117c82c84611b9506a624694c6831f2a148d98ac0830f19dc61a415786520e2c104410f9f7e3b5a084d3910e4503ce0e381bb0411021e3ff851a8103342c0e494b480fb0204012807d2706021a040c07d021e055c4f18087021202041eb818f01e6040c08590c3008a10a405e80b51776061c2a087a9005a218c509854f04b623ec94784571f59061e05a8187003f007c435418790c6136c5c289a10a0a11f42e34157821e01f404381030212020486180f3008a055c37580b5030e0db49bb8748830f1904428415780fa020404380a902ae061c0c792d317fe300c18182e8831f040c0848596830f01f40438157021e020408590c301e610a49bb92e51cee06a4579841d08361cdc2a781a9016a02f408181090c46189430e91710546061c1e6818f066a21320c7c86b04ce063c6374157810e01f40818109010203cc087836d07b619040ab8b271d3607246854157821e0db432083db00fa021c08181090102042c86180f3008a02f405a8851045a02c4101857902ae31a412d8fa88407342c014862313e215dc1e6418b8bce38b203ec087008a023403e810f0daa3214975407d810e0114046810f03164b9411380870e6a0114060810f03164b947ae808d00ba03cc03093770cfe126489c807d1bfe10a410181a90a9d080e0188b4f098e46ac21b8f110935062e39a8087008a03040c5820307b60db20c5c36d010e1cd402280c1021e0b0c0548a2f1eba0234030805d00fa016c6ff80f30c820cf424884b90316328c8f287d70a9e39fc37b418b81e6043c3208087008a023402e833d00c201f439a8dff058603040548a2f1eba124425c805b069e328c0c58a0d283a3a3c2a788fb24de1b6c73f8041081a1dec36e83131d563a2c40c8eb08923136c5a78b991bc219d44b2434f815228bc0eb425b8a9e096c65a42c3810e011404680610851075e0e181b7041103ce0878087008a017c046810901e61b541fd81d707f103ce043804500be02340848103045221ac087810b01e61b7c852842881e70db402f8087008a0234114886b259e04240818863016a042c1968b0b187e10a4079927883af0a7c161410f821e075c248808706e623c41a7829f07720b0c0d48f4089a3157c8c8449183ae021c0858ca51f92021c0eb810b021e0dcc6f541d7821e0dcc04380450e6a075c1bfcc910181075e08783731f920dfc2488087008a075c49a933b0ae5075e0438045021e0dcc7e4837f0922023402d805f00ba430495c81d68923021c022808d00be016c6ff85fb0ae60afc147829f05ee06a485089ef140212444fb437f9f92021c022808d0e6a043c1b98f75030e3d9c9758f69010e0114046805f1e1201847b58c030406386c83c91930ef61b7440c8f7121d61c920c3cf691eee37ac23184a91ee5043e0438187004a4e0c0c38087008a00c439a8dff011a20b40878751030e1c3c087c377021d061e268808707b6042c0408109020602f45938809177602d4022837f10d620b44318b0b218e061c7978a8890130ddc7e48dea8e4b0c247ac44d189a2021c022808d00621cd44168dff0e4a1d463a892ea8fdb219470f475180b6011410d8c8510da1a9c354937111320bf42b88b088e4b1344387c087008a02341e292ea89a3021c022808d07b60ddc7e48f6925d6021c022808d00be080c7ae8e1b1ee613440d486e590ca3a922cbc78d164e072468580b882474964091895b059225c219dc02d04cf04bc612425b9db64a3a113d2eb040701140d881bd1601075e9ba88e0821f021c022808d00be017439a833b1b0a3f82083c78d02a1021e0eb83d7010e41cc101810f020e2c9c040822703f21e341e2884a844f043c0838b27008e2c1c77d81b31a15080e0eb80871bfe1bfc41a41d7810e011c113802517d6096c0eb8151024e01f458b41d784b641cc101810f020e2fac11386eb010e011c0128081092e165c9bb913909ae1364295826705fe19fc26392e50f1a2c9c583802d03ae30bc1df86410fd9099e04384d909ae41cc101810f020e2fac11386eb008e4b3c3c68b27160e00b460b8c2f04ce25340b6459784060204839825b021e041c5f582270dd6021c02392d706da2c1c1968d0905ff3134090425b844e2fac80c822706ee080c0408beb0dd6021c023802505fe06a497d8dc3005a096c68442ff844e41cc1018081021e041c5f586eb010e011c01292cf0f1a00b43878c8f148251b2101cbeb044e1bac0438047268a15cc49a86b5189a33d2091c2d721f9021e101812311f241cc17f86d5010e) (ReplayFast.packedGroup 6 0x30dc47c40a3814607fc2dd83969ae735cc2f48fd8961b3bbc58684089e1708a4035802c9df736f435e49c59a2a3c2c0298f791a2a27147c146ad8d5a48ca1d4c3a91da51c869b58d06821f3efc390810e9bdb141c776494b929611548244dc1a29a36e66dc8dc09bd33bec6e68ded08c637a277dcefb20b611948404efb88d2119c82b4c5f98be3bea6b4c3d7261e43a46b44f7190d64d6a6b9cf011d0e0c2c7ed4213870635cc10989149ed728642e18a1c9ebb080409c80dc8a4b149450b4421841a10827adc9f713b20b4c46e4f5987120f32739c2970545384e0e494ae9ae70e0c4b7445788ae3e4a286c50d0879357674484671ae5352e70984671ab92fae5f58d4a9a8b118c2268e7299b335346a2845519b11b6e36d8ea90b063e427a7c023095e33822b3cc8f0acd38661838e189e5f08e49274ea79c3a0f847534f2b96321452790d0ed186d31b663682c49e33025c0724e7b8c8e0c82712cf8b099e38925f3ce7b17ce24c2788ceb105051c9639283cc9e0b0b3c6df4efb9e42355277cc52d12613bde78c898a9deb01240a8424f850e0a040418951049d3b7611e82809db71b0433d4eb18b3a10aa18dc58106353a6e21382829d270ecc5294e7b917a24540ef893098f339ec50e48f598f2274c29089cc8ab3156447a4e8f91062a7a6a9c147101d3406135827719c529f615c809e93733f4c81783071de915e62bc89b91aa609bc68049b984f209b477b491b93720eac53e454d85e2246a0fec1fd0a990c6e01b831a8517097c1454d03a5d6340a73fcfb5200d2bae3528aea896314cc2584e7187ae3b72713c4d927d928f605e8a3c9c23058c82a456f8ade3be25dcc22d17712ff61148bfc9ad71a9c6b5454d83de1532575c6b115d537ae99682849baf1a9c8c44dcb8292051c01642fb84fa10ba099c2fb05f204cc8a54dc990e242da6ddc2d3120d203e1188603101d26164c28f429b6f01f43bc406d810608fc0b2806c85eb0bec17a82f884cf099c17b4c798a5a31e26dacc3b029513f627e83cc98530da414182bb284d288616d94a691f3429461488f89237424401647ad92361eb45104c678476319a6d6c23b10ed216e7bd8f0b1f02216c7ad4ba1825a2e826d4cb790ad62e7a6d1ceab10ca3e1a6cfc73b0e6204647a78cc91e09361609e89c09aa33e444328eb4903702244e582911035346e6df8c5b05a651ba2c6ce6906163f320e8c58d03a1340e0188c3b1135022e045807c99fb09f403e4a0387b2280a47ec8fd13ce288416988ea835f06bca4c4cf5a232345a0d4c1a91585212e0de884a99570f140f14c798a462b52612cc25125d31be2fb886505d12a7e54f930687a7227c99183d2940f281c4f6475d8eba2d52634c3271a09206e40d82be98cf0aec43b494d929a0eaca344be997d238a262fc27704d6340a61fc3651aa13096498890100b2243260fc2d92015305e88982c497ff09c4672830b1a212fae13b826b19f92fa667780ef1ae10c6e18d87fa97cb00dc0208ce297c308ac11e82bb17c92f66141836925d92f4e7548f9104e2345a391c1490e450cee118860304560ae411d829106752f0e05b8b99817e00b258ac32716292c9e18483e11d452c5e86e94af024e04a465f4b0d860e0c4c71b4b0b899e2192583d46515b12c06197837091cf2d1419688e695f3256403a89e095b708e41414ab3849e0da4125491385060da44894aa189823e32548cacd271a0b446d64a87885e11ec2154a7b85060dda1c5c1f907160cf2535d279085529069e18eaf1f4609c468d4a3f989a287e40d90b6941b3acc7d682711a3928064f88151105a04ac19e48f9a4f2091c83680630911237e3c890eb09b517862f086bc81bb037446f41c1969223e20dac1c1036a08224f8c01317b117864a885e093df20b419e46158cd218524efc01d173d26ce74e8ed510ca407a4c2c5290a4e266a4bbd0c9182d0b0e16183b3074a2a424afca9712be0e949078a8492b71a9c4ad496582f62a5a4b1d0c71511257e54b83b11381256e35786b51811254ea55849a81230244563494d93a60eb44d9427b84f60bea048ca6d157e2a140488ac09297113c233906e8b7316e48824949947e0d6c4ab47a9838a06e44a1475f899211342338dd68cdf1ea47f2464b8cde1d7c32542559e1a09547c3464b8cde192a4a3d307054d24d64f68345129d246687b85f091f311dc10443e78d8a0f9a470c5b521ed2266795840890bf025c6dd485d83964712426cf4d19a920d6426883512dd21361ad8353154d2016402884d08ca119c809484d9b6e118c6da483586aa26122f8c5f1106a118c7cb484b828e06c408f802c8be33fdc809844b200912c62588c168843083c45e4347850a0d1c2158c7924f2217c8c686d71f9210821a3d2b923ce1de421092fb0be20d1a210c7792572479c97d8115085610842fd84952572479c9ee90c30062226442e84bf120621346d7884b11b64e4a44ccc1f257221b686180310fee15ee30f86270af5217625f849512062134425853f106207e48e4484da5aa4414152484b9dde21947fb88359fe611447f6480995ce0302402cff71fe611a46d547378e6e22c224cc49906851b964ef89fc8c231b947b444b58c2212d239ac73501811ea67ef84631fd11d7e14b857a8ea311dc072473792960b3c4a34735813a0a642df47259b1a)) (q (ReplayFast.packedGroup 6 0x547a7450d86d201f2224c33f08910ef61de8aba814b0294286406380c629f2126c6b315d5091e126856b0452157c6e48246940306f41298b389227244c1434965828236124afcc29050d239e1ed88e691f730fc143484b8092212a449c3dd17c11f364af89648293052450047b197b20a1a309c3d90c251e5e10c88928d6f1adc6b546f78dee23ea388c253162d198e1d18b2688df08ac7fe418983124c3a219c0cb02fe10cc33187110f2e1ec4237869b0f99335686180310d9e187c303499b86e22b6c1bb41eb83d628141d8899a996f035c30b4c6f85523e6415245bfa2724ddc2df4c5197de140c2b8907b097630744314c03864e295a325c0550c9514f6021858304d614f499f4b8384e24c0a136c17704da3d8a578c25100f911fe23f862915e12cfe01a8265267e1ca437085830b22219499984f504ad019e118860325d6018c033862895ff308c763470388c61c0a550c96b06b63742514d175158526f62658aa0932302dc9a7495d89362e12333c5d90ccd256e58192c086b326f451088cc84a725741ac895b25ae31445d4860315fe300c12985f686b3256c96b92e506b1257603e895b815209444ad85f718de132c261804917ba4b6c65b495b897e31ba4a4d30d0539159e4f7833d01764d6a25cc567097124662908a1c91b735ec66a82691b2d201e4038cf91d9e3b145148e8c900f1d2c4328d2b100e3c6a3f9c2590e0d1dae09e89908d73487c3f942739a5209d41398d408d5b256c272464b84d2516a304c0e710d60134a2d43c9984e2e0a129c59105ce1ca437087270e62162412993412556201a198c5830a7a4e9a17ac503186d07ae1db83b31319063e22483c90796342c4a480a9017a02fc05b818f11b63c1c0f5848b05ea14dc29a9227159a43dc61983a50c121adc3148331271a126c20d8a870ace01bc1e18caf12191826867833109350bd6685920b252e338470784b3095e489c48c41eb831e3c1c4a48449141e14dc29a922721ee11120c7c949017a11241e483cb1a161ab435386b524161e6428e85370372072c59f8a8916821ccc310863d0c960bd40f58445196a10c436590a107061dd43b5818e85eb1ab41e5920b0a6e2a2431e86b70d4e252405e82f509363bf48c686b885eb1ab435386b50796482c29b8a890c4225240dc8d0b0c7a1abc3048cad05ea223422480bf0f322cfc0e58733017a02a41e48f5d12ba199c24492ed084e3d2c143854e92bb122c5a0849510ae32d40378caf12411ab64a480b7017a02a422483c9079606045448c5b0a6e1ab42f88a0f0916257424a885728de01bc4118caf85b632bc422495d89361fdc21f49498892201422483cb1d911e6e95a92790f35215e2158473085d11261e4844910ad199e33391d486ab25241aa835312b93ba605e87a8889311241e488349d9336bc5eb82a69d4710544e54e9f90e25152719c8bd12de256492d89829b6f258c1b84d698116514a240c48b097a106c2404ad7842603f21f4d2971e9e383a1c1c38307d11f9e56b8aa7125e496c52846bb9d921134768425780a6095c7b143318796481c35d85d522c6174419882a90d73430c0e281b91dd21ae41a343318796173c8b185d30baa430c15182a9082a0a740e281b907860a1c1408ea306621f9a6adc61b0c0d1c3e2c3870e9a8b19ac9d64bf5a876351473384511cc1277e719844d1c5d22061b8888106ed20a6140807c8be709446db44d5a21e3bb40e94407832e3634908820882f3158c2af89df16f1045e87592b324c103662f987750dfa1e7c9b480fc81ab101c973407f80fe01f2068c07d022502ce14c80b302f201f410e80d502220364096930f01a6034458c816c81ab02cc03e8299043a0f5c0e48601020a10ba059c21d01aa045c14c821d07ae03543c681510166180206acd0b0532087406980d501ae21d45dc812d07f21b541b98e9f25f5045e03e811681a31cfc10e80d105321354863836725f50f4e0e58b1681a303441b941fd820a07f465f40b39a1601f414c821d07ae02cc0a3837310ea1b540888f8d07f10a6610e83d30daa0fe40238d5b00920d9c6b483d7022643a40098011054a033c14c85690c7e3dfa1e9cd5b17ea0f5c0238049261e08749ad8829022243a400990c305520a940678eeb06e60fb41dc85690ae23bec1e98fb9808e10aa6adc047009243a400992a91faa240c0674bf580921bfa5b0d2a90c59052600b802902a102ce0a38149043a0f5c43a811103fa02cc5fa44d589aa4b6a1acc3d707b60d625a5c5b105192a567ff8d5a944b28945b08b4a853316dc14c8a949f6f0a9420a8593852a0f320eec59303b93eb6828904308a241326c9c4631b253ea68518ff309864032292c995143a284425585249f47430c4724f9d90c643ba57ec6bd06562bf27b1c03525f13a8e02d80e49a233d8c68882711d45198e10786629df70cbc77d4c8ba49e177c6454f97a1864bec6df82cd28dd3e360e48b169f03372c54447cf8f9e05b25e0c6bd065e2f02168ca3105a229fa588c55f0ac62c4271ec5951c7935562f48d54960f2c1c5544cd999b205c42e041dd855a015c0ee4f7f892e4fca7bdc64928d908de2c882369e3b0644544449f8b6a127a2d4d3550b5127964f28f7e9dd7034c78e4cdb9dd63b7a66cccdb19b12f4e9e381388b772fac5e943979f1e415c2f4905883ff) (ReplayFast.packedGroup 6 0xd744bc439f8d9a229c73d85d9001d0d761ae814f21862b0c4e08aaf0d960b5c09e83b107c60e7c37483c11509258612380d7031201f4a29814f096615047a1896105ae38a44d4cd8512f125868618ac2896706245054267805a12cc5cb422786a60d044b041d19aae355468e4189948a091c163826707be0e8c1508189044e2f3404593c08313035c10c802b017a06240e84267948a2ef4045860904ce291412383df058e2f342418287047608f406b886b05f604347bf886314251826045828284cf091c5228609047208c41334609848e29141ef860906e2022c56d4609948a035c0908c45057d099e4bc8a6d06922b12123ca45152e08744bc90c3058e035c6398bb325521b541fd807d07f204448f18bbb12fe0a7c133932b048e007430489c30ed626a409e89c7135e170c1728f651a4e09a47604dcd8d864a92304c07d1e8615047148e8719de38042c382690c1131ce0838047009204425d9ca9701ae0874163808b02222ecc639829f11e12ece10e80d702222eec5b08373176621ac43189629b930c9c1c64a4b9a12292c7d14c51827a1ae20c1c18318a136b60c193ca820f060c083447f830611fa6cdc1831dd107f60c181fc8d5b060c35644078306101a57ec18315f9055e0c181569b2f060c7ce4c8b8306322a6c9c1831df52f060c18bc08ce3060c33842678306099a404c183101107460c181d09097060c42545e1830617820dac183036907060c181c09227060c48944b5830612d2470c18311c11ea60c187a88c53060c31445c78306171a22fc18308bd03ce0c180f28f2f060c3cb4d89830640b20ebc18303ad16d60c185b49343060c4d04c0983063022615c183185532fe0c18cbe986b060c61a4b4583062d125fec18317f9047e0c1811e8ff3060c3fc49db8306276a4a1c183128529660c18a5895cf060c573460b8306182a451c183114522560c18894910f060c44348638306218a40ac183102920460c188108fef060c3fb47b783061eda420c183108118060c186008d7b060c35e4209830608226b5c08b233d35a607584ab259521b60c1886c9acb3f7c7618b1d1fc533ae1e280bd11e201f40598c1499930c0c1888e2e970737bc7108e2b19ca0f5c5c14cc187561ae2099c13322f5036610b82db0b92032c06c8844993f21c48b740e583061efc0728106810b021403e4c4b8026008c4394c458116366a5fbc4b303c92f36310861b196d0a8606b8fb505412ef606b8d6890e736b44394bb3843a037c12186a926560a7c1fc4ba98c7e03aa5cdc61b0c4211bc1b64b8d8ade17e42e78e6c96b70d9455c4b3b802a0bc419c4b3383063112597cd171a3a118c6904a9ba7aa33c21ccc3992299296e1478a5a953317ec25e4a2f84a201f468249d580b227523c6c183037a4c1c54f82b90f1a203a512d2ed218e46124dcc12b1669127e24f9067089641da4a5c9b908123bbc1838fc708c63f5a0c3c183030e18b235cce4f0c0739743018df51c3a396c35c8ceb1cba17a429e84271ca10a2e39d873105151ae66fa8e1d04d2060c72e8b1d10ca119c231844d08b2395c25f8d651cb2394c6288e54873f38747278e5d073e33ac98a860388b239521cfc2a31c9e37d472e858501ce11641348e5528ba394496a844d1ca50c061868301061e37c2150c28f216e0afc11d86b105423cfc1cf45f79536170c54c445b924a170c49143dd9c0a37bc2f48e0287330a3c1cc81fb0d710f6e1e98f0287b3105415782a887af161c2c18fb085d3252c78a42e78baa4cea12fc82520b5094e3b5897903eb050c49b418384a6060c59985f68307094c1ee83d903064c1c51285f68307180c11883db07ae060c0fa828306d907d6517860304be17dc0fa82e917360ab417387cb0e62332422d8bb3084e2ef2173c603030628bc12f85910bee0f6c1eb8b2f06e107d60c183db07ae0dc43018a2f0b2217dc17387290dc2097c597418396b628bc301825f03ea2fdc59d8ba9004a0ab40c14b5b867e2d6a0c1c18300ae312a5adc603046220a40fac60304620f741eb8285068e07d42b94a2f8bee0f641ee8a2f04a62d6c2278947193d2ca61d5890684a702a41294a2f8bee28bc5c68b2908ca33025c6cbcd171a4b4c97a4a2f84a62d6a2d4c053006e16042c885a884a7094c5174d4f8d0a1a244a84c6988721c3261fc857217d30a65d6837697c3139c3e44ba388e64412111c59104452716045808c8a9737f44e244018802152a15bc5cb056d1ba60be86e908d250ca5bcc58f171240043e5800126c92ce603e8ce491e7183c99b482591e6113422a83d31b991bde32b86d887a723cc2268447209e17dc5d18b390b0e0f4c734803f06260c2c18890211f9a3fd414f860f1eaa1bdc086810508be055c13d46f78c1e073c61d8ca316f20de437b882497b310540604ba391e611442269056967323cc2268ee4964f18342698630962f14dc29a8dd89297284c5d148f391e6252c6ed48f391e64194824846320d62c5c5938c3b20922bac73a84cf1cea41247788fd110ca0c441289431200601f46344b27a09223cc832846320d62bac73a81cf20560c4c7784b1791e641947cd810b1a9e4124231906b15d639d40738585205205c43c186f500f609a477846b78d6a1ada042c25301092bae12983d2957708ac74f4a7d87b2362224fc4591b250816102849e8d67))) (q (q (ReplayFast.packedGroup 6 0x31ec89f878b0f5e00bc3c48793012a00f45f18baf0b0600fc02b403d907a00bc08580450a8e00f402f8b7b099a13e40b9808d04fa311a0d0c02f1702060c5c5413f805e060c68f8b96807b04b440791c4801700d40f44005800a00bc00584c1098a2dec0d08125007a2bac63a400b800a002c3d28787027d06863d28787000a04fe89f8c7a801700142a2854728fa0494251811b001604fc5bd419f97222db209fcc2d0f220764992400b805e3bd45bd40058a9215142a384c3027e128c2508005001504fe2a485470f4a1b8c3c3877f0822104c2a88b30807b00bc41789b91065002e00585550dce104a01dc4cf09962e2a017c545027e00ec4e68549156a06840178497033d00ee0178443015e00ec233826f027e00f42a3844f05da0fdc493444f805e00ec233803d0a92113c4ba808b163e2e4a227c4970341110e017803b027e119c2a489bf0a8e2724137803d07ef0fdc20d85031726325c53786e919950bb62a489bf015e247a09fc26f007a00ec0178545027e528c2338b93192e0bb429b84cf15810bb6a5185450a8e2b2428e869d0d2e14e456a84bf09a6431c295867b0dd229c456987ef130104fe1fb85350a660bb40d084950a3a00bc01d84730a06119c01e803b027e1a8434e86971726325c53786e915862b1c2f787dd0cf50bb601e803b005e15242a28ab505da119c13785030a662abc5378b9285db15142a48ab5007a00ec017844f08862e0429984cf155d00f601d802f007a0bb2244c41b0911110e01d802f089e119464d43f7807600bc176c44f08ce329a01ec26f05da315c01d802f08ce00bc01d803d197a310466581250986440c63942ed834200ec01785470f224c940ec826f18ae48a400982ed08e62dd455f8467098632f2176cded087e42fc2b088f323e109be01d802f08ce119466241d98a8a151c26c84d72566431c56441a1805e00ec2338820833f02bc495403b990200bc01d883d03b2067c0d0849504de106c2a289af14aa18fc17685330a6e2b542e18ad085db00bc01d883d03b2067c0d0849504de15141768ac1158614d46e242ed805e00ec5bd826f0a8a0bb456984f5130109be137802e834300bc01d883d03b2067c5bd85490a8a2ad46408469135e31d4281853318e21314557419f96f615242a283f7156a26fc0d0819f18ea31643468541015e12ac48f8c710116521c58243f7892a0fdc4e78c8108d2170c63a89d30d1a106662c8313175d0fde24a84970342067c0578c7518b224b434694b11261076641e802f0a8e07644e485b3092e02bc49341d9907a07642a28547159216cc29a8495159e52c456541d9907a00ec0ec8c7485db13146388503135e32020ecc51d03b20e8c017813f0d4215142a38ac90b6606342348495092e074c565892704363d7c54e42eb899a302a01dc83d005e00ec01782eb084e2c144ce8c7a85d72ebc393841918d611cc3d1873b25aa2fec13782eb17aa3202175c379264a30b418382ed05d631641fb868d088631c2137cc7508d2320201dcc650856320463d913f0f1e1cbc2bf8baf0076015c93a8be304de33f4623441988aa3202116d13f08322c6a017cb43045a2d8c5a3852f005e2d4c3028c45164a209c2a485450a8e2cac533877b0f0a1e8c25384a109462cdc2ad800d264a237c20192b3218e2d342398ab0845b2d8c5a3802f16a618146228b25104e15142a3842716ba2b943fd877b0efe1e8c3d784a709ee2cdc326822d0f22053c4f887bf218e3e02297cb2b188a2c9439f84d9005e2d4c30285490a8a151c2c48043081a1dec3bf87850f461ebc25384a1094613dc59b855b001a193499284030c5a053c335928117ae2d32017cc45164a135c30285450a8e4b740a7802f03362cac2c4840d0efe1ebc3de8b2309ee2d5c326852f191b19e43164605988a18145924b63988a2c945b186058996130c5ab860516a52d8e5b186dd0ef6299c5954b63a27e2d72591cc45164a18163068b23169a11345b141258c0a04941fb4c738b021032622cb43099e2d0c6228ae518e62d1c5ae86e98dd2464a639c427104d31165a1854702e213e43d7877f205216145b14c0b8a8e05c483e84189807347c6464bbd9716118c5c94a0180ba016c5004bb398d616bc2014095813a026c04a4b97972611345c04b29806e010457447eb8a92151c27c87ab0f5e1b743bf87ea958b15242d984ab155d271e2a48547276526be22a846718d526768698bae92c309dc605409597f6025463547eb9662104a374d0d1227d1a8e35189ff059628ea25bc57f145e4c1220cc5490a8e51d212cc269045d015e2c785490a8e096402b822f096e106229ec5e90a79021e01880450c9614ec97580868c9707140dc88111b35177e8f492b9106117661a1867d1f9115e656d8c02896743d46d78805096636ac6bd8865163a133c6d98c571ac512ce7a6850101de12cc2c4846728ba3fea280cec508ce3b42259cff71fd6161c32544778a2a11dc7954119889a046470b43e3842e4f9a0c3cc77030d0d8626784c31d010d7657682a4848f2ca446640d18fd6140415580d0831311f451740d192c20624259824707be0d740688497224a177c03e90b9133a30dc2bc8669195a0dda068c0d70bbe46f4892807d28a6122c06890b9133a0a7c61b8669195a0d841bb83a71a510d760c4807d048e12cc4b080d728a6) (ReplayFast.packedGroup 6 0x2f0448980f4810f0f2c894812505520a8c67e808706ee424c09693c10786354c07b4087824a0f2c151811b225218846c480e1010d04b667e837706e215e40854125824a0f2c8b19207009a486c160924f058a42545f6878d264a126c25e894a824b0f2c0369163240e01348949158823702dc7e2816c82173bbc5fa83130811021e3668d891a8a0a72036c3cb009a44a40c7808705520a8c05f8bd7186e458c3348799186a42fc018837706e23cbc9838a5700da153205cc0b91f4a115c7d740b981723e2c22e8f8e817311647e740878216063c043912901720dc41bb83cb009a00c415484150506072c0de80bf03622054905920d0291042e0c78087225202e41b883770796333415482390786354c15180f7a44e2bd205cc0870796188c4f880b901ee0a8a05cc3cb031e1b345c68087009a0aa415181cb1b12351457a924f12b9021e0c783cb08a602dc15180870d9a186c07b810b24360f0c6a293090171042e6c4861b0c422aec57a8c35058a1a145f640f7809a00c40c78d89001e188436691291a9e25446a291f301c3224c5cd4087831e021c67e83cb0546114c894837721264f041e18af5244e14dc06e83e11ddd021e22980b7017e063c1e5804d006244a407086cf231a4ae490393dd06ee0dc44f785fd22c60a0c4168b170a6e021a070c3cb05460a2422980b701521124026912912ba2e14245924f01c210ac037807d1396084c07b8dc3271a2b346578e3329221f9a07bd46f18b636fc15a80c923ae03da070ca2f084e106c14192fa81730f2c0c786cd171a114c02680310d0a18a461a80b9110a1ea206ece1f1c46113471640b981c22572050cbb9067102568c28c6c811b185c5db8872810302045a2828281034f04a5e820901421d4203cc2b917f9013605e804c80af125c882404d809a1d6c04592ad07964252026c08b0796305201ec58f1e1d00ee6f185e91bc900ce6868bf5005f0c4c777400d8da6188486180311ab500160028033179d001601980051636003401784cf02e2042a019c005001a00bc267803302e22bbc6ca8af6800b00140464033801a00bc26780410a8e4c4c6394005801a00bc267800500ae20da002c427000a003401784cf176a00f4649402f800a319441e800d005e15242a2842718f62c140198171007615846408baf04e2434c393872d0f0a1bcc03c8ba300122eca01dc00d107a109c582948718e231ec017803b009a31ac239910f0a0631d42668ac480770034a438c710c1a05c42a387950f5e13e427d84bf007501366408961001a521c638860d02e215242a285470b5e11442018c750012134c45286f10f5e13ec01dc64d0c5d00360068b7b001a00ec01781bd009900ee006802f132200ec026c83d0e2200ba01dc03b005e01242a481c90396342c42592dd020e31c441e8c7508f61304557403b800a3192006c00d007600bc26b812d009a02040de9082809b00bc26b860d22ae0134018812d242a0124002809701ba00b456280650996300a040c02f09ae18348ab804d0092020404c81b10181020601784d70c1a455c0268031009208240a98760809b04b40249197010206c40de80b910ea059c104403b908600345c98bbd0a3a134c22681a0801b0014006884316fe109c0068b8f001a2ba45948b870986013401d817716e500ee2a285470ff61dec39887a30946049408d8b7128620c64193819e801b025401d802f009215242a285471976130c5ee8a6711561dec3c287a309461284092800d0236156c61e90d721ba100c9928977283a3282085c5472626299a026c5470986013427c409580762f3a026c5450a8e1eac3d787a30efe12842aa840c807700ec026808d905600142138bb4809b00ec026881f0986015e6ca883e809b00142138c89098600f66ca8c10807700bc2a2854700762c4c2618aef14ce1dec3d184a3024a046c0268afa8077160401b803b081a1dec3d1803d005e15142a38bc50946049408d8ba5009b3bd499281d9286100f62c08037081a51c43c1403b805e130c0f440058a8e001401e804d045a1b743bd803b162632ec3fd85ad04e22f1201dc04d045a1b743bd803d005e00ec41b883b011a1fec42184cb025a2cd4419403b811a015c04a803b027e00f2046c04d007a133c60586e9163500ee026803d165208b436e877b011a160401d840c811b01340464095809a00f4594822d0dba1dec25f84d3081a1604046cb8f16360bac661405780ae00ba026c005005e15242a38045011a025465d8837171e042c26b812d006209bc209804d02a600b2137c02f012a02345e78b8f000a32ec01e86dd0ef6299c68f84cb198502560468005012a207c96f8842812b00f489f86dd0ef60234002802f012a2e1c5e28a6703d3132c5ee8cb8812b00f489f86dd0ef6023404a84bf09ae299c5b44095811a0254017804525b62da204ac03d227e1b743bd808d14ce132c2a981a1089a00bca4f8cc4811b00f426786e9179e00f426786e90b12299c3f5877b02e61b7462989c719fa2fca01ec005005e31c441e8c7b227e1e243c98095007a347c5bd808d160a12a420c408d805e31ec89f800518e200f468f8b7b0f1e1bd402a8961114900f60028c71005e31d401e8b0505d62dec02bc04925b900f641e8c7b227e1e243c9802f012a0014638810b00620abc01e8b7b1402040201ec00518e2)) (q (ReplayFast.packedGroup 6 0xc42b792c11142173c263805b00c6073c2a0405ba5d6017402d406380ca018c6bb870118320dac861803111424b042b785cf098e0a7c2e9942127ba4ae40228e13067e00cc78c8c5501c24f1c0a28c3b038629f40668090828b00c45e1816b043e2022070c52b0c1a4f22032c0630e0235dc01990c3006217fc03292c127ba22841fb8b0301c22f245e884b910920a8a070c5cf27ba430c15183d9082a515479a839d0f22042a052c17b16810196019842a80c700cc030c07d085500be861817525d601942138033005e018c030870d077223ec1b99399028901860198427092a0184032802f00c6029490394210d1a481c2e892b910da07a453d927904a203d4070870313b9075e84684cd1c3d03867c78e29099e075a052c175005e0a7c0328061092a109c01980a505f21c92052d0c3043e0a7c031837704a20a0c7588a251aea2f1c1e680e11b1a029447a862d097e075e5fa8eef10ca0c2c7e540639b1e266a017d0c300ca05d40308495084e00cc15192d5005e0a0c03181d7108e363c1b841d7850646141518415257228945e384e303ae481c8b188ad161d075e316883101d623d4586402f80ca00cc01781ef23f60dda017d0c302ea019415192d527ba4bac24a8427005e34147589185173e49e49b68d8f23d2177c8e488f507323a72017d0c302ea019415192d527ba4bac24a8033005e15ac21281d71b1e47a414791c90a7e22620ebc5630ae215ac93c880b06e500be861817505464b549ee92b925d6018421380330062075c36b91fb0e1a1fe40f885cf028a13a426e8115097e15ec269852517ea00bc4d941d780c201940ba90c3082a03047d182a325aa4f7461d92eb092a109c019803103ae157c212844927ea138c25d85190bbe282c227845114960372228c4cf0626050c77b8ea8889f1ae426781431dee3de2224c5610abe12fc2bd81eb239223d429f89b283af47ac903862a82eb00cc0328bad1dc2430c03280bf016e109c5d68495006600c40ba8283257201348c28f0b0d6618b20bac3751c8e4bec3248f6c81cb33c46768d9519c5019624a8427068e46140328495084e0d1c8c28eb10066039495c93dd0be60a1c9b7927902d2363c2ef8175087a35a408a41759f9217c2072c495084e0d1c8c39185218600c45e18175050e4292032c097013644d4143847c80c312540198061037a06c408f80b7037a012486180311b9603948f4862c80c3430ca574033a18600cc0248db5092a430c3698033009200c40de81b1023e0184100895b020d0186861918d128500ce01986d3218600c458185f8806700cc21380611aee1ec2030d0c3187615bc00e8bad0da612548c685f9084a49e40c88cb2806700cc861803117861b4c2fc849500661f540068909084a15043698443084e4634030806519462c84682828304a62fd2032d1a905461ec411283b9218e32ca030c6d3218600c404d92d500c246342fc88a10b9e0514a2a85412352089482f90c703f250c44244061a18600c404d8b988067430c369806900ca018403592eb03ae18a41a384230caa110c14180330a9d110e2da8ba2883335f46b3830b1b4d104e15482a5077e0734983816c8823277c71d41dd9c2a397c0ee8e0a88071aec76243f7a17e0a8a1f1c03519610f8605f804a80b7016c0eb43cb893e3eb21e1c239017e02dc018823f105a22444a14395944252b2123c3a3066639bc4bd82d905ae091a199c57306430a3c15142fd827a0ec435c41038116040c21742f9a12629ea178c5b70d79040e08181ef03e232fc1784103845a183c081845f07fe0ca410483950545040e1788105020610ba178c22d05510bb601182f1053908b611681e885d7399c73584691acd0af6317864106d21cf20f4c60f07820bf4011868d181e0be4345868703d2229c092922706660af4637924f0ffa05b20f4c60f07820bf400e802305f23784863868d181e3c5404581e9254205b215ec60f05fa04bc97b81e9197e09be045842e845b0f04992871483db098440341e98782183c026948083b3254412541c581920f8a0dcd0c30062219a0d0c2ab058e21c20cfca2f0a9d03a67b28eb7061638b2002c00501d1059e00287c682a7001438f413f800a07b2096c0050f89049634586870d79046e1438283186a2c0207bc48b1531038614194bd15ce239a046c08d1bce3aa2046c043007e387a043cea70cc638646f7404d809a063a036c7f90855013604386850d1214dc29a806d0796013401891290552105405f81cb0372038404680f70abe15a42b586070ae6312419087571c8e49dc3228bd281ef0f2c151811b22520ddc046c3cb0546021c29b806d009a44a404680f7023603d49038c5c8237362473640f7811a0f2c20a804d00620aa405f8087037207140708283102200b415186850a6e157c2b4856b053a0f0c17892d924ee192c4428c34811b0384141808707960aa40e580bf05461a1434485370a6a01340188293189203dc2af856b0bba302493b93c7011903de04391e9009a0384927849b07960a8c342921b082a00c415480bf03720714408802d03961a2429b853501ee080415e86bd15fa04e425a84e1085103de9278031102221045b740e1810e0f2c15481c5037202fc15184150d0a1a2429b806d009a00c46a7806701c20a4c15c82bb189201e442086bd04721ada070c24b1796) (q (ReplayFast.packedGroup 6 0x3d5a1c3cf311e4a163c25b43378b06010c6ca84cf09e213d43838b791c19046639d858305e2010c6ca84cf09e213d408c870716f23cca178cd9f20963c9c1458f5083bb2d9c9d381dc858b0a6404582af012e026c03e80a9058a0e8c22285f1084e0bc419b849b10be4ddc07a4337888a0b9c85b42f1a26a2ab463492b90872481c29f85410bf244dc35f8c5b1b7e471c41142c5880a0aba14cc08b055e01f42458b770a4a122c04d825104fa0a8c7098299008611641e485911c610a6616284471e620a6473542c59cc23c9c14cc591007e0f22126c4cf0891084e188830d0c0508264de8fa709863e3a0e0c8d3139e03b44cf40918122107a0ccc049054a011c61f804900261592089d13100d902466ce81c10ac9005e46e89f305b627da009c3370426012415482a50026104c1df81b3039a06fc0b68a9f065a0ae410440138332012415282a9066e084c04883690c820d9c02380170026120c7ac814f08d6124432185730226125c996856683330244067c04d0c46053a048c213008e024456d833706ee02446c780cf0d6a024419b8213065e191c3248c171f71033e19b804905520fac37f8091054a0a3c10980150026033c358824d058a0a641c981990a2205b2162c20119510a66162832d0411033e19b80490552084c1f68091054a322c35e8d930092084c02380150022409c0588f1481230cdc0248013070e0aa4152846b0122103c14c8573019e0fb4178440f81220cdc02483870552004c152846b04260d9407a86bd024a1b62048c3370426011c197828300920cdc1c384130426024414cc29906ed0246324832f054a0a24154857311d241c47ea83b902da23f4517851d1eb629940484387866e012400982a9054a11ac1c392b9054a1af42db8439019e0dda1c3c01300920cdc86182a90826084c02383ed0d9e0f341c783870bf6087c24a88e6870f0a0c56f4337870e01241098047002a15ac32390331d620cda1c3c38700920054813438780920a942bc8213002e43341c38641281a0a4c263804722be15e42a74387808e457c1c385791f92158a1c3c213219a15e45f892fa842712cc10983870b2a31a41b843878092084c2ca83710dfe0a9402384b305060aa41dc83c705120e8c11885a1067e04ec39f816d0856103c42b8c2512d616cc1c389d10b0229d21c3c9ab102e29cc5348a7716aa0e1c3b487a08b672a3c5468a5d15061d7494945af95860b6c54b45ad953a0b6c565421380920a9402384b3042611b63d8842a842712cc02382830572084c27f814e8427013400b80130022372c00a828f05ee011c25982830572257c2ca836b0b420cfc024813b186a35dc32d82a907460734615842f085605b420d848b081e10c410985ad05b611b44c145ad94fe2a945308a9317b61d4c5aa446d85b62a3456c8a7317b65134943421388da084c48a892d121a24c44808be71e720b9426585e91f9911b6488891d1246249445d92870b92506423645a18966011c024801300220aa414c82a506e219544af8c35024a11ac1c8802b1e7916562598579808e0a1a259c047009215e48af82a5126a12ca2bcc049055215e437f8373054a0ee414c8047002e4664215814f06aa0e8c19f813b0ce2165463e894f13d62654472800513e916060ac80048af30db41a18049054a011c259456380920aa471388048abf125c512842a87370a5c1cd455b829e15560268c768aa7175c2ed45518abe15ac31e873c80733ffc6be80391bed124658184908a9b341c4328d4c8a931aa4a4540198cbe46dc00c454782fa49722a2c30b19c9070685f85bd038114f68e28147139514de35c94b706220c1475d45358a6a39dc7578f8b1c4a10bc67e8a2f10c914d629b85351d5e21947c5453784a201f452045359f16132c2618fa11f3e315c5c2452f829e25b4224452b829e1122293c02f085512ce87a8daf1b624b5425988db1e9a09a42804525813a1112281c86b24c513ee467896d05b6270a27cc1a1216d13de0d981bf0411138e1e98e88898b010c5f244c1808200fc9b144bb9efa3de42268f84896b1ee4776843d1bba18ec10441dd9cc239ac2d781dc894f259c1b88805221e17c2251c15708bd128657394bd185d127e48c8a16890b2094840447d943a149c50544578e260dda0b0c1611ee1114e411946f05b6316a228c0450551113e02481bd1aa6041a224ce3f1c9a16142278ce90b4211243c1872f1be6096470d444f88a2113c72244519c7e1164726444f884e390471f8e4d1c9637cc29e8e1a8893161420684bf1c7e119c226846308b2358c7218e491c8a060c39943c38caa049430d862110e10e66968808686ab0d541b3825100fa4664517435584a201f48af42679a022a6a0f4d0c3067e373c0f482670bf6125495c839923b623041aa8281050e02242138c8f08920efc1e182a5260e159416788228787070c1e14449980a00c4154841507862f0c0508339183a04dc26d896287330cfc6e7896704cf0cfc60c41e9867e01f40f486d30bf64f748c685f90066173c1a381d90036510a0f4cbad1f91067634286890d7905ee3138cd482eb01d410687710eea1c2c37e813f033a1d320a9d22b02a505ae3fa8231156d05167c986991f1103863518bb111c902464cc893709e6264a032d18500d6099a031cd4f1211017624280f4806700cc21580652186) (ReplayFast.packedGroup 6 0x24841fe814f12f22b0c4e0813d07ca11248128345141629b43e08a451452172c0b5814f138225e409e83e508924094505834514da1f0452280c907aa190455f815b0e8604fc0be817f150a2b0419b8c1b256611c42a043fd92fe053c4908979138204f41f28449204a0c8c50543e5827a0dac505842100ea2ce21e4c14f13861122191c36b282108460be835304220ec40ac82e506460f94348869307fa0f22210c35501a1102e09283cc80430324010439598be28321acc3b718a10c7e2108dd285cf0514882841e858f149c21741d7a11a075c7c742ad897a0f2a12ec2d303a905162058703028903c6078825d04a503c650c825d00fa0ab44c290c3081e150473c88e519de03c46b842ad930a430c019854117d2239212ecbad143109560cb825d0cea48248e4841b217d090e27a8a1a8023004400d8243111108861ac839511a908264778a33059e243a091d0c3024604f44cb41f5981a2a2a0f3c76b03e9078e2968a2a82a705f40a941dd841e02bc0ee41d5927229120dec2e701e9063621c920682ab0aac1638879024904b60a4804d08fa052409681550a3a127c0c6821b0eaa06f40428e13228906f61e2831e825b14740a48155143a127c0de89ff0d8a425c096865b0d3646ac61c843125f607542ff855c83ab27fc47281e727d61dd43cf85ff22d22822096ca1d212e05540de89ff11ca085c104812d03ce0f9c36281e2825b28740aa849f03aa425c4ff86c5079e239410b8a1b1f861fa43b6812d0c6e18d44f692391421082684b89ff02aa239410b855d08ba17fc7e18f3883ab28740a48155093e06f40ea93dd18724bea0f1c469238e078a0f3cd7701c107560ea81e39aee27820eac5cd0bfe28220dec9ff11ca085c5708f6b14320b6c84b81b19d2a1a6c1f341958436063418f808503a9055624f81490a3a0634655808b218628644a78f6b031a27fc0aa821504aa2bcc50485c91d2a00ac68441558746078a0a4cc790a3a26542948e91141606544ff83b1129e27fc0a488e5015e32540d88a1915c2470c16d91a503ce1dd438c81548363253c4ff86690c463bcc50d8fc907821b244fa813d0559065628e8e910cd252920a4cbbb0291055609e81a48293253c106862314363f240d88195029205520caca0921862bcc50c89ff0d96253c0cb81951cde0f943ba879f0292144c21890bf285e47fc8b789e08363022c3118a1b129e19a424b8149245a145a0a4c4ab10d1041e3f2827704d6341a080c4991f9102965d38c36810b04040a480a5037a06c45a2827d017a02140e48d0b009208246e58107044210b41b88c2108d910b60de81b1014a2d140e48d0b041201246e5814906d210b2110c1bd036202945a281c91a1608240248dcb02020214019848c841304040a480a5037a06c45a2827d017a021457384a1297a082401983708413026c24d91250836509c1104101810a02f40528149039247f41b281bd03622d140e48049016e113c5dc849b01c60eec4a482a2814b05240528101050502960a480851d3602dc05e8149010a072468581b1037a11ec019849b249e02942a9853d0cfe244a052c1cb039211ec05e80850066013424d924f1a1601249148ef525b610048ac8209014a216a23dc47b00921236216837088f702dc05e81490a7a0a0a080c149036206f440880bd0092021421381c91a1647f41b583f90d4e1aa41108dcb02023384544442da5b6258a0a4c0bd029230a405b81bd00fa02140e48d0b0092126c2158a871096041a0a4c07d085602dc04281c91a1606c40de80491096047c77a810725b611ec5098425009a2422042c08500fa05242164085839206f40e58085241a342c0d8848d10222f0a246c0851aa60a0a219c61d0c4a06e20a4c0850392342c05b884a810b10cc04281c9094902160de808500fa10cc024804d1212195496d81070f7e0db4596814915660ae43e4842a810b10cc2fd81cb037a012496d810713e20544509804d12120214214911322b202e2042c1c91a1606c40de808501ae244a219c04925b610cc6db447f809a18b2219ca89039201246eb8b2c881f00cc2fd440593120dc2200c02317410fb63288a1a87c70a8c0e482a487a72b0c55785f5152d0f261d5854684670edc11940d9891a0362132c2650b510e6e7da8c9e85e3123c1784039952a00e203fc6730735016e03f805a84b300d412c4393845a2df21c3c04307c50cde0118b3a805300a435942f18a4610ca177c47f22090b1651c855883fb01240fe422b845619c20ffd12503fe493a159c0ed10261f6c05491ec855b05f4a194299a03a3a5212ac08b092e10ba110c85f093507762e18dcc811f023c0b3c08b1a05023e03e808f011609441ec8e1307a6138c585905a82330934432408f811e01f408c827d06950466045807d0532023c1578535084e026c2c1825104420a8c709808d045e1c9c39d86dd0e6204647c48f0d1f26301c7a38f870f4e09546cf91330e0e100440c86370566193c17786610f86059a08cc865099e0372047c29901160abc04d808f0b0601f412882c504fa4d7c1518e1302320ab470481dd0f961f4c145872f16ce3d4a156d051190e39f20eec5e926ba382208cc27d0b06094421381dd0e4e1ca43708119055a365425f84cf17ea1a34316803306d622ca156c2ad05e1046608c8337055b0e1c2c882ad096e))))) (q (q (q (ReplayFast.packedGroup 6 0x7c1bb83710206022c013410b812a007c310861b0242042c0e8868d028a074404a8655024a022c8618e3d0855074604a86550d9a022c68581d10b6a003c0f2868f0cd219ac470894683cb1a1403641d1809a188c0a7810b01660372085c095003e022c08581d1085607943d8836c83cb007c04a810b0116074421586550206430c1b486eb24f2058419e41d18216186c3108095003e04865e6839b034204841b6410b812a040c00f808b06e20ddc08580279f6a009c11c816118c5042e0859227003e02541bb8371011603d40c0812502c60aa20c0c6af0235058e05a80bb012a040c04581251a1605842b38cbf047e064c584410b803e02541bb83710206022c30f8627196e03d40b18125033a342c0b0833d055209040fe82a30af616f40854163803e02541bb86270c3e32dc1b890c31ef5055600f90c3022102560c08bbf02c6055435a86af0d4e074424b808b085602547cb41d1977e007c0c081550d6a430c324864526de1d220c0cbbf003e058c7e493e1031e058c5df801f1f92035c3468531069630dc1514155977e007c0b18fc9031e06047da8155033a21e406b4155977e007c0b18fc927c206047da8bbf003e058c7e4818f0116430c0e8815510f246fc8af8a191cde51ea0e8c01f2186053c1e4852f01a2112416b81e683032efc00f81631f92063c0c0819d03ca048c0e8852a83cb2efc00f81631f924f820c0c163177e063c0b2818103a3007c7e490c302461bac22484d7269e004c6708f9683032efc00f81631f920d2c5df8163003e3f2492490f482cb430c24b943682c7188c5df81810c8218fc31e854f26de28ba0b0c16502c1044609e943481af053c22480b3855a26a200fc0b311e20ee45dd8111003e022c1438f4127c64bea059c08b085602cc1b28bbb16c2125c10e8bf9050623ec1149185230e035c28184af034a0ffc0b181e51e5902ce088801f06e602cc00f8bbb0c5a04440968ceb2186286404580e707a64bec3248169095a20c431587bb03a215f43778f008223007c0458251145e044425f84970be60dcc1968205197e16ec0838463089a0e546f68219104a365413b8720843308644124111840a04445dd80bd1f6508165178251011643a45354111817a022c5dd85410729007e4f1821d0daa4aa41fd808b0856429451780b30caa007c088820519b2253a00fc9e30caa4aa410e83fb011610ac8528a2f01661b541fc81050886007c505838508460f940a0885517ea1e5c36f43e58116278c21592a9043a1b541fc83fb214a28bc00f8385084619542218105016620743cb82530dbe2fd200fc62313c619541c28029011610ac21192a9003d0e16954821d07f6022c21590a5145e1b541fc854f0c460e141dc8a07129d0f567808d8708ce3b8a1e9d0c31ed50e462cd898684333ab41388d1883b702d406981db1f6d074e10c9453017a07ec0e942e1933651b216fd0111ee617a48094107820e4a8a145cf011b1611947734275904a4dfa090c46f024109be8838ea883c315fc85e870e81df342c43582a8806b47cc35e40078bf614d42f5826f209e001c6e38035209e15fc8284035872214d476f825105564d1c16f872b0e520f7c3a386e105c24d742d385ab01de3ca42c5864d1a8e08e49ac81e11fdd001e13782ab209e14d482885eb04ea0e441288edf006a09f47948591096e1f2c3e987310e5e001c99f403585160a7c80d8edf04de0a3c82785350bd60e4412890510afe0aac6a3803504b21d1439486e10b4e0f7c1288557146a1c3a145d04f0a6a17ac1c88275067e414414582a2872310a429a8025143209dc6a342759fde3b7c13a83111cc509d676f8535209e3fbc13a826f06063f1c30789730bd64f4c50c426f9dbe0e4480d826f061a3fba137c39120363b7c13783131cc509be1c88415055209bc04291c487233b7c21483d3037643e41528e3d260e0e241c88fc706160c0c7318fef186a389a1e9d05107aa0f4c19f828b85f60a7c7a98edf209e15fc12885351e520a0c1458727274e023c0e48e6287a73b7c7f7831106060f4c73143d5885214d493c8a2f0bd628621e9d0d91f8d0f3e09e89ba874f430ca254209841228b46dd820915010c7618e8ed087070c441818e3a8683021486e4337866e24fc1a0893a866f0d4c1a289a6863f14046bd406989ee01a46e542ad8282508a119c61b03421eda0d7ca2b0d8d06a643287b4834b06643004183898237da0bec98d059623320bacced0616348a0b5c1af0a5a08820afc4d3030503b685f80d589360ab2065c0cb009a0352065c13f152e24842d780cb150a2b1c79d8ac30cbe085c2e183e681ab2b0c490813f01962a144e083a70b5e02bc54b8c7f0eea1c640be8921042e069409e8978819704fc5618921152e1b2c2d7897906a60e0c3b6874101aa291415a82890f9a03243ba8719079e03b44e0814f027a112435c83c1158e08cc5608d8d02be032c1b4815b02ea282a0afc9c1158604fc54b86cb124216bc1a983830eea1c6456382331582053c09e86b921d642a2076cac3124204fc54b86cb0b5e25e41a983830eda1d0406a8a45056a0a243b987df241e03b456340d5958604fc54b892112f20d4c91b80d9155d032e4bc8abf29562b0c09f8a970d9624842d783830eea1e7c32681a907a62abc0af80cb0f662d542bf879d01a904fe4bf8979063e) (ReplayFast.packedGroup 6 0x40400683768203040402d804513890406861804d25d60d1c3678687231a0762077c5830afe3b62073c22712f20d1452f40bd8552408405e903b2062116481040d382e21ae205ec01f2076118c81b8825013a217435c80bd1fce0c4476b40bd803e3e0c81d8463206e209404e885d0d72010428292490b0a057c61a9035099210343c1872f01a6013405e40d3855e350412c8ed6817b18b448187768177328c02b40b5983217ec0f492b7031e2eb4861806f00fa020c04480b510462a241c880210766175443b918d0c66477444e90af094e36bc2548c328043208c62d8dbf059e008205ac07d257202242fd81e9084e430c018929709ca13ac05b81f1040236bc6cb88048043316c4118391040600846df40a38a1a43aa04ac33f0ca2479c50d403b807609446e38d8310ca2c742678dd50376377c62b8d6c807714d46f1803b04ee329466e403b8a6a17ec01d8a1881171b6c6a885a70fa21f4c3c0872f081a4cfc754407f830a3b6a02bc5370602112418983091d7100ae1e382a2804f022c217801f80561ad4357801f0116046c0158027003e022c0738057014612fc03f86410c7a0d0c9b781ec80ff009c00f808b0056028c2f98057097e01fc0738fc925f6139c0f6407f804e007c04590c300fe041408680bd034a02d404a82870be63f2450c844918f202cc26982de812b02d401586b50d5e007c0458094816b00ac32a802b0d6a01fc05d8105021a218c05a88730c82022c0778284816b00ac03f810d020a1a9c32090eb0c9a02f40d286af003e022c073836d0686112405a8ea102463c247b48d1304ca3dd205ac07f020a043405e81a500561ad4013801f237e0f348a6853680ff022c00f802b014601fc14383430c823f22051c6b50d5e195404ac11b06ed01fe045801f004e00ac02b84d31009015e35a86af0c5a195431f811b0be6153a015c0270116015c03f809528a600ac0698103164e022c02b935b00fe4c3ca1f809528a6034c0158103014613a46d68533087a040400f855f016a36ba051c0270a72242463b866d0146146a080c08b012a514c0698057261e4d6c4518dad005601fca1f8027003e430c08186f70201040e2b094428203022c015802721862ccc6e5853309a610ac51e84e90226109204ac10100ae01fc0138541003e134c04a410180ae125c3b140b5867e37ac08040958a7e13f48e78dc080ff015c0b6807f01160254a2980d30145025603f8057004e007c04590c305520a9424181db079a11ac61b80b5050e0a0c37b809521d902d602b82a5003e009c1548f590116076c241846b287e430c05a837706da30d42b384751b7902d6013801f05523d64045935b0bb22012051c497087d025623a85e080ff015c0458027003e01fc42c802b082501fe02b8027003e022c0e9885880af009c00f8105021a02f40d28057079a0a7c03f85610ae215d433984f914fa21ac081809511ea028c05a810b068611240918f7282172efc05ac0a3004e02f400f8057079a0a7c082810d00fe15c42b084f90aea19cc53e886b0206069408583710cae16d2051c027017a007c02b83cd053e0414086807f0aea19cc53e80b50176022c4168cbf01460e2a081c01f004e0f34045853f0e4a065c203827b023e514203fc057053e007c01380bd079a0414086808b00fe14fc39281970aee32fc0b083fe80ff015c14f801f004e02f41e68105021a069404590c3012a43dc03f810b02ae040c114833d028a52f4375410b803e022c1b8836d050630045fa84ff0165040e01380bd003e015c1e68105021a02d405d808b105a055c50189ef01473c2c21540958116065c2bb8d8d197e058408b407fa1ee02f4082810d034a2fd477783110be1015e02b807f017a009c04a853f003e23d48a6808b01460e540f540a381160a842364095817a007c013914d021a0414081819718c232fc19483fe80ff02f400f802700ae453403f853f0206065c6308371065232fa03fc0270c5a430c00f86d900fe015c6858105017a04340d2808b09b6218c435809502160a8c4cd8881023e0ddc07a80a2821702f4082810d034a040c87b85f1061e2fd204ac49705cd015e03f809500ae12ea04ac027017a01fc0858105021a069435c8d0b003e288c05a80bb0152022c8618121067e02cc24b83e9085644148c284090a3a134c4548d91012a51e43ba8719026a0bfc168943503562c1a09ac01f0116430c170412180fe022c139812100ae1022090c105017a04340d280271a1602d405d808b0a82134c0fa8ce1129e125c6f5410b8a7e43dc2044103817a007c013914d0116065c6278c61197e484413f826103d502561e7896e80ff009c2b085710c62041405e810d034a009c00f808b012a240c03f82a3052e36248a68d0d03ea253a03fc027120615c42b08105012a39fc25f801f017a04340d2808b01ce040c1b4827b00fe453435c854b02aa007c1d34103812a4ffa077c08b1801025601389030ae215a405a80bb021a041404582a31ce63624149845f050e0ce41244027803e0254085837106ee009c0908165020604940ce832d047e0aa407781fd197e058c09a84db244d059604580950216048400f818106ed048600f809502160ddc1b886b5020608fc1208229011604842bd85b7054a3c54014886a8243042c013816482070254085801f0c120dda013c0950216)) (q (ReplayFast.packedGroup 6 0x23431684bf1aa2022c2c78da281d31fb46f74097809e00241ff8249012e01ec14180f501d20a7c89283ff0012013c14180f513ba1164086853481eb09245ca4097809e0024124827b067e025c08880f5022f0bcc58a411184920cfc75b808f172a0a0a07ac2830133059c047826e812f02640278009012e331c1b28369053e0f346c6804f120643dc39281448133013c004809705063004004804f012e0a0c19780990d1a049492480b881331a340a24097867e059c047826f1d6d013e004829f0492013c08083c70782025c04c8b1505ee0a0c1948045043a10b204cc04f078e0404124829f07fe002404b9435078208241d1809901ea0dc47bd840a81330cfc1b4944b04fe04f41728159042238ec71c80050bd2076204bc09900f709f440d404f80f60114217829f001201ec022809706d631a4215804f11f503567778bf5066240fc82e844d20c1025e03d804500120a7c1d180a9079a0a0c163809706d2300404cd12508dd025e19f82f927823634a25816b286a2c1ca12813d0d8235fc0d688030d062a8a03dc00907fe0a7c03d83b90132030404e8097067e0874573816906e2035415f8283011e103c6fd811128950356060821d15ce05a41b8809d049209f42078c01224a28fc2a080d4813301ec1dc80c1013a002414f833f043a2b9c6178329065a1c94777808f050501ee060800900f60f341f58365185e2b9a03dc0091e7a030404e8099012e0a7c13d833f00f6023c3168135226a449462586b1023e14fc06a4107935a275c4ea89b480f7002479e807b257210e4634840a80f703040048f3d013a3bbc31684d300f6121c07b8cda80f704340de841b10bd002603d807d053e041c00483ff04ce28bc2dd842b058e133c5f084d327da04fc068407b801201f4163842f053e04348928420809f4494086400980fa10ac08b800907fe01f414f804f0f9242941638475085d013e1eb804f161633947038b3f1c55013e68b8f0d19ea095a004c07d07fe37bc14f8e99022e041c0548cf71d52133c7548eb71d6a15fc2d88b9d0a3a0e8c3fd87830dea1dec39d817109de229403d8009009e014410781530519045e083807d07fe0a7c124827b022e3adc67b8def0db628bc7548da92052133c3bd87a3089a3ab48778be106a1045e12483ff00fa28bc5ca8d1102361512083c07d07fe09240838117072a052475b84631d510526597811b84e228bc5ca837c822f05241ff810700fa092413d8e291d663ebc68e8587061605c47b08da904ae3c4a083c10700fa0e541ff8929022e3c0477f85e90919045e1c3822f0e5a1e0408b811b1d0a40a482b411b823612361638a18823717a41cb90291d0d045e6a48b0b19dd041e03e8149020e118c5f540318062046a013c027022d00860138020846700c41194069806201a2240c027126111f6013887c87d300c41f4447b804e2f620bec02702f90826013820888a7009c229416b804e05aa065c027019503b601380ec827f009c09f4401806210020dec027037911d60138952802f009c00b41c1804e0702238c02727b111be01392ba88d7009c27d4465804e3be21e1c0310785091e01382468667009c199439f80620e7a22fc03117850196018806481c3009c0704081804e020207bc02701ed0f6601383d888b7009c22d41938062064a033c02700cd117601387ac889f009c240443f804e2b5a21ec0310d590c5601383148863009c70942c5804e0b12216c0271011108e0138d1a855f009c1574421804e22fa204c02711cd027e013809e880f009c42e43ff804e52ba1fec0270e350fee013873487df009c39b43e7806215ea1f2c02725090dfe013837e87a7009c25e43cf804e24ca1e4c0271bfd0e9e0188ce08737009c570438b804e1f5a1c2c03110a10e0e0138c5a8697009c46743478062276a19ec0270e390ce601385a4846b00c411a431d804e24b2007c031001d0c2601383ee860300c426342ff8062226a170c0310ffd0b7e018889685af00c444842d18062223a156c03111190a8601893a484ff009c476427b804e4baa139c02722b10996018929684c700c443d4261804e4f42124c027187508a60188894844f00c44204221806220e210fc0310ec1030601380c0843b009c10f402d806200b210cc02711c5081601388c48407009c48641fd804e241a0fac027121507b601388dc83d7009c45b41e9804e231a0f3c02711ed0796013892e83b7009c49341d9804e245a0e9c02711c9074601388b08357009c45e41a5804e22d20cbc02711d5065601388fe830b009c4654181804e22ba0bdc0271191059601388d682c7009c4694161804e22e20abc0271229055601388d08287009c46c40d5804e035209ac28309a235bc1e64031804e00c2091c5330329048662183830639047e948851882371b4c30341178442098c10481431981044e220816c82171ae405e90231db2133c6ca8f84803f34e400f8cd708ce350a00fc0bd0216007c67d8d431a2a09ac0898d3f1a722d9c226872d1a761e0438e8c1314cd044e69c84631a85043600f849a821734f469c84591a85041618586b882073f54080c103240e174495c87f7009a430c61d86cf231a0404018868d0af614ec86183d9082a0a8c1418287053a2e54630410380fa0b1a080c10122c6481a080c101001a05ec90392270ba610e41734101878e) (q (ReplayFast.packedGroup 6 0x18e2d681da80c304d46fc405b83f611da02cc19902a1006e23e8353068a065200cc63f04c9005e9bc805b1c55004635c8d0d04a50016008807d000a0b1c15440118022108416682cb063900460f38011000a03840818bad00fa2be4529899f076e007a008c9e1183e079a002c011000a2eb40704005802e006400282cb001e36fc1dc939906e6062200cc005002e003c1bb8189001e0b5200bc1e70022005c240810301c1005e00781e5000a0b2400b83a3003606ac09e820d09e60b141dc81f50a5a006200dc005003605241dc81eb00b24e640d2401b80360ee4070401b802e19e4106813d0746080c2328018802f004400281e9059205f41dc81e9059205f40818143001e05940c2805902f60604279939902a900460028c1f03ce0b3418e4005800a00446848a19078a005a008c00500c2006c02683bf0021006e4c5898d059e0812008c00f00c20fbc1bb80630036197c0078a1b025a077c4f4879b09e60042030c005175a2652002c00f14361084002806102060ee44a78f4109e61e6c5084061801e286c210800503360fbc7e4813d09e61124008801300c24d3c95c83a6800b003c002837680c728144f382cf032d006e4f989d9059e07b2008c6e504310016007842106e60cfc1d18103077200444aa819713f204f4002815b27322852008c3b913ea003c50d86c100220e8c00d813d03a204b4057869e8037003c50d8011074604b400c4011841a083c0e8400f801e004468483550841005e4c582d304090046034801b001e00441df83328023003c00d8069009a117400b806300fa0044215800f00d20024152801b085e4b54184816d039a336200bca35075a0ecc00b82d903f901a600d801100d2120c32a861b078618840d082a7186a067414882930cd2044a034c01b001e091c00880090036003c031c2a300fa018a030c013283d006e03e842b085e00441b390a5249e003c0864011a272034431280110daa1aac09c401181a2187431281a1097e01f4007830900360d0c32080110142291c188817701c9006e007830901a212fc03e801b089205c46958d351b2a291a00dc00f01a2188c22e91390c3a18940d0806100264b7407885f3002e0eb46b283cd05be1c8c00d806881a301840078153061203440a081590892004c96e9229029e1efc0a8804d024e242433e90a5249e04742124159801e054c184835706a627fa0a9c0610daa44040f993770d56298a09cd3770cb2327414982ac80c704d403140f193460a3c44f8a1f032604ac1d0406794f2074a007c6d30bf2173c6bb85fb006615bc180800f13e2510c0a7400f80ce15bc36985f90b9e003c1808d770272178c07883ee80cf17ec0198d770da617e42e780671ede008c81340678da63d242b786d30bf2173c00783010272019c6bb85e301e20db41c5864309e227f20a4c1610596255a09cc3551aee0382033cd7707be0382031cd090522286405e85e9003e342415582a901de3b6412c87270e5a1cc43c093411e463b6400f80bd20461fec09684bf2072101c03386b904260c2c0318fe9173e3f0209ac01f04ee02f208dc0090545045e4b782db0355044609c802c8143066443b8023014103d639f81ba81db09c486991f703c102c62f28cda812f025c0588ecd061e3b52058c31306223f9204bce671c02084c224405b831614d2027c2b90c2d00d600483d8805713141c38182804f009c33581010012013423d827b0492114446182a300560a0c08b839d14ae07ec01a8bc10d12122407640358506230c8b19427115a431a015c027001239cc4618101005600d49dc836c806b0404013804d118600ac00491631ce609246c093b9286100ae0268249004e002401583bd1b0206741959430805719ac22b40278012013413d8249194600ac01a8027082a0a8c8f99455053a30d42b4836f049602c2013c009020201341ff802b006a013c1248ca301520a8c52b844f004d013e015804d04f6002402d84d3218e013a02dc02b009a09ec08080090546013ca5580ec804f009c19f84bb01ba25ec1a5896d03aa1b2c0e24035805601341248ca304f60024368803506ca013e1ec8415054625241414035946e10541518549006900ae015804d0492328c027840506da1954310861b0466185c2b482010469013e015804d04920024368912703e2013c1ec82a316b20a0c15d823d07ce016a032c3071c5d016e004912703e207bc124842b00b613a4905856d17460bea02dc22509c239c2027ca3706e60474332862109d61fe4119402b809a09246518649016205a4122804f0da200ac14982bb07ce39c452c84e8809f05a4202811d0cca0e7a004c04f00ca044400481b70386016c05b809680b70194207813501ea013c0de849525720444004804500b609f41b881c3016e117c08d84710709013e0278064826b17ec032411b853e35641604065822203d414f811b01ea0194088827280cb00240e181cf016e02fc14f8085224a0f4c1e5842909aa16e403287e082370434892827282230f1400440f58222103c004804d01ea18b2088c11101eb002404281cf09b601340e181450172027408d80f510ae268448182e68237227483d8862822300240e7808503ae0134065862c81eb016c17f4097850617ec2078495133610241b8404f881e10d4004c04f001209441ff8097020217ec207802f0bc6) (ReplayFast.packedGroup 6 0x3c5c6668f768067130c62b8faa805f3e4c2c4805500f209b47bb4021813600f40108565000a003c6c7802f013600cc01e8dae806730640108033012a09e41f64095813600f413a4033a57200f404d8033012a1d9401e80cf1a0d025601e809b0066337c010809481374adc85f803d05490246126805e8117031c07f403d858e00ce010807c805f0ddc010c033004202d41434021812217ec2f18021020215047d98249005e00cc04d8251050e01140b3814d01a900ce04f80910012008408093dd256e0fdc0458bc9006604c475140338bf600840488033257200f2045c091001217ec01a802100f200cc95c8c99007b4dd454440218122008401e8079050d00f60488021007a021401a403d8122008405a83fe8043027c01084bf012217ec04d82510bc600bc046803d0bf60244019809b04a21844074817325e500f6045827d007900862fd848b0122027c0108083006a4ae413e833f006610e42fc86bf18d201bc08080a908be00a406b90c10186208c1c18391076603e206bc5fb012200cc63480f08043027c2fd8091005e4adc01984390bf231a403781012572026c12885e3016a0abc0b38633004214fc47a80d4804344dc41a8020813f0b1c048c09f1b1e02446bb93c08123035c05a809f1aee17ec245809105520e8c13e90c10402030c92790a7067e01bc8c686bf1b1e4ae404d82510bc642fc284842726ea2af40e68bdf0706208c2e08d9501f20cc482084552079024604f80d7016a09f4860820103e6024485340d781124adc04f91e90baa4f741528873217e1f3a067ccd108aa33fa01ec5910079027e04f92b70ec5027e2b2809f050e033c63480f1013e31a41b890c70872481c21592b90c5a134c26b802905060aa4152816d00963c2c06b8592819f11b404fc2a5013e4adc39c409f8206033c15282a925821c3490393dd256e022404190bf0a12027c08980f306e205a407841138a8214fc170811e8207033c960870d240e4ae42fd80b5256e109c28485410a7e44dc078c8231e0a0e0a067c2a5055217ec2e9809b04a2178c99780cf037a142455e864d08664d842d58fff184d033e15285fb265e159204dc09b0bf600cc089409b819e0944081905b02260024078906f08961214151809b1e06101c2cc886482274adc3b1827482074adc41290bf054a03c695b80f1031a240c88240f1a56e03c47d88763104903c67d892b7019e00241fb882481af00242fd82a5175a0efc997930725824f02067c0cf050d027604e80c0819f4ae405a8251256e479c067818d01ae059c3b140d784ea097c412906f089612141ed90530a81033e7d88f91104a119c0b38da0811f01f4029405f80a63da406784451fea3b141358ff70bd2033c2fd8a190502017c00384611b560bfc0038ff71d8a11846d585250bd2023c507835d067a141461b82f509621ccc56140cf9d8a3fd41358ff70bd21d2c7fa84271fd6163c61183310f961f4c22486dd0e5e4cfc000841709ba137c5718ff080a734dc4268d2b00a6118c69940539a56113422c8d2d1a5e057c6988cf91a561de458e405180a2014c192403185d6132c19a8e8680230efc630400d80220034018800d00220ef435580cf06d6003c1cc83c7001900c689c94a4801b033c00880d7001a003c0eb400d8c4203c41108031019e003400880d7050608f408140f180221b3434780cf001a00c400880d703ae003c13983c3050d00c60189377002200c430d86210372068406b8623009a053c078810384e6075a078c36b00f900c60188c35009a188c0a7801101ae188c1688615019900c630d86210c461cf41569139009a00c402283fa8063188c008861b0c4215444db816c8023186c31080310d1a01341ec861b0c420044131846e8023004434286cd114e188435e863d0c7e0ab408180f11aea08ec406866681e31a1461a8103050a004608e81030d0a188436686bd055a229c078868d0c46013429d843711f2053c00841038c421a1436686bd055a18fc08180f10c4601342138113023a14ec5af83c918350476086810282271a343428089021a14ec1fd84371b71040e078868d01ae188c026814f0d72279438440f18c4604741d88103168201340a7861b0c4203c40dc81a10d1a3d14139811313fe0af409983b50b6e22b4150843c823b040c0268623029e186c31080f103720684131868d286a044c08e89cf128226ec7a28163133e0d4c15e925b051204ca08eca19131a213c4c780d90409044e12886b50e7a28bc1b68327010d040e30d862101e21ad4311804d0e7a0dac08189950c36188407886ab03421ad4311873d06d641b45174103875603c4355861b0c42068435a86230e7a0dac8368103076a044c51789f4822722b4a548542820703c4355861b0c42068435a86230e7a0dac836819e81e31a343428c3501e21b341fa40f18c421a1436686bd0c7e1a3406b804d02060e941d8811d136213c407841038d0a1b3435e863f186a229c34680d70c42188c026811d123614bc19b83ab09e225a206bc1130d9a04d43118103114e039c3118113026a013461a80d6826b188c30d86210372032a08ec8a70d7a184c14b82ac82271a1c3118103009a044a081c103027d044e54b89c1029e0bf44bc40f1874a0ec449e40e195f2079a033c3cf00cd034625f8c8c814300542004079810a0ffa034c0790495)))) (q (q (ReplayFast.packedGroup 6 0xb2028c011147603841dc801305460a5c10d83f100a219ac0364051802228ec10d899f03e202d44f080e107720dec528895914a635fc52682551b7d004e05a89e1002228ec070895907720dec528835b05460a54648947307e60fd44cf80a514a607bc3528f6706b20e74009889f1771004600883df018d00460088959012e29440f380eb133e0d4c2cb87750dfa1dc43ac8215092601c405680ab00e6027c513805101e5027e4ac81e7012e0d4c06c8107148501ce1d9809e80e300444ac81e7012e0d4c06c8a43092603ac4cf83df0b2e1dd437e877101f610fc0398071018a041c1b880f3031e3a4a083c01112b22944a55948881e70f7c008895910c229443f8875906a602d41b88a27031e18dc0ae834914a6088c32940eb92b20d4c04b85970eea1bf438c821507be0ec409e81e7092602bc8cd843e813f01345294011801a294c008809703ce0b6c10b83b323461dbc3ec86811499004605a89e10022079c10b8107001a025c04f853312b2294c07583530766170c5248fe906d2289c1d786391461027e04b81e705b6085c00689a523461dcc3ef8a53013e04c2008c959148a025c0f38107001a02d44f08353028213c442287710ede1d3c3ec8a5314920ecc35c83170a3e053c1718a4d002228c407982e5144d041e00683a3012e0f7c52980c703ce170c10b8493036103ce1b493e281c325640708a5301c203cc51880b513c229445ad83c7144e013415182e5133e0a249e283ab254e0e02079c0b513c2127452940e18cf202d44f080e10436324494e80f281c303844cf40f3816a27841b28f3681c328c404b81dd03cd02d605a800d14a609440028107012d02d6528825101c2193412880b51b7e52ac0a6837300a502d604b895903ce13b452140a594a60edc4cf409f8d86124c2e1852d02c501d603a800d155205a404f4075814a27fc553807502ae25bc2768a9280eb2a9c4ff81571f9225bc03a84f300a62a74a558374814b029405a89ff01e6025403a837700a505a6007810682cf0c4435c41658b7e0c020b1c1e30fc620048d0406d87ce0f640364161878e18b20afc6270c3e185a0adc6690a625292075c63f01d612ac6b4815b213a50042dc40538082014a0adc4ab175207e428a41598b82143c3af834e82ab39ac58e8e8282a70f542349384823309240a5408f82320f1c0474119897e0104128800b0a6a10a46a885e70ca2035420d83e4811f0ee404793e31052024611c8100811f2a8402040178622005a020c04102a601bc02f8af102310106047825100de017c0a98449008202447688585081a1df43708ea508b23b2c76784270bd22bfa047c06f011d054e03e806f00be0244128886500de017c0a9831f0806118c19e8ecc82a70244037805f1da201f41288864812301bc048805f098612fc96f900f1f524b7c037805f029e072c2338db2829b0d8c1a64149805e2dba024c5ed0091051e124814c804b10a40128534813b01140e7809c828b2fbc0b385bd15d9022e0b88cae80a30144045414384ba0d2a083c5c3001500860108106827f0084229413980422b0a09ac021143104ce0108474826300840e041298042270a08fc02115210476010846a822f008422d4113804217da086c0210629040e0108f6a8203008421140ff80420e6a07cc021111503ce010835e81e300849c640d7804232d206ac02128dd033e010942c81970084a2540c7804209ca061c021284902fe01093a0817300844c140b580420762052c0211555027e0108aa4812f00845274095804225c2040c021021a11cc026868d07b210aa031ccfd054a36742b2841f00aa0bd42de80a7153e4cbc1548b490a0a0ee41c48c3506ee0dc45b289ca80ab01e402a814f010233f4217806309ae136402a841f02da11cc0b68013269e052c0948b188103018c26c84bf145e06ec213808110ca0252019c929145e08bc393873110ca0a0c6a88d171e1a00cc3f9409580420a0c51784d9143204b41cb4081804228bc1418a19083e02042a68ee71e060c6c74b40818bd237a2031c4d709b201542158cfd269e05b43f080a50549015602a84d9010a018c20f800f08260b7c27f4063810a0aa40df81b307c61bfc02a814709b20dc421a81bb02da029c1a3808080ab018c042805480c701343168655001e004c1e892dd165a02540108cb50042018c2788116812b008406540558eb6107a024c5e7001500f608a8015802a0f1c03e800d06ee1de40108015078e28640338015078e00347e483770d1a04b47b94015812a02fc0248045001a00543348531225e0ddc7e480530892025c0b88941034619ba00ac095017e01240228015007a2ae4010800d14463f24029844902e20c2402b9431085e11d42458b4f10460e0c4a0851d076206ba01ec627004202540248045002a0034217810d007a0dcc23a8b4f033a0cbc5178054813710ac78a85c6812b013423d4055801a4bea01ec61f04c500de01089870b86260a017c0210219002e7c98eb700163484017807d25be094458e8faa805f00bc0058d20806721fc5c8402f9c5a3e4c267807d04a2219475b400b9f263adc2c4800b1c5a40a43c1872f1d6e162401b806f247a08ba005ceb7001600bc7ca8033170a2bac0a2403387fa0cf41f192d50171002e7c98eb70b12159420f803314ce1e0c397873f1f0a0c1c005830d1eca) (ReplayFast.packedGroup 6 0x21942f486e1097e03b448285aa808b0c1c0824043802e3f041898e3a807f01540048251000200ac99f872d0f02010c01f803b18e6119c2678cce8087000414182510b0600ac99f872d0f020144215859d00d610bc02582a500b60a4c15c829118ce010c185804514b6071c1138b510b810116000804b002e05b44068441043e2fda021c2b90002160c015933f0e5a1e0400b842b00d610bc0258043008a296c16b81c70452089c5a8815903510116814804480b70004215828325da1ec419780cb01860174092862d09e6033c86394ab09a61422028c01713ba002c814850a8087005c0218e3a808b005c641841908d23f2a021c0771ac100fe00b800102e900ee00b800119e500e600b80011a4900ce00b8001003e0c4c1838ce68047008c1b6401d87220e0c15980d4802f000400b800300aa00741288a2f00c24444189826717050076014801d002e000456d832125a100c62f48134803b00c4001801d007200b200ec00300aa00c40028003000200ac019934d003a2e52018c003006200e40008282807312fc1938b1124ee003484240318006005c018812b06820aa2018c001005609440018017050624a45e3822f0e52219437080310626387c0728e5f1cd644f473440318002007c05e908f204644f480b40178006005c018839302f200b2018c0170006183c000802328620e341da801d1e2a30d2011c3270059005e001860f00020a0c6e48c31002e0ee417c401780020a0c5ca801d0c32183c1748c348007000c00080078ef200a2001c2870003000c000800700aa014400392df00aa00040018af100de014c186830300d9001e001800100ae3efc0438017008a2bc401b803110ca2c7435c84bf09960c1c23d8e37082238d42aa8bee8003000c578806f0002011c9148055097e014c432830d1ef2408c15480bd0bd2019c09a400180062bc400b8001017a0c4c734803910ca118c1b08825028a3a12000c023000600ec037805315e200c401c85e90002010c5b388650e521b842d581e10c9a0342000c023000600ec0378053006200e457885e9026a3a8c09b812f04fa005c4948e0b1cca4d743e587d30dba1cc43978819045e397c0008427046e001c18c844725a2398473982ef11be033409c4039802e0114001803b00de014c5788e6b02aa219487584bf0a1a11fc23d40319252000c578803f06264e9c39687290f021b8408585e9026a4d7413e8f1f099e31ca011c017000600ec037805315e2002c0118865013212fc026862d0146422a011c0031c3e0c4c7bc40178552000e00b8055002e011c578800310ca12fc01181c9028d008e96f80470e7e05440a789f10ab603d40b6888700b61102001c0170862000c037805306061ed200bc0170012005c001892900c62bc401c822f0e521b840118865097e00c409a800f025a4fb46b9403195e2000c00b8063007224a411787290dc2008c43284bf04fa017c326862d27da013401881610239017e57888650072133c6ae87f31a95008e4948af1190616342f4813526ba09f44fd4017800601bc029812100be0c0c188846713be118c6b0809d1c6d000e001812b21ae409a001caf10006219425f8017001208b403f862c802f2bc40018b670e521b8443284bf00e601bc0298311045a18b4326800f0106008c00b85ab06c2138c09b82fe802f0c445788865097e005c2138b1d09723a0c2f48360804712fc14d80311aba024c2d585e90a1d000e038800900de014c1888e6b00e201140398af100ca39a42f485ab053e1f2c3e98e150e761cbc99f800321622d2c15583791946008c1bf80c680e32bc403a822d00fe240c316802901120e24152902725a25214176836514b6071c797807080ff143459e407580e62bc40378053062239ac6b3858724ea1ca43708e6900ca2daa039caf100c6011c91484bf10ca04ac005932517560de47a3807321ae3662039c58715e249d488f8bd480c701cc004806300e7002c578806f00a601cc188886508ce075c6af809d01b9017e0378cc900bd01ce037805f0622387a038c22d0c1e0cac31684d10946036c1f4814880db2c747de4067810621bc095845e80cb1944734405180de017c18683031f7500ee1868166806f00dc18983a8806f019435c402d945e00a601d8037132a25fc01b803b132a0f14028802d129e286c1218a0b00ce00a44fa806d192201f48c486a901be0eb439180d3003d01b627993991421019e01b803b0ece2652014d1e3000a00a2028c02d143900f68f18010807700b450e81350d86170c01b81d30e0a00440ee91e313e900de07f894f00ea08540168135025a040c50e909700ce0a62016c94f005a013403a81350d9604b44ca8803015e074a016c04d01fe253c130800d005a265497d8115027a056c09681d3142e02bc0bf82f10076069c50481330e2e07fc37d8011000a2b72016c00d007900a6081800a802706ac0648013078e081c02682a304160a2405c849305a60ad43a186fd01fa02bc4a04013817206ac1698037001500460148013148a004451d80b513c20dec6d24029802228ec1dc80e08027004451d80e1012e02d44f083b912b20dec528801306ca289c028820714a600a41dd812305c629342e193c50cba148403f4029802228ec07083b9016a278402883f90d4e081c529837b05460a544ac899f06b2227c0cc8dbf0052)) (q (ReplayFast.packedGroup 6 0x284004809115410026005805100d5001e0028287000e001602a8003800a0004004800d00fa000c36a86ab2272034a001c0090002001403e808901060a0455c800d09a2240c9dd8003007e0a8a001c0050012000403e82810106003455c84d127760104009835b07724f8c05e8002801b00140048041000200f403e807f25a2014c090800d017e4a7419181f30146035a006c0cb0bd20c140384009800a0a1c00285f3005100160048001000a25fc23f400580020024007800d000a0dac07880b10195003e00680010012003c1b581610c5a1b4489381f1002233f40528a8901e21ad49ba80788023000401e800f00120dac0b082a905060dac1b282fb002e03c44bc89650195003e0068009001e0044014807d06e628bc1338327128a04a42d1810e80230034007800902c20002006c00901660192004c4bf0002003400a825106d6002467e80890022321402680b7078a1a9c1f484d10292026400980bd01d205bc00e4011801200d40064009802a0a0c0008251001a24a4217842b0186002400882a303360f8410d92d5016a037c05684ef01b5004601e836b06ca002415192d500da00bc07080df083600441c8894d003d00560148a2f001a005403e80010856461c158859d007a002400c82a3082a0f8410d8068803300244a68060801b000415483b9054a003467e8a9f01390036152842f001a10aa008c0b9027a0082006d2d50139000601880010022003400c8909005a461c0cc922900b2049c33e93bb029e4b7409d802b07c6039c0368075036a027a00cc0010332004401680191aa6046200cc00109b2009a008c05500030044049800100620044007828726ee02240158023005a00e40668057003603e421382db00322d02011c011012600c4008800f0002008c1438089005a461c9bb861d0c4a028c06280cd00ee013c0f9820100760c04060889d096a0592011c0310c3a00043128011001e00b401582a5009e031c120917108750046018864d0002000e00585f3125201cc032806b011a00a414384cf18e61df43708677171200da000c0250006010c00484150126026404d802f0001000e02180230062195432b8025001e0da467e82fb006610ac221800d001e094400480df002204740cd82c30005010e01886550cae0a9402180af013a4cbc7908a9e80870a940118031001a2424012800f06d233f48c380330096257c03b8043030e3844406809c804b002c011833f006201cc032806b001a133c09c80490b86119c08b8113011625f2011c031004610bc21480af004a046c115841d01ed008e0188023001e19540228009054608ac7888cfd084e167c04980aa808b00c432a82a5045602749978c3f25aa33f42cf4023897e00c4326892900e601ac046840d0efa1b8402280090546021c115858b22860944011404580d601140054057805601e407c4053805641fc032403f80ae220c06a80ba806320d4018402d850200b2018c02b007e0ddc1b8803101ba033c01c8f1d00f500fe02a8031007e0a8c1bb837100a633f47518191027d014e17c80d1187e02b404b80df02e2036a01fc00906ee0dc41528027013a134c0538c3f186e141c4e58083011233f47478b6480630174018800b00d600fc0a78085008900fe032862d009a02ca018c031001601ac22c8535089a00fc040805188c6018a022c46700b500c602e8055001601cc1bb825106e20c6425f8065006233f4028806b08b207dc01bc535084e0112018c37106ee01cc12880cf05f20a0ca5e8231047e021c02f8065001615fc0b8806b08b213bc0cd8339079a0254054804b01b23edc1c784d3022100ae029804100ba019c0378853050e00c200bd2d10c5a02b400b8037099600aa01bc4cf099a00da04ac1ab019203f437c86950e820adc04a401186420042070c15f002102c61558142800b0aac0024001800202c2027c04f002101ee03d801081bf00046fd40dd8556047a06dc0010e4103660008d0e81ab0aac17640d38556093a068c99b0021033e9e08010819b312c00840cb80020f72063c2ab0219031676e801081870aac47d40bd8556040205ac33b002102be0008108815b000475e40ab989a0042052c6ed0021028e27f8010813f00042e2409d80022af204dc7e1002102669278010812f0aac06540938556031a03fc7c1002101e6000936680ef21dc008407580024592039c0011d6901c60008ebe80df0004767406d85720042035c0011d51019e0008ed080cb00046f7406380023aca02fc00119ed01760008ea480b700046bc405180023a2a022c0011d55010e1478010807f0004756403b81c6004201cc239002100de0008ee28057000470040278002054c145401f8002170c76c4017885600bc344868504f6009c23c860b0135000e0008ed3017a007c35c80ef09dd0006001801700aa000200bc02b00510006000826904d600e2000c01700022ffc01d403385563002015c001050e00ac019801700aa043a019c055001200ac00b858d006e119c019403b802e0df201bc0171fb900ce00b825a80570944019805500120944000802b267e1cac3a3872d0f0200dc1ef8583002e00fc21588fb05561d1416e85e9190600ec8149330807f0004015933f0e5a1e042c1801713ba002c233805119a500de128803f00670aa403c80170002021c01b8033005601145b380430e52) (q (ReplayFast.packedGroup 1 0x2436a86ab00aa44e4003929d029e034c0f980a2800f01f40034009800e0f64001814f09b2001400080071ad62ae4023814b050201041dc808f084e) (ReplayFast.packedGroup 0 0x8003000a3242001c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32380 : (runProg 6 (evenMask 217) (s32380,get4 s32380 0) p32380).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h38 h44 h48 h76 h82 h86 h88 h90 h98 h100 h102 h108 h112 h116 h118 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32380 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,Z7663,(R u1 Z3 1)⟩,⟨(R u79 Z751 79),Z5265,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6352 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z7049 u82 82),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z4540 u48 48) u112 112),(R (R Z7849 u116 116) u118 118),(R u100 Z174 100)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5660,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2024,(R (R Z6563 u98 98) u118 118),Z2024,Z2024⟩,⟨Z3201,(R Z7160 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z379,(R (R Z4834 u48 48) u112 112),Z379,Z379⟩,⟨(R u26 Z1289 26),Z5988,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2319,(R Z6757 u82 82),Z2319,Z2319⟩,⟨Z3412,(R (R Z7288 u82 82) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1468,Z6139,Z1468,Z1468⟩,⟨(R u49 Z2544 49),(R Z6909 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3639,(R Z7516 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4076 u76 76),(R (R Z7694 u98 98) u116 116),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5311,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1799 100),(R Z6388 u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u122 Z3002 122),(R Z7086 u88 88),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4712 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z5743 u48 48) u112 112),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2104,(R Z6619 u116 116),Z2104,Z2104⟩,⟨(R u63 Z3244 63),(R (R Z7200 u82 82) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4885 u48 48) u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1362,(R Z6024 u118 118),Z1362,Z1362⟩,⟨(R u38 Z2356 38),(R (R Z6804 u88 88) u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3463,(R Z7350 u116 116),Z3463,Z3463⟩⟩,⟨⟨Z689,Z5099,Z689,Z689⟩,⟨Z1499,(R (R Z6180 u82 82) u88 88),Z1499,Z1499⟩,⟨Z2654,(R (R Z6956 u88 88) u116 116),Z2654,Z2654⟩,⟨Z3688,(R Z7548 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4174 u48 48) u112 112),(R (R Z7739 u98 98) u118 118),(R u1 Z44 1)⟩,⟨Z952,Z5463,Z952,Z952⟩,⟨(R Z1922 u102 102),(R Z6443 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3051 127),Z7109,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4749 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1177 u88 88),(R (R Z5843 u48 48) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2137 44),(R Z6690 u116 116),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3265 63),(R (R Z7225 u82 82) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u26 Z475 26),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1395 26),(R Z6062 u98 98),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6836 u116 116),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3536,(R Z7386 u118 118),Z3536,Z3536⟩⟩,⟨⟨Z710,(R (R Z5174 u48 48) u112 112),Z710,Z710⟩,⟨(R u86 Z1535 86),(R Z6208 u82 82),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u38 Z2756 38),(R Z6990 u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3763,(R Z7586 u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4355 u48 48) u112 112),(R Z7792 u118 118),(R u65 Z118 65)⟩,⟨Z978,(R (R Z5604 u48 48) u112 112),Z978,Z978⟩,⟨(R u38 Z1940 38),(R Z6527 u118 118),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z3137 63),(R Z7129 u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4777,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1205 u22 22),(R Z5947 u118 118),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2229,(R Z6729 u118 118),Z2229,Z2229⟩,⟨Z3320,(R (R Z7251 u82 82) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z550 79),(R Z4984 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1413,(R Z6094 u118 118),Z1413,Z1413⟩,⟨(R u113 Z2526 113),Z6888,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3589,(R Z7497 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5218 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1627,(R Z6254 u98 98),Z1627,Z1627⟩,⟨Z2855,Z7018,Z2855,Z2855⟩,⟨Z3830,Z7635,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3882,(R Z7670 u116 116),(R u1 Z8 1)⟩,⟨(R u79 Z757 79),(R (R Z5288 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6362 u88 88) u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z7055,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4636 u48 48) u112 112),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1023,(R (R Z5694 u48 48) u112 112),Z1023,Z1023⟩,⟨Z2029,Z6579,Z2029,Z2029⟩,⟨(R u122 Z3215 122),(R (R Z7170 u116 116) u118 118),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z390,Z4842,Z390,Z390⟩,⟨(R u26 Z1294 26),Z5994,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2331,(R Z6765 u88 88),Z2331,Z2331⟩,⟨Z3432,(R Z7308 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z646 79),(R Z5054 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1478,Z6154,Z1478,Z1478⟩,⟨(R u49 Z2551 49),(R (R Z6914 u82 82) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3645,(R (R Z7523 u88 88) u98 98),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4100 u76 76),Z7708,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5440,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116),(R Z6409 u98 98),(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116)⟩,⟨(R u122 Z3012 122),(R Z7091 u88 88),(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨Z247,(R (R Z4720 u48 48) u112 112),Z247,Z247⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R Z5749 u48 48) u112 112),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2109,(R Z6624 u118 118),Z2109,Z2109⟩,⟨(R u127 Z3250 127),(R (R (R Z7205 u82 82) u88 88) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4891,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1370,(R Z6034 u82 82),Z1370,Z1370⟩,⟨(R u38 Z2366 38),Z6818,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3489,(R Z7355 u98 98),Z3489,Z3489⟩⟩,⟨⟨Z694,Z5120,Z694,Z694⟩,⟨Z1504,(R Z6186 u82 82),Z1504,Z1504⟩,⟨(R Z2671 u36 36),(R Z6968 u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3706,(R (R Z7554 u88 88) u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4188,(R (R Z7745 u98 98) u116 116),(R u65 Z66 65)⟩,⟨Z965,(R (R Z5495 u48 48) u112 112),Z965,Z965⟩,⟨(R u38 Z1928 38),(R Z6456 u98 98),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z3063 127),Z7114,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4755,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1187,(R (R Z5853 u48 48) u112 112),Z1187,Z1187⟩,⟨Z2145,(R (R Z6702 u116 116) u118 118),Z2145,Z2145⟩,⟨(R u63 Z3271 63),(R Z7230 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z503,(R Z4924 u76 76),Z503,Z503⟩,⟨Z1400,Z6068,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6844 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3551,(R Z7404 u88 88),Z3551,Z3551⟩⟩,⟨⟨Z714,(R (R Z5179 u48 48) u112 112),Z714,Z714⟩,⟨Z1542,(R Z6218 u82 82),Z1542,Z1542⟩,⟨(R u63 Z2814 63),(R Z6995 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3774,(R Z7591 u98 98),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4428,(R Z7806 u118 118),(R u65 Z129 65)⟩,⟨Z982,(R (R Z5628 u48 48) u112 112),Z982,Z982⟩,⟨(R u38 Z1944 38),(R Z6538 u98 98),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z3153 127),(R (R Z7134 u98 98) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z356,Z4782,Z356,Z356⟩,⟨(R u26 Z1239 26),Z5959,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R Z2238 u108 108),Z6736,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3328,(R Z7257 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z557 79),(R Z4991 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1429,(R Z6103 u82 82),Z1429,Z1429⟩,⟨(R u113 Z2530 113),Z6892,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3596,(R (R Z7502 u88 88) u98 98),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z734 15),Z5236,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1631,Z6264,Z1631,Z1631⟩,⟨Z2872,(R Z7031 u116 116),Z2872,Z2872⟩,⟨Z3841,(R Z7641 u118 118),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3982,(R Z7682 u116 116),(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R (R Z5299 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1786 u36 36),(R Z6367 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2952 113),(R Z7065 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4660 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1052 86),(R (R Z5704 u48 48) u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2040,(R Z6590 u116 116),Z2040,Z2040⟩,⟨(R u63 Z3232 63),(R (R Z7178 u82 82) u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4852,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1302 26),Z6006,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2341,(R Z6793 u88 88),Z2341,Z2341⟩,⟨Z3451,(R Z7313 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z657 79),Z5066,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1482,(R Z6162 u118 118),Z1482,Z1482⟩,⟨(R u49 Z2598 49),(R Z6929 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3661,(R (R (R Z7528 u88 88) u98 98) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4116 u76 76),(R Z7715 u116 116),(R u1 Z36 1)⟩,⟨Z917,(R (R Z5450 u48 48) u112 112),Z917,Z917⟩,⟨Z1871,Z6414,Z1871,Z1871⟩,⟨(R u122 (R Z3016 u90 90) 122),Z7098,(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4734 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1141,Z5823,Z1141,Z1141⟩,⟨Z2116,(R Z6642 u116 116),Z2116,Z2116⟩,⟨(R u127 Z3254 127),(R (R Z7209 u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4900 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,Z6040,Z1381,Z1381⟩,⟨Z2380,Z6823,Z2380,Z2380⟩,⟨Z3498,(R (R Z7360 u98 98) u118 118),Z3498,Z3498⟩⟩,⟨⟨Z702,Z5132,Z702,Z702⟩,⟨(R u26 Z1512 26),(R (R Z6196 u82 82) u98 98),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2707 49),Z6975,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3733,(R (R (R Z7564 u88 88) u116 116) u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4226,(R (R Z7752 u98 98) u118 118),(R u1 Z90 1)⟩,⟨Z970,(R (R Z5504 u48 48) u112 112),Z970,Z970⟩,⟨(R u38 Z1932 38),(R Z6482 u116 116),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u44 Z3091 44),Z7119,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z320 15),Z4762,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1191,(R (R Z5863 u48 48) u112 112),Z1191,Z1191⟩,⟨Z2154,(R Z6714 u82 82),Z2154,Z2154⟩,⟨(R u127 Z3294 127),(R (R Z7236 u82 82) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4934 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1405 26),Z6075,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u49 Z2509 49),(R Z6861 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3569,(R Z7445 u98 98),Z3569,Z3569⟩⟩,⟨⟨Z718,(R (R Z5188 u48 48) u112 112),Z718,Z718⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6226 u82 82) u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2837 127),Z7001,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3799,(R Z7609 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4456 u48 48) u112 112),(R Z7820 u116 116),Z146⟩,⟨Z986,(R (R Z5643 u48 48) u112 112),Z986,Z986⟩,⟨Z2002,(R Z6547 u98 98),Z2002,Z2002⟩,⟨(R u127 Z3164 127),Z7146,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z366,Z4802,Z366,Z366⟩,⟨Z1273,(R Z5964 u82 82),Z1273,Z1273⟩,⟨(R u44 Z2246 44),(R Z6745 u116 116),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3355,(R (R Z7269 u82 82) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u44 Z580 44),(R Z5009 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6119,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2534 113),Z6897,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3616,(R Z7506 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z743 79),Z5245,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1651,Z6280,Z1651,Z1651⟩,⟨Z2881,(R Z7040 u82 82),Z2881,Z2881⟩,⟨Z3860,(R Z7646 u98 98),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4038,(R Z7689 u98 98),(R u65 Z23 65)⟩,⟨(R u79 Z786 79),(R (R Z5307 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1791,(R Z6375 u88 88),Z1791,Z1791⟩,⟨(R u113 Z2958 113),(R Z7082 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4696 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1059 86),Z5735,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u100 Z2075 100),(R Z6596 u118 118),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u63 Z3237 63),(R (R Z7188 u82 82) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z405 u88 88),Z4857,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1341,(R Z6018 u116 116),Z1341,Z1341⟩,⟨Z2345,(R Z6798 u88 88),Z2345,Z2345⟩,⟨Z3456,(R Z7322 u98 98),Z3456,Z3456⟩⟩,⟨⟨Z669,Z5071,Z669,Z669⟩,⟨Z1494,(R Z6172 u82 82),Z1494,Z1494⟩,⟨(R u113 Z2634 113),(R (R Z6949 u88 88) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3682,(R Z7542 u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4138,(R Z7728 u118 118),(R u1 Z40 1)⟩,⟨Z948,Z5458,Z948,Z948⟩,⟨Z1913,Z6436,Z1913,Z1913⟩,⟨(R u63 Z3037 63),(R Z7104 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z284,(R Z4740 u76 76),Z284,Z284⟩,⟨Z1167,(R (R Z5833 u48 48) u112 112),Z1167,Z1167⟩,⟨Z2133,Z6659,Z2133,Z2133⟩,⟨(R u127 Z3260 127),(R Z7215 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z455,(R Z4906 u76 76),Z455,Z455⟩,⟨Z1390,Z6052,Z1390,Z1390⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6829 u98 98),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3510,Z7377,Z3510,Z3510⟩⟩,⟨⟨Z706,Z5142,Z706,Z706⟩,⟨(R u86 Z1528 86),(R Z6202 u82 82),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2743 113),(R Z6982 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3739,(R Z7576 u118 118),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z113,Z4242,(R (R Z7764 u98 98) u118 118),Z113⟩,⟨Z974,Z5508,Z974,Z974⟩,⟨(R u38 Z1936 38),(R Z6495 u98 98),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R Z3122 u108 108) u116 116),Z7124,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z335 79),Z4767,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1201,(R (R Z5870 u48 48) u112 112),Z1201,Z1201⟩,⟨(R u122 Z2181 122),(R Z6721 u98 98),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R Z3316 u112 112),(R (R Z7246 u82 82) u118 118),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1409 26),Z6088,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2516 49),(R (R Z6881 u116 116) u118 118),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3575,(R Z7489 u88 88),Z3575,Z3575⟩⟩,⟨⟨Z722,Z5210,Z722,Z722⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6246,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2847 127),Z7012,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3823,(R Z7627 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4500 u48 48) u112 112),(R (R Z7830 u116 116) u118 118),(R Z165 u36 36)⟩,⟨Z990,Z5650,Z990,Z990⟩,⟨Z2009,(R (R Z6558 u98 98) u116 116),Z2009,Z2009⟩,⟨Z3177,Z7154,Z3177,Z3177⟩⟩,⟨⟨Z375,Z4810,Z375,Z375⟩,⟨(R Z1283 u90 90),Z5978,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z6752 u82 82),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨Z3392,(R (R Z7276 u82 82) u118 118),Z3392,Z3392⟩⟩,⟨⟨Z586,(R (R (R Z5038 u48 48) u76 76) u112 112),Z586,Z586⟩,⟨Z1447,(R Z6130 u98 98),Z1447,Z1447⟩,⟨(R u113 Z2538 113),(R (R Z6903 u82 82) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3620,(R (R Z7512 u88 88) u98 98),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z747 79),Z5257,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1656 u88 88),(R Z6310 u98 98),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z7044 u82 82),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,⟨Z3873,Z7652,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R Z7664 u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z752 79),Z5266,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6354 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2912,(R (R Z7050 u82 82) u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u100 Z177 100),Z4542,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z5683 u48 48) u112 112),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2025,(R (R Z6564 u98 98) u118 118),Z2025,Z2025⟩,⟨(R Z3203 u58 58),(R Z7161 u118 118),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z380,Z4835,Z380,Z380⟩,⟨(R u26 Z1290 26),(R Z5990 u98 98),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2326,(R Z6760 u82 82),Z2326,Z2326⟩,⟨Z3413,(R (R (R Z7290 u82 82) u116 116) u118 118),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1469,Z6140,Z1469,Z1469⟩,⟨(R u49 Z2545 49),(R Z6910 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3641,(R (R Z7519 u88 88) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4080 u76 76),(R (R Z7695 u98 98) u118 118),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5432,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1800 100),(R (R Z6390 u88 88) u116 116),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u122 Z3003 122),(R Z7087 u88 88),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4714 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5744,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2105,(R Z6620 u116 116),Z2105,Z2105⟩,⟨(R u63 Z3247 63),(R (R Z7202 u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4886,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1364,Z6030,Z1364,Z1364⟩,⟨(R u38 Z2357 38),(R Z6808 u98 98),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3465,(R Z7351 u118 118),Z3465,Z3465⟩⟩,⟨⟨Z690,Z5100,Z690,Z690⟩,⟨Z1500,(R Z6182 u82 82),Z1500,Z1500⟩,⟨Z2665,(R (R Z6957 u88 88) u118 118),Z2665,Z2665⟩,⟨Z3697,(R (R Z7549 u88 88) u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4175 u48 48) u112 112),(R Z7741 u98 98),(R u1 Z45 1)⟩,⟨Z960,(R (R Z5484 u48 48) u112 112),Z960,Z960⟩,⟨Z1923,(R Z6444 u118 118),Z1923,Z1923⟩,⟨(R u127 Z3056 127),Z7110,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z300,(R Z4750 u76 76),Z300,Z300⟩,⟨(R Z1179 u88 88),(R (R Z5847 u48 48) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2138 44),(R Z6691 u116 116),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3266 63),(R Z7227 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4918 u76 76),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1396 26),(R Z6063 u98 98),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2401,(R Z6837 u118 118),Z2401,Z2401⟩,⟨Z3542,(R Z7393 u118 118),Z3542,Z3542⟩⟩,⟨⟨Z711,Z5175,Z711,Z711⟩,⟨Z1536,(R Z6210 u82 82),Z1536,Z1536⟩,⟨(R u38 Z2767 38),(R Z6992 u98 98),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3765,(R Z7588 u98 98),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4356 u48 48) u112 112),Z7799,(R u65 Z126 65)⟩,⟨Z979,Z5605,Z979,Z979⟩,⟨(R u38 Z1941 38),(R Z6534 u98 98),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z3140 63),(R Z7130 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4778,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1235,Z5954,Z1235,Z1235⟩,⟨Z2230,(R Z6731 u82 82),Z2230,Z2230⟩,⟨Z3324,(R (R Z7253 u82 82) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1414,(R Z6095 u118 118),Z1414,Z1414⟩,⟨(R u113 Z2527 113),Z6889,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3591,(R (R Z7498 u88 88) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z730 15),Z5219,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1628,(R Z6255 u98 98),Z1628,Z1628⟩,⟨Z2859,(R Z7019 u116 116),Z2859,Z2859⟩,⟨Z3831,Z7637,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3883,(R Z7671 u118 118),(R u1 Z9 1)⟩,⟨Z758,(R (R Z5294 u48 48) u112 112),Z758,Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6363 u88 88) u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z7058 u98 98),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u100 Z186 100),Z4638,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1046 u22 22),(R (R Z5698 u48 48) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2030,Z6580,Z2030,Z2030⟩,⟨(R u122 Z3216 122),(R (R Z7174 u82 82) u88 88),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z392,Z4843,Z392,Z392⟩,⟨(R u26 Z1296 26),Z5996,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2338,Z6767,Z2338,Z2338⟩,⟨Z3434,(R Z7309 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z647 79),Z5058,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1479,Z6155,Z1479,Z1479⟩,⟨Z2594,(R (R Z6915 u82 82) u118 118),Z2594,Z2594⟩,⟨Z3647,(R (R Z7524 u88 88) u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4104 u76 76),(R Z7709 u116 116),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5441,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116),(R Z6410 u98 98),(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116)⟩,⟨(R u122 (R Z3013 u90 90) 122),(R (R Z7092 u88 88) u116 116),(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R u38 Z251 38),Z4728,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1129,Z5750,Z1129,Z1129⟩,⟨Z2110,Z6631,Z2110,Z2110⟩,⟨(R u127 Z3251 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4894 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,(R Z6035 u82 82),Z1371,Z1371⟩,⟨Z2367,(R Z6819 u98 98),Z2367,Z2367⟩,⟨Z3491,(R Z7356 u98 98),Z3491,Z3491⟩⟩,⟨⟨Z695,(R (R Z5123 u48 48) u112 112),Z695,Z695⟩,⟨(R u26 Z1506 26),(R Z6190 u82 82),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2672 u36 36),(R Z6972 u98 98),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3725,(R (R Z7555 u88 88) u118 118),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z4194,(R (R Z7746 u98 98) u118 118),(R (R Z87 u82 82) u98 98)⟩,⟨Z966,Z5496,Z966,Z966⟩,⟨(R u38 Z1929 38),Z6458,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z3068,(R Z7115 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z309 15),Z4756,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1188,(R (R Z5857 u48 48) u112 112),Z1188,Z1188⟩,⟨(R u44 Z2147 44),(R (R Z6703 u116 116) u118 118),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3273 63),(R Z7231 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4926 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1401,Z6070,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6845 u98 98) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3563,(R Z7413 u98 98),Z3563,Z3563⟩⟩,⟨⟨Z715,Z5180,Z715,Z715⟩,⟨(R u86 Z1546 86),(R Z6220 u82 82),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u63 Z2815 63),(R Z6997 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3793,(R Z7593 u98 98),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4440,(R Z7812 u116 116),(R u65 Z130 65)⟩,⟨Z983,Z5629,Z983,Z983⟩,⟨Z1977,(R Z6539 u98 98),Z1977,Z1977⟩,⟨(R u127 Z3154 127),(R (R Z7135 u98 98) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z359,Z4783,Z359,Z359⟩,⟨(R u26 Z1241 26),Z5960,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R Z2240 u108 108),Z6737,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3345,(R Z7265 u82 82),Z3345,Z3345⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4998 u48 48) u76 76) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1438,Z6106,Z1438,Z1438⟩,⟨(R u113 Z2531 113),Z6893,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3613,(R Z7503 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z737 15),Z5241,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1644,Z6268,Z1644,Z1644⟩,⟨Z2875,(R Z7032 u118 118),Z2875,Z2875⟩,⟨Z3854,(R Z7643 u98 98),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4006,(R Z7683 u118 118),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),Z5300,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1787 u36 36),(R Z6368 u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2953 113),(R Z7066 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z211 1),Z4676,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u86 Z1053 86),(R (R Z5728 u48 48) u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u38 Z2046 38),(R Z6591 u116 116),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3233 63),(R Z7181 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z402 u88 88),Z4853,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1305 26),Z6007,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2342,(R Z6794 u88 88),Z2342,Z2342⟩,⟨Z3452,(R Z7316 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z658 79),Z5067,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1483,(R Z6163 u118 118),Z1483,Z1483⟩,⟨(R u49 Z2610 49),(R Z6936 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3665,(R (R (R Z7529 u88 88) u98 98) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4120 u76 76),(R Z7716 u118 118),(R u1 Z37 1)⟩,⟨Z922,Z5451,Z922,Z922⟩,⟨(R u38 Z1873 38),Z6416,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u122 (R Z3017 u90 90) 122),Z7099,(R u122 (R Z3017 u90 90) 122),(R u122 (R Z3017 u90 90) 122)⟩⟩,⟨⟨Z275,(R Z4736 u76 76),Z275,Z275⟩,⟨Z1142,(R (R Z5824 u48 48) u112 112),Z1142,Z1142⟩,⟨Z2122,(R Z6643 u116 116),Z2122,Z2122⟩,⟨(R u127 Z3256 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4901,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1382,(R Z6046 u88 88),Z1382,Z1382⟩,⟨Z2381,Z6825,Z2381,Z2381⟩,⟨Z3500,Z7362,Z3500,Z3500⟩⟩,⟨⟨Z703,(R (R Z5134 u48 48) u112 112),Z703,Z703⟩,⟨(R u26 Z1513 26),(R Z6198 u82 82),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2719 49),Z6976,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3735,Z7567,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4232,(R Z7755 u98 98),(R u1 Z91 1)⟩,⟨Z971,(R (R Z5505 u48 48) u112 112),Z971,Z971⟩,⟨(R u38 Z1933 38),(R Z6483 u116 116),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z3093 u58 58),Z7120,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4764 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1192,(R (R Z5864 u48 48) u112 112),Z1192,Z1192⟩,⟨(R u122 Z2168 122),(R Z6717 u88 88),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u127 Z3295 127),(R (R Z7238 u82 82) u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4935 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1406 26),Z6079,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2510 49),(R Z6866 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3570,(R Z7446 u98 98),Z3570,Z3570⟩⟩,⟨⟨Z719,(R (R Z5189 u48 48) u112 112),Z719,Z719⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6228 u82 82) u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2840 127),(R Z7007 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3800,Z7614,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z152,Z4464,(R Z7821 u118 118),Z152⟩,⟨Z987,(R (R Z5647 u48 48) u112 112),Z987,Z987⟩,⟨Z2004,(R Z6548 u98 98),Z2004,Z2004⟩,⟨(R u127 Z3165 127),Z7148,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z369,Z4806,Z369,Z369⟩,⟨Z1274,Z5968,Z1274,Z1274⟩,⟨(R u44 Z2252 44),(R Z6746 u118 118),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3357,(R (R Z7270 u82 82) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u44 Z581 44),(R Z5010 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6123,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2535 113),(R Z6898 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3617,(R Z7508 u88 88),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z744 79),Z5247,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1653 u88 88),(R Z6283 u116 116),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2883,(R Z7041 u82 82),Z2883,Z2883⟩,⟨Z3861,(R Z7648 u98 98),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4052 u76 76),(R Z7690 u98 98),(R u65 Z24 65)⟩,⟨(R u79 Z787 79),(R (R Z5308 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1796 100),(R Z6378 u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u122 Z2992 122),(R Z7083 u88 88),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u65 Z226 65),Z4704,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1065,Z5737,Z1065,Z1065⟩,⟨(R (R Z2080 u102 102) u112 112),Z6615,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u63 Z3238 63),(R (R Z7192 u82 82) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z406,Z4858,Z406,Z406⟩,⟨Z1343,(R Z6019 u116 116),Z1343,Z1343⟩,⟨Z2347,(R Z6799 u88 88),Z2347,Z2347⟩,⟨Z3458,(R Z7333 u98 98),Z3458,Z3458⟩⟩,⟨⟨Z671,Z5072,Z671,Z671⟩,⟨Z1495,(R Z6174 u82 82),Z1495,Z1495⟩,⟨(R u113 Z2635 113),(R Z6951 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3683,(R (R Z7543 u88 88) u116 116),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4140,(R (R Z7730 u116 116) u118 118),(R u1 Z41 1)⟩,⟨Z949,(R (R Z5460 u48 48) u112 112),Z949,Z949⟩,⟨(R Z1918 u102 102),(R Z6438 u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z3045 127),(R Z7105 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4744 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1168,(R (R Z5834 u48 48) u112 112),Z1168,Z1168⟩,⟨Z2134,(R Z6663 u116 116),Z2134,Z2134⟩,⟨(R u127 Z3261 127),(R Z7216 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z459,(R Z4908 u76 76),Z459,Z459⟩,⟨Z1392,Z6054,Z1392,Z1392⟩,⟨(R (R Z2396 u102 102) u112 112),Z6831,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3517,Z7379,Z3517,Z3517⟩⟩,⟨⟨Z707,(R (R Z5144 u48 48) u112 112),Z707,Z707⟩,⟨Z1529,(R Z6204 u82 82),Z1529,Z1529⟩,⟨(R u113 Z2744 113),Z6983,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3741,(R Z7578 u98 98),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4250,(R (R (R Z7766 u98 98) u116 116) u118 118),(R u65 Z115 65)⟩,⟨Z975,Z5591,Z975,Z975⟩,⟨(R u38 Z1937 38),(R Z6496 u98 98),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3124,(R Z7125 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z340 79),Z4769,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1202,(R (R Z5871 u48 48) u112 112),Z1202,Z1202⟩,⟨(R (R Z2184 u98 98) u108 108),Z6723,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3317,(R (R Z7248 u82 82) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z519 15),(R Z4963 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1410 26),(R Z6090 u116 116),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2518 49),(R Z6884 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3577,(R Z7490 u88 88),Z3577,Z3577⟩⟩,⟨⟨Z723,Z5211,Z723,Z723⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6248,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2849 127),(R Z7013 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3826,(R Z7628 u118 118),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4512,(R Z7837 u116 116),(R Z166 u36 36)⟩,⟨Z991,Z5656,Z991,Z991⟩,⟨Z2010,(R (R Z6559 u98 98) u116 116),Z2010,Z2010⟩,⟨(R Z3198 u58 58),(R Z7155 u116 116),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z376,Z4811,Z376,Z376⟩,⟨(R Z1285 u90 90),Z5979,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),(R Z6753 u82 82),(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨Z3395,(R Z7279 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z618,(R Z5040 u76 76),Z618,Z618⟩,⟨Z1464,(R Z6131 u98 98),Z1464,Z1464⟩,⟨(R u113 Z2540 113),(R Z6905 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3632,(R Z7513 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z748 79),Z5261,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1657 u88 88),(R Z6311 u98 98),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z7045 u82 82),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,⟨Z3874,(R Z7658 u118 118),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R Z7665 u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z754 79),Z5267,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6356 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2932 49),(R (R Z7051 u82 82) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z179,Z4548,Z179,Z179⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5689 u48 48) u112 112),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2027,Z6572,Z2027,Z2027⟩,⟨(R u122 Z3209 122),(R Z7167 u116 116),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z383,Z4836,Z383,Z383⟩,⟨(R u26 Z1291 26),(R Z5991 u98 98),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2329,(R (R Z6761 u82 82) u116 116),Z2329,Z2329⟩,⟨Z3418,(R Z7297 u98 98),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1470,Z6143,Z1470,Z1470⟩,⟨(R u49 Z2547 49),(R Z6911 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3642,(R (R Z7520 u88 88) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4092 u76 76),Z7697,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5436,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,(R (R Z6394 u88 88) u118 118),Z1817,Z1817⟩,⟨(R u122 Z3005 122),(R Z7088 u88 88),(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4716 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R Z5747 u48 48) u112 112),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2107,(R Z6622 u118 118),Z2107,Z2107⟩,⟨(R u127 Z3248 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4888,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,Z6031,Z1366,Z1366⟩,⟨Z2358,(R Z6815 u116 116),Z2358,Z2358⟩,⟨Z3467,(R Z7353 u98 98),Z3467,Z3467⟩⟩,⟨⟨Z692,Z5101,Z692,Z692⟩,⟨(R u26 Z1501 26),(R Z6183 u82 82),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2668 u36 36),Z6959,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3699,(R (R Z7550 u88 88) u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4176 u48 48) u112 112),(R Z7742 u98 98),(R u65 Z62 65)⟩,⟨Z961,(R (R Z5490 u48 48) u112 112),Z961,Z961⟩,⟨(R u38 Z1925 38),(R Z6454 u98 98),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z3061 127),Z7111,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4751,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1180 u88 88),(R (R Z5848 u48 48) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2140 44),(R Z6695 u118 118),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3268 63),(R (R Z7228 u82 82) u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z481,(R Z4919 u76 76),Z481,Z481⟩,⟨(R u26 Z1397 26),(R Z6064 u98 98),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6840 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3546,(R (R Z7395 u116 116) u118 118),Z3546,Z3546⟩⟩,⟨⟨Z712,Z5176,Z712,Z712⟩,⟨(R u86 Z1540 86),(R Z6211 u82 82),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R Z2775 u22 22),(R Z6993 u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3767,(R Z7589 u98 98),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4358,(R Z7800 u116 116),(R u65 Z127 65)⟩,⟨Z980,Z5606,Z980,Z980⟩,⟨(R u38 Z1942 38),(R Z6535 u98 98),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z3151 127),(R Z7131 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z349,(R (R Z4780 u48 48) u112 112),Z349,Z349⟩,⟨(R u26 Z1236 26),Z5955,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2236 u108 108),(R Z6734 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3325,(R (R (R Z7254 u82 82) u98 98) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z555 79),(R Z4988 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1425,(R Z6096 u118 118),Z1425,Z1425⟩,⟨(R u113 Z2528 113),Z6890,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3593,(R (R Z7499 u88 88) u118 118),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z731 15),Z5220,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1629,(R Z6256 u98 98),Z1629,Z1629⟩,⟨Z2860,(R Z7020 u118 118),Z2860,Z2860⟩,⟨Z3832,Z7639,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,Z7674,(R u1 Z12 1)⟩,⟨(R u15 Z759 15),Z5295,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1736 u36 36),(R (R Z6364 u88 88) u98 98),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z7059,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R Z188 u76 76),Z4648,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1048 u22 22),(R (R Z5702 u48 48) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u38 Z2033 38),Z6587,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u122 Z3222 122),(R Z7176 u82 82),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z394,(R (R Z4845 u48 48) u112 112),Z394,Z394⟩,⟨(R u26 Z1299 26),Z5998,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2339,Z6768,Z2339,Z2339⟩,⟨Z3436,(R (R Z7310 u88 88) u98 98),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z648 79),Z5062,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1480,(R Z6158 u116 116),Z1480,Z1480⟩,⟨(R u49 Z2595 49),(R Z6918 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3649,(R (R Z7525 u88 88) u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4106 u48 48) u76 76) u112 112),(R Z7710 u118 118),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5443,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z6411 u98 98),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u122 (R Z3014 u90 90) 122),(R (R Z7093 u88 88) u118 118),(R u122 (R Z3014 u90 90) 122),(R u122 (R Z3014 u90 90) 122)⟩⟩,⟨⟨(R u38 Z260 38),Z4732,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1130,Z5751,Z1130,Z1130⟩,⟨Z2112,Z6639,Z2112,Z2112⟩,⟨(R u127 Z3252 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4898 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,(R Z6036 u82 82),Z1375,Z1375⟩,⟨(R u38 Z2368 38),Z6821,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3495,(R Z7358 u98 98),Z3495,Z3495⟩⟩,⟨⟨Z696,Z5124,Z696,Z696⟩,⟨(R u26 Z1507 26),(R (R Z6194 u82 82) u98 98),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2673 u36 36),Z6973,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3726,(R (R Z7561 u88 88) u116 116),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z88,Z4202,(R Z7750 u98 98),Z88⟩,⟨Z967,(R (R Z5499 u48 48) u112 112),Z967,Z967⟩,⟨(R u38 Z1930 38),Z6460,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z3071,(R Z7116 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z315 15),Z4757,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1189,(R (R Z5858 u48 48) u112 112),Z1189,Z1189⟩,⟨(R u44 Z2149 44),(R (R Z6704 u116 116) u118 118),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3291 127),(R Z7234 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4930 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1403,Z6071,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6846 u98 98) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3564,Z7416,Z3564,Z3564⟩⟩,⟨⟨Z716,(R (R Z5183 u48 48) u112 112),Z716,Z716⟩,⟨(R Z1549 u90 90),(R (R Z6222 u82 82) u116 116),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u63 Z2826 63),(R (R Z6998 u98 98) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3794,(R (R Z7594 u98 98) u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z139,Z4448,(R Z7813 u118 118),Z139⟩,⟨Z984,(R (R Z5634 u48 48) u112 112),Z984,Z984⟩,⟨Z1998,(R Z6540 u98 98),Z1998,Z1998⟩,⟨(R u127 Z3162 127),Z7137,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z364,Z4800,Z364,Z364⟩,⟨(R u26 Z1242 26),(R Z5962 u82 82),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2241,(R Z6738 u98 98),Z2241,Z2241⟩,⟨Z3351,(R Z7266 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u44 Z574 44),(R Z5005 u76 76),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6107,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2532 113),Z6894,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3614,(R Z7504 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5243 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1645,Z6272,Z1645,Z1645⟩,⟨Z2878,(R (R Z7034 u116 116) u118 118),Z2878,Z2878⟩,⟨Z3858,(R Z7644 u98 98),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4034 u48 48) u112 112),(R (R Z7685 u116 116) u118 118),(R u65 Z21 65)⟩,⟨(R u15 Z764 15),Z5302,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1788 u36 36),(R Z6370 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2955 113),(R Z7072 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4678 u48 48) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1057 86),Z5729,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u100 Z2062 100),(R Z6594 u118 118),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u63 Z3234 63),(R (R Z7185 u82 82) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4855 u48 48) u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R u26 Z1310 26) u58 58),Z6014,(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2343,(R Z6795 u88 88),Z2343,Z2343⟩,⟨Z3454,(R (R Z7317 u88 88) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5069 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1490,(R Z6164 u118 118),Z1490,Z1490⟩,⟨(R u113 Z2632 113),(R Z6946 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3666,(R (R Z7537 u88 88) u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4122,(R Z7720 u116 116),(R u1 Z38 1)⟩,⟨Z940,Z5452,Z940,Z940⟩,⟨Z1897,Z6423,Z1897,Z1897⟩,⟨(R u63 Z3024 63),Z7101,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4738 u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1153,(R (R Z5828 u48 48) u112 112),Z1153,Z1153⟩,⟨Z2130,(R Z6647 u118 118),Z2130,Z2130⟩,⟨(R u127 Z3257 127),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4902,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1388,Z6050,Z1388,Z1388⟩,⟨Z2384,(R Z6826 u116 116),Z2384,Z2384⟩,⟨Z3505,Z7370,Z3505,Z3505⟩⟩,⟨⟨Z704,Z5135,Z704,Z704⟩,⟨Z1516,(R Z6199 u82 82),Z1516,Z1516⟩,⟨(R u113 Z2738 113),Z6978,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3737,Z7570,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4238 u48 48) u112 112),(R (R Z7757 u98 98) u118 118),(R u1 Z92 1)⟩,⟨Z972,Z5506,Z972,Z972⟩,⟨(R u38 Z1934 38),(R Z6486 u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u122 Z3101 122),Z7121,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u79 Z331 79),Z4765,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1199,(R (R Z5865 u48 48) u112 112),Z1199,Z1199⟩,⟨Z2169,Z6719,Z2169,Z2169⟩,⟨(R u127 Z3297 127),(R Z7244 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4936 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1407 26),Z6080,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2511 49),(R Z6878 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3572,(R (R Z7450 u98 98) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z720,Z5190,Z720,Z720⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6242,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2841 127),Z7009,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3813,(R Z7615 u116 116),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z158,Z4468,(R Z7827 u116 116),Z158⟩,⟨Z988,(R (R Z5648 u48 48) u112 112),Z988,Z988⟩,⟨Z2006,(R Z6555 u98 98),Z2006,Z2006⟩,⟨(R u127 Z3166 127),(R Z7149 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z372,Z4807,Z372,Z372⟩,⟨Z1280,Z5970,Z1280,Z1280⟩,⟨(R u44 Z2258 44),(R Z6748 u82 82),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3359,(R Z7274 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u44 Z583 44),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1445 u76 76),Z6126,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2536 113),(R Z6899 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3618,(R (R Z7509 u88 88) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5254 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1654 u88 88),(R Z6288 u118 118),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2884,(R Z7042 u82 82),Z2884,Z2884⟩,⟨Z3866,(R (R Z7649 u98 98) u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4054 u76 76),(R Z7691 u98 98),(R u65 Z25 65)⟩,⟨(R u79 Z792 79),(R (R Z5309 u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1797 100),(R Z6380 u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u122 Z2994 122),(R Z7084 u88 88),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u65 Z227 65),Z4708,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1075,(R (R Z5739 u48 48) u112 112),Z1075,Z1075⟩,⟨Z2083,Z6616,Z2083,Z2083⟩,⟨(R u63 Z3239 63),(R Z7195 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4876,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1355,(R Z6022 u118 118),Z1355,Z1355⟩,⟨Z2348,(R Z6802 u88 88),Z2348,Z2348⟩,⟨Z3460,(R Z7340 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z676,Z5091,Z676,Z676⟩,⟨Z1496,(R (R Z6177 u82 82) u88 88),Z1496,Z1496⟩,⟨(R u113 Z2636 113),(R Z6952 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3684,(R (R Z7544 u88 88) u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4168,(R Z7733 u98 98),(R u1 Z42 1)⟩,⟨Z950,Z5461,Z950,Z950⟩,⟨(R Z1919 u102 102),(R Z6439 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z3049 127),Z7107,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u86 Z287 86),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1171,Z5835,Z1171,Z1171⟩,⟨Z2135,(R Z6667 u118 118),Z2135,Z2135⟩,⟨(R u127 Z3263 127),(R (R Z7217 u82 82) u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4909 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1393,Z6056,Z1393,Z1393⟩,⟨(R Z2397 u112 112),Z6832,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3519,(R Z7380 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z708,Z5145,Z708,Z708⟩,⟨Z1530,(R Z6206 u82 82),Z1530,Z1530⟩,⟨(R u113 Z2745 113),Z6984,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3746,Z7582,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4348,Z7772,(R u65 Z116 65)⟩,⟨Z976,(R (R Z5594 u48 48) u112 112),Z976,Z976⟩,⟨(R u38 Z1938 38),Z6500,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u63 Z3127 63),(R Z7126 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4772,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1203 u22 22),Z5883,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2189,Z6724,Z2189,Z2189⟩,⟨Z3318,(R (R Z7249 u82 82) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z524 15),(R Z4964 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1411,(R Z6091 u116 116),Z1411,Z1411⟩,⟨(R u49 Z2524 49),Z6885,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3578,(R (R Z7491 u88 88) u98 98),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z726 15),Z5215,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6250,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2850 127),(R Z7014 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3827,(R (R Z7630 u116 116) u118 118),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4538 u48 48) u112 112),(R Z7838 u118 118),(R Z167 u36 36)⟩,⟨Z1004,Z5657,Z1004,Z1004⟩,⟨Z2015,(R (R Z6560 u98 98) u116 116),Z2015,Z2015⟩,⟨(R Z3199 u58 58),(R Z7156 u118 118),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z377,Z4812,Z377,Z377⟩,⟨(R Z1286 u90 90),Z5980,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2295,(R (R Z6754 u82 82) u98 98),Z2295,Z2295⟩,⟨Z3397,(R (R Z7281 u82 82) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z621 15),(R Z5041 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1465,(R Z6132 u98 98),Z1465,Z1465⟩,⟨Z2541,(R (R Z6907 u82 82) u98 98),Z2541,Z2541⟩,⟨Z3633,(R Z7514 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z749 79),Z5262,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1659,Z6316,Z1659,Z1659⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7046 u82 82),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3875,Z7660,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,Z7669,(R u1 Z6 1)⟩,⟨(R u79 Z755 79),Z5285,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6361 u88 88) u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2935 u58 58),(R Z7054 u88 88),(R Z2935 u58 58),(R Z2935 u58 58)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4634 u48 48) u112 112),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5692,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2028,Z6576,Z2028,Z2028⟩,⟨(R u122 Z3210 122),(R Z7168 u118 118),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z386,Z4838,Z386,Z386⟩,⟨(R u26 Z1293 26),(R Z5992 u98 98),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2330,(R (R Z6762 u82 82) u118 118),Z2330,Z2330⟩,⟨Z3420,(R Z7307 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1471,Z6147,Z1471,Z1471⟩,⟨(R u49 Z2548 49),(R Z6913 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3644,(R (R Z7522 u88 88) u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4098 u76 76),Z7706,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5439 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1851 100),Z6406,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u122 Z3008 122),(R Z7089 u88 88),(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4718 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5748 u48 48) u112 112),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2108,(R Z6623 u118 118),Z2108,Z2108⟩,⟨(R u127 Z3249 127),(R (R Z7204 u82 82) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4890 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,Z6032,Z1369,Z1369⟩,⟨(R u38 Z2365 38),(R Z6816 u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3488,(R Z7354 u98 98),Z3488,Z3488⟩⟩,⟨⟨Z693,Z5116,Z693,Z693⟩,⟨Z1503,(R Z6184 u82 82),Z1503,Z1503⟩,⟨(R Z2670 u36 36),(R Z6961 u98 98),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3703,(R Z7553 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4184,(R Z7744 u98 98),(R u65 Z63 65)⟩,⟨Z964,Z5491,Z964,Z964⟩,⟨(R u38 Z1927 38),(R Z6455 u98 98),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z3062 127),Z7112,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4753,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1181,(R (R Z5849 u48 48) u112 112),Z1181,Z1181⟩,⟨Z2141,(R Z6696 u118 118),Z2141,Z2141⟩,⟨(R u63 Z3269 63),(R Z7229 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z492,(R Z4922 u76 76),Z492,Z492⟩,⟨(R u26 Z1398 26),Z6067,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6841 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3547,(R (R Z7401 u88 88) u98 98),Z3547,Z3547⟩⟩,⟨⟨Z713,Z5177,Z713,Z713⟩,⟨(R u86 Z1541 86),(R Z6212 u82 82),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2806,(R Z6994 u98 98),Z2806,Z2806⟩,⟨Z3773,(R Z7590 u98 98),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4424,(R Z7801 u118 118),(R u65 Z128 65)⟩,⟨Z981,Z5607,Z981,Z981⟩,⟨(R u38 Z1943 38),(R Z6536 u98 98),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z3152 127),(R Z7133 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z353,Z4781,Z353,Z353⟩,⟨(R u26 Z1238 26),Z5956,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R Z2237 u108 108),Z6735,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3327,(R (R (R Z7255 u82 82) u98 98) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z556 79),(R Z4989 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1427,(R Z6102 u82 82),Z1427,Z1427⟩,⟨(R u113 Z2529 113),(R Z6891 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3595,(R Z7501 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z732 15),Z5221,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1630,Z6260,Z1630,Z1630⟩,⟨Z2871,(R Z7025 u118 118),Z2871,Z2871⟩,⟨Z3837,(R Z7640 u116 116),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R Z7676 u118 118),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),Z5296,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,(R Z6366 u88 88),Z1765,Z1765⟩,⟨(R u122 (R u113 Z2947 113) 122),Z7061,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z194,(R (R Z4658 u48 48) u112 112),Z194,Z194⟩,⟨(R u86 Z1051 86),(R (R Z5703 u48 48) u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u38 Z2034 38),Z6588,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z3227 u118 118),(R Z7177 u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z397,Z4846,Z397,Z397⟩,⟨(R u26 Z1300 26),Z6003,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2340,(R Z6776 u116 116),Z2340,Z2340⟩,⟨Z3437,(R Z7311 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z656 79),Z5065,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1481,(R Z6159 u116 116),Z1481,Z1481⟩,⟨(R u49 Z2597 49),(R Z6922 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3651,(R (R Z7527 u88 88) u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4108 u48 48) u76 76) u112 112),Z7714,Z35⟩,⟨(R Z887 u22 22),Z5447,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116),(R Z6412 u98 98),(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116)⟩,⟨(R u122 (R Z3015 u90 90) 122),(R Z7097 u98 98),(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4733 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1135,(R (R Z5819 u48 48) u112 112),Z1135,Z1135⟩,⟨Z2113,Z6640,Z2113,Z2113⟩,⟨(R u127 Z3253 127),(R (R Z7208 u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4899 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,Z6038,Z1376,Z1376⟩,⟨(R Z2371 u48 48),Z6822,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3496,(R (R Z7359 u98 98) u116 116),Z3496,Z3496⟩⟩,⟨⟨Z697,Z5131,Z697,Z697⟩,⟨Z1510,(R (R Z6195 u82 82) u98 98),Z1510,Z1510⟩,⟨(R u49 Z2706 49),Z6974,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3729,(R (R Z7562 u88 88) u118 118),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4210,(R (R Z7751 u98 98) u116 116),(R u1 Z89 1)⟩,⟨Z969,(R (R Z5503 u48 48) u112 112),Z969,Z969⟩,⟨(R u38 Z1931 38),Z6472,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u44 Z3088 44),(R Z7118 u98 98),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u15 Z318 15),Z4761,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1190,(R (R Z5859 u48 48) u112 112),Z1190,Z1190⟩,⟨(R u44 Z2151 44),Z6713,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3292 127),(R (R Z7235 u82 82) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z4933 u48 48) u76 76) u112 112),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1404,Z6072,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6860 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3566,(R Z7444 u98 98),Z3566,Z3566⟩⟩,⟨⟨Z717,(R (R Z5187 u48 48) u112 112),Z717,Z717⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6223 u82 82) u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2834 127),(R (R Z6999 u98 98) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3795,(R (R Z7595 u98 98) u118 118),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4454 u48 48) u112 112),(R (R Z7815 u116 116) u118 118),Z141⟩,⟨Z985,(R (R Z5639 u48 48) u112 112),Z985,Z985⟩,⟨Z2001,(R Z6543 u98 98),Z2001,Z2001⟩,⟨(R u127 Z3163 127),Z7145,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z365,Z4801,Z365,Z365⟩,⟨Z1248,(R Z5963 u82 82),Z1248,Z1248⟩,⟨(R u44 Z2245 44),Z6744,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3352,(R Z7268 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u44 Z578 44),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1442 u90 90),Z6118,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2533 113),Z6895,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3615,(R Z7505 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z742 79),Z5244,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1648,Z6278,Z1648,Z1648⟩,⟨Z2880,(R (R Z7039 u82 82) u88 88),Z2880,Z2880⟩,⟨Z3859,(R Z7645 u98 98),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4036 u48 48) u112 112),(R Z7688 u98 98),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),(R (R Z5303 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1789 u36 36),(R Z6372 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2956 113),(R Z7080 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4680 u48 48) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z1058 86),(R (R Z5734 u48 48) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u100 Z2063 100),(R Z6595 u118 118),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z3235 63),(R (R Z7186 u82 82) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z404 u88 88),Z4856,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R u26 Z1311 26) u58 58),Z6016,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2344,(R (R Z6796 u88 88) u98 98),Z2344,Z2344⟩,⟨Z3455,(R (R Z7318 u88 88) u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z660 79),Z5070,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1493,(R Z6170 u82 82),Z1493,Z1493⟩,⟨(R u113 Z2633 113),(R Z6947 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3680,(R Z7539 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4124,(R Z7727 u116 116),(R u1 Z39 1)⟩,⟨Z941,Z5457,Z941,Z941⟩,⟨Z1911,Z6434,Z1911,Z1911⟩,⟨(R u63 Z3025 63),Z7103,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4739 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1154,(R (R Z5832 u48 48) u112 112),Z1154,Z1154⟩,⟨Z2131,Z6658,Z2131,Z2131⟩,⟨(R u127 Z3259 127),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4904 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1389,Z6051,Z1389,Z1389⟩,⟨Z2393,(R Z6827 u118 118),Z2393,Z2393⟩,⟨Z3506,(R Z7375 u118 118),Z3506,Z3506⟩⟩,⟨⟨Z705,Z5141,Z705,Z705⟩,⟨(R u26 Z1519 26),(R Z6200 u82 82),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2739 113),(R Z6980 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3738,(R Z7575 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4240 u48 48) u112 112),(R (R Z7763 u98 98) u116 116),(R u1 Z104 1)⟩,⟨Z973,Z5507,Z973,Z973⟩,⟨(R u38 Z1935 38),(R Z6494 u98 98),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u122 Z3110 122),Z7122,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u79 Z334 79),Z4766,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1200,(R (R Z5869 u48 48) u112 112),Z1200,Z1200⟩,⟨(R u122 Z2172 122),Z6720,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u127 Z3299 127),(R (R Z7245 u82 82) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z512,(R Z4955 u76 76),Z512,Z512⟩,⟨(R u26 Z1408 26),Z6087,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2514 49),(R Z6879 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3574,(R (R Z7451 u98 98) u118 118),Z3574,Z3574⟩⟩,⟨⟨Z721,Z5191,Z721,Z721⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6244,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2846 127),Z7010,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3817,(R Z7616 u118 118),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4498 u48 48) u112 112),(R Z7828 u118 118),(R Z164 u36 36)⟩,⟨Z989,(R (R Z5649 u48 48) u112 112),Z989,Z989⟩,⟨Z2007,(R Z6556 u98 98),Z2007,Z2007⟩,⟨Z3175,(R Z7150 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z374,(R (R Z4809 u48 48) u112 112),Z374,Z374⟩,⟨(R Z1282 u90 90),(R Z5975 u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R Z6750 u82 82) u88 88),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨Z3378,(R (R Z7275 u82 82) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u44 Z585 44),(R Z5033 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6128,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2537 113),(R Z6901 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3619,(R (R Z7510 u88 88) u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z746 79),Z5255,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1655,Z6302,Z1655,Z1655⟩,⟨(R (R Z2906 u116 116) u118 118),(R (R Z7043 u82 82) u98 98),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,⟨Z3868,(R (R Z7650 u98 98) u118 118),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4072 u76 76),(R Z7693 u98 98),(R u65 Z26 65)⟩,⟨(R (R Z810 u76 76) u112 112),Z5310,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u100 Z1798 100),(R Z6386 u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u122 Z2997 122),(R (R Z7085 u88 88) u98 98),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4710 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1110 86),Z5740,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2093,(R Z6618 u116 116),Z2093,Z2093⟩,⟨(R u63 Z3242 63),(R (R Z7199 u82 82) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4879 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1356,(R Z6023 u118 118),Z1356,Z1356⟩,⟨Z2354,(R (R Z6803 u88 88) u116 116),Z2354,Z2354⟩,⟨Z3462,(R Z7343 u98 98),Z3462,Z3462⟩⟩,⟨⟨Z688,(R (R Z5098 u48 48) u112 112),Z688,Z688⟩,⟨Z1497,(R (R Z6178 u82 82) u88 88),Z1497,Z1497⟩,⟨(R Z2645 u116 116),(R Z6955 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3686,(R Z7546 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4172,(R Z7737 u98 98),(R u1 Z43 1)⟩,⟨Z951,Z5462,Z951,Z951⟩,⟨(R Z1920 u102 102),(R Z6442 u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z3050 127),(R Z7108 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4748 u76 76),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1176 u88 88),(R (R Z5839 u48 48) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2136,(R Z6668 u118 118),Z2136,Z2136⟩,⟨Z3264,(R (R Z7224 u82 82) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z472,(R Z4910 u76 76),Z472,Z472⟩,⟨Z1394,Z6060,Z1394,Z1394⟩,⟨(R (R Z2398 u102 102) u112 112),Z6835,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3525,(R Z7381 u118 118),Z3525,Z3525⟩⟩,⟨⟨Z709,(R (R Z5168 u48 48) u112 112),Z709,Z709⟩,⟨(R u86 Z1534 86),(R Z6207 u82 82),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2750 u118 118),Z6986,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3756,(R Z7585 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4354 u48 48) u112 112),(R Z7774 u118 118),(R u65 Z117 65)⟩,⟨Z977,Z5601,Z977,Z977⟩,⟨(R u38 Z1939 38),Z6512,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z3128 63),(R Z7128 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4773,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1204 u22 22),(R Z5915 u98 98),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 Z2191 44),(R Z6728 u116 116),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3319,(R (R Z7250 u82 82) u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z531 15),(R Z4980 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1412,(R Z6092 u116 116),Z1412,Z1412⟩,⟨(R u113 Z2525 113),(R Z6887 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3579,(R Z7494 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z727 15),Z5216,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1606,Z6252,Z1606,Z1606⟩,⟨(R u127 Z2852 127),Z7016,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3829,(R Z7633 u98 98),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4539 u48 48) u112 112),(R (R Z7840 u116 116) u118 118),Z173⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5659 u48 48) u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2016,(R (R Z6562 u98 98) u118 118),Z2016,Z2016⟩,⟨(R Z3200 u58 58),Z7159,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z378,Z4827,Z378,Z378⟩,⟨Z1287,Z5982,Z1287,Z1287⟩,⟨Z2317,(R Z6756 u82 82),Z2317,Z2317⟩,⟨Z3399,(R (R Z7287 u82 82) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1467,Z6135,Z1467,Z1467⟩,⟨(R u49 Z2542 49),(R Z6908 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3637,(R Z7515 u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5264 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6350 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7047 u82 82),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3876,Z7661,Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32380 ok32380)
