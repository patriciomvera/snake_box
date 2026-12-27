import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s37509 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 846767993437601828) (lf 57349)) (node (lf 30239724216359) (lf 9150566924451595370512) (lf 8117459208518689669180) (lf 30239724216359)) (node (lf 14027382981) (lf 9298276019115222040654) (lf 14027382981) (lf 14027382981)) (node (lf 16040943823) (lf 7748299118475156291592) (lf 16040943823) (lf 16040943823))) (node (node (lf 9740061028098951421958) (lf 1116982327450206224) (lf 111057654333476) (lf 9740061028098951421958)) (node (lf 1392780) (lf 963886874261880856) (lf 1392780) (lf 1392780)) (node (lf 663631) (lf 105012756578316) (lf 663631) (lf 663631)) (node (lf 9150697582724241866934) (lf 882780301003620360) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 114908697059469) (lf 963877534318641198) (lf 882798992701292586) (lf 114908697059469)) (node (lf 93696104730989123407757334) (lf 1135043453861691420) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 712789) (lf 122606687420454) (lf 712789) (lf 712789)) (node (lf 1056893) (lf 828739304498331660) (lf 1056893) (lf 1056893))) (node (node (lf 1946378259) (lf 981863889643962384) (lf 7674692309255023198258) (lf 1946378259)) (node (lf 9224227824150619963546) (lf 7896161322331974303790) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942115) (lf 891820491177246788) (lf 942115) (lf 942115)) (node (lf 3244331) (lf 846758097833033748) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597575) (lf 3178861) (lf 103358119936036) (lf 1597575)) (node (lf 8486322024707362447522) (lf 783718697226534936) (lf 8117477227315245695044) (lf 8486322024707362447522)) (node (lf 129206509461643) (lf 14965792816) (lf 129206509461643) (lf 129206509461643)) (node (lf 111225898279994892218925104) (lf 74774038741000) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 11476770955) (lf 113262784528408) (lf 936839987327270950) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 819747494782369820) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 63227623530515) (lf 945860935041040404) (lf 63227623530515) (lf 63227623530515)) (node (lf 16980599027) (lf 6567707499954620760076) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570224147) (lf 1116999922186387510) (lf 882806686598234160) (lf 5570224147)) (node (lf 3825655849) (lf 7084387486198430908456) (lf 3825655849) (lf 3825655849)) (node (lf 12765696388745191374874) (lf 122608834625584) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3187075) (lf 7674737324360576057356) (lf 3187075) (lf 3187075))) (node (node (lf 85837127537679366701088780) (lf 6715371526736136437776) (lf 7748542335944778924082) (lf 85837127537679366701088780)) (node (lf 16980123837) (lf 8043645207327418089526) (lf 16980123837) (lf 16980123837)) (node (lf 8929278100447367282850) (lf 108864469794886) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408183) (lf 8117369114535909539860) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 990889780730806308) (lf 4630683653)) (node (lf 26940786647049) (lf 963865983540641816) (lf 936857581392625734) (lf 26940786647049)) (node (lf 7315480589) (lf 1004411577682149384) (lf 7315480589) (lf 7315480589)) (node (lf 16577880275) (lf 990866690986606600) (lf 16577880275) (lf 16577880275))) (node (node (lf 79174300680324) (lf 92369915805724) (lf 7748515307749944885286) (lf 79174300680324)) (node (lf 3959873587) (lf 954863182198259740) (lf 3959873587) (lf 3959873587)) (node (lf 8929206034056095482002) (lf 105015977410596) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 14020102025498287898684) (lf 909804095509135372) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1946361877) (lf 1080969474624847936) (lf 909834881834975280) (lf 1946361877)) (node (lf 66524816023593) (lf 9150539916047970631720) (lf 66524816023593) (lf 66524816023593)) (node (lf 6241869909) (lf 1004410480989077554) (lf 6241869909) (lf 6241869909)) (node (lf 3457297) (lf 76973062553612) (lf 3457297) (lf 3457297))) (node (node (lf 1269911) (lf 8855220860888101011472) (lf 8117414170323392626744) (lf 1269911)) (node (lf 141300197728441) (lf 9150512904345811009594) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781927) (lf 990907379560972370) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 7748479269057321205780) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 756694357259911184) (lf 891820483057057828) (lf 4765048839)) (node (lf 1400875) (lf 981886979388424216) (lf 990907373722501202) (lf 1400875)) (node (lf 61028331806791) (lf 105012756086796) (lf 61028331806791) (lf 61028331806791)) (node (lf 138554707312852) (lf 7674674271766769500168) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 7600842263877932630150) (lf 819747502097350696) (lf 990883184466690086) (lf 7600842263877932630150)) (node (lf 3825623061) (lf 954876376337989660) (lf 3825623061) (lf 3825623061)) (node (lf 14295916693) (lf 12818677796) (lf 14295916693) (lf 14295916693)) (node (lf 2105583) (lf 936825693676109836) (lf 2105583) (lf 2105583))) (node (node (lf 5838921751) (lf 1117010366271782998) (lf 111057922768944) (lf 5838921751)) (node (lf 67623924949035) (lf 7084387489496965791790) (lf 67623924949035) (lf 67623924949035)) (node (lf 138553297944788) (lf 1004411580903374904) (lf 138553297944788) (lf 138553297944788)) (node (lf 3408159) (lf 6936723450620822208532) (lf 3408159) (lf 3408159))) (node (node (lf 4362346521) (lf 7896071233846752313360) (lf 8117477220718175928376) (lf 4362346521)) (node (lf 1613893) (lf 9298113881832055013440) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 7231754255613330292744) (lf 16040943787) (lf 16040943787)) (node (lf 3457359) (lf 7748542319452104507412) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 90119) (lf 3539297) (lf 990883183660941348) (lf 90119)) (node (lf 88859811120682653817520134) (lf 92361661317144) (lf 909830486070214716) (lf 88859811120682653817520134)) (node (lf 13960265924) (lf 9298122900026426048596) (lf 13960265924) (lf 13960265924)) (node (lf 16040714415) (lf 747672307484622856) (lf 16040714415) (lf 16040714415))) (node (node (lf 92918464454789) (lf 4496523288) (lf 114356457701412) (lf 92918464454789)) (node (lf 26941189349415) (lf 1135023662652096536) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465169) (lf 860280997248581652) (lf 5436465169) (lf 5436465169)) (node (lf 8121032761) (lf 909801898499457032) (lf 8121032761) (lf 8121032761))) (node (node (lf 114909770817677) (lf 1116999921649516590) (lf 936842188229836842) (lf 114909770817677)) (node (lf 135802102669491) (lf 7822203205952626606120) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120885273) (lf 891817740988891178) (lf 8120885273) (lf 8120885273)) (node (lf 8658034753) (lf 7674692288364302270476) (lf 8658034753) (lf 8658034753))) (node (node (lf 3959644179) (lf 756683904920027152) (lf 7453367409167124955186) (lf 3959644179)) (node (lf 35738222026781) (lf 9298113871936450363438) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 1004418178778546244) (lf 1990885) (lf 1990885)) (node (lf 3457327) (lf 936830091722620948) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335443) (lf 3285391) (lf 114354578391076) (lf 1335443)) (node (lf 1384489) (lf 927833887449874456) (lf 936856481612562500) (lf 1384489)) (node (lf 1053955576127045770) (lf 860268901815189512) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 140753663541456) (lf 6936723444023752441864) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11476885643) (lf 117660831105048) (lf 7231925408891845099558) (lf 11476885643)) (node (lf 35737416622097) (lf 954855485616750620) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438020455122562727954) (lf 122605479460884) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315739) (lf 7305577262904345001996) (lf 16846315739) (lf 16846315739))) (node (node (lf 10134659219) (lf 927843788759089210) (lf 990893079265738800) (lf 10134659219)) (node (lf 35737953558553) (lf 9150422822457658785832) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733373595) (lf 122609640030256) (lf 121510733373595) (lf 121510733373595)) (node (lf 3285391) (lf 7674755338759085572108) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736230924) (lf 7895963147455695224848) (lf 8117504239017405317170) (lf 85837127663781805736230924)) (node (lf 516151) (lf 8855364996966898057270) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 1004417079669555274) (lf 7047258149) (lf 7047258149)) (node (lf 3391803) (lf 7231952420594004721684) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 882806686598234148) (lf 13221568645)) (node (lf 57727112224777) (lf 1135002771930857496) (lf 8117504252211544850506) (lf 57727112224777)) (node (lf 7315628113) (lf 1004418174752014344) (lf 7315628113) (lf 7315628113)) (node (lf 16309182643) (lf 7231925392399170682888) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301723147) (lf 100066497314844) (lf 7453376409769309945894) (lf 5301723147)) (node (lf 92487031319406406267060242) (lf 864793387331960860) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 5704933397) (lf 108864469516324) (lf 5704933397) (lf 5704933397)) (node (lf 17249050813) (lf 76972793561100) (lf 17249050813) (lf 17249050813))) (node (node (lf 83418980732527781374738436) (lf 1135014321366990912) (lf 107759119401008) (lf 83418980732527781374738436)) (node (lf 136902151184567) (lf 9150548923247225389096) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869853) (lf 1004417078058942514) (lf 6241869853) (lf 6241869853)) (node (lf 3195157) (lf 828743699055018004) (lf 3195157) (lf 3195157))) (node (node (lf 1237135) (lf 7822239221555506102288) (lf 7453367412465659838520) (lf 1237135)) (node (lf 9445602264933595545760) (lf 8855401027962940342330) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66528037642281) (lf 122609640243282) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293509) (lf 7305793440084505690132) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355786375) (lf 878304191582781456) (lf 990899676335603748) (lf 13355786375)) (node (lf 12550791339) (lf 927847081589604376) (lf 12550791339) (lf 12550791339)) (node (lf 114912858300615) (lf 1004403881369075724) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121147447) (lf 828737105475076104) (lf 8121147447) (lf 8121147447))) (node (node (lf 26939175854089) (lf 864783491928686632) (lf 891806189405732906) (lf 26939175854089)) (node (lf 4094107685) (lf 963886874261880860) (lf 4094107685) (lf 4094107685)) (node (lf 14295802005) (lf 860285396503117862) (lf 14295802005) (lf 14295802005)) (node (lf 2056431) (lf 76973062094860) (lf 2056431) (lf 2056431))) (node (node (lf 14429642887) (lf 1117012567442522202) (lf 114356457701424) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 9150422825756193669166) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 1004418177973239864) (lf 1827031) (lf 1827031)) (node (lf 3178789) (lf 7674593213570546450452) (lf 3178789) (lf 3178789))) (node (node (lf 532513) (lf 9298023783451228373008) (lf 936849884811231288) (lf 532513)) (node (lf 1026937276495052932) (lf 9298122889031309770816) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1126030764498567338) (lf 630578721601978376) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3195219) (lf 7748569341049868779540) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 882798990016725028) (lf 1106053)) (node (lf 100616656707719) (lf 105557411463192) (lf 990895279094595644) (lf 100616656707719)) (node (lf 13960249480) (lf 8855419057754612645974) (lf 13960249480) (lf 13960249480)) (node (lf 70926084186217) (lf 846751500763168776) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 756683911430455428) (lf 107214061027352) (lf 120953527566372) (lf 756683911430455428)) (node (lf 91277957943850287122137102) (lf 1135024762163740696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965201) (lf 860288693830090772) (lf 7583965201) (lf 7583965201)) (node (lf 140754200477880) (lf 936823496263729160) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 936828446616682632) (lf 878307492667850806) (lf 846774590507466800) (lf 936828446616682632)) (node (lf 135801968418983) (lf 9297942731852075089960) (lf 135801968418983) (lf 135801968418983)) (node (lf 991257) (lf 105015306240048) (lf 991257) (lf 991257)) (node (lf 17249050873) (lf 7305793435686459179020) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550627467) (lf 864770297587531792) (lf 882803390479368242) (lf 12550627467)) (node (lf 68723570860061) (lf 9150566940944269787182) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 107764958199876) (lf 1990887) (lf 1990887)) (node (lf 3211569) (lf 81371108605972) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3506545) (lf 7248150564) (lf 872488965)) (node (lf 57727112241189) (lf 1080956277062172696) (lf 990899677141106756) (lf 57727112241189)) (node (lf 6241787979) (lf 1004393985495842824) (lf 6241787979) (lf 6241787979)) (node (lf 7986896979) (lf 6789167505832317108232) (lf 7986896979) (lf 7986896979))) (node (node (lf 1155085) (lf 131952334995480) (lf 7231952430489609371686) (lf 1155085)) (node (lf 62126769446953) (lf 1116985074618007580) (lf 62126769446953) (lf 62126769446953)) (node (lf 133605361361107) (lf 122606686879780) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846119099) (lf 8117234002149041668108) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013723795) (lf 1135014320964337722) (lf 891816085010481200) (lf 12013723795)) (node (lf 66524279136281) (lf 8855301938875533361192) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407855771) (lf 12818677808) (lf 138003407855771) (lf 138003407855771)) (node (lf 3350935) (lf 909804097791148044) (lf 3350935) (lf 3350935))) (node (node (lf 221199) (lf 9297915697060171284496) (lf 945853785262669874) (lf 221199)) (node (lf 1564855) (lf 8855401025763917086774) (lf 1564855) (lf 1564855)) (node (lf 1876165) (lf 122609103339594) (lf 1876165) (lf 1876165)) (node (lf 3522875) (lf 7748461254658811691028) (lf 3522875) (lf 3522875)))) (node (node (node (lf 882786900221427845) (lf 3441023) (lf 990893079265738788) (lf 882786900221427845)) (node (lf 57728185999369) (lf 963870381587218456) (lf 990902975675990090) (lf 57728185999369)) (node (lf 6241689613) (lf 122604674154504) (lf 6241689613) (lf 6241689613)) (node (lf 16980582629) (lf 7748434226463977652232) (lf 16980582629) (lf 16980582629))) (node (node (lf 9731956871) (lf 117658683621404) (lf 7674755353052736733222) (lf 9731956871)) (node (lf 133603213598867) (lf 1116994970222805020) (lf 133603213598867) (lf 133603213598867)) (node (lf 6241820741) (lf 114362027737124) (lf 6241820741) (lf 6241820741)) (node (lf 1056887) (lf 7674593209172499939340) (lf 1056887) (lf 1056887))) (node (node (lf 116558232961156) (lf 1117005970372755534) (lf 945864778902454320) (lf 116558232961156)) (node (lf 1116998273120780456) (lf 9298140890235679752232) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6241820701) (lf 105015306682418) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 909808493555646484) (lf 3424537) (lf 3424537))) (node (node (lf 1826959) (lf 7084387473004291375120) (lf 882806689014251576) (lf 1826959)) (node (lf 565315) (lf 9298276008120105762874) (lf 565315) (lf 565315)) (node (lf 13282196222757368004648) (lf 12818677864) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260743) (lf 8117450179329202356244) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355901063) (lf 927848735286345744) (lf 936857579513495588) (lf 13355901063)) (node (lf 15772115115) (lf 1080969471201902616) (lf 15772115115) (lf 15772115115)) (node (lf 131405532717255) (lf 1004411577950584844) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130791) (lf 7674692286165279014920) (lf 16712130791) (lf 16712130791))) (node (node (lf 44533509398541) (lf 1080956280485314600) (lf 93465736511530) (lf 44533509398541)) (node (lf 1387141674337452052) (lf 1135023662652096540) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 5839151127) (lf 860290894061338662) (lf 5839151127) (lf 5839151127)) (node (lf 2023615) (lf 801717706465624076) (lf 2023615) (lf 2023615))) (node (node (lf 3825410071) (lf 756683904919994384) (lf 120953259130928) (lf 3825410071)) (node (lf 103916399583387) (lf 7896071250339426730030) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585337443753263136) (lf 105015709368376) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3326245) (lf 6567806583544469602324) (lf 3326245) (lf 3326245))) (node (node (lf 319523) (lf 7896161305839299887120) (lf 7305793462074738245692) (lf 319523)) (node (lf 12027736546106338197510) (lf 9150666030031676768320) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 666607514862911496) (lf 1957999) (lf 1957999)) (node (lf 3277145) (lf 8117513229723985657876) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597573) (lf 3228009) (lf 93465468026916) (lf 1597573)) (node (lf 127005875364007) (lf 119852807454744) (lf 8117459212916736180292) (lf 127005875364007)) (node (lf 6107521035) (lf 9298239994716249522262) (lf 6107521035) (lf 6107521035)) (node (lf 62129454063665) (lf 936823494652755976) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2885902347) (lf 105557411520536) (lf 828753594659766310) (lf 2885902347)) (node (lf 855780147877691534) (lf 1117024657037197336) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 132505178595473) (lf 1004410478975811604) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389615707) (lf 74774039298056) (lf 8389615707) (lf 8389615707))) (node (node (lf 1204243) (lf 963877534855512118) (lf 936846584397054000) (lf 1204243)) (node (lf 9076653869361651826838) (lf 7896026211044618059816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626206978123) (lf 107756703440944) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249018049) (lf 8117450174931155845132) (lf 17249018049) (lf 17249018049))) (node (node (lf 33537050976269) (lf 1080943082922541072) (lf 8117459203021131530290) (lf 33537050976269)) (node (lf 8389107741) (lf 9298276001523035996206) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 945864786217418822) (lf 1925315) (lf 1925315)) (node (lf 3391797) (lf 7305712375291212873748) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 891810587452260388) (lf 1409392645)) (node (lf 31338833174537) (lf 837765192095219736) (lf 8117477228414757322822) (lf 31338833174537)) (node (lf 7315480645) (lf 860288693024784392) (lf 7315480645) (lf 7315480645)) (node (lf 2023667) (lf 882780298319101960) (lf 2023667) (lf 2023667))) (node (node (lf 1946296333) (lf 136352529055768) (lf 846767996659007526) (lf 1946296333)) (node (lf 11216124835161333678120) (lf 1080959575597105180) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8929206034056162730178) (lf 14965669924) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 14020102025499227553884) (lf 76969035464716) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14161436819) (lf 954870336271843392) (lf 990895278289027120) (lf 14161436819)) (node (lf 3825541145) (lf 8855364989270316662824) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675162) (lf 860290894866645042) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293449) (lf 936825695555420172) (lf 3293449) (lf 3293449))) (node (node (lf 1319063) (lf 7600842263873569800208) (lf 7231970454783723536440) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 7896071256936496496698) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 1004423677142073424) (lf 6912794663) (lf 6912794663)) (node (lf 3440961) (lf 7231970434992514236436) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617319431) (lf 89619861536784) (lf 936852081955274788) (lf 2617319431)) (node (lf 11342758024) (lf 864793387331960856) (lf 945870278205522000) (lf 11342758024)) (node (lf 12249052440094292082700) (lf 1004384090159480844) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1135043461781422292) (lf 6936804508817045258248) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 13892706443) (lf 131954482479132) (lf 8117504232420335550502) (lf 13892706443)) (node (lf 1089973376418857106) (lf 981890277923356700) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14832804051) (lf 120959097602084) (lf 14832804051) (lf 14832804051)) (node (lf 974959) (lf 828739301008605196) (lf 974959) (lf 974959))) (node (node (lf 3691192343) (lf 1117009268907638868) (lf 936859778536783920) (lf 3691192343)) (node (lf 136352328261800) (lf 7084369475098456277038) (lf 136352328261800) (lf 136352328261800)) (node (lf 68725718556701) (lf 1004406083345154104) (lf 68725718556701) (lf 68725718556701)) (node (lf 3473693) (lf 81370840072212) (lf 3473693) (lf 3473693))) (node (node (lf 2214830097) (lf 8855274904083629555728) (lf 8117459206319666413624) (lf 2214830097)) (node (lf 1614019) (lf 7896161332227578953792) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 630578717843881992) (lf 7315742795) (lf 7315742795)) (node (lf 3375437) (lf 7674737328758622568468) (lf 3375437) (lf 3375437)))) (node (node (node (lf 22541666230281) (lf 981874338628845584) (lf 108858899480612) (lf 22541666230281)) (node (lf 8633913991695749628042) (lf 963883575726948376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125297806) (lf 1004418175020449804) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880247) (lf 7453367386077380771848) (lf 16577880247) (lf 16577880247))) (node (node (lf 82209907429036952849072140) (lf 837765199141748782) (lf 7305793452179133595690) (lf 82209907429036952849072140)) (node (lf 65424633258023) (lf 1117012562409111580) (lf 65424633258023) (lf 65424633258023)) (node (lf 999917328870719638) (lf 1004413778718703654) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445859000902036996286) (lf 7674674273965792755724) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 2214797321) (lf 864770297587499024) (lf 7674674294856513683506) (lf 2214797321)) (node (lf 138001260044443) (lf 9298023799943902789678) (lf 138001260044443) (lf 138001260044443)) (node (lf 876647) (lf 1004413780195098684) (lf 876647) (lf 876647)) (node (lf 3309863) (lf 7674611227969055965204) (lf 3309863) (lf 3309863))) (node (node (lf 1400995) (lf 9298113855443775946768) (lf 8117450201319434911804) (lf 1400995)) (node (lf 13893165191) (lf 8855392031758801862734) (lf 13893165191) (lf 13893165191)) (node (lf 16175194347) (lf 7231790284410349322248) (lf 16175194347) (lf 16175194347)) (node (lf 3490139) (lf 990873289130475540) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90117) (lf 3473761) (lf 882796790993436708) (lf 90117)) (node (lf 30239321546759) (lf 9150666003643397701648) (lf 891816087292264508) (lf 30239321546759)) (node (lf 13356277897) (lf 8043744303011894837332) (lf 13356277897) (lf 13356277897)) (node (lf 16040943791) (lf 8117233999950018412552) (lf 16040943791) (lf 16040943791))) (node (node (lf 9740061028098951421956) (lf 1116999919636250640) (lf 111057922768932) (lf 9740061028098951421956)) (node (lf 12617859212) (lf 981901273039798296) (lf 12617859212) (lf 12617859212)) (node (lf 7583965263) (lf 122604942622732) (lf 7583965263) (lf 7583965263)) (node (lf 2039929) (lf 8117459179931387346952) (lf 2039929) (lf 2039929))) (node (node (lf 114908697059465) (lf 981880387217866798) (lf 7453376411968333201450) (lf 114908697059465)) (node (lf 93696104730988573316399126) (lf 6715398561528040243240) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5839167513) (lf 122606687453222) (lf 5839167513) (lf 5839167513)) (node (lf 8658067521) (lf 7231970430594467725324) (lf 8658067521) (lf 8658067521))) (node (node (lf 1946378251) (lf 1080943082922508304) (lf 846774593460338738) (lf 1946378251)) (node (lf 9224227823600260169882) (lf 8043735274921919152174) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 1004411581708681284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309867) (lf 882786895388868628) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3195245) (lf 107756703318052) (lf 1204363)) (node (lf 8486285992611741450374) (lf 819747494782369816) (lf 909834883848290372) (lf 8486285992611741450374)) (node (lf 129207314768011) (lf 122607895044152) (lf 129207314768011) (lf 129207314768011)) (node (lf 140753663541456) (lf 747672308155727880) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13624254603) (lf 116559171977240) (lf 990883183661023270) (lf 13624254603)) (node (lf 35737416622121) (lf 837761893560287260) (lf 35737416622121) (lf 35737416622121)) (node (lf 63228026216531) (lf 990896931314827284) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980599019) (lf 6789068428839538032652) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570256915) (lf 1135014320695902262) (lf 891813885987192880) (lf 5570256915)) (node (lf 3825655833) (lf 7822257249148155150376) (lf 3825655833) (lf 3825655833)) (node (lf 12765696388745191309338) (lf 111063492804656) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3195139) (lf 8117459182130410602508) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736280084) (lf 6862945479326081286160) (lf 909824988243640370) (lf 85837127663781805736280084)) (node (lf 138551351550138) (lf 8855301946572114755638) (lf 138551351550138) (lf 138551351550138)) (node (lf 1876069) (lf 122608834904134) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 801722104512135188) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 97863514603556) (lf 4630814725)) (node (lf 57727649128485) (lf 981880382318559256) (lf 990900776652734534) (lf 57727649128485)) (node (lf 6241787973) (lf 909832137216704520) (lf 6241787973) (lf 6241787973)) (node (lf 16577880243) (lf 74773770403848) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 92363473354780) (lf 8117450189224807006246) (lf 1171471)) (node (lf 3691405331) (lf 1080963973643681820) (lf 3691405331) (lf 3691405331)) (node (lf 1744981) (lf 122608163455012) (lf 1744981) (lf 1744981)) (node (lf 16980599005) (lf 936825693676011532) (lf 16980599005) (lf 16980599005))) (node (node (lf 46731190542357) (lf 1080971125838446656) (lf 936856480001851440) (lf 46731190542357)) (node (lf 66524816023577) (lf 9298113868637915480104) (lf 66524816023577) (lf 66524816023577)) (node (lf 761947) (lf 891817741525762098) (lf 761947) (lf 761947)) (node (lf 3490065) (lf 765693303332306964) (lf 3490065) (lf 3490065))) (node (node (lf 1269903) (lf 9150368766067990708240) (lf 846777891995222072) (lf 1269903)) (node (lf 141300197728417) (lf 8855392020763685584954) (lf 141300197728417) (lf 141300197728417)) (node (lf 15503777959) (lf 1004423677276291154) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 8117414150532183326740) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597689991) (lf 819744752043212816) (lf 909834881834975268) (lf 9597689991)) (node (lf 32438747488267) (lf 1080966172666970136) (lf 990907373990936658) (lf 32438747488267)) (node (lf 12322920481182758551622) (lf 860285394758287372) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 138555109966036) (lf 7748461248061741924360) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 1187857) (lf 837761900606865448) (lf 990883184735125542) (lf 1187857)) (node (lf 4094058533) (lf 963883575726948380) (lf 4094058533) (lf 4094058533)) (node (lf 14832804037) (lf 14966161444) (lf 14832804037) (lf 14832804037)) (node (lf 2105567) (lf 945832893065068556) (lf 2105567) (lf 2105567))) (node (node (lf 12282159251) (lf 1117010368419266646) (lf 945870276460675120) (lf 12282159251)) (node (lf 94902964506261946789871642) (lf 7822257252446690033710) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16913244378) (lf 936853738202202168) (lf 16913244378) (lf 16913244378)) (node (lf 3440927) (lf 7231871355800711905300) (lf 3440927) (lf 3440927))) (node (node (lf 270361) (lf 8043645186436697161744) (lf 909828286778523704) (lf 270361)) (node (lf 11953940565910645915652) (lf 8043744292016778559552) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250187) (lf 7453115184498247565320) (lf 16846250187) (lf 16846250187)) (node (lf 3490127) (lf 8117477200926966628372) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 155655) (lf 3162467) (lf 91266444738596) (lf 155655)) (node (lf 100617059377319) (lf 95660598853656) (lf 936852083566051388) (lf 100617059377319)) (node (lf 114362498449544) (lf 9150666041026793046100) (lf 114362498449544) (lf 114362498449544)) (node (lf 8855513644349823500462) (lf 74770012209160) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731907717) (lf 13086457880) (lf 115455700910116) (lf 9731907717)) (node (lf 25841409253391) (lf 981902372551442456) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434513) (lf 105013292957716) (lf 62127843434513) (lf 62127843434513)) (node (lf 13872528070710259417144) (lf 909801898767892488) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 114909770817673) (lf 1135002774548742190) (lf 990885383758381098) (lf 114909770817673)) (node (lf 101717107859607) (lf 7895990182247599030312) (lf 101717107859607) (lf 101717107859607)) (node (lf 991317) (lf 1004411579963850794) (lf 991317) (lf 991317)) (node (lf 1056881) (lf 7748479264659274694668) (lf 1056881) (lf 1056881))) (node (node (lf 6107389979) (lf 783705503086903312) (lf 7674728338052042227762) (lf 6107389979)) (node (lf 68723839311931) (lf 8855401021365870575662) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 1004423676336767044) (lf 1876163) (lf 1876163)) (node (lf 3506479) (lf 945837291111579668) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597587) (lf 3375473) (lf 115454224236580) (lf 1597587)) (node (lf 26940786663461) (lf 954855485616750616) (lf 936856481880997956) (lf 26940786663461)) (node (lf 1053962173196812426) (lf 1004384089891045384) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140753663541456) (lf 8117315064743311228936) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13624369291) (lf 119857706909720) (lf 7305712385186817523750) (lf 13624369291)) (node (lf 62126769446959) (lf 963862685005709340) (lf 62126769446959) (lf 62126769446959)) (node (lf 120410953392339) (lf 105013293449236) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315707) (lf 7453151215494289850380) (lf 16846315707) (lf 16846315707))) (node (node (lf 10403094675) (lf 963877535123947578) (lf 101162049536048) (lf 10403094675)) (node (lf 66524816023607) (lf 9297996775047603634216) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139035) (lf 120959097602096) (lf 138003542139035) (lf 138003542139035)) (node (lf 3293443) (lf 7748542315054057996300) (lf 3293443) (lf 3293443))) (node (node (lf 270363) (lf 8043537100045640073232) (lf 936846586007912498) (lf 270363)) (node (lf 516143) (lf 7896161326730020814902) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 1004418179181199434) (lf 7315693637) (lf 7315693637)) (node (lf 3440955) (lf 7305739396888977145876) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 891813885987192868) (lf 10000375941)) (node (lf 31339370061833) (lf 837769590141796376) (lf 936859780147445834) (lf 31339370061833)) (node (lf 6241787917) (lf 990896930509520904) (lf 6241787917) (lf 6241787917)) (node (lf 16980582643) (lf 7305712368694143107080) (lf 16980582643) (lf 16980582643))) (node (node (lf 5301723143) (lf 107214597963804) (lf 7674737338654227218470) (lf 5301723143)) (node (lf 102816619585683) (lf 954865381221548060) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995625029) (lf 122608834625572) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980353213) (lf 76973061996556) (lf 16980353213) (lf 16980353213))) (node (node (lf 10000416900) (lf 963883583041880142) (lf 107759387836464) (lf 10000416900)) (node (lf 136901614297257) (lf 9298122875837170237480) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718605853) (lf 945860937054306354) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293461) (lf 846758097832935444) (lf 3293461) (lf 3293461))) (node (node (lf 1564823) (lf 8043600150440423374864) (lf 7674728341350577111096) (lf 1564823)) (node (lf 1153027620231151776) (lf 9150548933142830039098) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196226605860044900) (lf 120959097700444) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3342661) (lf 7453367392674450538516) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 864780748316999696) (lf 107759119400996) (lf 11208351879)) (node (lf 11745452171) (lf 954868679756480536) (lf 11745452171) (lf 11745452171)) (node (lf 131405666967755) (lf 882810539720867852) (lf 131405666967755) (lf 131405666967755)) (node (lf 7986896951) (lf 7231970428395444469768) (lf 7986896951) (lf 7986896951))) (node (node (lf 18143082815497) (lf 954855490918711336) (lf 909820588183650346) (lf 18143082815497)) (node (lf 4094107669) (lf 981901273039798300) (lf 4094107669) (lf 4094107669)) (node (lf 990909030104334484) (lf 1004400584578973734) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056383) (lf 7231925394598193938444) (lf 2056383) (lf 2056383))) (node (node (lf 14429905047) (lf 1135026965952036954) (lf 990907372917112880) (lf 14429905047)) (node (lf 103916399648939) (lf 9297996778346138517550) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 990896933730746424) (lf 1827023) (lf 1827023)) (node (lf 3195173) (lf 747678908983590932) (lf 3195173) (lf 3195173))) (node (node (lf 12953329809) (lf 7896134284241535614992) (lf 990893080071340088) (lf 12953329809)) (node (lf 1630279) (lf 8855419045659984740416) (lf 1630279) (lf 1630279)) (node (lf 7584194667) (lf 630578721870413832) (lf 7584194667) (lf 7584194667)) (node (lf 3277139) (lf 8117504222524730900500) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 909820588183601188) (lf 1138821)) (node (lf 127005875314855) (lf 113254932381720) (lf 990895279363031100) (lf 127005875314855)) (node (lf 1663051) (lf 9150566962934502342742) (lf 1663051) (lf 1663051)) (node (lf 62129722695761) (lf 882780298319003656) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1138699) (lf 100066497314840) (lf 7248609316) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 1080983764853276696) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7583965201) (lf 860290892853379092) (lf 7583965201) (lf 7583965201)) (node (lf 2056315) (lf 936823496532164616) (lf 2056315) (lf 2056315))) (node (node (lf 936836693155233932) (lf 927841589735833654) (lf 882803388063301680) (lf 936836693155233932)) (node (lf 7010591510958326464662) (lf 6863008542915004121128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549304248285167640) (lf 122607492284464) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 17249050865) (lf 7453367388276404027404) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698111115) (lf 954842291477118992) (lf 882803390747803698) (lf 14698111115)) (node (lf 4362575901) (lf 9298140893534214635566) (lf 4362575901) (lf 4362575901)) (node (lf 1892547) (lf 122608700719172) (lf 1892547) (lf 1892547)) (node (lf 3244337) (lf 6789203541226405904404) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3539313) (lf 828760191729549348) (lf 1409359877)) (node (lf 31339370061863) (lf 1116985074618007576) (lf 990899677409542212) (lf 31339370061863)) (node (lf 7315529803) (lf 860280996443275272) (lf 7315529803) (lf 7315529803)) (node (lf 8255332435) (lf 801715503818473480) (lf 8255332435) (lf 8255332435))) (node (node (lf 15944059559947) (lf 131948912074776) (lf 828753597881057318) (lf 15944059559947)) (node (lf 62125695639569) (lf 1134999473395925020) (lf 62125695639569) (lf 62125695639569)) (node (lf 120410819158163) (lf 105014769303588) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298289549712696230074) (lf 666609717644263436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161207443) (lf 927848738507571264) (lf 909830483788398640) (lf 14161207443)) (node (lf 4362543145) (lf 9150449844055423057960) (lf 4362543145) (lf 4362543145)) (node (lf 138003407790235) (lf 14966161456) (lf 138003407790235) (lf 138003407790235)) (node (lf 3178761) (lf 7748569336651822268428) (lf 3178761) (lf 3178761))) (node (node (lf 188431) (lf 6715398548333900709904) (lf 990889781536456754) (lf 188431)) (node (lf 1564847) (lf 9150666024534118629430) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 111063493083210) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 8117396136133673811988) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3506559) (lf 101162049536036) (lf 1105927)) (node (lf 101716168335497) (lf 1080963973643681816) (lf 990902975944425546) (lf 101716168335497)) (node (lf 7315431437) (lf 105012488142856) (lf 7315431437) (lf 7315431437)) (node (lf 16980582613) (lf 8117369107938839773192) (lf 16980582613) (lf 16980582613))) (node (node (lf 11745239183) (lf 117660831105052) (lf 909818391173873702) (lf 11745239183)) (node (lf 837769598262853778) (lf 1135009369000722460) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241820693) (lf 122609505796132) (lf 6241820693) (lf 6241820693)) (node (lf 1056879) (lf 747674510937079820) (lf 1056879) (lf 1056879))) (node (node (lf 116558232961156) (lf 963886879429279828) (lf 990900775847247920) (lf 116558232961156)) (node (lf 136352328261814) (lf 9150666016837537234984) (lf 136352328261814) (lf 136352328261814)) (node (lf 1024093) (lf 122607492726834) (lf 1024093) (lf 1024093)) (node (lf 3375389) (lf 936830091722522644) (lf 3375389) (lf 3375389))) (node (node (lf 8191210140627507527822) (lf 7822257235954015617040) (lf 882806689282687032) (lf 8191210140627507527822)) (node (lf 581699) (lf 7822347334334842257472) (lf 581699) (lf 581699)) (node (lf 13282196226605860044840) (lf 14966161512) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3293511) (lf 882786897804951572) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13356032135) (lf 954852740864573456) (lf 945864778902454308) (lf 13356032135)) (node (lf 15771984011) (lf 1116998268757737496) (lf 15771984011) (lf 15771984011)) (node (lf 113813078204559) (lf 909832137485139980) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130775) (lf 8117414143935113560072) (lf 16712130775) (lf 16712130775))) (node (node (lf 44533509398537) (lf 1116985077504344104) (lf 7231925411090868355114) (lf 44533509398537)) (node (lf 1499191) (lf 981902372551442460) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 1004406082137194534) (lf 135804116164807) (lf 135804116164807)) (node (lf 1958111) (lf 7231952416195958210572) (lf 1958111) (lf 1958111))) (node (node (lf 2214797333) (lf 783705503086870544) (lf 120953527566384) (lf 2214797333)) (node (lf 138001394393259) (lf 8043645202929371578414) (lf 138001394393259) (lf 138001394393259)) (node (lf 843877) (lf 882810542942093372) (lf 843877) (lf 843877)) (node (lf 3162407) (lf 7231889370199221420052) (lf 3162407) (lf 3162407))) (node (node (lf 352291) (lf 8043735258429244735504) (lf 7453367414664683094076) (lf 352291)) (node (lf 12027736550504384708614) (lf 9298239982621621616704) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211023) (lf 6567707497755597504520) (lf 7584211023) (lf 7584211023)) (node (lf 3359067) (lf 945837292588253204) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3260777) (lf 93465736462372) (lf 1138823)) (node (lf 127005338427527) (lf 131948911755288) (lf 891820485607211076) (lf 127005338427527)) (node (lf 58829979639883) (lf 9298276023513268551766) (lf 58829979639883) (lf 58829979639883)) (node (lf 111225344864161882050265136) (lf 945830694041714696) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5033517067) (lf 105564055535640) (lf 882796790993518630) (lf 5033517067)) (node (lf 1071961176664260774) (lf 1135039055815114776) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16174948497) (lf 891817739512496148) (lf 16174948497) (lf 16174948497)) (node (lf 8389615675) (lf 666609713080860684) (lf 8389615675) (lf 8389615675))) (node (node (lf 1543675923) (lf 981891933365026870) (lf 990889780730806320) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 8855256902879259574312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398212635) (lf 107764957872176) (lf 51133398212635) (lf 51133398212635)) (node (lf 17248952513) (lf 882782499758440460) (lf 17248952513) (lf 17248952513))) (node (node (lf 51129237020685) (lf 1116971880478375952) (lf 891810589734125618) (lf 51129237020685)) (node (lf 12953559227) (lf 7822257256844736544822) (lf 12953559227) (lf 12953559227)) (node (lf 1925283) (lf 1004418178912763974) (lf 1925283) (lf 1925283)) (node (lf 3424565) (lf 7453286327881157722132) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 909824986230177828) (lf 2483134469)) (node (lf 57728185999399) (lf 864786790262095896) (lf 909835983359918150) (lf 57728185999399)) (node (lf 5033730061) (lf 1004406080123928584) (lf 5033730061) (lf 5033730061)) (node (lf 2056435) (lf 909801896485978120) (lf 2056435) (lf 2056435))) (node (node (lf 9887580933094851559428) (lf 138549404860440) (lf 7305793449980110340134) (lf 9887580933094851559428)) (node (lf 11216124826914795094032) (lf 1116988373152940060) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8043744303020015894674) (lf 105015306240036) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 14020102025499227422780) (lf 828739301008506892) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 7748434236364146507923) (lf 963875884313002048) (lf 103361072824368) (lf 7748434236364146507923)) (node (lf 8120639529) (lf 9150512894450206359592) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029609626) (lf 1004406082942500914) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326217) (lf 945832894810177548) (lf 3326217) (lf 3326217))) (node (node (lf 1319055) (lf 7822203192758487072784) (lf 7453331383668640809016) (lf 1319055)) (node (lf 96718788228421268288176160) (lf 8855301948771138011194) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911047) (lf 114362027933776) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 7305757411287486660628) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764803079) (lf 107212047581200) (lf 990895278289027108) (lf 4764803079)) (node (lf 101166412513416) (lf 927843783054671896) (lf 990906274210873424) (lf 101166412513416)) (node (lf 12249124504285802430476) (lf 105012755988492) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 138555110080740) (lf 7231952413996934955016) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 11745222791) (lf 136352529055772) (lf 936839988938145830) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 1080969471201902620) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330785941) (lf 122610311200804) (lf 121510330785941) (lf 121510330785941)) (node (lf 14093889000144529899582) (lf 882782497342357516) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 5838675991) (lf 981902379597906006) (lf 945866977925742640) (lf 5838675991)) (node (lf 1531963) (lf 7822239238048180518958) (lf 1531963) (lf 1531963)) (node (lf 8389369885) (lf 882810542673657912) (lf 8389369885) (lf 8389369885)) (node (lf 3490077) (lf 81371108507668) (lf 3490077) (lf 3490077))) (node (node (lf 4362346525) (lf 9150422809263519252496) (lf 891813888537444408) (lf 4362346525)) (node (lf 1630403) (lf 8043735284817523802176) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 6567671468958578475016) (lf 7315742763) (lf 7315742763)) (node (lf 3391821) (lf 8117459186528457113620) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9739988966106397196292) (lf 981891930814890000) (lf 936859778536783908) (lf 9739988966106397196292)) (node (lf 12684976269) (lf 1080977167783411736) (lf 12684976269) (lf 12684976269)) (node (lf 8781650092566125265038) (lf 1004423672578670604) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577781975) (lf 7674728314962298044424) (lf 16577781975) (lf 16577781975))) (node (node (lf 82209907429036952849072136) (lf 864786796906020910) (lf 7453367404769078444074) (lf 82209907429036952849072136)) (node (lf 93694038668630720082395158) (lf 1135026961187029020) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951382) (lf 1004417077253636134) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105473) (lf 7748461250260765179916) (lf 2105473) (lf 2105473))) (node (node (lf 3825410057) (lf 927820693310210064) (lf 828760194950823986) (lf 3825410057)) (node (lf 7010609527555859234970) (lf 7822347324439237607470) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 1004418178241675324) (lf 942183) (lf 942183)) (node (lf 3326247) (lf 765693307761541140) (lf 3326247) (lf 3326247))) (node (node (lf 1466531) (lf 8855401004873196158992) (lf 882808888037507132) (lf 1466531)) (node (lf 15503909063) (lf 8855401038958056620110) (lf 15503909063) (lf 15503909063)) (node (lf 16175194343) (lf 7305577260705321746440) (lf 16175194343) (lf 16175194343)) (node (lf 3318163) (lf 81371109064724) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 909818389160312868) (lf 286725)) (node (lf 56628540153895) (lf 9298239956233342550032) (lf 7748542341442337062972) (lf 56628540153895)) (node (lf 14027382921) (lf 8855401042256591503444) (lf 14027382921) (lf 14027382921)) (node (lf 16040911055) (lf 666607518621007880) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731907719) (lf 1135014318145765392) (lf 990906273405468708) (lf 9731907719)) (node (lf 1540236) (lf 1080980466318344216) (lf 1540236) (lf 1540236)) (node (lf 5436465169) (lf 105013292859412) (lf 5436465169) (lf 5436465169)) (node (lf 8121147497) (lf 891787499989942280) (lf 8121147497) (lf 8121147497))) (node (node (lf 88520417976457) (lf 1080959579020197934) (lf 7674755355251759988778) (lf 88520417976457)) (node (lf 101717107957927) (lf 6862972514117985091624) (lf 101717107957927) (lf 101717107957927)) (node (lf 991319) (lf 860288695306485802) (lf 991319) (lf 991319)) (node (lf 8658034801) (lf 7305757406889440149516) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959660571) (lf 1116971880478343184) (lf 846774593728774194) (lf 3959660571)) (node (lf 1548349) (lf 8855392014166615818286) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 909834889686761540) (lf 1892581) (lf 1892581)) (node (lf 3326251) (lf 891794094777827348) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335435) (lf 3244397) (lf 108856349163556) (lf 1335435)) (node (lf 8486322021408760414342) (lf 837761893560287256) (lf 909834884116725828) (lf 8486322021408760414342)) (node (lf 1053962173398212802) (lf 860264503768612872) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 17181843694) (lf 6567788562548890320904) (lf 17181843694) (lf 17181843694))) (node (node (lf 11476787339) (lf 116561319460888) (lf 91266444820518) (lf 11476787339)) (node (lf 26941189333009) (lf 864783491727163420) (lf 26941189333009) (lf 26941189333009)) (node (lf 102157552558725185994768402) (lf 1004423673115541524) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980599003) (lf 6936642381429482881036) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570453523) (lf 864793393975787578) (lf 909828284765110320) (lf 5570453523)) (node (lf 8120639543) (lf 7896044225443127574568) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439179) (lf 122609103093808) (lf 121510733439179) (lf 121510733439179)) (node (lf 3219847) (lf 891789699013197836) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280076) (lf 7084306408210998558736) (lf 909824988512075826) (lf 85837127663781805736280076)) (node (lf 532543) (lf 9150449851752004452406) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 108864469827654) (lf 7315726437) (lf 7315726437)) (node (lf 3506487) (lf 801722104780570644) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 97863783039012) (lf 9463472261)) (node (lf 31338833158153) (lf 1080959575597105176) (lf 990900776921169990) (lf 31338833158153)) (node (lf 7315529797) (lf 1004413776705437704) (lf 7315529797) (lf 7315529797)) (node (lf 16846315731) (lf 74774038839304) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154255887) (lf 107213658325020) (lf 882796793409601574) (lf 3154255887)) (node (lf 7717969971) (lf 1116992771199516700) (lf 7717969971) (lf 7717969971)) (node (lf 6241820755) (lf 107764957872164) (lf 6241820755) (lf 6241820755)) (node (lf 16980598973) (lf 945832893064970252) (lf 16980598973) (lf 16980598973))) (node (node (lf 5704458261) (lf 1116998271643877440) (lf 945863679390810160) (lf 5704458261)) (node (lf 66524279021593) (lf 8043744278822639026216) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369947) (lf 1004411580500721714) (lf 8389369947) (lf 8389369947)) (node (lf 3522833) (lf 81367081975828) (lf 3522833) (lf 3522833))) (node (node (lf 1564827) (lf 9297942718657935556624) (lf 846777892263657528) (lf 1564827)) (node (lf 869299194305118368) (lf 9150539925943575281722) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1108016365720617126) (lf 115461539561554) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3195205) (lf 846758100785922068) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134560903) (lf 878301992559493136) (lf 936856480001851428) (lf 10134560903)) (node (lf 10994736874783047434250) (lf 1116994970222805016) (lf 115455969525842) (lf 10994736874783047434250)) (node (lf 12322920481182758551566) (lf 1004400582834143244) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023543) (lf 8117396129536604045320) (lf 2023543) (lf 2023543))) (node (node (lf 9346855575561) (lf 864783491727163427) (lf 91266713714726) (lf 9346855575561)) (node (lf 4094058517) (lf 1080977167783411740) (lf 4094058517) (lf 4094058517)) (node (lf 121510330671253) (lf 1004396186532397094) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105535) (lf 990868890009862156) (lf 2105535) (lf 2105535))) (node (node (lf 14429642899) (lf 1135024766928781398) (lf 990906273405468720) (lf 14429642899)) (node (lf 94905178124558541550665770) (lf 7896044228741662457902) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16913244372) (lf 1004417078461595704) (lf 16913244372) (lf 16913244372)) (node (lf 3490079) (lf 7305658332095684329492) (lf 3490079) (lf 3490079))) (node (node (lf 4362346513) (lf 8855301925681393827856) (lf 909828287046959160) (lf 4362346513)) (node (lf 15369674949) (lf 8855401031261475225664) (lf 15369674949) (lf 15369674949)) (node (lf 16846250155) (lf 7674476113383164837896) (lf 16846250155) (lf 16846250155)) (node (lf 3539279) (lf 909808495569223700) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 286727) (lf 3195235) (lf 91266713174052) (lf 286727)) (node (lf 96218610196615) (lf 100059182235672) (lf 936852083834486844) (lf 96218610196615)) (node (lf 13289160840) (lf 9298239993616737894484) (lf 13289160840) (lf 13289160840)) (node (lf 1974385) (lf 801715503818375176) (lf 1974385) (lf 1974385))) (node (node (lf 11342520453) (lf 92369915805720) (lf 115455969345572) (lf 11342520453)) (node (lf 61026049810471) (lf 1080981565829988376) (lf 61026049810471) (lf 61026049810471)) (node (lf 925777) (lf 801722101760671764) (lf 925777) (lf 925777)) (node (lf 16712130745) (lf 7748569334452799012872) (lf 16712130745) (lf 16712130745))) (node (node (lf 720655664502898824) (lf 878304194132918326) (lf 93465736970282) (lf 720655664502898824)) (node (lf 135802102669479) (lf 8855220874082240544808) (lf 135802102669479) (lf 135802102669479)) (node (lf 696345) (lf 945860936517435434) (lf 696345) (lf 696345)) (node (lf 8657969217) (lf 846753702739410956) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550627475) (lf 819734300642738192) (lf 7748515314347014651954) (lf 12550627475)) (node (lf 4094124061) (lf 9150548926545760272430) (lf 4094124061) (lf 4094124061)) (node (lf 1876131) (lf 107764958167108) (lf 1876131) (lf 1876131)) (node (lf 3522863) (lf 990873288056373268) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 120952453464100) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 963862685005709336) (lf 8117513256112264724548) (lf 31338833174565)) (node (lf 8634058124478159274122) (lf 105012487553032) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17181843664) (lf 747672311913824264) (lf 17181843664) (lf 17181843664))) (node (node (lf 13624500363) (lf 119859854393368) (lf 7674647266661679644710) (lf 13624500363)) (node (lf 62125695688721) (lf 981877083783626780) (lf 62125695688721) (lf 62125695688721)) (node (lf 133605092925651) (lf 122605479493652) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846250203) (lf 7674512144379207122956) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013707411) (lf 1080966176089964602) (lf 101162317971504) (lf 12013707411)) (node (lf 31339772715033) (lf 7822284270745919422504) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003407855819) (lf 122610311200816) (lf 138003407855819) (lf 138003407855819)) (node (lf 3318163) (lf 8117477196528920117260) (lf 3318163) (lf 3318163))) (node (node (lf 270351) (lf 8855193839290336739344) (lf 936846586276347954) (lf 270351)) (node (lf 1581247) (lf 8855392018564662329398) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 1004423676739420234) (lf 7315693605) (lf 7315693605)) (node (lf 3473723) (lf 7453313349478921994260) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 909828284765110308) (lf 13221601413)) (node (lf 57728186064937) (lf 864791188308672536) (lf 936859780415881290) (lf 57728186064937)) (node (lf 7315529741) (lf 1004423672310235144) (lf 7315529741) (lf 7315529741)) (node (lf 16712098005) (lf 7453286321284087955464) (lf 16712098005) (lf 16712098005))) (node (node (lf 5301985295) (lf 107215269134364) (lf 8117459196424061763622) (lf 5301985295)) (node (lf 133603213631667) (lf 963872580610506780) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995624981) (lf 111063492804644) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153060609606779068) (lf 747674507178983436) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 116558232961156) (lf 981897979403911246) (lf 909835981346619440) (lf 116558232961156)) (node (lf 136902151184553) (lf 8855419032465845207080) (lf 136902151184553) (lf 136902151184553)) (node (lf 761941) (lf 990896933328093234) (lf 761941) (lf 761941)) (node (lf 3326229) (lf 882786895388770324) (lf 3326229) (lf 3326229))) (node (node (lf 1826967) (lf 8855256889685120040976) (lf 7748515317645549535288) (lf 1826967)) (node (lf 1153027620231119008) (lf 9150566947541339553850) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 108807751488355205487820840) (lf 122610311299164) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162439) (lf 7674728321559367811092) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 878307490117713936) (lf 107759387836452) (lf 13355835527)) (node (lf 15772016811) (lf 963875879145439256) (lf 15772016811) (lf 15772016811)) (node (lf 114912858300559) (lf 1004410478438940684) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986667575) (lf 7305757404690416893960) (lf 7986667575) (lf 7986667575))) (node (node (lf 26939175837705) (lf 963862690173468712) (lf 936842186350526506) (lf 26939175837705)) (node (lf 3825508373) (lf 1080980466318344220) (lf 3825508373) (lf 3825508373)) (node (lf 1761367) (lf 860288695038050342) (lf 1761367) (lf 1761367)) (node (lf 2023663) (lf 7453286323483111211020) (lf 2023663) (lf 2023663))) (node (node (lf 963870385950048390) (lf 1135039060579942512) (lf 115455700910128) (lf 963870385950048390)) (node (lf 103916399648923) (lf 7600923345159537033262) (lf 103916399648923) (lf 103916399648923)) (node (lf 761937) (lf 1004423675531460664) (lf 761937) (lf 761937)) (node (lf 3227941) (lf 747678909252026388) (lf 3227941) (lf 3227941))) (node (node (lf 12886220944) (lf 8855364976076177129488) (lf 990893080339775544) (lf 12886220944)) (node (lf 12027736550504854511682) (lf 9150566950839874437184) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8389533805) (lf 666607514057605128) (lf 8389533805) (lf 8389533805)) (node (lf 3293523) (lf 936830093333495828) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 936842186350477348) (lf 1204357)) (node (lf 127004935774343) (lf 116553869918232) (lf 103361341620284) (lf 127004935774343)) (node (lf 6107553867) (lf 9298140915524447191126) (lf 6107553867) (lf 6107553867)) (node (lf 62129722695729) (lf 891787497707962376) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2885787659) (lf 107214597963800) (lf 7231889380094826070054) (lf 2885787659)) (node (lf 96218744414351) (lf 1117012562409111576) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948559) (lf 1004406080929234964) (lf 16174948559) (lf 16174948559)) (node (lf 8389615731) (lf 990866691792273416) (lf 8389615731) (lf 8389615731))) (node (node (lf 936836693155233928) (lf 927848737836482614) (lf 891810587452260400) (lf 936836693155233928)) (node (lf 9076653869361651925158) (lf 7084369471799921393704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 105015708942384) (lf 1794139) (lf 1794139)) (node (lf 17249050817) (lf 7674728317161321299980) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698373275) (lf 963849490866077712) (lf 7453376416366379712562) (lf 14698373275)) (node (lf 8389140541) (lf 9150666020136072118318) (lf 8389140541) (lf 8389140541)) (node (lf 1892515) (lf 1004413780866187334) (lf 1892515) (lf 1892515)) (node (lf 3326257) (lf 6936777493816350752788) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2483101701) (lf 3424627) (lf 846774590507466788) (lf 2483101701)) (node (lf 26940786663433) (lf 1134999473395925016) (lf 107759388131396) (lf 26940786663433)) (node (lf 5436432397) (lf 860285394489851912) (lf 5436432397) (lf 5436432397)) (node (lf 7718199347) (lf 828737101985349640) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140957195) (lf 131954482479128) (lf 828753598149492774) (lf 1140957195)) (node (lf 62126769446929) (lf 864786790262095900) (lf 62126769446929) (lf 62126769446929)) (node (lf 133604958691475) (lf 4228251684) (lf 133604958691475) (lf 133604958691475)) (node (lf 2072701) (lf 666609717912698892) (lf 2072701) (lf 2072701))) (node (node (lf 12013756563) (lf 954868679756480547) (lf 936852081955274800) (lf 12013756563)) (node (lf 4362543129) (lf 9298023796645367906344) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956933029675210) (lf 860288695843356722) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211529) (lf 8117504218126684389388) (lf 3211529) (lf 3211529))) (node (node (lf 10551816850932691550222) (lf 6862972500923845558288) (lf 990889781804892210) (lf 10551816850932691550222)) (node (lf 1581121) (lf 9298276005921082507318) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 122609103372362) (lf 7047274567) (lf 7047274567)) (node (lf 3375425) (lf 828743702276407316) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006706695) (lf 3539327) (lf 101162317971492) (lf 1006706695)) (node (lf 101166412513416) (lf 1116992771199516696) (lf 111057923014730) (lf 101166412513416)) (node (lf 7315628045) (lf 122604674187272) (lf 7315628045) (lf 7315628045)) (node (lf 16711983317) (lf 801715507442368520) (lf 16711983317) (lf 16711983317))) (node (node (lf 13892722831) (lf 119859854393372) (lf 909818391442309158) (lf 13892722831)) (node (lf 1089973376620322978) (lf 954868679756480540) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5704818709) (lf 115461539381284) (lf 5704818709) (lf 5704818709)) (node (lf 1007735) (lf 7231889365801174908940) (lf 1007735) (lf 1007735))) (node (node (lf 14228299908) (lf 963886881576763476) (lf 108858631045168) (lf 14228299908)) (node (lf 136351858475176) (lf 9298239969427482083368) (lf 136351858475176) (lf 136351858475176)) (node (lf 761885) (lf 105015306715186) (lf 761885) (lf 761885)) (node (lf 3391773) (lf 945837291111481364) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 7896044212248988041232) (lf 7453376419664914595896) (lf 1318945)) (node (lf 614467) (lf 8855365002464456196160) (lf 614467) (lf 614467)) (node (lf 13282196226605860028456) (lf 5460866824533992112136) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3342663) (lf 882786898073387028) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7305658333200028598407) (lf 963859940119330832) (lf 990900775847247908) (lf 7305658333200028598407)) (node (lf 129205167055019) (lf 1135012667535654936) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092566125297862) (lf 1004413776973873164) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130743) (lf 846751503716155400) (lf 16712130743) (lf 16712130743))) (node (node (lf 82209907356971112272592904) (lf 1134999476013858856) (lf 7453286339975785627690) (lf 82209907356971112272592904)) (node (lf 31339772796967) (lf 1080981565829988380) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 1004410480183771174) (lf 118211661586583) (lf 118211661586583)) (node (lf 1958079) (lf 7305739392490930634764) (lf 1958079) (lf 1958079))) (node (node (lf 1677893641) (lf 819734300642705424) (lf 7248609328) (lf 1677893641)) (node (lf 138001394393243) (lf 8855301942174068244526) (lf 138001394393243) (lf 138001394393243)) (node (lf 876645) (lf 1004410481660166204) (lf 876645) (lf 876645)) (node (lf 3211559) (lf 7305676346494193844244) (lf 3211559) (lf 3211559))) (node (node (lf 417827) (lf 8855391997673941401616) (lf 7674728343549600366652) (lf 417827)) (node (lf 14430101703) (lf 9298276011418640646208) (lf 14430101703) (lf 14430101703)) (node (lf 7584210991) (lf 6789068426640514777096) (lf 7584210991) (lf 7584210991)) (node (lf 3391835) (lf 945837292856688660) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 97859890708516) (lf 1204359)) (node (lf 127005875298439) (lf 136347495137304) (lf 7674755369545411149892) (lf 127005875298439)) (node (lf 99740291233317385788735498) (lf 9298276037806919712880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 111225898279995991998988336) (lf 990866690986508296) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9597722763) (lf 105557613084696) (lf 891803990382477350) (lf 9597722763)) (node (lf 1071961176664260750) (lf 1135043453861691416) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131955422773392) (lf 909832138022010900) (lf 131955422773392) (lf 131955422773392)) (node (lf 8255332411) (lf 6124985642184786214924) (lf 8255332411) (lf 8255332411))) (node (node (lf 3422724115) (lf 1080963977066709046) (lf 97863514603568) (lf 3422724115)) (node (lf 1515577) (lf 9150404808059149271080) (lf 1515577) (lf 1515577)) (node (lf 67626072694859) (lf 122608700391472) (lf 67626072694859) (lf 67626072694859)) (node (lf 1157563659344281792) (lf 882782500026875916) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 51131384569877) (lf 1134986279256293392) (lf 891810590002561074) (lf 51131384569877)) (node (lf 139101174472891) (lf 9150422830154240180278) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990851) (lf 990900782491205702) (lf 1990851) (lf 1990851)) (node (lf 3522869) (lf 7674647256766074994708) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 936846584397053988) (lf 4630618117)) (node (lf 57727112241161) (lf 927837185984806936) (lf 909835983628353606) (lf 57727112241161)) (node (lf 7315628107) (lf 882810539452432392) (lf 7315628107) (lf 7315628107)) (node (lf 1990867) (lf 936823494652854280) (lf 1990867) (lf 1990867))) (node (node (lf 9731940491) (lf 138551552344088) (lf 7453367402570055188518) (lf 9731940491)) (node (lf 11216124835161333628944) (lf 1135002771930857500) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 8929188018558074372242) (lf 122607492284452) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 114852675792889672121417788) (lf 882782497342259212) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1220629) (lf 963877535526600768) (lf 103361341259824) (lf 1220629)) (node (lf 8120639513) (lf 7896161319033439420456) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956382669815962) (lf 882803388063408178) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293453) (lf 990868890815528972) (lf 3293453) (lf 3293453))) (node (node (lf 1564833) (lf 7895990169053459496976) (lf 7674692312553558081592) (lf 1564833)) (node (lf 96718788228421268019740704) (lf 9150449853951027707962) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040911015) (lf 122609505992784) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 7453331363877431509012) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764852231) (lf 89619861569552) (lf 103361072824356) (lf 4764852231)) (node (lf 101166412513416) (lf 954865381221548056) (lf 990906274479308880) (lf 101166412513416)) (node (lf 1695823) (lf 122604942032908) (lf 1695823) (lf 1695823)) (node (lf 138555110080724) (lf 7305739390291907379208) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 13892706439) (lf 138551552344092) (lf 936839989206581286) (lf 13892706439)) (node (lf 4094107699) (lf 1116998268757737500) (lf 4094107699) (lf 4094107699)) (node (lf 14295916741) (lf 12818645028) (lf 14295916741) (lf 14295916741)) (node (lf 2105595) (lf 891789696731316236) (lf 2105595) (lf 2105595))) (node (node (lf 3691175955) (lf 1080981569252753494) (lf 990902974870536240) (lf 3691175955)) (node (lf 33539064487979) (lf 8855256906177794457646) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766869) (lf 1004410481391730744) (lf 139103053766869) (lf 139103053766869)) (node (lf 3522845) (lf 747678905225494548) (lf 3522845) (lf 3522845))) (node (node (lf 270365) (lf 7600923328666862616592) (lf 7674755362948341383224) (lf 270365)) (node (lf 1663171) (lf 8855392024062220468288) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 6789032397843495747592) (lf 7181262891) (lf 7181262891)) (node (lf 3359055) (lf 891794097059708948) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9740061023700435124228) (lf 1080953530431176720) (lf 945866977925742628) (lf 9740061023700435124228)) (node (lf 12617859212) (lf 1117005965339246616) (lf 12617859212) (lf 12617859212)) (node (lf 8781650092016033906830) (lf 105012756545548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781943) (lf 8117450172732132589576) (lf 16577781943) (lf 16577781943))) (node (node (lf 82209907429036952849055752) (lf 878307492130979886) (lf 7674728333653995716650) (lf 82209907429036952849055752)) (node (lf 93696104730989123407855654) (lf 1117024657037197340) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553853078) (lf 1004418176765280294) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8658067577) (lf 8117396131735627300876) (lf 8658067577) (lf 8658067577))) (node (node (lf 84626873552489231146975240) (lf 954842291477086224) (lf 828760195219259442) (lf 84626873552489231146975240)) (node (lf 9224227824150620029098) (lf 8855364992568851546158) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843843) (lf 1004423675799896124) (lf 843843) (lf 843843)) (node (lf 3162411) (lf 801722100888240148) (lf 3162411) (lf 3162411))) (node (node (lf 10773348921001831055364) (lf 9150548910053085855760) (lf 882808888305942588) (lf 10773348921001831055364)) (node (lf 14430036103) (lf 9150548944137946316878) (lf 14430036103) (lf 14430036103)) (node (lf 16175194319) (lf 7453151213295266594824) (lf 16175194319) (lf 16175194319)) (node (lf 3375457) (lf 91262686642212) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 936839987327189028) (lf 548869)) (node (lf 88859811084653856798556166) (lf 9298275985030361579536) (lf 8117477222917199183932) (lf 88859811084653856798556166)) (node (lf 14027366537) (lf 9150548947436481200212) (lf 14027366537) (lf 14027366537)) (node (lf 16040911023) (lf 666607518889443336) (lf 16040911023) (lf 16040911023))) (node (node (lf 11342520455) (lf 2349039640) (lf 114356189265956) (lf 11342520455)) (node (lf 1433647) (lf 1117009263874179096) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 860278798225293332) (lf 7583965263) (lf 7583965263)) (node (lf 8658034793) (lf 7674755336560062316552) (lf 8658034793) (lf 8658034793))) (node (node (lf 114908697043081) (lf 1116988376039227438) (lf 909820590465564714) (lf 114908697043081)) (node (lf 101717107957911) (lf 7084333443002902364200) (lf 101717107957911) (lf 101717107957911)) (node (lf 712729) (lf 882810541734133802) (lf 712729) (lf 712729)) (node (lf 1056889) (lf 7453331359479384997900) (lf 1056889) (lf 1056889))) (node (node (lf 6107144219) (lf 1134986279256260624) (lf 7305793456577180106802) (lf 6107144219)) (node (lf 4362575931) (lf 9150539919346505515054) (lf 4362575931) (lf 4362575931)) (node (lf 1925349) (lf 1004413780731969604) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 909808493555744788) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597579) (lf 3342701) (lf 111055640854564) (lf 1597579)) (node (lf 8486322024707295297670) (lf 864783491727163416) (lf 8117504248913009967172) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 1004379691844468744) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175186128) (lf 6789149491433807593480) (lf 16175186128) (lf 16175186128))) (node (node (lf 13624270987) (lf 117658683621400) (lf 91266713255974) (lf 13624270987)) (node (lf 62125695688745) (lf 927833887449874460) (lf 62125695688745) (lf 62125695688745)) (node (lf 102158438002440724053245970) (lf 105013293416468) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980598971) (lf 7231790286609372577804) (lf 16980598971) (lf 16980598971))) (node (node (lf 82814444134824463330082835) (lf 878307492936286266) (lf 936849882931986480) (lf 82814444134824463330082835)) (node (lf 35737953558569) (lf 8855274917277769089064) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139083) (lf 115461539381296) (lf 138003542139083) (lf 138003542139083)) (node (lf 3260675) (lf 891789699281633292) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663780156267462668) (lf 7822176171160722800656) (lf 7748569357542543196210) (lf 85837127663780156267462668)) (node (lf 516155) (lf 9298023804341949300790) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 122608834936902) (lf 7047258181) (lf 7047258181)) (node (lf 3359035) (lf 6936804515414115024916) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3506557) (lf 846777889042399268) (lf 10000343173)) (node (lf 57728185999397) (lf 1116988373152940056) (lf 108858899759174) (lf 57728185999397)) (node (lf 5436383245) (lf 945860934235734024) (lf 5436383245) (lf 5436383245)) (node (lf 16846315699) (lf 6936777487219280986120) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301739535) (lf 95668450738204) (lf 882796793678037030) (lf 5301739535)) (node (lf 63225878470707) (lf 1135007169977434140) (lf 63225878470707) (lf 63225878470707)) (node (lf 5704933445) (lf 122608700391460) (lf 5704933445) (lf 5704933445)) (node (lf 17249050845) (lf 990868890009763852) (lf 17249050845) (lf 17249050845))) (node (node (lf 5704491029) (lf 1116999922857476160) (lf 990899676335603760) (lf 5704491029)) (node (lf 106115288719529) (lf 8855401018067335692328) (lf 106115288719529) (lf 106115288719529)) (node (lf 6241869853) (lf 909832140035276850) (lf 6241869853) (lf 6241869853)) (node (lf 3391763) (lf 801722100888141844) (lf 3391763) (lf 3391763))) (node (node (lf 1826971) (lf 7084369458605781860368) (lf 7305793459875714990136) (lf 1826971)) (node (lf 1153027620231151800) (lf 9298113878533520130106) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 62129454243881) (lf 122609640210514) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260741) (lf 846758101054357524) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208302727) (lf 837759150552727568) (lf 945863679390810148) (lf 11208302727)) (node (lf 10994736881380117200906) (lf 1135009369000722456) (lf 120953527664732) (lf 10994736881380117200906)) (node (lf 12322920481182758518798) (lf 860288693293219852) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8121147479) (lf 828737105206640648) (lf 8121147479) (lf 8121147479))) (node (node (lf 26939175854093) (lf 864783498371137576) (lf 882798990016774186) (lf 26939175854093)) (node (lf 3422855189) (lf 1117005965339246620) (lf 3422855189) (lf 3422855189)) (node (lf 14832803989) (lf 122606686961702) (lf 14832803989) (lf 14832803989)) (node (lf 2056439) (lf 76972793659404) (lf 2056439) (lf 2056439))) (node (node (lf 12282159239) (lf 1080983768276009050) (lf 114356189265968) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 8855274920576303972398) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 945860937456959544) (lf 1827035) (lf 1827035)) (node (lf 3522847) (lf 7453232284685629177876) (lf 3522847) (lf 3522847))) (node (node (lf 270353) (lf 9150449830861283524624) (lf 936849884542795832) (lf 270353)) (node (lf 14295801989) (lf 9150548936441364922432) (lf 14295801989) (lf 14295801989)) (node (lf 15772246187) (lf 8117197971152999383048) (lf 15772246187) (lf 15772246187)) (node (lf 3162451) (lf 909808495837659156) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 93461709930532) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 102258473926680) (lf 945859282820808764) (lf 127005338443943)) (node (lf 13960265864) (lf 9298276022413756923988) (lf 13960265864) (lf 13960265864)) (node (lf 62129856946281) (lf 828737101985251336) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11342585993) (lf 95668450738200) (lf 120953259130916) (lf 11342585993)) (node (lf 91277957943850287122169870) (lf 1117010363385823256) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 663569) (lf 860285395295158292) (lf 663569) (lf 663569)) (node (lf 17249018041) (lf 8117504215927661133832) (lf 17249018041) (lf 17249018041))) (node (node (lf 7674566190327676371080) (lf 864791194952532022) (lf 828760191729549360) (lf 7674566190327676371080)) (node (lf 100617327796375) (lf 9150368779262130241576) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120868889) (lf 1004423674591936554) (lf 8120868889) (lf 8120868889)) (node (lf 1056833) (lf 846753703007846412) (lf 1056833) (lf 1056833))) (node (node (lf 14698111123) (lf 837748699420655632) (lf 8117450195821876772914) (lf 14698111123)) (node (lf 8389107771) (lf 9298122879135705120814) (lf 8389107771) (lf 8389107771)) (node (lf 1925351) (lf 122608700686404) (lf 1925351) (lf 1925351)) (node (lf 3178801) (lf 81370840170516) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3482023) (lf 6979715108) (lf 1089541)) (node (lf 22542605918217) (lf 981877083783626776) (lf 945863681135755332) (lf 22542605918217)) (node (lf 5436432453) (lf 122604673597448) (lf 5436432453) (lf 5436432453)) (node (lf 1990771) (lf 765686706665242632) (lf 1990771) (lf 1990771))) (node (node (lf 7453250302387237781643) (lf 131948911812632) (lf 801732000116785190) (lf 7453250302387237781643)) (node (lf 35737416572945) (lf 1080956277062172700) (lf 35737416572945) (lf 35737416572945)) (node (lf 118211795902611) (lf 105014500835364) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846250171) (lf 7748299120674179547148) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161191059) (lf 1080971125435793466) (lf 882808885621522480) (lf 14161191059)) (node (lf 66524279136297) (lf 7896071247040891846696) (lf 66524279136297) (lf 66524279136297)) (node (lf 120410684874907) (lf 12818645040) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326211) (lf 909804097522712588) (lf 3326211) (lf 3326211))) (node (node (lf 221207) (lf 9150341744470226436112) (lf 8117513246216660074546) (lf 221207)) (node (lf 1564859) (lf 9150539923744552026166) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 111063493050442) (lf 6778560549) (lf 6778560549)) (node (lf 3506491) (lf 7674674278363839266836) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 936849882931986468) (lf 13221666949)) (node (lf 57727649128457) (lf 954863182198259736) (lf 945866979670638666) (lf 57727649128457)) (node (lf 7315628101) (lf 105012488110088) (lf 7315628101) (lf 7315628101)) (node (lf 16980533461) (lf 7674647250169005228040) (lf 16980533461) (lf 16980533461))) (node (node (lf 9731956875) (lf 113260637044764) (lf 891803992932794406) (lf 9731956875)) (node (lf 133602945163411) (lf 1080966172666970140) (lf 133602945163411) (lf 133602945163411)) (node (lf 46734814781461) (lf 122609103093796) (lf 46734814781461) (lf 46734814781461)) (node (lf 1056891) (lf 7231871351402665394188) (lf 1056891) (lf 1056891))) (node (node (lf 14228299922) (lf 1080977171206242382) (lf 936857579513495600) (lf 14228299922)) (node (lf 105565532897448) (lf 9150566937645734903848) (lf 105565532897448) (lf 105565532897448)) (node (lf 8389369941) (lf 1004423675128807474) (lf 8389369941) (lf 8389369941)) (node (lf 3375385) (lf 891794094777729044) (lf 3375385) (lf 3375385))) (node (node (lf 1564815) (lf 9150404794865009737744) (lf 8117450199120411656248) (lf 1564815)) (node (lf 1597507) (lf 9150666026733141884986) (lf 1597507) (lf 1597507)) (node (lf 13282160193960349040680) (lf 122610311331932) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211591) (lf 7748515297854340235284) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208417415) (lf 927831143100301328) (lf 909835981346619428) (lf 11208417415)) (node (lf 12550758539) (lf 981890277923356696) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967751) (lf 891817738975625228) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712130803) (lf 7453331357280361742344) (lf 16712130803) (lf 16712130803))) (node (node (lf 44531361882121) (lf 963877533915988008) (lf 93465468076074) (lf 44531361882121)) (node (lf 4093943829) (lf 1117009263874179100) (lf 4093943829) (lf 4093943829)) (node (lf 5839151175) (lf 1004403883113906214) (lf 5839151175) (lf 5839151175)) (node (lf 2023647) (lf 7674647252368028483596) (lf 2023647) (lf 2023647))) (node (node (lf 1677910025) (lf 79166716444688) (lf 115455969345584) (lf 1677910025)) (node (lf 138001394393267) (lf 7822284274044454305838) (lf 138001394393267) (lf 138001394393267)) (node (lf 1056861) (lf 105015709335608) (lf 1056861) (lf 1056861)) (node (lf 3309861) (lf 765693303735009300) (lf 3309861) (lf 3309861))) (node (node (lf 303139) (lf 9150512881256066826256) (lf 101162318364728) (lf 303139)) (node (lf 12027664488512300269574) (lf 9298140903429819285568) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788193594314408036) (lf 6272559592575707807752) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342675) (lf 936830093601931284) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 990885382684229668) (lf 1335429)) (node (lf 100617059360903) (lf 117653515763736) (lf 7453376426261984362564) (lf 100617059360903)) (node (lf 7181393995) (lf 9150666042126304673878) (lf 7181393995) (lf 7181393995)) (node (lf 62129722499121) (lf 909801896485879816) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5033271307) (lf 107214866432024) (lf 801731996492890150) (lf 5033271307)) (node (lf 131403384971431) (lf 1135026961187029016) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027448465) (lf 882810540257738772) (lf 14027448465) (lf 14027448465)) (node (lf 8389615723) (lf 990866692060708872) (lf 8389615723) (lf 8389615723))) (node (node (lf 936836693155217544) (lf 954863187500105782) (lf 909824986230177840) (lf 936836693155217544)) (node (lf 9076653869361651925142) (lf 7822239234749645635624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 122608163455024) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018097) (lf 7748515293456293724172) (lf 17249018097) (lf 17249018097))) (node (node (lf 981886983751221386) (lf 981863889643995152) (lf 7748524321546269409330) (lf 981886983751221386)) (node (lf 68723839311901) (lf 9298239972726016966702) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 1004417079401119814) (lf 1990891) (lf 1990891)) (node (lf 3162419) (lf 7231925398996240449556) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 882803388063301668) (lf 4630585349)) (node (lf 57727649128487) (lf 819750793317302296) (lf 7674755370644922777670) (lf 57727649128487)) (node (lf 6241738821) (lf 1004400582565707784) (lf 6241738821) (lf 6241738821)) (node (lf 13651140118578511626290) (lf 846751500763267080) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 1946263563) (lf 136350381572120) (lf 846767996390572070) (lf 1946263563)) (node (lf 11215908654132681310224) (lf 954858784151683100) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 120410953375891) (lf 12818186276) (lf 120410953375891) (lf 120410953375891)) (node (lf 68726792364093) (lf 747674506507878412) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161240211) (lf 954868679756505152) (lf 945859281344233520) (lf 14161240211)) (node (lf 8120705081) (lf 7822347321140702724136) (lf 8120705081) (lf 8120705081)) (node (lf 8191345281055680184474) (lf 1004403883919212594) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3260681) (lf 936825695286984716) (lf 3260681) (lf 3260681))) (node (node (lf 1319067) (lf 7084333429808762830864) (lf 97863783481394) (lf 1319067)) (node (lf 96716463925156082222497824) (lf 7822284280641524072506) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7047274535) (lf 1004418179583852624) (lf 7047274535) (lf 7047274535)) (node (lf 3408193) (lf 828743702544842772) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543577607) (lf 95668450910254) (lf 882808885621522468) (lf 1543577607)) (node (lf 12349415590) (lf 1135007169977434136) (lf 945870277937086544) (lf 12349415590)) (node (lf 12249124504285802479684) (lf 860268902083624972) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16980418773) (lf 801715507710803976) (lf 16980418773) (lf 16980418773))) (node (node (lf 11745222795) (lf 131952334995484) (lf 7748569350945473429542) (lf 11745222795)) (node (lf 1089971177395601554) (lf 963875879145439260) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510330785989) (lf 122609640030244) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007727) (lf 801717702841729036) (lf 1007727) (lf 1007727))) (node (node (lf 1237015) (lf 1080980469741125716) (lf 108858899480624) (lf 1237015)) (node (lf 1116998273120780456) (lf 9298275998224501112872) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8389369885) (lf 122607492759602) (lf 8389369885) (lf 8389369885)) (node (lf 3440925) (lf 990873288056274964) (lf 3440925) (lf 3440925))) (node (node (lf 2214830105) (lf 8043618164838932889616) (lf 7674737348549831868472) (lf 2214830105)) (node (lf 680003) (lf 9150512907644345892928) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 630578717038575624) (lf 1925227) (lf 1925227)) (node (lf 3293515) (lf 7453376399873705295892) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1122313) (lf 963877532305375248) (lf 108858631045156) (lf 1122313)) (node (lf 129204361715851) (lf 954876376337989656) (lf 129204361715851) (lf 129204361715851)) (node (lf 8191291231262545068174) (lf 945860934504169484) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880279) (lf 846751503984590856) (lf 16577880279) (lf 16577880279))) (node (node (lf 82209907429028706310520840) (lf 819750800632234030) (lf 801734199408476202) (lf 82209907429028706310520840)) (node (lf 30239992635415) (lf 1117010363385823260) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951430) (lf 1004411579695415334) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1827007) (lf 7453313345080875483148) (lf 1827007) (lf 1827007))) (node (node (lf 3825410069) (lf 837748699420622864) (lf 6936804531906789441586) (lf 3825410069)) (node (lf 102816351084699) (lf 9150449847353957941294) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 1004411581171810364) (lf 942181) (lf 942181)) (node (lf 3227943) (lf 7453250299084138692628) (lf 3227943) (lf 3227943))) (node (node (lf 1368227) (lf 9150539902853831098384) (lf 7748515319844572790844) (lf 1368227)) (node (lf 15503843527) (lf 7896161339924160348238) (lf 15503843527) (lf 15503843527)) (node (lf 7449731119) (lf 6936642379230459625480) (lf 7449731119) (lf 7449731119)) (node (lf 3473755) (lf 990873288862040084) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 101158828245028) (lf 1335431)) (node (lf 6715398561535624495238) (lf 138546786828312) (lf 7748542345840383574084) (lf 6715398561535624495238)) (node (lf 129207314800843) (lf 14965792804) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991730552880) (lf 74773770305544) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10403029131) (lf 107215269134360) (lf 909818389160394790) (lf 10403029131)) (node (lf 1071961176664227982) (lf 783718697226534940) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 1004413777510744084) (lf 1728595) (lf 1728595)) (node (lf 8255135803) (lf 666609713886167052) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570207763) (lf 1116992774085738550) (lf 97863783039024) (lf 5570207763)) (node (lf 4362543159) (lf 9297978760649094119464) (lf 4362543159) (lf 4362543159)) (node (lf 12765561280206010400794) (lf 108864469516336) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162371) (lf 7453376395475658784780) (lf 3162371) (lf 3162371))) (node (node (lf 85835946946058649289785356) (lf 6420223621556246741008) (lf 7674755359649806499890) (lf 85835946946058649289785356)) (node (lf 16980091067) (lf 7822284278442500816950) (lf 16980091067) (lf 16980091067)) (node (lf 1990819) (lf 1004423676470984774) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 7748434233061047418900) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 945853783786012708) (lf 2483200005)) (node (lf 31339370061861) (lf 954858784151683096) (lf 936857581124190278) (lf 31339370061861)) (node (lf 6241738765) (lf 891817738707189768) (lf 6241738765) (lf 6241738765)) (node (lf 1990835) (lf 945830694041813000) (lf 1990835) (lf 1990835))) (node (node (lf 9731940485) (lf 92361661374492) (lf 7674728331454972461094) (lf 9731940485)) (node (lf 1466419) (lf 864791188308672540) (lf 1466419) (lf 1466419)) (node (lf 8929206032956583854226) (lf 105015708942372) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 14020088513050138345532) (lf 891789696731217932) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1946329107) (lf 981891934036115520) (lf 891820483057057840) (lf 1946329107)) (node (lf 35737953443865) (lf 8855392010868080934952) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810525) (lf 882810542271004722) (lf 1810525) (lf 1810525)) (node (lf 3375377) (lf 990868891083964428) (lf 3375377) (lf 3375377))) (node (node (lf 1826977) (lf 8043564121643404345360) (lf 7748479288848530505784) (lf 1826977)) (node (lf 106115557171361) (lf 9298023806540972556346) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577781959) (lf 122609506025552) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 7674692292762348781588) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764917767) (lf 107212047613968) (lf 103361341259812) (lf 4764917767)) (node (lf 12349415560) (lf 963872580610506776) (lf 114356457898064) (lf 12349415560)) (node (lf 44535523139655) (lf 1004393985764278284) (lf 44535523139655) (lf 44535523139655)) (node (lf 136355684057300) (lf 7453313342881852227592) (lf 136355684057300) (lf 136355684057300))) (node (node (lf 13892968591) (lf 783718705078321192) (lf 945847188461338662) (lf 13892968591)) (node (lf 3825623077) (lf 1135012667535654940) (lf 3825623077) (lf 3825623077)) (node (lf 117112149942421) (lf 14966128676) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105591) (lf 909804095509233676) (lf 2105591) (lf 2105591))) (node (node (lf 5838659603) (lf 1080981571400237142) (lf 111057654333488) (lf 5838659603)) (node (lf 32439015923739) (lf 9150404811357684154414) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832845012) (lf 891817741928415288) (lf 14832845012) (lf 14832845012)) (node (lf 3359007) (lf 6567788569145960087572) (lf 3359007) (lf 3359007))) (node (node (lf 2214797329) (lf 7822284257551779889168) (lf 7748542339243313807416) (lf 2214797329)) (node (lf 1728707) (lf 9150539929242110165056) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 6936606350433440595976) (lf 16040943819) (lf 16040943819)) (node (lf 3408207) (lf 891794097328144404) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9740061028098481635332) (lf 1080971122617221136) (lf 990902974870536228) (lf 9740061028098481635332)) (node (lf 1540266) (lf 1135020364117164056) (lf 1540266) (lf 1540266)) (node (lf 1712209) (lf 122604942589964) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 882780300735184904) (lf 16577650871) (lf 16577650871))) (node (node (lf 79724190736521) (lf 963865988708352046) (lf 882798992432857130) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 1135039055815114780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 1004423674323501094) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658067569) (lf 828739304229896204) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269787) (lf 963849490866044944) (lf 7231970451485188653106) (lf 1269787)) (node (lf 9224227824150620029082) (lf 9150512897748741242926) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843811) (lf 122608163815484) (lf 843811) (lf 843811)) (node (lf 3195179) (lf 828743699055116308) (lf 3195179) (lf 3195179))) (node (node (lf 1368103) (lf 8855419019271705673744) (lf 7453376421863937851452) (lf 1368103)) (node (lf 8486466157489704943750) (lf 9150666037728258162766) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194287) (lf 7674512142180183867400) (lf 16175194287) (lf 16175194287)) (node (lf 3408225) (lf 828753594659684388) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p37509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7c9b852c98ad24b22975c1fb25d54b361d892cc8faf013c3eb53b1808e4ddc0a553af808a02423a8c83b0ea10a7610f82250b7a0a729d6c78108194eae0978152a7530a6406d80d301211d863b081b4a74f01041f153a58b22196a3d1c83b0f454e8e2ff8624a743019c039840ca73f01cc2e183fea73b036c06b802c87c70f441f1527b832249ea25ec3df09794e6e1d980d325854e660ed8389272f06140d1539583ba20240d1875d8f821d729c9c6a706f94e462fd85f90b414e3e4008839907620e29c6d38d271e289c1958a22a71f0d0c1988b14a71b0d14197834114994e2e0338047012112f632484bca71315a433d83fb09f94e1e2b4878126e619ec27e44bd827212f29c2c40d082211a41ff5383817226129c0c3dd0bce16821bfc3af06fd4dfe2ed80950b06099440987858f661e129bec12f097d4dee00c802101214de69b79372a6ef007404853758dc21b329b9c06704494dc62b3856909714dbe2e085bd0df14db6134837ca6d70ab45bb536987be04bc25e53678d4e0dfa977c71325dd4d961ef84bca6c716d402d85d100fe1f3640e87398ff61ce23c3c7cd0f0d4d86062829087030ebc1c0535f875e1a9c1c0535d8dfa1aea14fc3b3053d4d6e2d385d0a6b30a6c9abc6070c0616829aac4ef0a254d4e0f9809504cd4d3e208840d08de0ffa9a6d34d269e3c6421c8f3ea69f4d349a784371e394d462d383e2a69f10f49a6cf311e5a113c789534ba69638d40778ed8a69703c40798ddca6933dfc0ba8e34a68f1b9c36e8690a68b1bfc35d5343887e10ec919534183e6026c13347c98ff61f223a5c7fb0e954a563e5874d8f661d32407c58f0b221aca3c0c5c325291dde0a381a28e831c54366415d8926079c38585f5075603141ad87fd10062134417875f0f0e212c3a0882d051e0a4407c80fb0c3a187c13085b700b2025401885db0b4a099c3c187810ff620dc395880f0eee003c2c1820902ba19ac0da86db02fe1a4c1c0428f8bea0eac15680c5051d4cfe0698112a67b1c541e5533b8e060ee299cc70b092615c299bc1eb07954cd63be8768a6674c6c38886f8a6630f6c2b5856907fd1e5e04d8264822f20f43cb4111822e06ec088532f82ea3e0a996c2a7056226da995c13909810bfe1d482fea6531cd43e2532787b601b406f83fea5ff0f6c2b592ff19f54c961829294859f00b494d82cf062d4c8e0518426a64321343c3531f8ae2068498ec7ff0eab21143aa531b8d461a842d0531983d6034c08a5317a05242841178e3ca62b177c305422383ee088a989c0a308514a560fb9294a62345a421c9158879b0eb438c834907994c1e794922b260e4872794cf29087610e479c4f29a49a114c7944e879cf63a4c21c8e86a61f0eb41e6530d836203e2985c1eb022d4c260c38522a60f110421c8f14a60b17d4153861ea60717d41008290a57715ac06f92baa603028c215447987b60a7c23c92ff80e60ffa97ed2fd2456114479c52fd889e115478a52fb9e6a49742299226a5f3034c08852f383d24bcc97bc5710f7a20164038804a5eb07ac08a52f383d20ef2978c69f03160d9a977c5f90df14bb62b383af0d621be2975c64902720b5a974c0d325cf07ac08652e58b7201841f952e3815216542c9858f04f2063401652e1845e4b7e0fe92dd80fa1dac39ac83f0e694b6e2ff8628a5b3041c06052d7825a4b56025814aa5a709240fe52d18e421f0a967c24303f9209641b8824a59b19fc0b58316a597191c35882d8a59319fc0b584faa58f17f431452c5837606e414f86ed06314b0e2ff829e82ab1a9429c414f82aa00540a752c187ba4b02316d2bd0295189e31386e10c594b062f380ad08514afe2bc85cea57b04ac09481d2a56716dc00285d10ee74acc3b952bb8c1211e295cc3b305394ade2b5860908f94a0e0fd92829eeb10047ba477b8ad611e2398c7310ef54ad63bc87d38ff61f4a3e6c84d10551c8639087cc800b001400085b7040d4ace41e88148faf0f643eb52b18bb61764809477d907a1df2957c0050006176c13252ad887a451a3f5c5db0bb243ea394c7290fd5001e0038001102f16d41f847258e4a205a3e7c7250f9d43a6876840121d14aae2008edc8eeb20fc3ba47d78b6213a41f4429987660a62396c72d0fad4aa63ba883f0efd4a9e41e8772a54b078c24780790ae24a8e07e92a190064a7e4178740a53b05940b4802ca537059c0b1802ca533159c06a80d1005a12cc29c85370bc610a21e5c3ad07954a5e06282a901f54a560398224a5271e9c426884087770e941dd529188821872947c12d05ad198e37286e104d60a7232ec6630b1219725d2cba5066e0c7c1998b1c974b4a3c5d2832116654a3e192833b16294a36945928d067a0c94526528da5162e941918a72a5170cdc18f833514a94a26286850b0a022a3a943c6190c2e47ba942c44f1d1d4a0e096863f05ad4a0694091e508a64722940c4410876474a93fc45323e549f6182835283fb07bc0fe42cd83ee16441668226a4f71b9436e826f070149e615582b5136949de93b86170c2644ea93bd13d0c32485293ad275223e18648db52758c2e184c88e527385560ad44e152718dc61b740ca8538a4df01341f4526d8096054a7f8c4c709a23fc2935d26b24da00c401a8e9aa4db49ac6f6803b1ba949ae0198039007e375a934c1e90771) (ReplayFast.packedGroup 6 0x504c1f152db8e264b6aa11c5550ae1102e03b840aa83f508c13483cb036e06eca0f545b8dd24fc2a2cc2cb0059515e38d9336a83b06141c8941ca8ab07ac99e430f861e0b5aa29c6df0dce1b32a28cee51db610dc76f544f84d209f2a26c7130c49512e21d914aa89319dc37c5447882a51162fb84648c87190c37c54438e360f2aa20c5d1287f1c943b5543da87a114421f9140a87b451c21d915ca877179413c54398bda4d42a1bc7fd26420a3ca1ac26105054d4606285f526a150ce31c865ea86306141c481a4a85f0e5c38183baa7834f0407c53ff83b2509c1c893fea85b1c4c9d1542b818a0aa407c5429a5d614f2a13c557284b1c042b8542384d21b74370838103864fc2a10c803105a4a7c3fe9321056603142fa9305107e08f407d415d855a0572a0fd3f10dd20e02a0ec69b06d1506e29e9419a5d60dfaa0bc70307761af4a0ac8290f6d4e1e38593872671208e3928822a8271dc43e55411a6421cfaa07c69f082a148aa06c26d0bd1022604480bf0221502e94d8318a813033423354078d6214f20c0c1810345501605f80bd0059500e94d8312a80314f429d84ab0ac94fee9fd829aa7ff06142ab81dd0ffe1d5405c81a4a7fb124c15a93cea7f7082c94653cd8be64f329fcc2a9018a4fd29fbc04b01814fd61dd93d901f10b46355818d05a20e0a9f9c0d327e309a495c475d8eba21229f7c08f02214fb623f8626a7d7062c34f8368a7d3062c29153e784f20a029f2c06704454f8e9c38570a61b4c340d253d383ba4f4a9f0c1950d6214ea9efc3f508ed18861fa847b0dda13f230dc6210da6186a9eec1dd0ae14f6e38683baa7b31d0c3de53d781a64ae29eac70f07754f4e99c931d03494f4606993bca79f1c3c97b83baa79b031c23253cb80c602429e4c4451db54f1e0d2931d0ae120ce3df8832a78b15c49e1c80510614f063ee873ea77f034c13493bd8bfe4ae29ddc60925714ee69a1861e8eb34a7c3ac53b78e521f1a9dac6990a414e1e35e938590521ffa9bfc23d205d4de6896912108a63b629b6c06300ca074a9b0c72b0ec54a8e24992a326714d660da8810a6a303e430e93438e8a20ca99dc5fd08f54cb600d8090a63f0fd427e5303818e03ea97fc49b0c4d4bf6416861ca5f717fc14d47b18f622022979c1390c920b62977c8290d8105761d7815c88f30ecc23c5299819e4a62970c3dd27094b3e0f9937e859f0ec4167429d83ee0a72962c3b326b14a5e0fb9378a4d3077498f4855806a4b82429c1f7270d21461539302909f0e94979484da5fa4bea425c4412685211601b935090871a8c977483f87564d8241ec3b326d920ee159932c906f0e9499d48358ad24bfa3cbc5dd0f2d20be38d8628902f06f4962480787a6205a3fdc5a9259d0ef61d283bc84cf07cc133426583e6099220ec3d508391fe60f2929687db0f4c1f643f387a60fca180c3a9060108260f88208840f07c4103429187560a42181c3a906050bf61d482fc85f70ea417d4365874e0d92149c3ab05250b260fa82c88f830e9493443b9874a0ee21dbc3a5076d129e1eb84a687df0f4c1f743f187a60fc2252c3d709491d7e3e0875e8f7f1f043df47b18f821ec23cec7c10f391e363e0878c8e8b1f043a241b5900e06d23adc8070eb51f8e40387e28f67201c3fc4743900e1d0a007c7b3001d1e563d987948ee31ecc3b8473b8f661cea395c7fb0e551cf63fd873c8fdb1fec3f6482d905e20b23f0c82f0fc11e2641787888c6f20ec31b479b90761e6a093c845024d20a642288428feb21143fa47db908a1f6a3d4c8450f511e66422879890172134405472f909a1cba3f9c84d0fe51f7642687dc8f4f21343d3479f909a1e7a3f8c8290fe11e4e41b87928f2320fc3c84767907a1d9a38fc83d0e3d1f9e41e87e68db7215436d4813909e1b6a408c8530db5203642886da9017212c36d4637906a18da2c1c80d0b051d9e40585828ecb204c2c147639022160a0dac76503691d7e3b381b48e8f1d8c0da472f8ebe06d2093c747024d003e397800e8e571cac00747278e4e003a391c723001d1c7e38f800ea76707742b887ff108a210c34d86ba86c70e9c1b14367874e0d9a1b4c3a706d112a61eb84a89fe313547f85393875e4e4a0aac56702a94dd63749374a6e707dc9b9526f87b249ba9c0c1f927014d9e1d79366a6fb0f7c9be53258b864c9299cc1e726714d062ee9340a67f07ac99f532387ba4c8a995c64926554c061ee9300a59707ec96552f1874e4bc2989c3dd26254b961e992e4a5870ecc961429b87660a6a150c3b3054111f62b5847c8a6b159c29a43e987b20fa2216c3dd0859109e1ee8426884b0f74212528f83f64a3a23bc56b08ed11d62b5847488f715ac23d431587620c5218cc3b106310c6e1d8831a89730f7c25c4383875e0e0a1bec3af06f90dee1d7837a844b07dc112422183ee0882113c1f7044d0b4e0fd82d285af07ec16b44c187be130225dc3df0975087e0fb821e89ff15a427f44fd8ad213f227dc56909f50c4e1d88312862f0ec418b466381ae198a16dc1fb05b50b560fd82d485b307ec16c427983f209e21ffc3db07fd10a61ee842888570f7421544bf87be12fa27bc56909ed13e62b484f8878f0eb41e343c9875a0f221e2c3ad078914f62b3853c8a73159c29c45378ace14da29dc5670a754e7e1ed939ea6e3)) (q (ReplayFast.packedGroup 6 0x163c2c885b304f2025c214842b08f6125c28a84fd26ca02d462b8c7718de30940ba84ef09922a0205ac6f1039613f49b283af07620b6c3f683d3016a329c6148c851912323c65085a900b607bc04a81251ad607f205ac3d3075e0ec416d80b5012a351c61a82e7185902d61e99365186634346a384ef099202d44f847ed9b42326c6648d431b3216a408e8635099207f425487ed0edd025e1d783b105b6072c3788c63193a0f5404b95572aaa351c6d08d091992350c2d481f30bba07f427e876926ca1d9c31a8d98aaab0f541d783b105b6072c3788c2d1866313c61a81ef0bba16a427e81fd26ca1da4aaa8c46aaaf0f541d783b105b6072c3788ca7190a322464785a903de177427e81fd26ca1da465095558c6a1d9a6a3c05b075e0ec416d8d47196632ec0f9811d0e3e05d4399807e9a8f016c1d783b105b607bc6a387210e3e0fcc08f811d09da4d946a54d478ed207f417385a91aa10fe6a8383af0dea073c1d883b308fe11ec1fc83e90022004c00a804f009a089c2c7859108520b6c6318435193b327466682e71a8d318e62b8c6305ce316a6b5c72b0edd0fe623f83f91ad65544aa9c6eb038a137427185389ad7138c2b68d6aaa0f0ec41d994c98b8601cc1134d6b88fe0ec46b587812a62103a6b5c47f039e06f4a648dcb0dca11fc1fc86f12a0e312c12986911ad61a24a6b55079b960714375853b0dca11fc37a862b1a5603cc30c89ed2a0e27faaa8c3b107661094213858f0036089a1fcc6f5039e0ec41d9847b07ee0fe4113554f80360302aa6c469258154de2929300a6a716c4271926e995f20942f7478d97e20cc45d146db8f1a1b6a643cc87195d33c6273814e99db176c9a94ce98b4a18542ea4c87aa6a33a417382e3190e33c467683af075a54dc0a74ced99da0ec41d683528b9b15e42e6554b8b6a016c1f955498dca1bc434855478b6a4d6aaa2c6352a8704942535541808e54fe27093aa99db095c676553d8b6254ee02483e8a6fb18f49be553987620eb41a74ced995e54d467483b1075a0b7c67655378ca60e8a676c34f19d954d61d783b12a6718fc16a553187620ecca97c067043d52ae2fa94aaa677126499d552d872a20daa95c3a70d36202aa94c79f0f694fd638681e5056a4fd2a09d41303f9549e021803f1ee554960fc81f70535548e38b86248c87191c32155218cd20b0419282fcaa3f1a6c35e5477805a4e74a3b551d817207640d2551b8c9e195c9ab5519a5720a7c136820f0b4151160669444aa2f127420855158dbe1bb43124bbf87322efaa89c4950c4d54461f5840ca927151434c870103ba509c1cc9492aa1f06543588538aa1b033c068802c83074f641de40b7816e060c0d2550b830a1a6c1b35509873e4d7aa83c543082a1204924550583ce517e244945eaa0707aca7bc34d29ed54062ab81a4a9ff1e8c3d554fda2ea3a641209092a9f7091481754f98b5e0f8aa7bc719261d53d6a7a824d047e424aa7ad031048e45d2a79d4f329ea414c120912aa9eb093c124901ea9e738d473382431c1d53c62888507183553be94e84fca9db0cc40ac94eb8cd20c02a74c4d90a79539e0b581d2a9cb05ac27f5221a69a212c910845324a504ce09b813303a5538e2828a1695f7154c2aa854315f5538625584f6a9bf154c2aa8a1ea9bb154c2aa854d15e1536e0f083950e06536619a83b8a9af123c24089eea9ab279c2448bd6a9a7281c2448c00861f0b3418754d1a9a2280c2448bfea9a3124c24389eea99f182406f847aa99b100c12c548382c2520aa65c40304bd1ede3d487b6a993023c08a53d583d24f529f4c69f27d1531e247848d1405531631f865ea5fb156c2f686ff03ba1234a1392fd27c550e60ec86ff017250e2986c1d90e861d6c98654c18172076424794c0a987031c0ec84892983509ca5fd2a101f152f60b0866d036a1e9417f54bb81b6085c14f52718dba49c2a5cc4ab09f5039e0c283a703b252e40cf80e701da1d1c3a8817ca9731d5c3a987510e5e03a40be549fa93e063c16954b780b20822a42c6092909529614c81c90635527e975949f05a95286a5094a5133652d62ad94b38bda1bfca5692efa5de1ffaa58c1a3035e05f2a57c14103ae068aa56c1dd091a509aa55c2ad0c3952a61568abaa94b5294a5054a7a8f2068aa52c5530dfe4ce43ff88290bda1b02a51c5ed27c552865018afd0ab602e40ec848f284e1ffc3aa81a902822a62a4fc6470a7152760b18312a9371f84401549985824bc2a4bc2c106cd52560b584fca68b153c34d9345270a4ce2a49d3850d75524606380c516fd4f8e38093e2a91f0a7c106821706a952369ce829ea9170f7c1ee8536a913141c609548785824442a42c0df053d520e33682fea90300740a5475f8ebe1f92a3fc18f03a551f61a3930f0dbe1b84a38547b8eba0692a3cc75b0f5d4bf640186d725f94ece2ab93b2a8ef09ac95c5475874e1e9c397836702ae0afc18b54738e4a160aa0cc20b05360a643769418a8e3082c14f941983920c62938c195283249c2a0fc4ab25914eee1cd941e8303037c9dd413f827e0602a37c7250f8951b60e18114a8d71d540d253cf83d24f3aa34c12d02a14c469889142a8cf161c2cb865ea8b309bca2c53c1a78211920d0c143034150ae2b892a1285551963fa87fea8c70694a30c75b0f79517e06380f8a8bb) (q (ReplayFast.packedGroup 6 0x15c2101c2f5040654d466a8ce119b2328c2278caa84070bd4a9a8d3f05ce325a0f8c1f1040608149b04c8188723202670ccab05ce355265dc12519753366173844f1a9933561d783ad19831b2c1d14cbb8c6a12a2649c2e7192532161718d3e98b70ab410342f5aa6a32ec67082f5190a0b9466042f5aa6a331462d82f519c2330465f8cbb0dd61b941d883ad1ae233541c782c1070e2e7c5d384e70d9933566628d711ad6366427084e719aa33640928cc5012e0ec41d6834f06a608a43418cdd0b6e4d6c40a87e70a8612a26ccccc1075e0eb45db8d8187262b2a6b8c04b0986131c9d58cd49ad7012c31a953f19a9338666283af075a0e8c3658cd9089e33826b3c525084d0bd617a8d6b1ace0ebc1d683a29ad735ac65d4d679976359c6b5c2dd1981359e26886cb19b1356e2c385970cb10bd665d8c5b012e0bd41d783b107660eb416e8cc1074609ec6598cb705122d645ad83370ca62d7a398c7310f95354695382069a97005401180c09a870f8c9db84a69a6b08ac1168d149a5716d430985ce9a4716d4684c6190b9d33362da85ce994f0ab415a8a3a994318f49b24c8789d20542629c63d0b41313e021945d03f9312e01b83e3265201f2623c68326b51d9639c8c34812f025c3b28c470b52169c6624c479b1a16bc66e4765812e1d9464347478f461d1a621c2b5055a2dba61ac05b00fd30ce2cb865a984b18f409784e126c9201e27783f28ecb1d94403950707620ecc6128c33188632ec6aa8043186a087c11481fd045216d43b587250b9e18546884c358086019c61a8249194e07f2621c3af07620ecc61fc2d505a6164461ec01d044d30961d783b1184930ce1d783b12a6634fa616c27904fd3096a998d42900f0ebc1d895331aa11d963b28d8d100e30946274c29814209e2612d5071b42016c66e80431ba20ec41d98d2f048207f43b4876f0e421ce403e80e301da10e463e8daf014630941138011018130962c785b3262611741f848079ba2111422984391b7631f46d7804501464b623b2cd09185a1d9461e953104a60b7c6ad47658eca314ca98825305be35c23b2c439184a32843b285db186654c412982df1a091d9621c8c250eca18bc31a8806984b010c6668c432a6208a4614480787620ecc4038229043e0884a98801b0b1e311c2158525089e312a403c04307620ecc4038c4703fa1dbc3e483e3089e114c2618c4b1a463092403c043199a0ec41d98067044e163c0fe876b0e4a173c30a8d27089e114c695953718c11d9621c804307a233340fa85830eca1f3c3b88807045207f2403d50707620ecc10f82212a62014c00d858f187e310c214845d100d3336a8383b1076616cc2da822700ce30fa616cd092a0e0ec41d98cc5185a3324670953100ce16d41148cb7044e18542c885cf102a34d421c8ccc9a6b0f440fa8ca11966176c69a87669a1307d4a8383af07620ecc68482290492087c1108cc519923384029801b0b1e16442d983d104f232cc2ed8439199a10a422e88070f9e34d42c14d09aa0e34246c08cc91b4a010ca8381fd0ede1dac39c87c90e4a0f8c6a586151a3d352e1d883b30b9e17542d9822700a6143c03f4d098e6e33146708439199a16d41e981f5194232cc2ed8d090ec618bc69ac63519aa0ec41d9844f08a6336462d84d91a47149405184bf08560074686c58f044d342601b85b500b61f4c39c87c907e601fc28183e2994f00dc22284530872329a39bc5b500b600d439b4ca78b6a016c3b4876f0ed61c8439c8725100e01fc03e85cf03be031c30a860f278132861d783b31923179c0568278985307f43b58d230e4a2a3e30a85ce8e6f07f43b4876f0ed61c8439c872507e601fc28485d0812f16c404b43f9a8e61742131d43f0b9d02d62ed8766812f321ca8381cb075e1b941d886f107660eb404b8d0d09fa02d410f82212a72014c00d801d0b1e16442d9869104f20b6c5d28d051a6a357c61c84dd1ace342431a83d309860fcc3ea87d10e52098c64884df2a86359a131c1f3075e0ecc019811d02ea003c52f8263148102d664380971a1a1bc4a8381cb09fa130c1d783b104521f5c05a83f91852313c2da84dd09c6554c62384ef023e1cdc341864d05aa30d461686350b52129c2e887250fd11cde614811f09de312c2da9535186a18d425387e90f9e0fb422e95511886145c545851118250fe61fc80970fae1cdc11484c309ba138caa98a8f0066016c0ba807f0e661c843f38ca11b8a13bc08f83f30af6129a650c5b507e613bc6e085051a8d2a3e02d82290de2541c0e584fd07620eb46538ca10b6a13bc1f98721102a2a3c344835319211cde02d822909860ebc1d886830c9a137416a8737194e328464785b509de049431a83f3094e326e39487d08e6f00cc02d817500fe1cdc3f893551a960b9c66a40b5990e541c6d08c3f193635ac32680b5199135aea8384e31b3a554c0ba83b1075a351c34483531abd351e2a18a94951f0ecc1d685d3171a2f9c1558a8e9a1b0fe437283b10de20eb4a98840704a632246b14d099abe13bc6b34a8f951e2f9c609817b0e1e150c4274c9d93fa141c4c24c898d224a3263bc07f18df1cd4631c76b03f9315e3b781fc8fdb05d403f40b5875e0ec417382d51a85025ea8381cb075e1bd40e783b10de20ecc1f4801100260054017804f0092013410f82270452) (ReplayFast.packedGroup 6 0x33acad58cee8137026c124957a813716d42db809b19d615f4173957a8afb16cc2db85b50afa33dc998801d002215cc62c8c572af515f62db85b5013633ac2b4856b273e55ec17382e318b235dcabf957d1b1e1f5c2278dbc839b0b7cabd409bab4a01dc2da85b70b661b8c2b486ef0ace15ac04d8cef0d2205ec3448a870c7e07349cf840d09c6351c6c741cd839a1bbc67b83192662007416b409b990e18fc04d82ef2af5026e2db85b529f2366c643811f02ea00cc2be857f0b6615a42b58dcd273e4cc46b0809b19e6014c00e873329ca1c7c16c809506d633926e6c6f303a233dc6bb830505ae0b5400e836b2572089a04dc5b70b6a53e46cd811f02ea00cc2be857f0b6615a42b5939f266235846798053003a1ccc38f82d906d6339404d8c511b99321e2da85b70ae634cc62c94e52af604b40258c57806a315cad2857d0f9221146438dbc99d715a42b58cea9a8b16d42db8d3318b25394abd82df2b3e3512ad6ccf72b57094c0338d388e931cd43a455a99aee4e7c67955a78ca6158aad2c5b50b6e130c9b895a51b36131c6de55a5898616d42db93711b3613242628d331b1e4d4ca724ceb9a8a4e7c6754d9b8ad215ac67e939f1b353586998805300fd31062b4856b18824e7c6184cef8ad215ac6b0939f19dd53962b4856b29c9568e1299372ab4308c41248c30aaf715a42b5957aab3f04b4936559d8e761f52acdc4e1097556663eb8c58ab23041c9c54c5998b232b2684c30505a9327e2d482431a1132662b3856b014610b262ccd3318b2327c64c93532b22329264fc5670ad64c8c21c8c9eab2f20542e555958e424b92951c1e7254502d60f985a50169564e6da85171b9156462b3856b264610f464f558f89b24dc2a37d46f26b555fe2b4856b0b6e16d4abf55898046052aab1c305043d215602c8854aabb1e6c3d54d5384c607f2699cd332ad602c41404d338232354caae95890b5200ec699958d2ac61dbc3e484c309ca0f8c6c384411b2534ce69284411a65563601d87faa88351040fe5589ab12338aac5c45f07e156262208cceab0f011c9bb8150ab0b139cab155838b6e016411e8206a5a716a496955818b5207f2abfcda7273e340aabec56709ce5582abdc5b70b6a32c6658939f199555766a98c9f2aba557e2719562aabb10ec64c4dd38d9619826e6c5690ad616dc2da8cf9273e36523afc75f08c9371e2d382490ba136f62b4856b0b6e16d428dccf5273e360a28cc51b0a324d62609d39f08192ff62b485670ad6304c20a8bfc9b1f15a42b585b70b6a35fe67f939f1b3d354e6bf87d71aa635ac21f8d539aa636b26bfcca5087e327a6b5c43b1b15354e2288d869a0318fc66fc12d05b132a6182928298ff18fc6b54c518ace15ac99144cd8e421f9c25384a50af610541f641198232363caae8dd28233046426684e9195205d462884e31aa6373208cc1191b1e16c43eb83e9009a31fc66f8d7f26e2371c2668569195206642648d0099bf337c6e681191b1e36f43eb8ca89b7b04646c784cd02ea31446a9c4070ada36f266fc5672ac104669b88dc7098e354c08c804319bd354e2d78cde9a03141c57443f180c216e41f8411987c61f0c26686e30ad21bbc2838511180e1a4426685070ad2144460387e726e2371c08c84a70c6a354c6808ca902822ba2680c569250604b46804119a6e2371c2b48119023e04946548d53250634060a883050696011c6808b3d2abe3142abcc51117f91c9e3948726aaef01a4998557589ba4dc2ab8c4df097555b62b485670ad6109c21280230b2e1302ab5c5670ad602b42f3842caac31b2c2b04db18c7e0b626d1c5671b461054ab54da38ad655b2266c4cd2ac2374cab88dbd1b6255746c784d71b8e13bc2008da29b6313346e9955d1b1e55cc6d8844126a631faab9c5670ad6109c21280130b0e0fa2aaed55d087236c2ab8c6f30dc611fc31184810ad655be2468a7aaadb141453e55658ace15ac50c84151425133666f956d19523734ab082e71aa653e46e384cd2ace55bcab255678ace559aab7d56d19520b9c6a9956f29f315a42b394f8aadf374cab68dcd09d610042248dbcaadb053c6e684e91ba6113c6c7556b8a0a2a52ab4c5431431559e5418547142955962778da2aac315a42b38a8b2ac237342a38a16aac355846c7856b0ad229e42b38a8b082a55746d8556189c65584ab1854d1b99558e2b3855eaac315a45405559aab215c294ad2950291557e1178cdeaabb159c2b5932318fe114c6e949eb8ad215ac247848113d5556e3858493267255669e1861eaaaf07a438786990a8a0e54a969415a82a1aeaaaac03101da31be6378082aaa70bcc1aa55518512081aaa1c4c3098e31e425dc5690ace12ea9b8c63d26e112ee09784baa9f30f7c9954c5b8b9e316c03e54e598e24e7c62f54b7886e114463a54518d6206541c0543da87a5142a39c1f704ad4f0638b8690a76f51bc2e75361849e2a3a994c305059a0b5a6e8c5111939371603082069b771a9429a4da58b2208926d0c58f044536762f3842a9b3316946958d71a87e07f22e6c5cd0bdd35ae1b582d89aab4b2416b4d4d8b6a016c1f84d39860a0892670c5b7296d33662da85d099570c1416b4ca38cfe539264bc5af008607f2649c22b03f9323e02194f884070bd4a9a8203191e0b8c6494c8f991e0bbc69c42058e1e)))) (q (q (ReplayFast.packedGroup 6 0x127202ec1cd07d6102423f81730976106c0e685a700820f8c3e387f10f961d343e187e70e42026c608853f2b1e300c1f985130016017c02e8687029207742b887fd08c21bbc25281870e5e307c1218c2088c314fc25d841b039a169c02083e30f8e1fc40b985130d0e1f2c3a6809b0f861c841f9800b029207742b887fd0fba1a24342868300ba017c1f6958f17ee1f14392851b0ad2159c2e785f308ca132c6b48c231516147423044cb8ad2159c12984cb168a188ca4986cb1695300e608958f0976106c0e685a700820f8c3e28725180530460b984bb083607342d3804107c61f14392813d0ad2304462084eb1502300e2778505180531062b48567186318f42604c1182e612ec20d81cd0b4e01041f187c50e4a04f42b4802b182230c4a7c84eb1502559c2778dc2986330c46a782e719b530c62d38c31089e338a618c09b05ce090c5478d56982304f42b485671a5a32e4ab382e709d64cac68941738a362fdc25d841b039a169c02083e30f8a1c941f585690ace05ccac7863d0982005461884091822041cab6943c9863019c04d8091045214449ad4c118976106c2d3804107c61f14392809b182214442e54c1197ee041c25d841b02e6563c2d3804107c61f2c3b8861519065634ab694b719b505ce25d841b039a169c02083e30f8a1c940b9850909de300e377954682e7300c5fb84bb083607342d3804107c61f1439281730f861c8404d83ed07e6017400585110b9617cc243870b0ae21ff43ee84650c1a1f9c1f584091822041c20a84a5087631e2608c56b0939300e25d841b039a169c02083e30f8a1c9409e85690ace14fc27585112a8e30442a18c029823073427786ee97ef54440e647fb8c7e32aa25dc1cd07d610343fd84bb198d1fee0e686f30dc615a42b38d3318b231b4acd8d931b1213bc3fd84e71b1631446c385171a3a189430a8c108ff7364c37986e30ad234743128615151a143460246f78c7e196a377ccd7048634a2311c623197a0bbc69d462385ce0b94661446182924d54343818703ba06d439788110ffa11842b8451b8a3633d43118cf90872340a28dc51b18be1bbc9a98cfe8ddf188c67c843d1a05146e3118cf91a66557c67f851b033630c40ba95648c47188c37784e32ae51bbe6818c5118be114c67a462398a2317c6998cff0c4633d4628845118bd188e67f856718a2317c0cd844b19f6101c61885d782ea55a228dc407086233ea265c6e3037e019c12983051a720d442c882d507960c1437b81d118ad12ee17382ed05de12ec67a8d751aba3504129863f099512ee17382ed05de1b8c37785b10976356469b86910c7e196c3658d6d080e15b46b244bb8b620b9c20d81cd0de61b8c2b4856b0a364dc420395730976188c2778c0517ee121c6a48cfb0c7e19840e3806704a60c1416a821f0afb09a4a84451b839a0b9c17785690ace15ac26e84e30a3618fc2be8cf31afa35ec0338253060a34e427782d70b1e008c2168d171af2090c28b8b448afb18fc27184dd039a15f467e8253099515f6277857d0996101c2eb44cb8de6074403384ca8baf33fc67d84491a0515f61298407011e27ac67d451b9a9e101c2b68d4889970c1410f82d506d64ae220dc4c90836130c9b884d51b1112ee6d58db70866372220dd55f0835128e3e9876e8837130c9b884d30992370a0e6c1cd0ad215ac65841cd8a3635146cd83d7039a310401a841b18b212ec25184e9099621143e5877125a5146e2b4856b1a424e7c67344a388360734620824918b212ec2b4856b09464e7c3eb840c89471bcc371862504b2340c30a8b3e88370734620824905da33bc6a28d9b07ae16a40f7809b0ad2159c2b5817505ce33ac177863f0afa4e7c67382592aaa28bc5148a2d29ca141425185d1102a1d9c2eb841b0a3515f62be81cd188200d412485a919ee34846e683052aaa163c16a94e519320d6c1b58d951a161fec6b0d335268135162b4856707be4cac675959b05ce316228dcc9919f1132e2b4856b0a3512ee62c85690ace15ac26184bb1b3635149cf95991b06132c2af8d9e9a8b316426184bb1b3634cca728567190e33d4265855f19fd321e2618b4d8b6249ba2bec5690ad656a20e6c57d1a4215f45a68d97080e360c66581cd0b1e321ca728c991b2a10e46d34ce5808616a426a83e319531f2c3b887fa990f010c2d48d332b1a1354a2e4b4d8afa2d346bb8cf71996321c1778c58990f0b8c1748ceb195233ba5a6c57d1a421864371847f0de618ac67b81cd0b1e159c6658243190e34cc62c94e52b3655f464c8d9b1b3e365428b8b4d0426094c9418cef05be33aa643c57d19ee332c03381cd0b221bdc0e882e705da33ac677830504a60b5462bc36b053915f62b58569273e101467d840319ea111468141cdaaee332c0e68ceb18ae33bcabb8cf70afa0ba462c8d77190e55f46c18d9f089e369a643c6e30dde16c42748691298915fe02280a125b10736abb81cd19de0b7c66541cdaaee33dc12993e519960b9c67b82530de607446998c5929ca564495c8d972ad6369c2198d94813716cc2db85b501363104abb8cf70afe34cc62c94e5190e33ac0e68cef04a656440a784e90811321e2d985b70b6a026c62095770afe316462b8cef1a8a13a42738dbd1b1e113cabf4c57aaee56b22bfc5b70b6a026c62085b319ee55ec2bec2e705da) (q (ReplayFast.packedGroup 6 0x57162868aee9693141c5a455c380d211daae0c7791b8956fe0a08af2ab7b0d0c1948bb2ab77059425f55b987d63142adbc511146139fe83582411cfd56cead9824f0486386239ac15918911c8e39a8722ab6b14ec29a818f26c956ce84382411d2156be2aa95aeab631c3cad7d2f70f8156b612c820b06a6097a602c507180956ae6e68cccab534af40b64c6f806a31baad2c287044d567e62883f50c15567694d83172b3704d40e95599a5824a069408f011de610e477b559184160d4aabfce991d1211046f4557b832a063425f55699e0e07f2ab3c03519f2016c96e556582d60c626a8cd510ed132be657876ca55f2084413877d0ee24abc0fe4f079e0e1da2950d2a101e937162dc8dc4aab749547a0843b24694fe609a93f898c71e44631555583b60e5c41b55439c0e0b9c72b5511a36e0b9c7fd41abaa8638120d3c1a7035606a241cc6ff0eae1d6c41c884726ba1b0436a9510a71f00fc0fe468b99e64e3c345554385ce3952a94c1d90aae33cca8c88010ffe03b43a88755296154662ab8cf3263a06a2a88c6150d15542e3808d28aa134e7c9938298aa032a64a7dc507182d08ce1268233201553e6a7c833d064a25d2a7cc9cf06462612a76d4ed067a0c9452954ed97660c8c54c5287a50e47a430a91e69673120459c54e5868a29c2a5bc06f04495286979831aa93741b4765843b210552565188b530a122d1aa47ca310a1a2cfaa3fcd7d20da111c7655477a81e2a642868c0aa8df12045ea545d94e614345ef5451832a0e0aa23c51116a5368e6d1908320da10dc848543980e6088aa18ce09046e387a995c06f265550be2278ebc8f331e643d050cb81ae432a3b9c5b72b061dcc2e752838e12078494149ed890227b2a13ca710a0e2f92a07c5110a162a129fed4a118394fe61b682d8a7671e6c3ab53a78a2229129bec51113054dc62888972a6c318549155351a6a2186430b8ffaa6a33fbc30a8feca6771b843768690a553101427e4d17a7420892398c7311a2d081e95482068ef31de43e992e4a6570c2c1125297a656185c94b532ba126186484452d38872385a94cc44108c94a5e30a9086a50753b4a9483b8a40f1c841f951f38066384a865c0a105313c3e2db85ce9e0f1df43cb4f03839204326e6c7cd00f936fe0f5930e9b7b182424e4db781da3ad26d5c46b2581368e6d19069087a418a6d1c439089e41fa6cdc0d30531365e6cb8337066a2a626cbcbf1067a29c26c7c2970c15362678384391e05360e6c1906308823af26c1c45308723b026bec445089a3af26bcd06508a63b0a6bbc43b1e1d35b60db81c3021935a623593129acb4bac27d4c5b80b21f0c3e587c5254e1cec3928c5a9abb0ab42e74479a64e11e26acc1c32531355ea9294769a9f4d5ca8c40db81b6523a6a4c2ad26a135162ef842a859f16741674d438482555269dc5a526c10c3e037830e9a6f0774a804d35892250e2695c1e527f134a61c793b29a4354c494b46ef83ce1bba0e8c54703a1347601d81fc9a2f169c9d34d138b4a34aa685c0cd288d340e0c5940e99fb079c9fe48518756214267dc71b261d30560b38c1499f300d49694ce1847a338267bc3912a1533d60ed942e99e70774a13484587a221123cbc1f30f2d1f0638787c099df13849be4ceb81aa4cea673c1b70386044a661c5b50b6e432a658c485018e079441b93d901e9326600b8019272131a6a79823f049a387a632c09518bf176c1324c5d89aa0f8a62bc5250855314633f9494989319a417f4c4184d25142611c0a1013a4ae2610c5712936119a60fc023002a0424060442d8bbe10b2036c06d03a530561088318982353cc601c24b04a253ea5fec5b7040d2fee69a809697ef190c16c48a98ad603540e948a7914e22a42d049618a0e25825a2cb45089e10e49034b45a3f210f48f94af3943a05145774ae395c6051c0a08a6a95c728440a28ad493d70b04178484f874251523e3c6010b411bbe15680c5092652fc99c46858e1e213a2ebc0c7091617cc233456d815614a4215451d8ace51fa28dc5f32ab507460c38172837f07740d1417383ba069202fc1db2861017602e957502e6017caaf8dc280bf05cc0e6805f00ba026c27785690ad6557c3eb8c59037e2b8c2408db9080e31340ba8a16837f31ec01c81d1037e02e428d8c4d080e36e408989ea8a37016c0ba83f32b3a01ea0b9c1cd02e6144e277855508c315a42b3854315e505ce02f805d2aea31e4699819b0ace05cc2eb8c4882e7101c2258db680bf0174aba81cd18a24d4c3eb805f02e636ac2308407086236da230c05d039a55d49a987d718b205cc624803302ea017c2308c511b56368c3418cd70dde16a49b1446198b215a42b3851308c23122289c4070ada36da0b9c5b12aea4d4c3eb805f18b201341f48c5109de05cc265c407097715b46d4843d1b7d05ce2b4856702e63114230c1750a862a2a0b9c5690ace145c54585530a2230543298bfc80bf316462885690ace15ac6e18dad09de017c2038c4d02ea2a2c20a8a7880bf1bcc37185690ad636e422f848d0c562fea02ec17300ba3164acd8d330976169c0e6805f18ca31e462e95430c6a049427780431a85106e277954482e7017462c8d330976146c941830500be169c04d8c5d18d2550c02182470d1251bc1f1405f839a0fac204840d020e1bcc371856b0c4a) (ReplayFast.packedGroup 6 0x2c418e835316fe189c23f85070a1a5b145ef8be72bd25892b62c70f2b5d2dfeb6181e317ea2dfcaec56c395ba0aa455d4c9d8162022464e85fd1336220444181e329ae57642868a0713ee5b0632796258cae4e4264ec08914061c2c4cd8c9d028202c437086ed0a1a27dcb1283a1079606e4a6385552d2e49a4a5c8187140158964cd81e3140e531caec4c9d828202c404486e926d65aa44f385f90bfa1c3c0cf817f030e143450089f7193a12acb124b7fa9aa0aa45bf52a1a54215c25facb9905522fd23acc75901e95afe2888d378e0e5af450d8a63153606142ab869b0eba34dab5ec2ad0926282c51c8d2914915aee1568493157657645cc56b9855a2d7ab5bd2c92d2d5ad619e8ca6ad67352c96a56b18556262ab57c3f518a15ab62848b8aad5704e425f56a9ad52279c19e8978ad530cd419b8984ad4f0e8c13f4b5996b22e8ab52c2ad15695a8e5f982ad16f126ce4e389b313992d661568b58ad431c04610569f87421d02068c2a903ca0344505839714915a764a382a9121125164a282a9120d5a6e1548b5c93670aac4d95699938a0aac50256979ba23274282897ead2b4dacb49c511194d2e2e5c5969313792e2e5c582ad05522f925c5cb71056a2e2ab49c9e1055627eab46ca730552291a9b5d68d24e62fc41548b94a4e749cc9b5568dad1a280ab48ca53055a28dab47ca99148e0ab44c24ca7ad1e329c4bc82ab12e55a3e538898305522912b46d27313cd581637696050f8d5a2e370827f0796028437681b703720efc27d827f25d659b2b44c27f079602840db966cad0f14442838b8cad0b4bcc68084eaad07005c01280c0ad034c3c0dc8318aa9f0044aa7567f9a960b62b3ecc1d0aae2bf2b3dca070aae266a195c91106562252b3cc2c1294d59ae4a38329124102260478088acb33fdc84782e72365595e8e286152385589e38683b8ac23157453756078152597a9c4c61724cd4bd637683172c76095a068c7090771022637096110112581c97a80d12cb10226b0881112c32022497f86ed29f657fc9c484fd09f60fd41fe964b0c16166ca0284af07d21042a80d6272a01584697f84972c96587cb0894fb109e196a52fc5051522297c6948a16ac9f141c57b95d91835584624b964b2c22587c37a86e90de61b84376825903ee4dbc2d085e1050202fc05e94ef253a59aaa7dd64f29f6589e2889626a9f7593ca7d9656ac9f593c288850514da0aac520564facae141cb2756778b760ffa906d20d0c2a482ab3ac30504b159ce21d8fd4acdf59bc29e4e999d32186430a8e929d333a4430b8e98ace318fc16b565581aa11dab23d64717760e3456d4af3acaa2bcab37c53b0966159203ac0d100e959b6374827b06fe597ab35c07303ee16ec1ed86f50de61bb424b860b273e178427d8281020204240999404acd316d469d566780b6599601a92deab7b294c1958a708f1b56f43c65663895e13eab30c1e903ba078c508565f8bc209e2781c1b91e055976068816700e9595eb2b8a98ac971614b25565b803e006c0088211253601d2b2cd63b04b1595e53982ab148d5956adf8147150d53beaff94ee95a70e1c1c9839515a558660dc9618aca707e414056518b5a31bab27cb8d05562f9a9a7d34f0b7610320d4c3932a4251840d4564d85060dfc13c546f891a51bab25c5870c152f360c381851799067e0ed83932a4251840cf564983b60e4ca319520ac8f0e4c1c38aceac23164cb08564587260e5455e563b8dea1ba437986e12c75590e2ef8428ac831bd4379963f813e02740e9563d8582520ab1dd36f044d54660ee9518ac73141454056378a0a229aa36c1b728d958d62ef9312ac671204499563183860e0ab0bc1b92c2d58be1ce94430c7e06dc9b3561d8d32152c0c3961cac5b121c5b6562b82820514560562985ce46dab13c50515195896989853cac4715549344911913e0cc448854a583f207dc0fd94a4aa43076c1c983b88f3327ac3cc9520ac43061c397561f8b22165c305561d83461d763ae935cac370c5c18a8167044558660e48114ac2f07240895615871a039a256c4ad09f557860db83ca8ab31564af0561383820552b08c5990c151dde0c2838d0eed583e1fa84f6ac1b023c12e560b83ee07ec18a559f82d6567ab04d2f32591567e9c4959eaa5754ac34d839110821aeaa53ccf707220614a5352dd806a4b7467c5607868e36fab02c3f52bd51f1e30287c6ac071ee43cd82f09aef48246bb91fcac033fd42638fd4abff0f7c1ed84f6abfb312415f837ea8fb05ac18d92c903f60f7c32485a0902f0d1ca3e820b102d57ee9648356abf31a7c0c58520abef3dac1158f58abeb0ffc20655f383f207dc6cd55f19e9a3d4421c8f5aabdf18f432f55ed8d961972af5c4ad09ed57a625692c898d331a412594f2abcf004411355af83d20e4cad755bb89fa56ec27b55e5828a2aa27afc2011ebd578e34c81872bc31aecaefc75d034557763d182feabb7090c1158e2ca1b7576c843822b21b5576e1218237200d08d612782350482402a4eec48113b94bde38781e10aa64bdca6d4b7f890a2dfaaecc1412a31575e0ef814101725462aeac16b0635574e1208f58aa330e64a8c55d18a2225c2ae7c70725df155c679839925dd57360a0814515d9572e03b8258a72b4e542b84b1982b2056c58c55c98416095aae3c70716a5))) (q (ReplayFast.packedGroup 6 0xdfc2098347285115be288857f01a2204c2fe94910ade123c4a28abb0bfa2b9c38081e30be21bb428395c515ee154c2b88c210ffa0fac3ee94e11a162be24a2c1410732155c38081e30dc21bb46948cf32a521ffc18e8755078e4c3c283850d03460e6c0dc8bcb178a52e45e6456f8bfa5244370817101121bb4a69856f063a0c8c1e3930f176a0e6c0dc831725e6141c9648c1a8adf2c044fb85070a1a15bc60d8c0f017225141a3941f0ac63bf24fbcb010bfa30040f185f1017215544a28c212b72593a2bfc5110afd27be9798ca28aff204c044899b1386281cb3d85fd13de033438081e30be21bb428689f71ba2535c6798c210ffa0fac3ee94e11a162802068c6e90112204c2fe857f0be22fd438394d52b5e03445348a11018e12246948cf3292629643fe8a6f0fba065423284132bd108260308208abd31414a008a6c81a30cdc15480d1141628f43de8489100a33caa6ac5f10112204c2fe857f0a222fd6b30968d2d862fd4a48814107321c042ab95e917ae5354610952907d64a342838c5117cd57a62ab87010732050419a81a901e254a22bfd6a92cc215fc4bc896f130e25eca9687bd100a1204679457f8a2215faa54cc91050134de4f182ab137d204e04486e10dda204caf48347078e4c3c1c2839b074207540dc8317057e4bccb5b94a92d1e1c1c69b96bd01e2286c5318d29153552a6b0e851129522bf2b0ec511028258745e7964118395876156870b09262da46948b98902702242f88a952bd20e6c1d0961d2c5e1444b4883a90cd259f450d8a6315360b0434d86fd102559f638296bcac9705040ac83312c2958beb47962f2d722ecab17c1df2c5e0ab457e8bcf183a05041609641acfa529ab17c15906462da455d962582825852b0ec5f12c3a58944c1897512de25dc4c38705075219a4160869b102733dc3d48812ac4b1444b0e56218bda547ab0ed68f139e266c4ed8a0703ae0504160967b294d57a60449694952b05c414249b3952a26caae5c38d071e2b7aad7ca49055229d2a11c04501814ff61cc961ca7db06e41e552f5868e097a0d4c141035149ce12f830b04b1310eb0f964b0cbd30a66218c2917b93596b5182a9172d30a61548b8496ff075c5acc1412cf11e3e4ef89f5055626ea0b8c78f091e1b849398b7f02e21c1c3768b5924e60d1c3708b7f0bf235941d08627079609fc60f81b7014230a4b36962f05ad359693983470f1e079c5bf85fd0bf605c438380b101121444aa794df044e15c412c880300ee4a7c97a478f96fe4fb4370927316fe05c438386ed0f1e2d661e3930f07360e840dc825f16b2189c18b92f3080a328c2888a5e8f1f49cc1a3831d076a2dfc3068229057a1e3c39085fd02e21c1c04485f10dda14444bd897312de25d406681dd0cd214146b285550ae2308440083eb25ca1e8c27e8157060149ce0b885050a2202240f68b7f0bfa49cc24793fd03ce1c1c058825f16b201dc02280c125ea590494f816b1006508c50b541b96f20e3c5b053fd82e21414288831d24e6079c5bf85fd0e0e17c41a993fd142228ec5348a6d0aaa0314adc8c20a7fb0aa4ad78a0aa5eb079c07a8511018e031451e527396fe4fb493951779f4e45dc1739046a4e749cc5bf85fd02e21c1c04485f10a2214144bc897b12e625fc0f480cd25ea0fac610855512dd4bd66288b58a4e72dfc93985fd02e20224288848112f549ce18e81710e0e022428889792b5e25ba6b2c51112fd327621c924a97db5a644f44b7f82e202c404486e10dda2fb45bf83c7261e0e141cd83a103722d6418b92f32d7e5ada5bfcd65091e2fb46b2834724e605c438380890a0a327452280c51436079c058954f2c7615545bf4c9d855a29043708a0b0dda155464e933914921ff41d087dd079606e427e931f07d6175c51e52738a2205c26b2c171011214444c1848d17da02240b8851112e6260cb4b86e112de077438385f10dda15542b887fd0fba32744c383a1079606e427e931f07d650244bd4c9d8bda573a5f6c17101125a4a5acc25f04ae019cb1d46b990521ae254acb59056a5a6a411c48d13c915fe4f38a072cf607a4387952d0f7a2014a6b857082e302c404486e102e22614b478a472d1a17f42478a7d03a22a741d08627078e0d1caa7963b04b215fc13f41d18dc228743748701073234a46798a650ffa1ffc1cd87dd0eaa0f1c1e5944503a20d1c0db841328362a520b8cc9d03c602c437081711046123c9398bed063a0f1c987839b0372097c12b80671aca58ea939c0892d061b841d083c7068e141c286968b12c65b046034bed993a208c247817103c602c437086ed17da0d1c60a83c7261e0e6c0dc8d65a5ea4bcc964964e97db17f4a4881e301620224aa7963b128a2c04380855316ff572c950494583c61ba437086ed028257645da81592c2a2f44b27839b079606dc0dc8d6506fd208e0b88c9d0162022441186e107420f2c0dc86ed0a0e251498f84fb2c3e592c9ba84d90cbd2516a8082ad1719208e0f196bb183a2bf41cc93fc82e332740f180b101124dac2fe94912d86189c23f8823251a0cd45bb83ab0a1a05ec0b8850717be03d45f3941f0e7e58845f6482381124dac2fc80b1193a17f45bf86271ad21ad44a296c3028249cc1148d4b25aa3edc7da8fad0bb216942ea88230bdd251664e96c301124dac2fe969d128a) (q (ReplayFast.packedGroup 6 0x4c6a428c2011eb91e1e2e48705018a4c143c38850939713741f440838ce613f2040c083000202024cfc99f161a26b41548b308f1f30a43c7422d939608b4123823b1ff9521e2df86f8933f521c15a82ab133d521e58382ad13495056a92802d273a019c14f5137966626bc15a8b52a16708ac11f90b2986307dc1504a01986213aa4ffc5f7288a58b414846db875617dc36d829093e7060c07c49e383ca03d49ec83b893af122c9fa49cba256571480f49bfa2da45242678f8e93570e54381941529b5265e37486dd0c4a1a9489b8a0113e6278c4df89ff13561a9435389d70d421b744cb83a1078e0d244e582d5071a521a4d5c6a50dba0a9c4d583a1069a0f1a89bc6a5226d58e6720843d1c755826b0492cca94305ac62892c9269e5282b1bd1212252113c89649f38d4a27cc50091378a22260269bd277226927ce352962f13fe0ed469b86a713ae1b0c1c386c50ca644e44f984c509a644dc6778f80ac5f1ba436e8624ac5b1f8c3c5405d80ba0462b0ec7170c5556ae02d86150b4a093cad555598e160774aac55eb953e2abc1558aa4823b047c08e918cabd32a9459a83911641577e14b8e22abb71c2c3808bf295b30a9cb1645418aa2150456c4fa7961e0aac5994c5d80663172187c131061d34d61568d349b1f17846c747358b5e3e9a256c67709590cc61988734ab9f19dcaf554098bee5022ab2c5ad1a3950e633f9564a69f170ca1c4d698bbe35a2852ca19269d08b6852822d205d57161189098a92352443665307a60e3cc67988445089a10cc78955afab5e5714222844d1de5571677c8453239556be8f491d3088e3c02a18c60907ba50c4b215529886647222bfc5250afd537e0838408898313d42604961a9be258445b54df8a2258daa6ac5112c71534e11890a6a9234d4c1425475820e0a12a2ec5df08493cc67988435088e4892798cf1d085e3cc2a18c02526ad438686d90e0a85302a41bb8135032d2f6e56a854717b5388e0338e22a83f070429c53c78082010c7a94ecd9dce08c47664b39891a2ce29e2c2a305622e12870d02922ce08c48504b7d85462df2800c0d3021938ae7159001049208bc87053c38b7a0882704ce09150a4e162808a8c9c131434602461d8e164f1430e4c019c1230029bfca31269b289c1558a2096932d24519850514592d262888b48906720cc48853158a0e2d1a6c7c5bd1b1d4886a7e90b79c8a09248184a95a7b620ce4198a949c5738ac70e82311d29402e75c8f45033640b2800d08f047a4022716c1f904fd382611a95db286134a65848b2d05562cfa476c8b10a0e2572446c88d0a0e23b211cc2391a52387c704823b1c1d34a66948247045a38b2694cd291ccd08e68008251047209148055001a0023ffc11e9052a003092411790b29d0f3a1c21784451d153e9e2d585a7212538a62d485ad0b5e48d2713c42f21a9388e2de82229ba3422421c907a9acb10e48134d298462389a26dc04b09b64eaa600cc1b1c8630047054c1b98364dfc7fe4c1b849208bc8524c0f9c86091c7054c0782ea3e32600c2490462388a5facbf51cea38441188e2897eb2fd482e823d20012fd61178249216d2f361538a3a8c0318049809654979711c498a4bc58c925aaa5dec03f1bf12be6219844522812bde2418d0a94ff51742888a7e8d2b1234342432b86561a520dfc1870a8e06fa46bc8d70a8e259a488c70d07790cae195834312212a5e33482fc952b1c3430e461ba786186a53fc50b14d529be0ba8fa694c3301c2838a86949714442859638821f06e40e4810e94330f6c1ec840c942f09ac05e82808d7b1a6c0c286bc942709a41cf827e84fb02c413e46bdabbe1af24a2c3df00320f64015884b829613aa409c7db0ffd1ec667987b128391d66a5c85628d2f063cb374695acd622e2345c5530ae115fe2ef846b084915be37a86f30bc209e4b0380a503a5074662481af06cd05c66b282b52d4505be0f3868a81a34d34910884b08aa11449124089a70a4d72006c00d01120e8454a408982e2003440980890c4e11fc0b7856f2d1a07440ec857f01a206141c687070d1702e42aa93c68adf5aa44b796c512f105be409862708fe17f4376856f0d1614440b7419f830a02e40cf416f83be5b0ca488141017215540b7831d251a0cd45de8185071a49a40b986cf28ea1d4a0b7c555017205040ef96c5177a06141c6961502e605bc3ac456f9026189c23f80892d5214442b7468b801a05c42bfc39f050915be4cd96c513cd074650882a91415034652c82a914710036068881302e215bc2bf894503a2123c38081e70bfa18340068a131416031c2fe8a130be21bb4282850b142e2854a6f857118421ff41f587dd29c2342c50c400d8e02079c37082290dd217c4376855719e61ff43ee8d29292629bc0638c2108ca104c006831d064a0f1c987839b036e06e45308a4b062e4bcc29e400d87a6155c1cc8cf30ffe20a49ae86970d2a1b54ae787010a0a1a2c2da85a5199a20543908767001a0fca537ca5b13ef0e6c14241d1902617f4044848f143a291c53e938303a125162bf81e710262a74524848f018a1c1c2fe8a7f0be21bb4282850b15222a24a6f8c210ae20fac3fe94e10fba342c54b457f902617f4044896f12e626144c3897b0e0e033424086e10dd217c46798d2929261ff44bb89810fba0e6c0ca8465078e) (ReplayFast.packedGroup 6 0x1e9c130838d06d11e1e3c4897d092628ac2e48705147e4c14a6a8787106219fc0b58c510fc64c7c1f585d714ed3cfe38d83c683a31ad479f41afa4e20d1c52781af070a0e841cd8a8903a229720d7c683142a1c1ca598a5d277606bc1cc8a890e2a1e244be8a3f018a28540ec80b9091e15543778571150a200c94f952b01f106bea598a5d0e0e49c41a38a4f063a28543c4897d03b205bc2478555035e05fc0c385711506200435887a32bf9554e3538740aa57003431254b38e0e1e244be8a15030a52b61c6816f891e05ba9e8ca15030a1e244be849302dd49c679f8cfb87425a62625c48f2a151e2650a81eb109e2a246258789078a33ec1c294b315091e263c4884f15124f445438a15068e293c1cc81d114ba0e6c938945715091e263c492ff15091e265158789147e4f4454385c9054e1e2451f85f5109e2a246258a15091a55623c4d3d1150e213c54486fd18961e2413081eb142a0eb445188a501a6366c95c93bb0be21bcc52e839903a254ac5278667042e2a049648c51026650149748405267d4f46a56950314561c643c4826103d628546258399266e0e6c1e6930f14ba293c18e81850d360b041b387ab0f4e1e8c4209553150a4f4451f820105fa1b4435d55538dfe5882a72c06705391e26427878903d60f3432e47898f1252b64278a888f1307ac50a8789150a52b41c283910796297438c9270a95b1e2454294e518961bfcaa98719266e0e6ca5655538f122a14a728c4b0dfe49c4a56d62114b949c65438a1524e21ff4a56527187364eec51f85f503d60f2c52786690dfe1ad41d4880b0d322a0c2b29270a9cb285442388052959312e2ad8a148f5b01642d38c4a8f131c6c6df831d28ae0e145278a1507362974a0e81d105821eac3d68a870f461e24a818a2b2aa628fca72847f2a15554e10082fb05fa06cc36c8292a9cb17fc41752df8b0a1644330461b8926186c99c4f3f8d0619726e7c6832aa5370e1c781d09b73155450a4dad8566080406285f5107e504407d47878a2225f45278a2b147e124c3c34d9f869219d43484d918896112478e4d8d9b1a111c229925e9b1b48d4226922886331bb471183189b1756a40e94d85888a33fa6bfc5af0b5247426b9c4f503a535ae223845321110d061a094e49a7f497c21a9254986307e46184d2da5921e0268dcc51269e50e2683c71706961a42662c3b102c6566c642c675062d31ae9c8862496bb54d469f8d1b18d6341c6c883af0dea1b941d883b31b1a189430a8b6705822d72635cd91075e0ecc6488d85190a11046354c8584f654d46b98c851989341e04b82891a0d33fe1f0884d088e110c79f4cdba57a011c0a84ca5ac021354264922e900f201c66d4c7b864626ca626c0ed2b55201e08c85a92dce201c6268db90c3234b2626d6e70232329463d8d8b0ad6101c24e8c4d01c635fc96e4ca59ad61834b738119100f31ec6c5809b0b9e205440f87210ee207f467c8001007e313465284032ae2367c4038dc298f731ec3068dad189a16bc08c96e70136098e1318cf898f736b46268d7f0b5e010c63d856b19fe36e424e80e31a5a090496f4cff8ace15ac2178cfe9b5b16bc0218c7b0ace15ac08c96e7013607f43b587250b9e183468793231b7210bc6d64d0f8ad6041c24e4cffa64636b263dd6e719fe313463d8d0f1b16100c6cf8dcf2aca1dac39281191a26101c6dc4d6b8b520462687cc7b08a6373a67fcc7b1a5a09040768cff1b3e559c08c4cff848235fc01d85690ad64e7c67f8d6b1b5a55ac68782890ae935ae6b58435080236e26bfc5690ad6016402d8d7eadd313bcaa556e78232090c69656e5891a5a32b71c04d018115d604a8574adc3063c09d4575adc215d42b98207840e0992b70c1fd1aa21da42bc96df8efa0992b6ec5a9049233e4a1f8cd89aa335440fe45318a6214ac27541d1864a0b0434d86fd03a221042a986ba9aa700fc6a956db8e3618920e8c79f0f4e0742b6cc39d26cd5b5e0dc930eadab19cc27b56d38caa19342d056c18766181c37c46598c7a137432c4f3188fe10440228f308327064cb6056a3808a5a8ab68c6732d9f1c6434856cd8b2e1982a3dd47b0d755b2e0f583c4ad9306ec67d56c7832a1ac41bf41a9866a06a2a9dc4092a76103ab61c58d0b3e1962b5fc3f52d7d5b060c7802cab13004cac444238956573ca7084f90dce19ec0e0929d0b42108c29e56bf89f213dc0e486ed08f55af6352853ca80f0654a0346a98d521ab42d056bb81aa11ea1f7cc9b07dd5ae63898628ad6f013405180c09037070427d47f18fe2206aacbc7212b2d5aae08288a8ad47028c016569d814200b2b4dc09d01461dea0c4c12f005902663be809904ce062438f56998e2a0f1a649c5af19255a4e3b48cf8ad231f54b47c77119f15a36385857093ff03344ff55b183d256c2b45c64b0ca21f1ab3ec3b10cea1be2b3dc6650dda0c040ff829e9b3b02b46ce566f8cf613f2a8ec64305a951e60c2941d28f25472b35cff91faa10dc7f3564fa2e645742208ee48c83191432086f881af035c95c5641ab1a090c3b687930571318e63182b8a5274a4c35d463b8d365074949935c8c7318ec31c86f886cb0c7c16087c10f6e0d92b16c6710cde16820c1c1e50305571633f94a08307060c07d4911856a2442614c7191b7d2c3635286a10dce194c32895bb07f6))))) (q (q (q (ReplayFast.packedGroup 6 0x10043e780b380b613bc3b285810af60fcc3ea874d0e76003c0a480b300f51f3e27191988ecb05d408f803900b613bc2538d4d0fdd12a68d484071ca50fbe1f780151b710fbe25487cf089a0fbc81e81750e9646aa1f7c4a90eca1fa41f787cf0802383482182ef23061b2c723c5b10cc1383601c81750e9640e481f805b09de552c08f87d51a9b1d3439d8149017201ea3b2c7e907de1f3c226844126ca4a2c27687648fd30fbc3e7844d08aa35348d7936509da1fa26a6d1a90fd213bc200919889530fbc3e78039089a110422a8175099212a49b284ed0fd24a2c3b2d19f207610048d1876523291fa68d49041080246cc8cc8765ad22552a254c44d207e469c20091b1232e33e412487650edd0fbe3e7844d088211542cb858907d2004c1f784c9095210046a6842b0fd246cc29291b09a9b18f48d047e98b2e10a422e863d207e465c317d6911a9912a68d4919f18ae469a1f7c58907d2004c2cb862f0f9e113422084550fd246ac20091b32346466c62b84290856016c8d8845d0a2a047c27783ef09511fa63e781750b120fa400985970c5e113422084550e96410481d903d0856100428a90390fd2315c81f47e9823e12a464d96e88e97169401c8cf904921dbc637874b0e7202e403f800b02911f3e226844108aa4c149c18e0d1ca6393c72684011caa392c2da85b12272004c00a92ad1ca2047c2778e470c5e165c25384290fd211743e783ec9c8f115472982ef1ba6391a9c1c44d08aa4e0a982d3052707101c024913923514c167298e4d227200542648e51255b18f4945c525097d33d6105829e8e8f4f6407b433182b21d1c1984cef87321b020d2c185072206924f7c9ef25992b262c396cc950f0924ab34a6594ca26c415a8b3494cb0ac415989e8916f138caf64841851231923dbcad32b962b221b2c7d716b90d8e144958285fb149467741ad87420f2a0b9c7b706c61edc0d68365153205cca2a8a7327e6299406992b9053e0ac4519826105f91ede1b28a99130a0ad453993bb143a29949c18185071a15549e9436382e6213c0d680d3053e05cc1b28a99108228cc1058a55070a4ae41308a730e1a4fcc532928d143a0b04a9081850f6e0d8a420c2b1074229ca417c05d0c711b562b4944886cb50b40b9c1ad153a05cc5398365130a0abc5198a1d0aae0e5c36a80df14fa12249e893fb2b611b562ab81ad25724fc4130947914c90d9650e8a9d02e629cc1cb8557035a034c95c82610e024fcc9e88a65283a1ebc3d3875b1082017c226951e82e70d944c286d5153a06b406992b904c207ac9f98a65071e28742ab8cf3283a061423f87af02261d6c05881728dab28743fe87a7035a0d944c280d32572098454e941d277629921b2ca9d0e024eec532869b06ca1ffc4148a1d0aae50621b2c1ad143a2a742ab8cf3267211fc4178a9884fb0ad42458a94835b06b454e83650aa609f21b2c1ad153a1b542ff8a990c1229f4243838506ca29cc1cd8a652a16287213ec5ff1532182453e84870e1622dc2b8880310124a7c3df8a8704fa29ca543c1ad153a1b5467a8a1c84fb06b454e86d50bfe2a643048a7d090e1b8499b8a1d130a4f4413e9504916f077450e41ad916e28720c5c4150d3e062c68187050fee06b43f08464916f077436a85ff1532182453e84870e1615542b888090f7e22dc539839327b522de2ff8a990c1229f424381dd0e1615542b887ff0eaa22e445b93bb14ca546c3bb8a868dab4ab454e86d525154ab62ff8a990c1229f42438a1d255a261415a8a73277650da956ca1d0bfe2a643048a7d090e4ab45199305286f542c53252ad8bfe2a643048a7d090e28749e88d9b19e620243df87ff10520774385820b286e29949dd92ad14e550de2ab869b28330e4435d53d184c209a43d88a64a51728743048a7d0bfe2a64243870b03ba15c43fe88090f4e1efc9458985056a29cc9dd8a65030a0e349c193d2a51717fc54c86ed109e29cc15883932c4e4a34519831d0416506418a826104d20afc532818506c50d963048a7d0bfe2a6424385f103d24f3c54a85ff153217b41b28a9c8dab0d942a98a9c86cb22e445b951b150e154450e42fd83fe082c52a82c1070e07a4387928b06ca0ee436a87b90f460bf2982d3bb14e60ac41578a99277e2612956c3b5251a54b2938c16b0cfe4b3418d820b06b112ce0c784b30a6d44e62718db98b620fa20c4c78d153103f6023818881ef03dc0d680fc93af1204ab74831818e275a3c4c543082a1c162b894650a450da621c92ac835f0da45428831145606bc5438a150f1225f40ec88a3114a02e424785550e0a36e454485650e0233cc4018399227248440b7929f049e06c407a4db98e32192c3288c6a906306bc54387190f1225f41a683c7091e1c123c3c6d506cd0da650a878912fa076424987051b720da4b4680b1286e28fc9dd8a5d142a0e3438593d08e0b28541d0839b1512542c52e43698f1225f42498a1503b236e4b4686ef0ffe28fc3aa93bb14ba06141c68172835f1e244be81d115121c541b48a85035e11fc24492c714ed06be50a81d115121c541b48a850aaa1c1c0d78a2b0f1225f40ec857110064a7c38293a3147d1c1650a878912fa076415280c5017203e21b4c1af145628543c4897d03b21c142e482b309261e1c9dd8a5d030a155428d95590ae229dc36b87fd0302) (q (ReplayFast.packedGroup 6 0x173c40a877d254e32742019010993b0a242ed8bfd00120992632c403080a419403483db2d4635f259bc403200515e648286150b4a3234202840300d20f6c59b8c6503fa1da43b6876b0fce209439285d50b9e1a0c2bc85b70bde42fc21984490d6a42f486196a301461f3c2cd81fb2d8610ac86090a90986145465d4c65807e0f6c0348403080a32344828b3718ca32747e64c65807e0f6c0348403080a32344828b37008a31940a58f62993b01140a54c65880616dc64f8815254e0014219828918ca07e496a952698cb011403483db2d4600b405090fa966f169459b958d03fa3b3c78a802f0b6e327c40a92a7000a10cc1448f1318ca3b5259bc6150b4a1dac39285cf0b6e2cdc85f4905880a100c6a0840319b638a4646840500d20f6c0228d4d005a327462781f90c4e48a491a89050c2e57cc0c08d6790fa12144a74c9d83f2189c6b3829b2be6327491492350c2e123c43e4c9d8b3e1634a188c9c9acf130c2cf8905193a359c22284d502a63fb26b3c4c3098e1344932928b24cd24160fc86272452431491a90ff0c2e0a244824d4d814632746a69228993b32745e2842f24a9327664e925e9a9b2f1491a4d419b1a3d04696cd8d1a5a3cda5e2c445178931ee63d8ca69a7b260c191833d066a273450189e50cea5b3a696cd8d088a3c6a66dc405080641ac843844521253236202840321b61e142228c4c98cb07e4056802c989b313411b824320193136849822b21c929ae535835506b202ec0f588a907fd2f162199222966f11347674a6b81d60ffc45481eb069e27fe33a831a90834f145b782a717b920ee41d82a50546277a41dcb6f055e26ea413c6970ac51fa602292bd020a02423eacf5905ca410a3c2c785200608dc8354785848608ac86247758eea090c11590d28eeb420411b9004812b165c04a4763846e3b2239ec83b0ec61cf23b2c1bb053d1d8e15282a313c91cf64e082af16e91cae28889d68b07035406784288aff13047ff823720a5130612190b2895317fc00644a1850a1266050827e88430a1c9a743d784ee4ae2198c1af14d50a2e210877a83e717f4b3b41798ce61a42091d3c10dda5872090c0d3053d047606a85fd09321dea075c67309f503960ee85470ae102ee33f95d4813314945e2409584da4b1203ec38f05825264a7f9482806303ac41380e508a640dc8898095045255943b7873d0e721da43be85ad01ca114c04c8e49006211348c58441231211540768d4300fa05d40bc800900b602ec8c3954d232243cc30a85db19da529c2f740eb88a6039404a822901d5026604a822908a61134072918b080a461c8c885b50132207c075c7712aca40da04cc5a50452173c30a9112812b15fc229844d01ca462c5ae8d41088246248c880951c9210148c385b501d64634277811d03e6029c09183f307da002c22e84250a2a02643f784a50986132466d8f9681330394229844d231602547248405230e46442da80eb231a13bc09183ed01321e143b881210951048e0728453024507ce0728453089a462c04a8e49080a461c8c885b501d64634277844123120474214845d07da048e88987d50ee2039422991910243563481b411d81ca114c04a8e49232211048c4858f0bce43cc04c90a927ca0a1c632877d0ed240dcac691128133114c0728099232103ae22980e5089a462c2bf8b5d1a8211548c784412312149409381330f9d02663f49112812b15fc229844d01ca462c5ae8d4108aa463c220918900ee02548c68525024e04cc2068469084e109405585970982074a04ac45301ca46443b280e508a60f5c24f8031232234f4226918b08aa463c22091892a9a11a4879881903e602542ed90a9047a016409183310efa026438f8c65023a0484250828d05163e5c2739037166e4b74075875e86631da467c90368247016411e85b70bb602540f983d70062169405a92cf0b061d8c399881505161dd4395807d00fe1744670812301d60cc240ccd2d273d02ce26480b28aff0394229844d231611048c480b10afe12543a5d2c1050115fe0728453222646443f490a90c2a169422a918f089a462c0ea8441231215fc1148841080a553472490f301da20642ea940f0986139c81b8f9702ea1d2a40cc5db012a00c440a881d10321df439c873d104a33b404080bb0bde05d4a534841845246448c38ccd103e40dc3b8958c8fd3039422986150b4a11348c58455231e11048c482370b6e173c40a877d0e42210487980ad2a9a1fa48c3457f83724e842bf84050216461c4ff8525231a13e427789fb01722bd24ffc581002602422bfd1912226392420693ad01da093caa68469273e4d3c4d692c90afe4f5a3f4d2e507e213bc22e8d6723191f3e26c92ac8ecb461c2bd91128e9b1f342e845818856057c6d0457b80623132254c44108a603948c4844d08ba27fc9608c6521e50fbe2f185270855057e6ce8181084d049e053846d084d03961f7844d09520fbc22080e50fae3e6a072c4070af60fbc3eb8fa31be603947cf96e92d223d1a072c57b00b600c41f784551f4232341e9849f0a4a36747a38f7103de02542ed8a872d265a4438f80eb01ca0264aa5815f024e1d822bdc3ef0af610043eb8f988af711341f784a98fae3e721f7c3ef09c60fbc226845523521374254857b235d02ce0ba811f07ae00e4059457b82ea047c1eb84c30072) (ReplayFast.packedGroup 6 0x34f41058e29250e5402714c18f07864a3269ec08f031e0f0c202862720292416136827e851724141919004831f063c145472ba4ca111492b43d78986053a145c3d70b860f0c6b984050c4e0f6c9a7828b008a011c045828104da5b4c69e872b1b424a5c11f92869b43260c1578a708e57189c395850d1ca934f63138479291e1cae81c928688f325c451382b514610a2e1eb934f267601a404893d701a607fc02e87810cea170c6b9840507b60a2c395802d059e4a6c32a8473270211e21ebc005002a095c64683c308061cd4202862700d236841eb809101a634f21ebc1c9000a005412b8c8d0786101403484730c4e024406983d69b4335cc0028257191a4cec1e184050c4e1cac14f937f0a0e36846cfc4af166d35ce0fb802900091cae99d818f051635cc2e1872a9ae74cec0c783c308061cd42028627191a0a7c69ed37f291e143494b8c4f1a992cde0b280ea8e5701a4998933b268e0f0c9a787812cfa1c449f8872b166e01141d18284966f0f0c1d180c105091cae99d93472cfa1c4403483db011600b466283a3020a0a12337c6910e2219821ebcda10a0e4dfa145c06907b6004c01180051aae4d3a13bc63d097d063e99d9347078610141ed808f28e6095c0f681ff2a0e170c02e818f2da60f5c145939f0cde09dc95c85e9299202aca734277aa0e02a413b872b03a519be05280a70bd10f5e12b85c328e60f6c0c796d30786023c0468405080601a4016865303fe0174a8381ed26764d1c1eb92bd198a04cca6484eb2572179c41343d783920f5c9cf84738ce6598a1ebc62707ea037c801418f84ae51cc047808d0786100c202862700d20f6c0c781c907ae00b40608b3707ea11cc3374b37a73e19cc27d84b7084e4c1a1ebc25707ae03649cf418f84ae07fc02e81ed28e64cec9a38b371a7a170ca8383db005a331409994c92572057c2f3818f0a7230742b24b3784ae4cec3bd939f07ae030498343d783da095c1eb8b369a7b028c6964b3787b651cc12b85c3183a15940ff805d2a0e4d1c1fa933b166e4c1c21280ab014e35cc29c43d783fe01740f683d70d221b84145939f166e4c1c696c0ad05010a2e06c828a87af170c37686750ce6532499383d68e6b38a439a906d0b4a41aa60ec64b0ca2168259bd507184658fc395c16b299119be95d900287871014201806907b62cdc1e1808d28e6095c2e193310e5653dc38c81bb078e367c34894c90dda19cc3378479257202b42f39381005a5b4c3288c1d029e189c06085652b5e35046c286191a7a03c475382ed1d7930760dc81b7029e0e6c13d82d5027612e4292884c8e570f0c0468229166e1014201807719f634b439590410e6a33ec31394772a02130c1fa8c1d189e413c3449086983b280c54c8c1d17fe031c859828507363dc2859c7011532077c05885532541410631391cb20ca48a4714868914062a6460e85d503be207c3b8958d2bb22bf2395c403080a2cdc1e18229011a34b4313950107ea1caca684d2d8c4e4a5c7148d4d008607f43b787c907c6130c26884c7251213541fa935109b6534428789d689b7410430a8d2d24b6136c92b5041a75649626a6cd4d0c324d826a6d2290c2e48d21e1cb3700d20f0c6a6503f8926542a1e1c7810786319638c8d9e87871e0459b84050c4e01a41e1867f012240fca8043c380d2170c9988781166e0eb41e183c7261e06e418b8091002a011414095df06d62fda1e1c781166e10143138c65207e0f0c0b5950087872cdc6328045207e0a043c0831720820f0c1425041878a1e04202862706d64bcc9649500a07f011c202903ba52e40fc9434b37880a0eb41ed808b011e07ac6df86df0dc21b8c38c903b03ee4d3c3c080d3267e4f5c611959d166d40ee04784050c4e3234002903b252e4a1c5a4816509f604bc81fc2ed26a140ee0478579a88e15e281cc17726a140569b596ad194d40469b58ca70a1e1e3a802c31f14e1400e653850717153dc62888afd179e5344a858c1c96bf0c8c5af4f1da26e3c7415982b113cd3c7650182af17e13b563c0829e9cab27d472a8b3e9d9f52149604e55855e2f72729c2b3056a2cb2726cab10a222822706d277241936865a38b0b05562cba6c6cb0f055a26ba6bec6730cfe0d526a6c005195300540484c6580d202425d1c02900460054a01490594a60cd45d14579811e28c2002c57918ca11144828c650c3215e42d38c8d00d20f6c654900d0b6e173c40a881d254e1f242238ecb166e406c1448005085e110c1f190832122131cb5180a3211a166c62b4ca9920a31942bc85a7191a010c65483e3085e110c26184c71a9a16dc6b88c9e9a9b435487192ad21bd319648285790b4e32342028d4d2112010ca0985a718ca0f8c02284c309aa05347f74d4d8b4e323420284030c2a353480385b70b9e20543be92a7193a405459b8d789a9b18542d3804303fa10e4227876f0ed61f2439283e30b9e130c26385b721ae434495690d899ff16fc33983fe98cb169c79c803d08760f8c9268cff0986131c95692588af3241420284030af2431c91585b718ca440459b8f1d20da336e64f943f2b19319648284030af2431c2db840524563234144906d1c52327c40a881f254e1dc400281fc966f07e403483db008a5a722bcc579080a100c59b81f920ca319465dc43320c52cde64689050c2a15e459b85a50b6e))) (q (ReplayFast.packedGroup 6 0x1444283903912b219cc4aa50398a0e57fc4aa501981be4ada0aacdb125e604d40aa500786920f1a802c3490cea0c5c0dc83cc8c8b16142c88c6a8973191425c4fa7891a17b430e4f718f025212798c71b06b1360e6c1949a9e271a9432984be9d6f005400981969b671be429686408eb31d642b24da183d60f32320c641097d35e65518ab31b862a826b9cfa716a5354e2a185550a9a2baa6a0c453087636ca65dc55703ba4f8a2bfc57f1d8200f4831457f8076010c78944c18bca0dcc13c4233898208cc2bf4ca9846e4062646c7850eea10ec3b1cc8d04561d8a646ced304863ada629c8f111be0aac4734b15866a0c8c58a4c4f87b60fec62980ea986714445124c21961e14445104c178a222ff651082ad12e11d963b283ca97d316bc6274bd58cfe51f25d1d447146111e623c82b3056225e2535c63d0cc127b650282af17e5273615889de831f142c0c74835ab9a051c50d48199b4228c23a7ca750a0e2fa21e1c7110d21063e51585111681001603483db1ae60f0c002808b031e2e8a2bcd2bb1031063e011874f000a023c1e1818f080a15e42e19325265620d4b70881902be4aea41ac579031e170c034933107860014069808f076635cc1ed813303d604141ac87e927ae4fc4142826d13991fa614b82808af315e41e1800501a6023c202862700d23234a42829f0dda59dc0b284fb095e523a3a7c3c3000a034c04783b3031e35cc034874f025e04b4094812b0fd20a7c2dd8a6a8fd3023c1d9840507b6170c40c92bb03025aac2f3933f06b25b4c0a7474f800a022c0a545798af20f5c2bc8069080a100c39a83c3000a023c94b8d4d01a60ecc6278243023235043f492d48af3100c2029297000a023c0c7857926a23234121932505ce03f693a91aa800b03f424680048a63123c4f6400580d2001411480fd080614c479880908a6332341148d7300d20f6c298939f10324b0414096a3096e4c8a298cc8d0b86063cad180fd080a189c1fa848f13f614c42838da08a630d244c18509298d001607e818f080a189c0028253091e26b2002c3c30806101429880048e571cac836842f21051cae2228cba8a63008c26d8d4b260d136ea429643208111ce26a8ffa81fb0f0c143818f1ae6100c39a84050a6208a40468253000a136c07e872b0e9e48a42398fec8e9f1d3c85f8fcd0b6e354a3a7c043189e07f43b587250b9e13542db8f688e573d4c8039065210e135402085b7276e0f8a07ec023080a100c03483db01fa1cd439590891a9635e2395c72b102a207c953877103fa000402190bf17fa48a2395c72b217e3c3c914472b989e131c3958f0f21ad136e39a92971a9a15e462784c309a2131c26d453180d232a43a783c3031e35cc201840500d20f6c00281ff0b8620d4048938b002600bc14282810a6209b41df8bd51a821a0c3138c17252e3d4c83284d52da6395260bc735048615e40fe943f0ba92f5614283bf06b12ece2c38c328a634e2cad1830d26560ecc142828104da09a414a95df03a62ecc1a483a10782065c37c85310cb92ece1428359139b30741d1474f80d24eba2bcc735252e35349a8847389aa313a1e1c40508e64a5c2018d4d031e0f0c0028023002a32346b9873500d20f6c62784c3098e1354268935101fa136c30c872a88e71014313818f078632343a78a31262a063c1e18c8d080a189c3a78579000a05944e68b5308e6523a4e6c68306a91d3e0c784050c4e100c1f58077011e27343a78a8d148a329c4c183f5018a0d3453d8a990bee12240f3870708ce30843f2853f0e8a03d4058884c8e9f063c5ea834d080a189c04789cd0af20c7403b81e307d63dc42888b951766305c0ac83f5028205f45ff94d10e9e1f74a044f718a222bf25eac4050c4e023c4e6818f078600145ea8b8a9c5326641548ab897ab0594288850d26d611cc3c749cd811e063c202862709da27341a69002939b13b420286272a0115e60c783c3000a101431385bf0af2023c1a3834b202915e60c783c3000a323420286270af116fe05d8139259115e651881630af204e496493148af30c6c05d867529290f0e129934e831f101431383c3031e15e404796950af2095c105818f07864a342df8579011e10142018d4b2b5d16fe1ed80690af202346b9802d04ae082c20284a104d60e1414096a30b7e38a494345bf8af2095c0ff808f0b7e0fd40c783c3080a189c201900529da2f547b889cd13064a0c4f24bd594f62ea49418bd4a00b2ffc0c48a031ee312148e591e91a7b10e48ee45798b7e0fd42bc88190f024b3409c934f00d24bcc69e8269275e0a0269ecd7300d20f6c0458ba3942e00b22bcc5bf031e0f0c2028069191a0014a1c80150122189c5d292870af116fe0c783c31ae6101403483db0b7e1bb4b3b8609001a4d3c6468005002a008c81c45bf831e0f0c6b9840500d20f6c69e8c8d000a095c00a80231ee242cc80283b128162e8c0b185bf059604d41ff94852d5652a2859cf711a7a095c64683c3080a189c4cf948520834b0414d4f719a7a0014011801504ae32340c783c31ae61014313806907b63dc41ff85bf2073502c802c627174a4a1ca4a4f71a90a1dec06a899e9a7b34f420184051ee2401481c9055209211148275039848647448f3844523dd4016202840329ea093411f906b088a421a7b8c18f169134f60c784050c4e) (q (ReplayFast.packedGroup 6 0x3aa248ac3db07ba3f5c17691d491fb0f641ed91c705da3f22465c3d907ba0f7c27788fd11960f641ee83df05da3abc7e7843b1fc124361ec83db07ba4184837843b1d7d232e465906691fb0f641ee83df23be3bec21d91cc919b16742c586cb0cb6141c46648d987b60f7c7cf84ef1f3123361c2853f0b3a00ac1ee83df119a0b64329940712ca256c469814103ae1c04af148cd91a600ac00c814102963e4c19a8323036a319448c48cb9d8a10ec83e48c5898616742c58dd2913f071c37c487189ce21c2195c3c90655221638c933690ff4b2c29a487b82ba124ca104871805600640a64575807615d2436c719078d21a66b081fc90cb1b2c275485f8cea341a3bbd2d107c508262dc8208845b08cc11641b58eee06d40d0c3db07ba06820dac865127e06d44a4885f038236ec2ae893907b60f7c28090d290cb58cc499814311fa150c20a8d0b0fbe1f743fa87fd119a1ebe98486cf01c91dde0da894910ca36ec49f87af0162050c3bb894311fa21b42a186ee90cb1ebc0588777128621b40a188fd0a7e1bba3d7c777128621b40a188fd208214fc377886d017223323bbc7770f5d217e1ee83df2d791dde436877703ce25b429f90d7028623f442f893f1a1610543ef87dd0fea1ff42b886cf21b1217e0a180270b320f741ef8811a80e4f9a3d7c933092a1d5a3bbc47f092612244a18757126506d60da88cc8eaf0f6c1ee9062890b0f641ed8408836b0f6c2428757036a33ac4a1475783ba1c042ad814311fa0f741ef89332c6615c43fe87ff0fba1d544148d0b288a24fca038927034a1104862448583ba1c042ad86b5004e0f6400c83dd07be21b4060848f01a215c42b187ff280e1d544a38926836b050c47e83db07ba34d443681a1892e59520a1c1a1028606d48608933090a1d5c24393bf12851d5e0a181a1036a23341ef83dd090a501c49f9493129112160a181a1036a249c4a488cd218258cca8541b5836a07ac1e5859d0b161c6432d41b5803200ac0a593bb03d6034c1d9859d0042162c1ec859307be0e1489b94f7079a08949cd8d9b053e09ec37686f3267e11fcaff816d0cc2074c275817f0a7e06d4445850711a506d649781b5117a542c44b41b583ae52bc3aa87ff2d1906860a1884f218224cc24088cd0aaa284c493818503ba0f641ee81b525b64c1c4a180b10be61c2cb72818b0ffe24fc3aa8dbb0aba24e40d0889e836b43044998481119a15540a18a13124e077424d89430be61c2cb7287ff0eaa062c49f8dbb0aba1ddc49c4143828625b40da848505e600842c987af044a1d5c46247af8f5e0d3443247af90221ebc46c853f267220043d1885f29ee219646d85111115217e0dd888b02b20c8c288967b2d9e236a3d7c5ff11161444a9188da8eaf4dec6004485836a050c242896c8ea74a7c401857089ff0c3411244859116204427f84850ea64dec46d87570692232a3abc0190056052c4628079067237d470782ef0d963962242c3db07be232c65184848ea7205c46544ff8b3a162c01593bb05b21ebc46544858a12234a16dc511124106d60a1896d102214fc860859d00560f6c1ef81d910be4eec0da82db05b212144328915121a031c1c78141074e061434d81a30ea61d6c397884702ae056c9ae8919124219cc27f44858b3a162c3d7892285b706d49dd88110056167417982db0eae1214498475782b2076429f839902820c8c3ab80b9034d1d5e3ab875102fa01dc50c41b5902243040da80c7114106d69dd8811036a2254432c59d0056162c16c87afa00a196a0dad3bb036a061444b41b5a7760ea40ec88bd112e21940da87af058233da432c59d0b1616642c983db07be055c0b084f9114d217e0a187152746009c00c80c121820f641ee849d260d2046408907f10fd204642f81dd218221c429f85f30e16121c2b887ff100a1d5444288830e320f6c1ef93bb10d2216c1d3818510f620443329187200e0f2c43281b90cda13fc43b5187870a52ba442c70b0a7e217c0ee90c110e2121c2b888050be60f6c1ef93bb10d20e9c43d88110cd2199c4328ca310ed21ee1ee83df0d261a6c34f888510f61c541d095e10a7944de2ce858b0cb543ce21c924892db009c00c80c1208124be4b6950b125d437e283888a9b770f741ef8dbaa0ff1c6c9d14485858223740158019117a052c0ac8141064658547be440b8e2a0e74af093668287050c2ff840a828721b48608933090a0f741ef81e720fe14fc86f893f280e249c0a189490e0215c43ff8755119a251e05c81a4927b1c5c9d1414387be0f7486f893f280e249c2b3907f0a7e21b48608933090a102c1d987130d4a157446686f9127202e40c2893d128e1c1c9348143113d24f6339850112791ae635c87fea1bf4304499907f0a7e21b40f384850816031c879857121be1ff2879c6fb2745437e8608933082a1f743f984650dae436698488cca1af009c00c80c0a0ff21b42058027003203048608933090a183414383d907ba50f486b893f0a86105479692512c8241fa86bc3dd07be501ca458535124e23340e186a5277a252413087b08ab3051c2ac440b92864304499849d0e1621b40f3848b018e0f641ed88cd0aaa02e420592a0a1a713e449e50c58722547a861c0b92545430630483db07ba037c23e50b38ce657fa831c5fd08e941061ec83dd01a140e615593ce92b3) (ReplayFast.packedGroup 6 0xe6c9c9837b036e070c0e3837d0dba0f24161890b03ee0704373831b11ee231c1cc84f11206152c0f842c3875a005c31641f190ae167c0fd858d004a07dc00b8fc31f2a3d2c7b083ef0cb644e416282c31f7a0d347dc84170832237c02185af03e113c60ca84f08d7f1afc26384c91f511afe7d884d523991aee36086cf0d7d167605193f68b3316dc2d482310ba1164e2d785a7205d15fe020857e8b1719c42e2457fa52a0f8a278c1fb03f21ac41c1448583ba155424780b9254111e639e899e87bf14f429b86a50ac90f7676f914108a645821edce551ca627344d343d988f220621e7c00f0c9a19546a743ab83ce124c6a4432b869a33ea181c54d0d090b6e3fc9411107d09f68b9836922b906fe5a2920923fa10dc90941b58e4601fa0c5c5430902062a015c141037d009e38a8dbe8043034c67a401987224e5a007c02b07b200641ef800f0042212c35d40218042009a0d6d5dd0f55068e38a81ac83433fc47e884c92459060e2f9827c828713147e74027801e25141d5400f801e009c1ec801907b6103496c8408823b448489284392259017e3aa805e81931c0c0c1400f8192003a065c28505020e6c13c40c987b20f6c1ef80cb0192047422081431e2d032e1ed83df01961bbc21d8f3b09de3c9a0a1c4ef1e2104761ec83db07ba0f7c24240c988a610e406440cb87b20f6c1ef922f09de486a064c3db07ba0f7c78f84ef1e55008685981a2801f008408e81a107b657fc37683dd07be13e40e4847d03821b9c29e82db0752055c859853f079e0f642af84c3036a075c288896912a2120420a857f001e1fdc3f987e10ffa51142b889090e1e050a007c18703ea4c2428f86d7024a55143af87ef0192032c00741b583ea0f3c1ec83dd117222b4450870703ba061c240841501ca15fc3fe87f30e5e147c06480cb024a1c9caa241a38a1a142c45c41a19116144485988da823b068408e86cb12ca0e142ce858b0b32164c45388d303c61c0429f83dd07be0504af1895b280e24ac0c2869b2a161af4226947a823b0c0c469853f0d0613c40da81a312ca15744ad832b12960e4c08e41a38b3a162c2cc8593072e229c0a094db28c2068a332c397295e5184a6d44f191a61a0c1da866512ca50d427846658a7e15744ad832b0cc913c635a83b511a614fc1ee83df0cca13c43d8892b08c7501c2b143038b3a162c2cc859308c5008618180210eae234a231c46312c51e2603c8dac8eaf008486f46ef87b60f741ef924f09de48f2010c0210a0a0084181859d0b1616642c984638a22229a010c30300420eae0d085010d7506862ce858b0b32164c4aa850d114d0086181853f07ba0f7c0d0802112b6501c2ae892b12ca1a6c67b870107224a4a010c1a100420f6c1ef83ab0dde118c2778ebf05de139c75444639d8a0bbc2738eae8757118c1d54485a43e13bc90b44638332167401583db07ba0f7c24284ef09ce23647a7839305d20b5c16c81b508c63eaa242c4e70332167401583dd07be23647aa839305d20b5c16c81b51f62118ea03834912d10eae1d5843b07b20f6c1ef91f709de47c208ed0c112020f6c1ee846310ee0474b2a895f08fe40e2231d0c112020aa467e93cf12be11fc3ab41a18606118c24281a10a2a569a377c3db07be3c142778f0a83431c3c0ee853f12a206848608883121202e4247942a890b14fc0a186650a0e224445081a110b6121424a85f7116919960a189011296068443b8485092a257c2fbc0b90ddd13c6243848909e2141c42d9457116913c64af945710ed118e28a83030a7e0cac2b143ab87b60f741ef91ff09de4812195c18703ba0cac2ce858b0b32164c453841509020eac44881430e1e15c438287fd0dae1f743f9846309de147a1d5c4150756342c2fb80cd0fbe1d7c3fa84f10a3d0cae283865312c50c0e010853f07b60f741ef8ca32bfe13e485986650dbe1b9c3768157038206e40e4853d08fa0cac16d82ff0f4a0c0c4b4895111b610542408788860714fc18142db87b60f7c8598ca305b62252195c31d06551e2640287b30f5d0c0e28883db07be13e40e483dd2bfe1bb423e81c10dce14f40ab86652166328c27688ad112a22e4450888b090207740c38707082a15c43c488010ffa1b5c3d187dd18920c0c6858463065e5702010c02121661b2c89b4021918a008435dc959114900860158019029600820d1c3dd07be4e640d1892b280e256a178c241045638920d1c1db030e068a010c871063a16742c580270b320f741ef86cb0cb6212401082f1076a050c35d85071022256a35dc3b50286009c2cc83dd07be204445642f1870a06d435d895b1236520c3cf87b50f81008643886cb0b3a162c32d8849063a16642c98021114e22f444a955700fa06d41cd8896804321c4365859d0b16196c17888490042164c4658143036a089c1a6850711a623bc48c890102823d7a465c5150a7e141c4654849863a14fc1a481b50d76232c42495570a0e22f2424c50711591aee1ee83df280e0e8a178c59d0b161b2c32d831d070a14fc01583dd07be0b5c16c8349280e06d435d88dd117a25ac0a0818705e24ecca5746bb8d761a6446a88ad0282580caaa46bb8e0626ac35d888b10921efcaaa48cb8b3a162c2cc8593114e256c4b28699135521c62ce858b0b32164c46688a707b621c4465890d11fa245421d8ef505da)))) (q (q (ReplayFast.packedGroup 6 0x46a484282e71fd520ae05d83fe8e8b079c06282ad0e161f943ee87450ffa20ac07c857108aa52aa2fbc5550bed229e2848c34914b154c9e7407194964a24530406d80e201b2451c70b27b9228605c930c913f154cb72489b83fe01749b740dd81ba00b244bc48d2d892256365863d2af64d9a449c4ab29721574b09467789ee314433b82d68ef316d42e588150e4212041f645d58aa63e9a26fc04f025e137c0a845d38ef208222b9c5d50ae6174a3f6c0330fd922462dd9486911f4ad46e244b5896a18fc09d488b86665b12007c00f1839191600786449107003ca464095801e0252440c00f2da521f600796a28d53003c3544423801e108a43cc00f18d5064e007819290ef003ca0a4875801e2c32439c00f2c5921c6007940a90df003cb45486d801e5162435c00f2c09219e007965a8f8f003c3e34863801e546a430c00f1aad2176007950c90b7003c6a74859801e4d5a42bc00f2809212e00793909093003c999482f801e4c6a377c00f253516860078d588b1b003c94e402d801e00b224dc00f0b4107c63dc87b50f461e9c0f840d7a582057ca2e80d6815f339c057417d83ee08b40fb822903f605f41aa80bb046b167c2c6859b0b2a25820bec01703ee38b400f86cb02c207ec014865302a205f41008235093640b42698917114602ec2838952893707ec118835d85ce44720bec1fb03ee425c7fe82e71eb9007e2cf80290b1a07dc00b865b0cc21a340be801f06ba052c7ae435d83ee3ff40fd82e7212d007e11481f71802005c00f809102c20014153835d09364bfc476449b83ee13dca7084dd09b21024804849b11ad0d760fb82291802005c00f8091000a0584153835d03f6090c85782e71ed50d7627084e909ee102424d88ec82fb05840fc817d04560a24654417d802e00a40a58161040238b4417817d077e0f3411a8141119108d67a282311f1d05f611481f7046a0c74716838503f60d3c1ae80bb0fee1bbc0ab83b70f721d440be81410a0e2342417c31d1c5a07ec0fb8893117602ec1a486ef2aae22ac40cc4f107450c4e0b0828703f607dc2ca81f90626586c0e086e7070508ee04b8cdd047632fa408c67327811fe60e2889e8fef07ec0fb89fe8feb011496c43a5874a314a3f7c097105d1f8623f8d848fbf010c64947bb80ee30423d9c0a12cd90b3e2cf82ce8f5f17fc67a47ab83ca24423d2c70f2bb51e7e007828702c24e723c3c70714bd1af61c886bc8ebf07749ca475787c23a1a300c6012d7506a60f081a88e7b092496e472f83ae5762393c70125dd1b4e24795d68d8316b495743a9875252f2167c679059d08d611a8c1a8cdb0e1cae545518302542228cce9702ea3fe220cd19300623baa1e4c0d50ef50c0e2478302877b079439f929f26421eec41f86d305520ef21d5c70b07550e960b082a3054e25021b0c7bd076d0d7e2cf858d0cb50d760f481e311350be6a5f8570838f0d344364161838e07dc0fc8d9b02c10bde38585f327725412178cf5b05c241120b0c161038e0f24360849c82c3071c0b095f308321cbc24486c110f9058617881c702c207ec0fb81f92be6549414c88610dda1ba406181c303760724a52838305ee53dc42c851111010bde435886710c60d7c0f483a910ba0c7c16081852b6252f42a8854710ea21cca5c887882c3058417881c703f607dc0fc952505321b8437481c303760e0c17b88e311ce0f2c1d088c12a1623d217bc1c702c2549437694a503f207dc14c81bb05ee243ca7b88930a22247a17bc1c705e205840fd95250dd207e40fb829903860e0c17b8925058242b481e889b0a2246ac2d485b70ba24acc6b842f7aa4a07e40fb829903761b841e594f70b3e16341d0865a82c3079c0e383c903ee07e43938161056a0be49ea83612a4a0a6437685f10186529417b891285f3071c3938161056a07ec0fc911906ba43b20b0c1f90e5e1b0417c80c703ce07dc0fc952505321bb42f886e903860724a52891d02c20ca445841618e1e0e943e095b10f7a14fc3f1846708ca0fac20984fd0a7625744b3866d02c21462393c1c70e4e07ec0fb81f92a4a4bec14c86e92c6224b2397c3c903ee07e497d894e8e4f079c1e482b506be4f3c9ea8361125213c44a68547119d0d863de87e30e860ad498185d700ee0fac207435f83f20be61c2827e85ef0ea40fd81f703f20ad438681e5223243b4850835f06c20bdc17c93588d8307dc0fc92fa85e3071c0fb81f925f6071c1e495f305e210646b342f183f6071ca9286e903f207dc14c81c307061bb4a5295f30452005c9d493170d820acc433886305820bc481e46c183f621f4496891d0d8222c2391c18502dd1bbe44d850712751b0616080791c9d10660e383c909261062332d03d209e0b847a94419890e21ba20bc59f0b1a19820c1c1e503050f2606f86091861071e7168665118e071c47d870f082e242c20c88f92ca6061405883c92c91105e35a890b118e071c1d1841709e2240a332c555118d152eb419652883307ec0fc839f2725105e0e388fb030e152c332888e8793071c47d8335111d0bfe24682c58aaa4f3a0e3c1c712160e8471641c7918e223c0eb82c511ee071c47c855716b10b1644781fb03ee02ec47f82c50692142448342c583f607dc18a83130dbe5b5a161c1df00f205f20f8c78705fd071e46381c70282223a0e3c1fb03f2) (q (ReplayFast.packedGroup 6 0x43261ed2f5044d30eeae68835150930de037821e9863253412c4c2f987a0b5a615c1090202074a613c6790df130761d9829b257201ac5864c1b80d608924afc78112bd15fe00d857e9823521424e4c0f869e4cea4b3d05512ce3eda601c71110852fee2838aaa97ef20a435d4bd9852a0c6a5c3c0c709092d661948b1e968b00142044b0d9136089233bc30d0df115269758676882b152420a457f802215fa36ac6d50cf6126a585d19305ce3f5257cc2e71d552ab63118a7895170fec2e24a7997b229be28383308c4714343114a6b881a104424a939e94c31534ad84a5fa7ae1b846df42d185a20e0c516c6af093528661d98891264d27fe7808ef7087a3bf24e6c13326c9272eb398fe693573a9c75a84391d5519e633e86790935267e0c9853a92db1234298496b850e05843038603110125a62f186f892cf0b9c8be49658d1a1a3c37c49638a222a124b0c02302d9257e24e840e92bb573441a81ae92a305ec4a840a5814a03824adc6e50dea18924acd33b2a452556960930689ff170427f495389aa37da4a8c1771bed253e5378e58929b5324206494b87be157a2bfc01d10ed073638781a8801713540ba8c5d0afe1f2c00581cc929305b40e949478486090473a49458e2a1d924a1c47d0939250631c849a822707ac089493f860a532249dc717268e217c49cc89b044d24ce047825e926304b4016492f80c6570a496c5b109ba29aa495c92b028a051c4b7492b92fa05044c94929a2b6453484f856b222d249e4938ecb0b4a3b22493c5a90b5a3d02492c2ed2051248e0c98538924306f40e78112923f09c42f4491d8d5214d23c6d16522b210f48b441898f1a56f40c4491b85020dc41424919aa1e324248bc58d09f124561548b0a8c87190c16b437986f209e2489c2a5055e2dc2488c91105da0b7c7ce49119f5e0b9c8bc490f83220634016490d9db6450c21a914092174c4457c9161085e452a484c1630275241e2828511151501be037806b03a5192609c86491955240e2d889ca9203093c2db8c5a91ff13f4041943291fb011c2b448fba69e53241a592cc91f310a421385e30a7123de14b965e91df19fc0b594a10b7e00b442e819103a501b6036817b02ea3d22036ce0f02ee37b202ec05d00d9224602e889091db0174a8e48e380ba36ca320c05d0c81237e02e8d8a91bb0174b6048d980ba331246bc05d17ed212602e963e8c73017431c484380ba59f2321c05d0c8504ce02e8132900f01749b6477780ba210a3a6c05d1a411d2602e88488e63017495e46f980ba1be20e9c05d03a51bce18e8c0318d2303a32fc1850d3651ea316c2a3054a2782311c50114d9172e2e5850d0a0e2cf22e5ca2b0a0228b22b4c05d0c59159e1cb95b08ac316e43b344bb8ed6098e3928ccc839b1cec3f641198b22197a04dc7310411017646b8263100e026c02e82ef0ac1017602e8119013608c43118d7b0e92132446c8be91ae9026e67181cd00ba188c66b811904c6201c04d84e3198e169c2b3804109920f8c3e187210996332c202844519a5026e0e684bb197a159c311805d0232236467185a519ae132404d8cc70ad201041f195770f8a16142028725298a334c34186130b9515a666b8ccb19c6331c26585ab00821dda0e6c4bb04c6201c0e68c3b185e30dc1778c2b09ce04b49368d33184d073608c805d047a23742b48567027a07342d28ce28ad3237408c805d047a026c2d485690de617422b4c5691495073608c81cd013615a462c87ed14961d3246ec11900ba08f40e68263100e130c27384e318b21fb439d87cb108a331c1778d748fb3131c5f4407f806a0164117807e8c47098cac78806897712ec172856784c6201c2b0c56718b2139c2af44bb857e1f6431187d905ce098c40385670232563c365805d19ae13242b588dd185e12ec02c87ed0e761f2c4228cc709c6158246ecccb000a32e246dc81f0ba12366131955f100d235e13188070d96159c2b147d98e921f6462c48d5802252023ecc2632afa201a3a4cc9504c6561440346e392ea0c7c4bc427584ea0e020a9c4e502a515ae27784cb193655122a2c285050209c41d14523808e052a0a4c07f0e920522289c5451559132e27792e4897707fcad0823d185d11861558a9484c711841318437087a1b8c28984bb1b26343c2008da718aa15a42b387d72aea31646e4959302ea13bc54544618ace15ac230842484c7098c2918db484c70464371856b04c6132c24e8401080e365462280e3150e333a265cda90c323492131c26309963112131c1190136333c2d4824904c51bceb47881e839b016402d81cc8dc71bcc37186248a47113c21e8d868a27144c641843f1b69144e22a843d18e911862c785670ad655b499184270a46006cab993310a4613a42898cad1b92320c6d384ef03361182289c45518e2144c63c45238a46364c22a8c6c8a47113c2288c8288cb1bb4a914415830e105422c87d90fba1fcc23286d70a45234e2a9868491a3091c122957e919f150cb72423b97f608ea466c0132659232e0f181410aae52c2464c7030ab602e40d448c78aa656c245ec8bd147e23162888b86917b142c2868a46831f063c5a0850d146522ee9a78c50917322e453e850514f122e628395788cef19dc0b284f8916b11548a548b1891e2292456c5fd092a5872315c4950c55187e385861e9157) (ReplayFast.packedGroup 6 0x3b7e22684331dbd44de7709159088245a260bc43522c126e6b4b84912a0115fe02480910afe280c4dc8c16a1af010c86b4d498dae505a613d47714fe0ac40c749558762309a298c4790a620a02193d4f50bda352419f832714ad14c6a678954890f121c2984c17982e56da88bcc4d0f0a114c3b15041a082512c7745113ad8e102c2b14d299a5214349a6948ea08310e48894f71ac8610a421386ad12c93a6e7b894ce96fb3a6c82082b12bd52b6659c946f15b212045be511388823b6a876c4ff2bbe1be25accb591a9140de13690368a0346ec21991c4865314041944a7987b2144478e46238c4629e2528c9d728de0cfc59c4501955a172c19f83270a022942311c4c30c46172c158850d2709437e37c81210981436628683d894f3382453c82b10b9521064208d289a6b00f469a50d7807600fc75350d38ce6020ca7796171199431630990c1a9a640c2830cd9d2d8e324274dd06115b512c6258891c86530ca474d8b9f065a0cc21d2cf9f0749359e2a580911ace126a859c47910b221de466900710ee11e281ccacb15e20e2c56a4ae995d2141c50a456ba142453c88c856b22c5363681c91489407280c6c64b03855a2c0a857d0af054e0acc4e250af940a0a945cb49b99372280a856cab116ae1ec45944a0394060a9c15989c294072e541528a02937342b415382b326e1121e15382b3090e26e2856d37d21530a949d3509f856654026c6cd8d16a5425e3e3847aa0fb216414f50679db600e47c15063a9762182830d5eb05462ae2820d5eb054e2ad281cd09b0462408a14ed53100ce54bc069829ca06f086424d5007802a4dda785c6ed063515469a785c30aa127de97f88cd05023c2c38d96db274627dcb2f4f0ba5fe189c24a82812582101c202854b01a23c2c38b86450c4a22542b24f0b86b24a045d28d331e153f867f082ef05c63e8a7f0d18305ce3f127e7d0371e9a0b9482b435d9f1e0d748174fb1a102468c1738fe49e2716a41218c6298b30d24b4042f7890e0bda1e7cf9f079d1a863508f12912b17ec62c488389b222523a2c4930e890ef615483bc90b7549444140958b0e0252323cf9f10b50dbe323836e9f4f122c9e64f9fabe6152a7cac52509ae161c21580230b1212fa7c9c08d010e023c2a5802c913707fc44d47878a221e1a627cc4f010515661cc855895b30ac456c42db85520b6a41ac4c3106933be37e8cee8c770e4431d4773847a1dca436c1fb10d922e657d88b922c932a65a49697091e4382486c409000a32a4486915908763b821a1cd3306853dae1548aa49a7b03840e9442f885e111469e442fa3ca10bc8f44f619ec60b9c8544f5f9f06408c173911290270abc15288129e7720ec59689a705522c226c3c63f1b0d314e0eb8c529e570614a57423f847e360a793d34f081d3c7e2279164862f0c5cb0586ee9e2f14f429d84d70ac9204e51d851116ed02be016885d015d115e22b88130ae13c46140836b04f13bde77b8ee927923b8277bcef72286114c8b44ef7889a111c8a54b419dee449a1b5c28106d60a121a1cb41165a0d0c51548b9890222e2785cc5116913c1612191e690e3582c4384865873e4bcc4324ef7a25a11148904ef584e6126a775c26f07053b361cf82789d6f10e48f04eab826a074a194c329145534c6698845318c13a6e19f8327149d239e0c68c2a91c3238418f88e69d1716d466d4e8789fa2d2272cce5b08a639a272ac44123c1394ea8a86909a93352453a4b5996b228d2727c18d10ad1f961a683a28f3b1e743f24bbf8cae212a295c52b0ac519b63368bbe9b6b36d47394e27a99209626f5c58d09f5378e7138de3087237aa713c45308763a2a712c0a904f1374e2758133140137262b184ea9b772b4caf44db5a422416cb6e92009b6709048474da98aa6155456f4da789820a0235cc7010d7215c26cac6730785364ea3986458e26256ca8a86450eee003a6c5c10b0206074a36ac6d50df1362638b86449b0f18f409d436f86de0b526c2c0ab084d35ee1b788d69aeb1a9437c4d6780ce162a6b0d1c3208e092472c48ef876223ba6acc1ff0442226e04b889a917722ec05d4d5789ba03aa6a7c1930a6d2f6e82d8e73049248422a0c54117b5190e1c0818d0c860df236dc3b10dde00b40e981350635033606686da91d705f44754d49966a0cb45d34329965a0ca458b49499696141c51a4807900e25222a6c5550a9a2aa2379c6f329e534d60208e9a9a670ce4199833b14e5324e0b28c92951719ec5454d259d9a3ae2690d0291f12343e17691269a0f0ebc0e94cf59c5a003a675c4331e5d338e2a693ce99bb437471390c699af0ff40164cd3a17e10e48684ccf82ea3d4a665c43d204d331e6c4844124fd33165138337146532f651a833d16ad32e62aa8684995b408489d82491c6d32a64868447085e3b7a651c0411e89301e6038e4099373b5c018911e98d705dc0bd8df096bf31ac19e8b5e8bc7178c23e4c6b98d6291a64acb49031e324e25784f89907289c2838b2e98f305140a38a0a945b294c54d8a991b86298a355c3830d5628b263ac0a308f931c614b825498db1aac1c1493b84ae019c49d437586ea14ac75b493b84ae4f04378893a98d70c9451b46b18d62514262dc18d03a604c41c14c598bf2220262ac50d12e1258600d896098a705049fe4c49a742089a622c1bd039e))) (q (ReplayFast.packedGroup 6 0xa12782c3a105093b867d88ee1087210ec7a04ee19f6248d42208f1a9c4727dc1aa803d000a31446b8d697213e2d22641c24317d100f6057803d119a125c2038c829acf177c2124d2d82fa2232486c90d050100f60578407007934963628660807b00f40578281092e2d62683c63f06d60b5262bcc570b2e4a2a58ec29d1b352956a9c823a8a470ec4377851d0ac5106eb38863f026b04d40988d0705a9018e21a8d14807b401c2918063015e101c01e841b14aa1c641ee88b51e5a4dcc3a685850b221b0c3304a5586aa162e67d865c8837401c01e967100c60eb40578405080e152c4fb841b0e32194c32a83dd0b1605e4348849d10e6107c3b3c5631401162e32a864d0d1a3dc42ef87c7110225942c5952f02bf40640af83ef1e0917ae04194e1039211f42ef842a88370d5420d4321864229522e3c33906462c7220dcc9b26f20b8416f8f4487a30bbc7704329a04a40ac20d901c807b02bc2028c5100c6319403880af080a31440318c65015e1014203900713ee2d24a8087351ae2171c8bc84c3007a326c7af81f507a20ca41f184d90f861f9c692863508361d9c2f591569a4b40ac1738f8a916b0ca476d88b5228d0ca6194844f08a23ba2194d17308a63b92031c0af13ee34941949587093a4e2c2028063267634b42c586550c9a178e9c0828080c7011c04880632b0e152ca9c86550c9a1f1c6b385e312c9320e1408b59a5820f72194c0af1a4a388c2028407200e27dc64190b322f24de41ee8c9b06520a2c0bc96d50e221f3c1938b590aa60b847c650b398a245e49bc90b30b95320e0578d251c46101420390070a9611fc32a86530c9a34b486982d70502179c6ce887329c2320c14250d39c4602bc6928653080a101c803847f18a20a148bc8c83870a4de48598949114a320a859cc9b29ea3d7c170904188a63a7a770c2e72221388e692834f0cea02bc1d889f71a5a12742358281050a3674347896525da1b141d14d2d815e101c1eed04107b93496057840706b210d49bc4a4d86720ccc1908a4c8a6340845f4912e8227134426a8f8c815f02bc69681130a6202bc99f8c94822727dc05790d31dc214c469296170806044c21496bb299e1bb43708e2316fa3c442aa828521b60c6c1c2834f0d2210d494395b1166114c605790d313ee3b8446680490502179c04880670a623cb626d8c949dc3044c8b490d31dc2012422a913922c935ae8328d6b1d85248649582b312b914c64668f2d0851044e05789f70a62434c0248113221e42cc4fb853121a6100c0248113221e2484a6796bb0dda1b84711848d0d2208cc5d1492193ee02bc29890d308060124089910f12424b0459c946f15b208cc15880d327ae539437686e118a21a44a80510f8122019c1198bc88227434c29889f723124634528811316720ce44eb4a518806443c528518d9db211348965189a1a6012429889f70122019c1168bc8a21f5aec99d8434a1674cfcb65906705012ff65fe8a309deb18fc3304d7585da0b8480e4d258bce0a02673d01f1efe0b9c8874c958502179c06546058e2a35d2298c0af216614c41d68c951dea012420180af0a9602443a580630c093256859853106920eb44fb8c9519ce585c99f81eb2a5e22a459c91171ded32568598531069202bc4fb8bc90e963a6ca978409000a34942238d8c8a6342cc057834f0a62585c04587f721a6100c64a80d50c0b11ec3028db8a1a72d1477b4531a16602bc4fb874b0a623cb4a9e8ef69e5b0014a6784788a63152c0578531080601243028f2c8a6327dc77b80050a6142ce0578359075a3bd41aa89f721a642ca8c3d6af00e1434e2018c51137142ce4fb8ef7137200146285067873632424b4d61f0c71177e2ef89689e5b4f2c23d46058bbe18144404f058a5a13aa77ad61719ce07ac454874a822703540894d71a2f20d72699c08301d60fec4408276998b12dc0754ca9809244e264ac74b015d00f68338041007a3a7a60cc4c317d12f26247848d135924be2cc89258b5235c2243c9251f110c6642c8318886b34cc6628335067a2cca057c0af090e248421a933f050230a408980cf121b45f40654435982e121cb0b80af121a100c04189f7125e10d25d8cc03069d24be3298622886b305c4fb8487121a0a041428763074a585c0578403010659540248ad9086a019c5be83a30aaa09bc1b9802d104e3cb492e4435886a2b64477cc8312924bdc9bf485390862c323b1c269074501f63b18a8d14a62a6c531807d15251d8e2838bb118322bd45bf8bc8815f214c4868049182e0014243961713ee02140578113019e10d464a9653005910d686d8775086a1d8a057d6552c2e0e94613857f07ca59bc64984ad005a3bd40574853982e001424396552c2e001442989f70afe4cfc08993e5019e163c065485398a2214a2bfc3591692540469982b128de3c14827456f91de07ec05d4487921a0124048892f182e1f5c00280490a9627dc04880670ade434c03190070b6244e41f4864d0ca641f48598c6505ae121c86d89490aa622aa243c487167115be4fb856f009202440338ca88adf01240488065000a13f4376857e88ef11dc23a94cf037607242b74c598e3219d462c518386d60b628bec5e50bc225928bcc36b1b61456e1998339066144dea9c89649e5b49242208f349dbf11342198f2c982f44dc76f8c171dd1) (q (ReplayFast.packedGroup 6 0x9c370847b073623f41168b39015e39344d5814126a23e2207ec35504661d342038063075a00f40af80ff020a0214201804518a223f411a82cf18a20eb442b810b01f90b3e42780bd18a20eb41af88570db61bbc29186ed0a3a11ec45c42338e9a057c031803d0466011420181f7017a0eb408280ff010a215c0998917080e0eb4085873101fb4bfc5a480fd2a0108ce03183ad007a057c0828233078a0b3c280c27b053908ce0af803d03ee021442b8063109e02f407f81050e9a101c201804506aa07dc1d68133122e0c2c291851d0c0222e2031c03d02be03fc082808525fe1d34203840300c60e94280885706b215fc5d2823325fe0ecc37a8d6308f62b62119c03d020a03fc2bf8ba525fe02f41d28403008a04cc9438917046652522bfc3b102165272280c15f25fe018c01e80850e9a101c20183590afe2e94a97829d1d3609a413d92c1250e591c28091bc8aff00f408280ff2a624bfc1d28857017a011462886ef0a3a18042bf406382be4bfc3a6840708060d6403189f7174a44ac8939123213244b4116892093ef31441168b489243184c6899495102a13b4aca406386b2018c01e815f01fe041404281f710ae1cc408582cf174a339a167c03d02be041407f81f7010a215c08580bd0e9a100c0228c51059e0c5c376867d27ca4f5c81b83e500e121de8ba843322bd1d3601e874d06aa057c97f8107020a03fc43b83ad2d9636fc3708921000a11ec13d88fd053a08cc59c903b015d248601e8355075a03fc082810725fe02f447e87f529da123424348d78b0a4e9243bc15f007a041c5a28435007a057c083874d06aa2d023fac7f516811d3601e874d000a537c0af40fda6a24a5c173824301f91fbe16c961f11ad1d360af803d0762041c042810501fe23f43a6884f017a01141af88570dde04cc28e92c90a46374c038474d86b210d45a04623833a4a8a295cbe91f05057e01e80452a9e02420a8cbe9203d022e9bf808b148a0a8c538410b82623aaa081d0c521c102be8708ba280cb1cc40a8403d807a0eb403280af02be042c08188fc82bf4ec4032403d807a02bc0af810b02060194295954911f914ae0af80af0216040c03280472a7215a211fc96b024100f601e89f7184e00f41ac815f010a27dc1d28065008e001411f822d1692324c016852b0b7b4dfc2888d72847f00f4057815f010a042c08189f7074a019402380052a621cc40168c8d18a2285ca7d415f93ee00f403280472b0e11e443b896b14f10196057840700c9022e1588bcc80cb08fc0af8623015e248438c8065109e042c1e5828120ce15940684065847e325449086230e3202bc0af810b0796022c01e8065222e172a045c1ff26e616f43f7874c80cb188c057815f0216248464a8b1d1f3e0eb4081803d000a5b54041813300ca09ac045802c8e9b4dcc3a685851a49188e64a8921047e057c1a7933b007a00144fb86230ce65b541e1863d0cc216149b9822d024234a264ac921047e057c01e800513ee368462886229243057c49089f7007a08fc613808b06aa36fc36f803d000a01c40c79653045a53bc646d52f04d60a72486c64d0caa0ec483e8859043223bc95c43278d5a0a2c19388db94460c7c513423f82be08fc057849705024b04403d2810f2b360c17685ea8b1726ac504423f8b1608fc1d68795100e008c4864807815e00f4002815f047e162c085808b092e368446d8085075a040c40386532ca6064c3b348db8e320eb433996d529c213646b380d08f2b02bc0af84970b16042c11f8719079636841da8683007a0a1c58e896b258204849b9874d0b660dbc39a80e3191a0adc770879511b5323677082431b0523be8be88808b17057c045808513ee00f41d280af0206042c1a7823f0ca6162c0168497000a314464a8281069e0ec423f92c10152362c1858c8d11dd32564b588608b170ec401181330a4613aa295c26b275108fe2c5815f0a5602bc4908497007a2d24116823f0539162e0af852b015e125c01e80050b1636fc01386df29c2158c608c281258203422c5c0af02be14ac24b858a924302bc0af84970a5600f40028c51050208fe9608b49047e4a022c5c4352b320a02295c15f015e125c0428355007a00146288359075a2d2442794750502445c1e092c1061643b4068852b1b15057e01e89f702be24842c593471822319438c81790e9a08cc2e54c11a1b20f6a2c5c92102be00f44fb858b07b23c7428783da9243057c05788cd007a00144fb8921268e4cec6088c650e324c3c3a681bb053e32544a14c119242194c01e89f70ec611e258acfb520a60b9c8bd492182be00f44fb89211ae202bc01e800508fe3144ae78cfb050a0a0432d839b04c216149b98233139742b4726851113572894a858a34924300f44fb8a788d5b0ce458a45eb9356272c22084531f95057e0af89f70d5a382401e89210b96388c38c8c651e0a17ac0ff93730b7a1fbc2c2866092431ab40af803d13ee188a356c15f1c4602bc466803d000a27dc62896d501060d3c0dc81cb0e320f2c31e828107360e848be82790cc216149b98c108bd7248462686152bed057e80380af1c4627dc01e8005119a17ac329864d0caa152c24e87c7226e057c23c80cb0d5a1d9a2f5c64d0caa1a3c34680af2a72233401e800513ee17aa796c5a9288117ae2a5849d0f8e17aa3b1c2810ec6) (ReplayFast.packedGroup 6 0x211264ac1811b3a4062646c037008237b263ac65306b131ae12c834b299131668119149049238e261fc305187d313617283d1203904a696a96b3025204ac6154c2785c60bbc7d04bdf89aa2fa2551c38715452f365db838d15a92ebe1868352968301bc1858d3c963b082c12c4ad9844e0d2c11144c5898a4512155ca7f28ee0aac45e4ad384b20d621b6c1c106da0c6a14dc96b05352a9e9a7840c952356cc8149167049238f253cc96b14db1e7c95c4a6ba05a45c41248e408f6f0b947a9466d8f6e2b4c3364a51a69e087c9e1806b08f9182e2ab8a0681bb182c37c40d981b20372526c48d2c8d182e44d860a944716dc6a84a17817249a20c1caed15aa264c0c18ae093ef1bbc18d44b98d4a12e24eec01d1a7127365ed905b17d247e236ac6df0da926fe96480708dab1b9c37686d485af5abc24e40f7817203da104d2b5041104d609a82d6925310ec22992548d532ddc19e8a3a8a7b1aa429e4325864a0cdc18f8bae864b2e7c1928bde8fc31f848e04921a136082489f491599220a0a070c01d01c2042a486c5df260123f66dd81be91d7027463a48e19d3e03bc7c4477385121dca447c88f07e121de72c8ddc909b154c35c481990322134228845323d92136780844f1df92046408884d089e3ada408d1d323da10dc8f2452383ce07744b743218642148a289c5570a2515e612e85788b832a442828a9c8af315e42068a6b269e20449d1871b086a21da2bcd51527821bcc43b8b490b8215e243bc6f32a2a4f045a4818f081a0fec3139515278258bc43b895b2a2a236e97f854b0eee23663278657093521de26184951766236443b85630eb20704a0048d9aa9a4c4c14048b9954e502454f488d955232e459648779b462fa48e9884da39e10f48e448279092030240cd1d3239e115477947758eea25c23fac915165d05460a891208bd317a406047e1a372113c8e24775944e0aa4510476796660aa458745e9814609cc2f4474d8d62158a398c5ff10b51476526851c8db732bc0fe442f885e474ca9491ca8d6739840ba8fae8d5b31ac9a44697886e4582340c3730bca1aca300cbe92371171e36585648543184c2b940df8c12037c15045c1a8724b0cb648ba48b031be444886808aff00dc0208df48af32d2468d85228adf479c7308249209d148e2918a33064a288a291c33d0b8d147635688da8a034b243c084f709f21704a5b44758e2e210a238cd1b043e4d3c11081692cdd10c608582d8882f0b5c9758b368793543c97596c686430ce419d8320878b0e341cc8bd086bf1f1c23a4327892626ba0d0c2e722fd050e7f881a109a6050a057c68f0c7202ba189d50f07450b462298eb082fb05f481c8be107222eda14ed1ab05ce421a116ceb305ce3bc20c6d18105ce3efa07ec84d0fc203f20bed039072e0e245e3415f891e2772082c48f2d2d03f66c89233089a3c62057c6b312c90216183836d03a501f67f0905c80c751fc6b5403d94da14145394027807a007e013806302be041c042810501fe06341d6871918b230a41e582d1015e00140be884f073603f41f2935309ba5b5400f888d0c9a0b5405e831d25fe215c84b8f71167212cc57d807d2cb2185492e401f8c9a02f400f90971ee2438462684330ee905f6057800502be537c01e40af82be009c0c68c29007a041438c83cb010a0eb40318c5901fe041c02280af080602f4427839b01fa4bfc26183e526a6193426e82d52daa34b484b802d1ee212cc0be8afb167245920bed0e110ee24a421990c0815f057c013818d185200f4082871907960e1404283ad05a2018c07f810725fe011420480bd109e05f42b28417005a04cc59b85cb015e3634870844322e105f605e92ff045a215c0be88f511824bf4478422d826613ac4858f7107de11c489b418d804e057c01e80ff020a021408392ff00c601140c68005074a02f4116829d069e4cec09096bb16fa022c56c81410d5a1f5c7d7429d8cea1b6a116c15f007a063400294de831b009c0af803d020e4bfc031818d08060a7499d95492d7608b459c912705a2121a167c6732daa0f0c496429d804e057c01e80ff020a02140318045069e19d414e80bd1a5a1b6a0c6c15f007a02c4167818d05a254d46888d1505be0bd2168c0ff020a23f20c6c15f007a0b3c0138085020e4bfc031840926765524690822d16720fdc1fa83c90b9608b405e80ff020a194c32a864d270209fc3fa83a3031a0c4c470418d90ae042c0c682d0859f00f40af80ff020a0d3c1d888fd004e0d3c33a83b102be00f407f8105010a041c97f8063008a02f436d81fb01760b3c2cf88eb139a02bc4df42cf9c5a00a432988190ecd0a7605d856f0b7e07ec865802c84671aa429c41038c263e42057c5cb02063822031c027007a01140338091020a018c38c83cd0a020f2a031c03d008a019c048810501fe54c40fb8857004e041c97f80af26764d1c46c88532a5e0a743c08711299e09a413d92c108121a5c4138063064e4a1cb238afb2381018e01e810700c61e32057c34f00ce00f4022809103ee215c0139531020a03fc099810b0e6202f4083830b121214740c68581015e08cc03393e50b0a4b8ca9d86532d4d08ce204890d01fb16c4a9d40af8af24d3a031c03d020e4bfc528912908624492013c03d0e9a100c203815f25fe041407f8063075a08cc07e83c5261e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27746555217a5d6543ca4f520d8e7e1f747d35209869a364a86fd1c92079346e1a48d1a906720cc3de87430fc64a6407c507da7de369e0138110825f09cc0a5802703d6369c08680d5025e35b40678cf111f2053c27480d09b4f009c13981eb075a053c2b4810109d2104208ac027022922a638595c69057040483e8c2a84e707ac41587190796011c86f804b069240f41d6811125d2013c00980110502032c139858f0ce6378a415d0df075a011c0258d6d03d63c0c454810d25d2004c97f82850502032c6d3835507820e6c2c785971b0a20ac902c047009e103286fc04700964ba400995031e0a2ecc0654d41aa0619725d2c3ad07622e9269ac5db04cd320686b8d3498e735046408c7284e7178413990de8b730a04250826f84de0e8a103c5b9040d43ce915921d087a489a67bc44f21e525161d0894496a30b044f5955d19ed144e28985570a8e2d2c2558b508a272aac55984ab0a25407697f9205203a26ba902d2ff2ba148063d889b0a03b4bfc2a587170b2a18942fc888118a923b637c830911d931de01a8c769c6744747198249203946c60e191b0a3ff3ae46ec82491dcd47e63c08c370382020a6c2c30d1b0919dea4286090ced47de97f8b4914820a9ca8049398df20c3449c4c2f8b0a162461751df8dd23c5a5e5c5bb1795473e93280b31ff54726374827b27ad470e30c9388a37b185474a5057a5fe509a706cafb2c9d17ae62c81750bd5081e1448061040d378e24b95f49bc319fca7d4ddb9bb600c472b4dcd8b7e01c22c1c5df0b0517466e685d097f312045fc4d379c1a34da4a0c5b10d1e45f44a04da7819e369a6e8cdd120c931666f18de0969f2d3c55847f99a2631622f2d14724621854919437988fa02ac82b87f8815302a43fc85e506f146ee8d986152cb1309e6d18c27037d41660fb8073005910a60558428a0af14cc21541198b0a04627f0c6a52b6936166c786f88343068482b4911a5a63882332c9110cc91f56a7a912d23de090c82a407d9fc21f5403e4d778a523612494c9290882488a663c66d198e35da0e2c1c51e363d042278f3c838b071491a845124cd071622a84532461042e0e281c3021659c26d9cd511b6540f61d68d6d25d230da3dbc8571e0506360c6903d0f6e41628d9d0911ff20b9c8da51b1839204ec06c4b05964e2c1415689a2a35f0dac1d151ab84e209fa221c443229514be29784269fc73fec2298eb29cff3db42298e9c9a27344c73f4e79889e10e47f14de19d0239e42208de08b27164c81185a9229146a601184af1bd515266288548a2f70b8c7be50218aa645ea1e8cf8107a240828d3c8f90a6d468e9768d9c9433286414f48dd8cfa23728cdc91123363d4a8d0d14309aa3e228cfd17f04b1466e170903c973b2e74a858bb48e9b1d341d15199855229028c9d1931891465e1528b769b6736cc74a51958aaa154c4ce4f6b9ed62a7a8c9d5e707d1463612f8257010e462644d8226a26b40a489a82ef1f1103d60ef80f4a303101c12f517f8b861032480c5a7120145ee2a18bee971f141c5c751458aa6155455949bd8c5a26f289bd4e31439445e120824f01da3b2222bc1e708ad44464368cde977303b4756456f8486093c6f640a5852a0292123c50d141109162b782451d22091c70c424584a2091484340a7814e425a56bcad7071a2ee283ec1c52221240601b8900993b08dc64e4dbfaa9e36fa76fc4491dbd35ee7cf907c8dbb1b746bd43fb8cf60fea302c3ad0c09362627395ec998b059466245958b2a362204acf9f012924c60fd893092af152c97f895691e3152c97f88f090f71c2c43d48cb8732232a888c1b70ad135ee3748d7a98ab31544d34b4f8a8e2d3a887cc1304b943e69dd8a0296bf2d7ca7682ad29f143b612984109047123c41150e182ee05ec6ff452383c6148a86dc8592571436615689d0a1a707fc12b50c58da62ac2861c0270de53c8e2aa90c28c0318048234de79e463cf476396dd1bcd4306b5a936aa167042c16943fb87f613da231c463074542be1a58259052e58ea856c2b52d4929463c0901914a1128e251958a94cb299484fc039007e3b0a532cf5300763ab24f6ca6513da2d5284ac40118a140e681c917096030834580503b841a218281cce41205a5b748a949438802250a7f8c861044d349e09789169a3f025c68f84cb1a4d3e8665585911a713e768128be9227d3c663be92a70f2e43e46e29094940b12342478a049dc31444adf4ecfa2922fa4817453d832614f275bc08d1f261e7e135879e9d572904b4b82ad2a01389e7e982e72321388e3e3849c9c27329c5c585030f1d36fe2a58d4b10f9023e04780269b77094c01348e7875e239a6c8c3c10e39362e2888a0e9af342bc5888b55055a26c25f6c9a11346370c4d8417182e22fb26b3d32f1c7134b66968d6694835a1c5208a46878b1e1c1e24d73992211da6b8cb5d17d20bd266fcecf192106360c682ef05c63e72415c8d519be20aa6b5cd791561359e4cd8a072a16276a696c5111a59358e1828c008c3b1b5c30e479f8f3e0a62580c29710c10f161e28b01071e2b42657ccaf1f19354612782431c39186e159861a9a7b0d1c7134b0396062c6a696c975130a25dc6e18986948314142888a40961f17dc5874d29a64e0a7a692c2491be20b9c7194d13849e090c7094caf9c0603b475849019202) (ReplayFast.packedGroup 6 0x23c27e8e1285eb256c115820307660eb423c8027169a311211bc20303960ecc1d68d57200508ae1158c8b196e54d41738d10845732dc2cc822b05ea318401d8d2f2b021da439082371a2a080c04b81ff07620eb42d88eeb06a2533468f42f5812e34bc1158c610d06495a11bc31d06c9080e10182371a622d7211bc20307660ebc11b8c9118e62d7211bc09703fe0ec41d68575046e09641a742378876025c11b8b5d0fbe0bd46598289188e20549538dc5088e33242028cd0988f025c2ba843b046e16dc5ae83b1075a311c1a947df8aea0ec41d68353012e10ec2db8b5d0fbe1dac3928237188d15d666a843b012e08dc63e8d0518ce32fc00282890ae9335618e8cd48aeb15d40308d5e99ab025c0ff8e1b18fb025c0ff83b3075a09742bc8c4508f110ee5ae83af076633541018c7d087624546d74dcb871a2742101c0b1040533565ae8f2f19aa11446e54f2f840631f22e8c059006e169c2db85d0840708ac1014f258d861b1c44d4f1b89525b6a77fc63f1c8d3bae26e95ee829300cc0ba81489da713a432e4e95a11a4b02748c5010aa13a2697f8a309d0b40744d64e2b849e03cc0404de988d24c4a048c08f012115861e985609ac74d4c2084aef8aaa2bba148c5f5052135562da8cd91e5a205400092069a87009c6f84c578166483a5e2c929089a1f5c5e28c57247e101c742817520ee16b46a1915498af24a422687d7178a1154200925b22720124748908702ea16b46a19166978b3fb42008fdc925324a47644b699f2a135c1f48013002a315a494c7d71d661e1479b84491e7a16b489c8015009237a40ba82ed1dfe08bc76982e70ff63bc2434c929087211040948f1b16d22f143c2c5ad0f0a1f5c7594785880e10046f48f2502ea016c8258c768e671a3c38e4129925210e4219807b24522d745e285ad02523f4c01f82ef05ce0bb48fd919123a209ec31f90ff0e6604240808431010a04d2399c63f1a9636c4655835b0f0a21a203dd35300f5133625080c080f724a421e843924621f5c4948439087a48c42208f3d009a36e45e28929087a3fdc01f84411e7a10e4918843324b6130c26e84070802498474a9243023e13bc0ba805b099a596417687330c7e47ac3f6807b1c56038c6a58caa978b24a421e908f125210e48358bc5125133ae59b8d54978b11049a98ec8925333ac79789290fae33ac7978929178a492c84085ad1fca42042038e8902ea350c8af4ceb978a492c6758eeb1a96488c67b8fe509aa3f9491190811f622fa417682292ce2478c0138d629dd72f14925915f020e3a24675922319ee3f9407185ab18ba05d43e5873b010209048404ceb99d63f942748b4c99d742045e2924b19d6101c7444ceb978a492c2d68401247605d402d8ceb18ed2f1623f8bc516d133ae120915e978b10cc5e2844926a64942272c4e5029d2da65b4844d19d52da65b48f3699ef08ac0944c5b875e316a640c44519ed160e0e785828dd700548d444b18b2212c2297c34b004d0e761ce955283230f84640410b83223baa055c1b702150296055852e80d701ac05246dd8dd61b72857c3e1121540de112859103ee161486d821e90f7079c43d4d8da15e097a5a0c3b1168134f669e825e98d731ac12f4643875e190a3c2c7851b1912c62c484b0989b0e1462643f183f240da104c20907e149b60d8816ea4934bfc2a58713243b193c43c4bed97da26ba8ffc55b2cf1412e6f491ff04823b22053c42b014e10925fcc48d17f11206246848115c93b361a98b1d06b1371e90e8b3507262aca6e0c1f92a1e32446a74d7b81a635ea6b8c0d30c8d187e07d93430c3d307e1428ecd0501049ea9b85250b2e049c25f8c1f026535be40a8721000d322602d92488977010c2d482430976560239bc2490e6d30e61148026974b00d411e95810ed61c942d485b717d2371c287822e96d311049254b03999a412a29ec013014614f234bc44f0d2d29565b485111471131626884c48d47180c35149a1960626823e6cadb215a26422ccc22914a90d9637283b10de20eb4644407f8b321f3403f422b9b822e946b895391ade32fc04b8c391a2a08ac1b24ba59ae254e4aa48ba49b83009c6b8c7d7016208a49368b5d1ae21344263804b19e24eac6e0526d898613a46b84d0d9a1a09e2932c9f7063602fc78144bd8a9212f292cc2e71dad391e2718e46a1634f3c4ef4fff9d7637741208ed88f5b42c4707905320921eb47ff50b19afe2fa472d88552161495e01d8231846224ba927c1412bc920f6a2d883c90a73584126824b1ce91b569a3933b10a513de36a84f6a4930904b32523381c6215c0299664914f3364453954a993f249464f4d5d81e65992115c5b70fbe1dac3928769254e16bc11595831aba2152917c5a9049212ec67c522d8b5212ec9c752278b52092402d8c76a43f14946ce521d87320e545524cbb8d360e4465d4747856a1d1c3d549efa8724d3c4f7508d881a11a420846a38d465032354c6a9066e0cd45234d4789423e4a06cc0d927bd241e2a189072912351a23bc47f12da0fd423b508ba9de335e8d48cd6a09b413421c9054845f01641178c76a0e7192c43c46db8b5a1b6a73cd66b1cf23f4421e8fca9f373e6c21c8f9690cf0d4c43383589c37095c013457b9d8a4234839908b0af6386a861c2292185486e0ca86b1061e074a4eec5890b0a)) (q (ReplayFast.packedGroup 6 0xe7c5c485670aae232c07781cc8687103c9a786f0848b49bc206417f80ca05fa0bec4710de101964ae817d137e01941da86950686125c0c08609004e4aec74d8d9d048a1a9460183588687034c30493f10302009c97f847f1b4e4aec74d827b1b3a1a94601834306b229346b04695a5fe2fe403289bf25fe1a544458aec8d2b26fc032817d004e297c0a7895d076a058415886951aa61a943568359069e2376388884311ba180c0074a5f911628524aec06502fa26fca6e8a5f25fe2a145768c0d067e159c38181a908fe257252fd4dd137e01941588695151228541cb82fe8d2b26fc03282b1067e1a524dfc17d00ca26fc5548a2b03c24bfc59f870d091a1554b4688090f7e53624dfc393155125760588da6918b0cd418f8a4e864b3a5c8de8e4082fb05fc0328325076a0e141c0817d188e023cad64325811e1c9c192817f00ca0ed40b08c470ec6097c106820f01a602fc42b8db921da04246f18133166d1c9e0478258864b01940bf872704164bfc192472780ca05fc1da872706a6023c58e472782fe034c0908c6105310c961da83252cc251dcb1387bd100a1c9c2888aef2dc91c9e50a85552dc905fe03292ff147e2e1419a848d2d8a2ada06dc393156d01960328331118a01940bf871903d60f341e58b5b00ca2adc03283310282075c0bf884f07362e248ff8b6280cb05fc0f5833125fe0584069806501b6540c38c83cd004e0f2c08693bb109e09ec6608d9b206e0074393895d249e58ac0a08af1159617b4160911f1cae09048224727804e53742b28f8d1ff2380c7ab85ad048248ca032c065008e012c08640db82fe034c0f58161011e043406d8a5f04f65b2a06dc1eb01a604344278d4106aa036c42b8133137d05fe5b78d1f08fe4bfc5ee870b0662078c0478ad515c61554b4687ff0eaa05fc0588d6d1a2a2edc2be8be107621c9a68ac38d1e5505fe397962317c205fc68a4d1fa5fe2f74385833115aa2b8c04792f928da02c4246872f2c462f8468ac1850afa2eda471c6730c124c7c1fa901902ca238cb6a4d119bae066c70e4367a5e20d9c0c28aea9a0b0c141b74127828210ea04bc097024d019604b80649057025c41544f7812e13da36ac0970da9335604b921a91db025c4764085812e0212668c09723f119de04b86769993025c6c24939812e24e24a0c097128123be04b88ee9983025c8594827812e209a06ec09701b9243604b890c8b03025c2c04431812e10c265fc09722f9177e04b85de92d3025c4b44cb7812e3dc2659c0971ba530ae04b8c2a961b025c5864965812e259261bc097186d01be04b806e80bb025c02e4891812e2242471c09711c5190604b864091bf025c46f4849812e212231cc0970c7104ce04b81328eef025c3bb4749812e1d222b4c0970ad11be604b86f883a7025c0e94c9d811e4ec2255d4b90956507a46dc09711b5322e8dc90470fb246fa0d2c55703ba33cc98e81a499030b7c1768fa28fdf0b7c1768f9681c3025c3f7802301c131f67a28f851f1e37c411d873698e70e3421d483383ca0ad42f980c710661eaa638c85927ad319e009802310b51e7e009879e944716a45114c61811e31c225bc4b72dc1311e328864b1ae10e060698f9f070131161f380508f3f008c3cf485ba076216a5d3d5330cc9036e0f580db042e1b846cd827b0795159e2ab856696bb00541658316958f38e4720844f1c891e16ae98e0489ff13fc434917489ff40bc27f914922ea101c7218ac716ba29ac22a96b70f092d76200915516d245b405993530f092b1e27f91490fae3e3a27fd175012e40bc378822908a6113c77391712a9e028c6b4859d07de3e3c01386f309fe259437c86c705ce44744ee86f692b70dec336483d84d233023efc62712d91bd61418c9107b91bc6114802718011b966e18afc8c535324964939e8aeb3204926843724b902be04b80af0cb910ee7e2857508763efa2bacfc70aea11247e145759f8e10ec7df8629089a3a9221dcfc70aea10ea314c44726a63ee221dc43b1bee3d2c2238fb9080248bc7dd443b888e3ee4203843a8aeb18547c0443b9f7e3f1c2238fb9089a112421d8ea4888f3f1c2ba8f4b1f023f142238df71f8e185425d84051f7516663be92a71939111e7a58f810482025c7e387d917d2114c2278439088a3f042618ea51f863ef40938fbe820f3e040838fb91f8e111c6fb94750aeb11147df444784fe041c7dc8f4b1f8e16ac071844504823efcb338fbb2a9a10e47de41079f8a038c7e381071d4a11347df84011f763d2ca3a8a871bed041e07184470802041c7dd8df7150e3d2a223cfc71f7e112421dd3531f850b7617482dd05d63d1a1c0c26925720a6410686e9289e393c1c043b387660e641c98ba687672afc1ca8ac687632f842f68bdc875f27e42f689f4875b3d6c7a286151eb10dee134837b038620f21b2c12921250bd62509423050908ee2d685a922e908de8188433204d08ae67590a4840717fc6de41cf90d248d20e5d24f035e06f60a38a08812f080c04b81ff039606f420382592a7106f617a822b012e07fc37a86e507660eb40de862904b2023c11b96948397025c0ff81cb04ae06f611586f5039e1b940de83b3075a04543148478839708ec101809703fe072c37286f104ae10043488e8685eb256c1158203012e07fc0e586f107660eb417a8259299a) (q (ReplayFast.packedGroup 6 0xc7424a84050f66152c255858507fe2ee4afd84f5097e14ec437888d177a2f84584850b06ed2f8626a82ef028e3dac8114bbd977a10ea446cf3b11192ef626a81471ed644ba5dcc5870b0a130c46c8dc728022bec2b189cc89573264a26865a88e338146fc8c831bd9109e24a8401080a15e49cf8471092a10042028579273e45fc3d995152c5e430c12f8d17269e05ac83f886f1772109c255818e977310d44084471813a02849de825f08e12a8e97f96b28f674bfcb5987b311f71c5c97f854b112a18923d9c7b325fe352a3d9c7170c4a12545518cff137e4b7c1ff85650e2e255420293a30f66100423f8bb91b6223ec60082591cf2493c2c54bb9a7c209fc635827707364b2460747b38e2e4bfc2a580a12a9a4e8c31286450bf207ccb2f856527c209dc69992c9038259c43d94aa3a5fe553a4aac5df1bd112d625a865a91db05d463b4415818e1052470cf731f92081c7b14865a09a41223d6d2c104fd1e3601a8bbc8ecf23840798bb88d933b1c076902c8aeb15d4879442da15a5ac21bbc767055e465a0e6c38506ee0b64b2382b3056207321bbc479063309a413f42d985b22a941c68b2085b30e4c55140ff812a515407f8651011e0b2a07fc09501fe18fc3538d091af60b64011943b04fd03fe047809528aa03fc38882ca862305041c9843a81ff0254366808f01fe358c08842cba4fa2b4a104c5e10df103fe07f81b7037230ac10440ff812a18fc07f843108360c1c0e9837704fd03fe1658209020203fc20842cb812a5154165953306a61a9c388949085970254a2a8305041249bc047865315a5082604a82848263008c1658278812b02541cf9532812b0e8418c80d70ca60254098839f25e64b243798b48826331d406b4095863259d431f80d70cae082404a8d71073e0b6409883191a020c448c0811086231b2c04a92ff0632035c329863f27f230ac12a831129962f9c5bd9655001a1ab44eb878c86230c2418882548633035c0478095041105567e88fd508aa3a9a06bc63f073e0b6400a8db90c7e0e7c16c80230d96055416a86c90d8a10b44218b7b28ce0c4418c8c1f290a035c068442d8c7e0e7c16c801d00460b5497992c90d960554852808f17c2351406843198c7e0b6409893f917c230ac12dc08f082108261cf8d0110c9038611c87ac812b18fc1cf82d506321b24362884325e64b2462689b90c7e0e7c16a831916f60c4436486c511da210c04a82d525e64b2412d82391691025604a863f073e0b5418c8b7b06221b24362884325e64b2462680e1290a0e84a7d40e18c7e0e7c16a831916f6025422e831105e61bc42038403214208248a740958c7e0e7c16a831916f60c442d886c90d8a07ec4aa8c4d012a03841d081ec863318fc1cf82d9002a36e43658be10b6218fc1cf82d9189a07ec3e38155004610b442c86c901c20b5497992c9003a59dc09886531946103c68a8319001a305a68ac3bf03d9328e2d8863f189a07ec7114ca19ff2498c0599244990b132c7574c61943a0cdc5084c4d8c7e16c436481fb10f12f861cf8be097cf1b2436281fb11360c442ef88d897c318fcb3f4bb79136088a5d7c0c5076d212e97f854b10952e266dc801519412e16143816110b12e0e37885ca807b00f4283851117cd2e0688f903105ce3e425bdc6c90d8a1be25b7c25f04b225945d747df88fe1f7a5b1c25924e621245a04b5b96b6328c8114b5b808600fc7c143d187a231348bd8f44967f22442064b379b4639e417781be88872cdc8b4844322e52cde59b91430892451a59bc4451e3d2c267c18f8708723e42498c931062d2bbe0c080d694334e7c50c4ab7892e4c4a547c34d04bd297e2da909c947f3cdc30a8f3893e70bbc6d149bf8e2e194497f854b20e526ee1828d5889ef0fd423e442389ee5b546ad43e988460fa24aec6b50cb9169e2d383e2919716943788a8e915b09040fe44bb8c2a12ea437d42d2a2a1d62420c51d190a10d23cdce691cc211346ee475ba09e3aec22690548d2b016c6ae4465a6f24a0440c84651de63aec5f487d909aa3bec17e8ea288cb39642b380ed08ca16bc229966723b5159e824845320a911968e991c70b5a32221edc4390f2e3dea1dbc1e513e502be56480ae867313542638ff2839b372c4c8406590820f6c143806481b7274c4e491ff13f100ae4dd8a3f0056036c584802700f22adc0a781411c0a090c6f640db805622f40bf8161039a1e3c3228b89117a00ac0bf81cd0f1e11949e081cd16de0c741ca80db118d07360bf89bb147e077c45e834d038e2adc67d839b02822e242ab8b632cf231945ad402b947e00ac0e6833516dd07360e6802b147e22f419c832b1611073601580db039a456c58441cd956e2e2451f88bd0aae33cc3ff81c70eaa0e6c68a8b62805705fc4dd848f156e05fc4dd80b90aaa00ac5b78a3f03be22f40a086d31712073407b80f900f206c4584926924121c2c5c241cd947e05fc4dd86d3171215540ef88bd02c24a7c40196e50c8a2e1206dc8bd02fe26ec2498489170a22b45bd402b947e05fc4dd81df01b60edc3de87e30eb61ee43cd81cd16c60ed451f88bd02fe26ec0b08ab7029e141c0a0802b170210ec5c1867307461a9438886f90c96194443789eb10962dec5ad8b852b72175a0e6c17f137628fc0ef80db076e1ef43ad87b90ea22adc0a781410876) (ReplayFast.packedGroup 6 0x16943bcc6130b6a565c1f94039805e49ac0c887f10806101c5328683007e00e444a88db152221fc49384ef0c261de2017c1910fe200bc4814a919d9600e47ad48db9eaa00e476248959eb200e4764487f9d7e00e47a747f1a1ae3af401c8f4c88eb225423a475d8f02418c9a746e1818e17cc2ab96a08ba738845f48e808aef32fc007456b8dc25a2200cc69b0eba006228bc185292d14561738df0896705d47c844a7811e0bd2243c5db040d09d621d917705da0b8481a40d7896621fa03fc0a715222ec42d880d7161a44d404a86f70d0609d426e91630986459c81485a9094e01fc71e8403229e4d543f88cd880ff2ec42d880d7161a44d404a86f70d06121c8939167205216a47c4803f094e029c9b1914f264a01fc85044a7814e2c347c4817511b509d613a80d7a0522c3406b8f8884eb2ec42d88b0d015644d2053cb0d226a40a40538bb10b622c347c480ab01af0b9c88c40ab8c7e035c33040a78156029c12c40ab814e103c5868f89176216c40fb85c3015640a41739119226a18fc49f830527f20dbc24d8b8512ca09d2055c25f014f2c347c48bb10452023c201854b014e40a41298d0e814f2ec426e9163229e13bc5868f89023e138c8b284c322ce16c4850856b0996174c31f87d10e420bcc3948815094e12942bb85150a2e33648ac86831b3a029c0558bb32a6602549af4bb1961a34848149143234210446dd86f117d12c363eb8b63161a40a45f4914296c708a4548c02715212c365b1914309a2131c8b28b0d22c52d8e261804f1b712c3617e90ae8d6743843594af5829e2b8c2364ad3829e11b2555c06b0819043e42b810e84eb1bdca99882f012a09d2232d379250256bcaa684651ffe396412085669547028c21749f390ae40024e6c92b15c60ad461d499f970a4ae24afc1291ff523f60218c8c91ef010401f91f291c344cc89784392279237e7e58fd50bb2238246dc0271c79223633a933b28e121beae68859829e10ea3dbc44d12511ebe5db86f08f0b0c14484476190d2499a35fcbb106b1058e0b187b68c57139c2b2461f809a13322eec03d2a020ad4b4b457fa99e35ca2bdc0450509149e51a85ed146112ee0f3861e8957158cb178f1688db3edc7a485ad09563ea42938faf080e11b46fa44ab9f6e16ac25d8df50afe12ac3e587711e9222b47bf44bb8a4e12ec7d7446d88da149e2bd8fa908fe149a2bdc4451f6d14b62ee8206897710147d584071f523edc7da8f4909763dfa293cfb71f5e11242268fb326a63a8a255c5ab07c6130c2558fa908a610e422784451d463eb47d98faf012e1afa255c5b11b723d2493780490b5a3a8c6fa844d08db3ebc2008fab0e6e3ed21bcc68d16f6192c3288858844b54cc1e8406f8452009c037834918d101be37887610452009c38c8a51044a226c1bc83a10736203c29990c3077e01bc61b90df09561d8411486f114a211b4112862b06f20e8438c889b0736203c299852d0a4e0dbc3c0802721860efc037903704f65b5446f856f0f0a376c1738e211c2a15ec6888e1f0c2a13bc57a43798ec21bc4114878114a21c640139337050a5adc206422584521bc4112871906f24cdcaa7828486f31c6411480270ec21bc411081810de609b4304822518361e041df806f0d1a0de2315c7610bfa1c6431547858482093c88b9195211d1d8638c87af03d60f2c3c283490452009c3788781207a1d8400d840d196e4d4c437888d048638846a8843d1c2d223603d94fc90df090412783648f5f1c643c283490f5e08a42ca93a30f67088437847af8f0a0d24114802712be1bc23c2c229004e31a22b7c56f0f091d8658691c9043d191619e8bd68c7b1b0c36386f88c53195c9244589a8d61d821b4d14b06d24502289cab11412142455544f59e4a4b7a255ce9b043d0ffe3f4800c83e7363413f416d8f660ffc97f854b0b2a548c32285f91102553c2b281f310be25641a692ff0a96548c2ca85f9110217f4b1a962f2a2a01143d9899f084e352c0b681ed104d109eb6a863d2b750ffea9192ff0a9622540524245a49e28240a38a2a83e7548c3d992ff0a9617e42fd8881004e029620685b1048901ae97f954f084e10143d9806b07fe0294b6d839b1a7a0d54ae281f2814b1ecc2028401092a2a8c213806b07fe0294a2696350d9651342fd951511b6035c569934f0452003425586971ebd12fe08984d31f0512ae8a38f8d09aa12aa052c06b04f6109c5518495080210143d980a505961d32052d2ff03da09ec1ff8359045209648bf8629189224fc1d18b630d62029457d865d098612ae73c8da317d20b9c8c743ffa0fe3b32035c40125fe109c5518495080a1ecc13f954d07fe096403584ab0f5e41fc1a944ab84b24e7c13f84a12a2a18a449f84f5095651349ba888311ed12ae32e875929722bec61343ff884e1ecc1ff81b728860d621ffd2ff0802109c13f954d2c5e553c24a840507fe30048bf939f1a724d3c995907f285a21bca008afb12b62f6a1ffd2ff0802109c13f954d2c5e553c24a87b3095616441ff84bf20fe50b413494010ac623f225fc5890b2e16449a78bd506a912ae97f840104fe5534b1795152a9e2a8c20287b30a9612ac38d94432db622440dc85f903e613ec276818f0986236426c85131cf227cc4e644ab88fe1004551842725fe1284060901d04fe5534b178d4b2a9e)))) (q (q (ReplayFast.packedGroup 6 0x2ccc55884352d890a2638988f307423cfc0c78b49051258bc6be86f88513193c5df4207a5fe26bc23f8489258e2cea0b4c5532945054e380868a82532d4c5588b3316ae28cc1cb848d066a231a087ca3302822ac206ac08f01aa18840b28169021d0186030807b811e36fa030c02700c2023c03d82292d6604a44af8bdf246901eea1184030142024c114807b04a6054a03dc07b23dd054e0a98129248e4954886852d21c9054e03d9174814f0a7c5f44061840e018401380a704a60472053c08f004e01840a982072846029c20280a10b5208a40f796b316b607f43b4877d0e424a9c14491412136452c68c90e7227e1fac4908f19268224bc2b084cb0cd20a3434382c70d3a18dc406428997d21354584420782a6023ca1180a1012601842d480270452081c12990cb04fe5acc144837d19a60ba440a881f0b321dc464b90fc86fb48ac6728fee85d318547878cd28513094c2d48229080a0ba43b4876b0e4a0f6c1448c830986135473c86cb0cba05b41a68ca685130a241be43db87b610bc144c4470b6e0a244659100888f431c85d85b5119510be2d4804319061354281850f125e35547b243db8efa16a41be804319061354281850f07b624bc6aa90c886fb3c6491290bd0b3243ea174cc97271e237a103c153011e508c04e80a100c2009c0588207070a10bc408840505d20df424e88eb267600321bec42f04064ae2174d3bd12763c6ca8a84a9289a158c2b2862529c21becb4b8a411a5600f2103c4992845054e047942300c2009c23f8207154611fc11482532d66054c0218445193e16dc66e415385d210cc86381531fa90ba67e581532179081e23f890b00c3023c0308207080e10cc2019423014216a4013822905d2094c0538cc32d66232c40a881f254e1dc40fe938f00023de4aa88f6885d3100ca11958905d211b2103c403011e01842d480270452081c8ed85b5080e44b48f48375993e348c22f8d6e840f508c05080930b52009c11482532d66101c1038f9122d2429c8ab84a3271d081e1039241219e3f7c0a9c5b702a5081e2da82070a5a44240a98f7a840f43747b68153807e327a030c0270452054c201808f2846028491e91e5220e094c8b090d52d6601841448fe7007e288a0a9c403008a054c050808f0181054e04780272846024c0a9840704524774882923704a6176c053820721a1054ea1180930b52009c114861302a6094cb598375271e48b43b490c9229a166488143759eee3f5c7b384871f0d054e3098d4b004e08a402291d5245a1124236815323c10ba61748243250e10cc91691d685d310cc893429f89aa11b2139c2ed05d2111a10fc4c522d6131c8a3415d82ba4ce2104ca1d066a2b720e9c04b0502011c0278e950096004c02783dc81971a0c796401793462c8415a8b268027074c0258281050a0df410f80cb069619d41a48047009e005c0098763235e053c2608475117611e40888497182649920e9c0cb032f194c0a740cb843e011c0658b1d06fa0d64065907f032e1bb4065837d043e0c3433e867f1a5248120cbc37d00960a141df80cb050209a410f804f002a004c10486e90dba09cc0e98375032e14cc068427383922f620e9c29f0616074a104c37d00960a1410f83c101960a0433b86f91992012c10f8047009e0054008917901764292065c37d0096004c232828505021304289859104e611e406583c104111646289837d0096119414280130502130410f8347001a1be45bd871c8a270df410f8047061a0964027804b06fa119410f851304e709cc1ac45138cfe0c341408261050a11e450190671e0a0e6c0688d790de214fc582863b0a2511961be804b00260a1414084c108ca545414086f90bc212a4065835888cb004c025837d25fe0a1410f804707821c4c1d1891b08ca189c0f684951681119612c8f3086fb0df4025821f008e013c00a85910cfa460c8bf831486fb0df4025801522f10df6025828108ca087c00b92cd06fa19d4b0d826d1102011c63484650b950df60238c690b76119421a837c8b77087c9668465200a2d2210fc21f0f621b842dd87799e360d4a370c04b009e1ec42dd83530502011c10f82590022004c142839b1a1a0e841c281ff0ef20c7409e8cf101a203f423f840d07d6423469685230f321e7444a8511145a299c3708a5a912b2f445e786e117811e766c58ad08f331e6444a8511158a2bf43ce8ae6912b05cc5068dc3143d1e66a85889502e61e6452b48958a22039c0ac8bb48f63012c1408047043e013c3d8887f98d610323d8c21f008e096414a83cf029d1e764f5879d0bad1de610f804700960044142827305020d4c3468d8d12ca2dec1b987e48d931b2470e45bb843e1196023825e843f011c027804b00221de42dd8c6919f60a14140839b04c2087c43f8c29179211942c58323163e2c4c3d88aa090ff33ec19089cb08fe4d2c9858bec843f15e410f87e92db516ee02582850ef20d54140839b1e0a09cc023804f002e4eb4208840d08fe053c0378261070a0c7409e88ef0b762a2c2c58b1917f621fc90089a290ff039c2838b248ef30d3c28e804f00960a04023846486fb012c142804f1b12206201dc27106f900e62c285910ce219ba017c1910fe249ac0008683005e101c2018a65007221fc01d8eaf1d663aa475a892709de1de243fc001112a236c548887f09de) (q (ReplayFast.packedGroup 6 0x1e7618e90ed20ca1e6603082588f1341948e582ed05be1e247e6478d881201fc9a786f11a9a07823c4d2d723151d7e6cb82090d5217dcb54444b8ebe113422591ec8ebf3c042248efc866f0cdc53e4753872a28d233ec67d16c2436433e8bba85e30bc482a475185da0b7c7d24749a2b628ac19a8b2c8e13187c142431f8e12284418f8a0c8e130cd41918abe8413318419e82088acf159c75d44bb8bea031424984ba8dd7192c5c2874886c322841b046d1930e1444503456983a615a234ed4f9092653b20edc1e503b62662311c8f71e9915d68d89096882b2a941528990865711e403f42f99bf20b9c72442c382e2156c2164201a50a3a4a04bc4d9012d0666960817f893a15d20bcd1c925f104a60718129141228bc20a8a2881b705e457483b50662036c0bc814f02820ed4198817f069a141c1008b3c82ff11b41da833118ca141c1918baa82f3036c1da83310a461c6406a82f902fe071c55486eb00f205e401588e315c21a7439f87dd0bae0fac9f6808282f3124c38c8179069a0d245548789158105fe06d80d502fe17dc015417f82fe0be406d814f076a0cc419593bb0332072c6398b228333009c06a86eb00f2080471b81990c4505fe17c814f01b60ed4198852301aa071c0bf802b27760b0c3688201168505fe1da8331029e071c2498127029e0ed419886d1168601e48ad8dad02fe11b217cc0db0a460e6c1c280d50926053c17c8acb07422bc434d816885f303541da833105860be41d08bc685f3035438583850e450b0e2498cf310021d443af903f173605041918159058611b41a68b2281b7148c4c9870913f2053c49582f908761d4c4f8839b01b61d7e1a496088ea70ed453747098e121a9c38c814f12560cac9dd89a700561bac8ad86dd069227246ac88508e13274c4c9814f12560e341d0843a8da3050457842f98732264a100c6eb040105fe1a4834d13922c5c159820081ab51dc0bf81e101aa27d43758a851876053c100c0791a85067e2aa82f882ff05fc4b18c0a82ff067c5ee817f15da0cac0e38c0d0736542c5e1419f84021b444ae86d118161c2454280d513ea2bb46068c3b072621bc1cf819f17851b463688c0d0d9e2a14576834b029e30ec5d68393035a10ec1cf8bc28da32a1457680d5119227d217cc1e705f105fe06a848f13e9035654280d502fe0cd45ee4201866a2a1206ac0d517ba05fe0f5817f050e51dc70495031a3607846688bad0dd6080461d814f1eb903565428c0515da255c06a8bf92d89035624b80d48d9f053c61d846c872f0d34b6841f181720e5a0d6c185066a076c1c98159058207c41dc86cf0da206b425846eb80de0192355cb7b0745032606280c886bf4aec166835f0b8624fc35542cd859a31b2370cdb314d5049e1cc81268d93387483a908f205a1b24ad546dd829e24ac23643f98b4a0fe234ec48b26051a5e13e9313116912fe55584108227044c25f91468aeb25b42ba4369855a16ea13ec36904f91a2e777803123591a1e06385f309750da634b836881df072c0f080270d0e537497f85130aca3fac62a8e0301de3ac2343d4dd25fe05b42b28caf18a90786a47868716aa07844d68aaf0da628c2343c653174507860f08b310d3a2abc3438b551d121a2c1cd8b2716fe144458d8da1020d1a7655786870aae2d52345c1e1166207ac74483cb0e3214f2343c1e1109e2cc20f0ce890a22041ca47870f1d1207844788687168e1a2c2a685711012194c3df94db16a91a563398cd68d1711fc06a8b388d0f141c744420583b6151c10240118022006c10b8870885b1f342168e288cfb49e45b382a913b119de97f808b02822df231dc951129d06f692781bc8c6f05d4b2844618bea1182310c9291e8103de3a980f68ba319ccb074561873215822c4c1850b1116ee63c802a8b33080c0064591895251320b0c28702c2218c5bd454da28a15542a686531c9915de80388cd0092019c01645618e0249b4a60453d8a22041a1cbc55b2aaa0e5ca314533a16e093c1218e208a5b24646ce45178c9a1954425451382da189a287d27106a5132e0118d26898f1a2408344c5934a08044db44b1871a145a251c1f90aed1266357891e8907120c419423d847a17421c8cf9f18e100960128390832306443f8403b8d5e00ea244c4dd1711121e01a88ac88eb025437b404380861e32232c02316b9115e2d88eea805300a437544478b3e12c2015c17f005510be4b4849a87b7123c22b4391803614f21bec1f912810c9e18e919a85d3244c4de42c784821a52146c04b10550a260fc88ee840f3d0449481c4825325c405c8a08821f352454a4107821e2d4c2468ab1040e2d5c0838b29021e2d4c34d839103ba05a2087cab1020e2ca40c2820716ae0e4438092ff02de26ba083c2070512043c97f8107025e04a2087ca33040e2d5c55886d3135d041e10392ff02520e6c1038b571562043c1cc81068513081c14489af25fe04a41cd96ca851328cc10390c516ad081e558820716a60a241cf828d064e0b1c1748b3306fa31045a78393279d0df6103828d16a626bc5878ab085d30a344d78289040e2d4c55893bb161d0b1e87c8f1c851b0a344278b33040e2d4c44b8ab0851b213c21a42899652081c1448b33109e26bc5588185115252b2144cab1030a081c4548b53071212342aa810f0ebd081e1448713040e) (ReplayFast.packedGroup 6 0x19fc33d8d1702421bc42de411d926604340b2843503f20594499810d086a07ac365855d023a367413f411d804a04720f5c10d08fe2bd4342853f03f106f6499810d02ca10d423f81eb1f3e07cc29f863d10c62bd40de868483e724cc0868165086a07e40f58f9f126604340b28435011e4bfc0de816110c64fcc63481e105b2595a0dec10d25fe053c3678af500ca11b415881bc83d724cc0868165086a07ac31e821b0cee07cc569421b926604340b2843503f30094b1b41eb82ca24cc0b381eb03e7043421a92ff0cee0e9423684e12b12004c6f591f683d724cc0868165086a009408e893302ca043421a80251ad24de20b3d2ff092e310a0b2c653126600941e186750ce619c42e58d170de1058e0b38162825f0094584410d825e5b2c1cd884f03f20434047847f04be14f42c5412f811e0094206812f068e213c6a0849703d6096469e81f7273e4e8406989f3095e15a420d81652dc23722097c10d06aa04bc086884f0cba07e42a6810725fe078404780e303e62d2433f816b095a1d6432d8519064a168c637909083f30434012808f04521bc40fc84c3092e430c1aa830b043630ac3fc8533089e10e43708d77046621a4641824f122108ce0ab886883f307e442794dc84371bc41148025011e4ba455341f9811e213c2b286e0821b30a40f587190796540c1e68025011e11fc20687810de204bc34681f9021a160c10d8653073617ac2c5421b98521c6434681eb011e07e408685831e06540c1e68025081a1e0437883cb01a2172c365875883f3023c0128c29081a540c0f5871907960f343c086f103f21a344aa812f0396171c73c41f983d61c641e5839b0ca630a434681f90052023c012840d07fa02c4a8181eb079a1e04378847f10ae162c47a872f118107e6a8192ff03d60f340478025081a1e0437881e10e320f2c05883eb070a125c23f85cb047e194c2a689490bda1aec423839b0fc6162c39788b883eb4244763845320d107ce97f85110a4d063ea7885c081af196c2238afa80eb2ecc46b8425085208ca012c08f0fae0f7c27184dd07ce063c200849701c601d410d81f32a1e009432980cf196e035c1e88b8106ba1f9421e854d02af409c1248e3a819f02f406792e70b71009620085b10fae063c1ef83e709c6137403a81f3011e07d427c83fb02ae009478141f587be138c26e84010fae063c1f3807503e6125c047823509c6168426e87d70b6207e405e84b5234d07ce071808f043607cc0fa84f9120d086e8b88e4122a62a1c81641f9850a0a0496084752c9e20ac5c041f3811e07cc0fac6830ca62bec81c41f3811e3c0c05e81c90372055c11a86ef03e6106c1e841f3811e11fc1a9884f07362bec3c3903882af4b240f9407587be137427183e7031e1f5c200849707c2023c03a81c11e0602f447c91a702ae4b24b6a81f3922e07dc12c835482af023c78180bd03e62bec0ab876103ea22141cd853683eb07240dc92ff046a54043778615083646ca0f9c0ff0ca612220abd661063a2bec3b08157070a1b220abc08f1e0602f405881571c5a09fc3778353011e1b84b30831d08fe4bfc34182891b6a0d3c2d983b304b21e942b881ff10021ffc3d187db06020bec22c845b0cd607d41ea85d907f101d61ef84dd09c60f9c0c787d70b62100424b808f09f20c84615821b0ca61a34347885103f209ec65f8289110a07cca87819300ea38920f9c68328522bec3708db51b8e256c12c821503e602a2428c31d04fe0e1429b839b2a1e598457d86c988fe4bfc3d295b10ae21d3c82b87ff0bda2fda29bc08f08fe4bfc3f283a300de45142c5894903c217b428c421b892e10042d887d7031e0f7c1f384e309ba13e41908c2b017a04040478235043609fc23a8489096b064c433884f1766196c9898446843708d404792c1096a14d4a878d4f123a50ec03ac21b00e912d6a148489a5fe540404791bb15f6213c25a4321811e4bfc6b69653050249ac960853709120c8425acecd29f51226341865305122bec2d986e10ec23cb4364909087bf1f5c2d88401092e023c97f926f1ada3c0c14092c111fe12247048a4b12960f7c6a99039064a1d846f3861519410c8642792e7096a21720c7c5b10802023c8c090c3064249bc78185cb0106063a190d1812186153420084e309ba430c04792ff03c20c94419817b141211fc19086831852194c99d903913564fcc045432196924b241904833a3d644a430a91ec9057115421e8eed15f23b02299c53329f920368488ecb08a241b23f8c8692ab50fc61f881208fd7359481144b3896639123e6c5a5257e1b6a3d8cd3703c1173603f86150b991e7671688570509019e0338073081d1e363b485db2dbd1e263b5872519b2100c8eb46b38fae06221b9d29700fd096e35983d8849b50ec37c41898c4e01fc6a6825b2452093478a818924521694915418986e601fc8328229050e5634b20876d0ed60ed43c9872505763c3c2e7857301da42fc2d986831cf6082cad1818923950936914807f1a9a0dcc3ce824c86e7102403f800503c2093c73d424da396419412682ed1f990936832807f2452472c126825b05be462c31f928f1a9a57240f0425b86e647d4832825b05de3f3212dc37309420a1412d93f686e74194204878901fa4c1c1408bcb19220dac1b9918b05ce0b7c7e691cb12ca36223c4c78d0f12))) (q (ReplayFast.packedGroup 6 0x8402e808f28da4c645b180850fae333c2a6802101a604540ea92ff03c202c45048527144e15f4b728a2500be1ffa02ec02100ba022c3eb8f5281170174042817500422d8c97f85270a9a213c0458a270d0a0bac9e740858042422202ec02116c6038c02e80852cca1cf42d6925e810b00845b180e300b6016431b808480bb008404780e300ba215479387d71ed10216920934f21b901762d687d71fdd00ee04780210221009630e86b8804300ec37686e7021a023c5b7803b00420434012808f01c6017405484c3010a19d4338851d1a2e0382042c021021a023c01d80a9218601742618085004a038c21a8b490a020382042c021021a023c23f92ff010a04040848569019e029412f90c3086a07846e3846d228a03fc26c8832814b033c01d86ed0dce043404780a4819f00ec346803b0dda021405f8101021204cc067885b0cea023c08e825c819f00ec042810902021b7c33a92eb0d0615a4373810d004a023c071834f0a3a11b40678d590cee42648908e35047a44aa067c085020204242b4803b0dda008408693f3074619b413a4085811e043401d80a9010a097c28e8675086902a637686e70d1a02965b78358810b023c08680210076017426c80a480bb1bb4373865d0d1a19cc5b790c30b9500ee0548025007601740108565021a136404240a98076125c3a540858ac6118ca038cc680bb00ec01280d100ba00ec010810d011e4bfc14282810ec6033c1d184c11b3a02a412f82590e66021497640a980760a040868021050a46bc04780cf0ec61304b2992ff01520d641a7896524ca11ac6c740a98042043414291af011e3c0c0128841103102960128818810b11ac06e405d807600840868544807700840868101021215a401d83a304f602142c385970b361abc4cf8c5b10ae01740908afb014a02a4097851d08da19dc894412f926602a60528021021a00ec1d1827b0202042404285970b0e267c2cd86af18b6215c02e83850ad204bc1a9868f0bbd0296010810d00760e8c13d8101021202142cd86af18b602f405f8025011e1bbc615836d20b2103202ec10d00420e8c04785630e9a065466a813500ba5972042c03b04f6043401083a30202042404780850ac61d340ca84f11856058c20d4085807609ec086802107460e1408081090ad2009404792ff02424c04054812f010a02940fb831b04fa49cc1d2412f863a00840868025011e11fc1a9834f04b2253473c83cf01fd0296010810d00760e8c13d8121020204242b480bd017e009404786ef010a30ac47389f7121e416410b8211117632cc0524121811e065427886b11856058c90b40a9a60204040848569004a39e46d182ed102100ee097803b004202a42b1810d15f619b404781210dc2371a090c025011e0e0443f40a9821a00843368109020204840ca96c718560c1c20d403b821a0084097866d0076158c09081952d8e0d4c1838c2a8077008432e92ff021a1c7401d812f1c5a04040848569004a023c275813310ae04dc0b2827f1d9a219c02e8359001a02a20b2c101021215a40128121260220441758e78826f009424b8696825f00ec012812f156e2382097c025004200ec08081090ad210ec716810d2cc202f405f847f025e0c7407f849721164c4c0df853f0d9104be01d8025011e214c0978ab7037d04be08081090ad200ec0128021025e38b405e80bf011e11fc2b284d90c7637ac55b94070b16125c887412f8ac64c040df4121821a0084336808f032a3104b638c2b061e095411c8dc681ff537410d403b8042161c2cb8661020204242b48021021a023c23f80ff176600ec13f8271197e19b45fa863b0b1500ee0108bb30b2e0404716810d021202f405f8025011e048418e868f0696177c09a803b0cda103434a81bf0a7e0434b3080210d91048607f960c823b0094047894c81ff00845d985970b1e02f405f81090202023c13f91ab197e09b4218825f062e0882010c10d004a0474090835306b20084097816701fe2dec31e830b04220a143ce828d1856059409b84eb28cd059e047811d024204bc08681bd06b104be086811d02420d641a986ed01fe084410981f7004a023c09788d90bc20a04852802910ad04be090802102cd03fe08e8121021a1c9c1ac4021823a0484086835906a603fc04780208243047408686510c9607ac090812f0d9607cc097811d0d1a2dec012808f25fe2f2c206412f823a1a343888025011e38b409785df001e07e436686a50d4e243448a41f98d862cfa097c653029e0474090831d021a11fc0fc853f025e1a1457141f9824207ce012827c824304740868025011e04840f9840d03f231ac1a7421bab622b8a0fcc10d023a0484012808f03e6103434680ff25fe0d2c1d2934f02c60c6a0f9c1210c96194408e810d03d7311c1c88b8507e20d3a090c11d01fe0434047835306b20484010cf9f0042082c0b18f0a82430484a33810d023a0d641a9808f001a06f45bd8165050906f63738b6e82cb02f405f811d01fe023c5bd8e2d02c649946158211121e30b2090c10d023a0d641a980ff004a023c32786571ae200340908b7b0c7a38b40b1831b050a084c146827f11b2179c59b4121821a04741ac86570c9e35c41a992ff1bc1047608e893302ca06f437686e70dbe048424b8025011e103450c91f6824324cc0868165023a06f4376802525fe) (q (ReplayFast.packedGroup 6 0x849be449b80423c72007c03b001d125e010883a87b300841ec44898076220223cc03b10f911ae01096b6832700ec0c944638042265a22dc03b10e9116601d88728897008423c4447804226ca218c0210f1d10a601096a8884b0084aa7441b80422e2a1fec021194d0fee01d94ee87f300849b543f180761f1a1efc0211a950f3601d882e879700ec2c640c1804203020f6c02103d90f0e010897c876700844c143a5804226d2016c03b00590e4601089a8870300844c4437b804226921b6c02113b50d7e01089d0868700844ea43218042268a18dc02112ed0c5e010898a861f00844e242fd804226da17dc02112f50bd6010898685e300844fe42e58042264a16ec02113bd0b1e01089fa857b00844f2429d804225c2146c02112e509d601089c284ab00844bf423f804225d211ec021130908e601089b0846b008450342338042271a110c021131d086e010896e842f00844c642018042266a0fdc021139d063601089c082ff00844bc41798042278208ac02113cd03ce010899481c300844ce408f804227a2033c0211301017e010817e80bb096446b8c3d074500ee2a5802180ce0084047818d00ba00ec02f841080cf00ec5a6806680bb0634100835902f20634100834f03f60174047802125fe1bc418280e106f62934045811501e503860fd80e10de105e60fd808f00420d0c0c68201069e0084047803b2c321fdc13d946d02f24f5c6cd86030c0e0c141c1800f07450806010808f26320d0c0fdc05d25fe04720fcc6130f6d07de19a8644831b017404792ff1266123437981e0823b12340f040e1a69e047206bc9ff08aa395203ac0d7116e01d42d880d708ea1f5c34583e101c206347f582e70109063622a908905ce3fba06bc0750b621bdc3eb818c80eb197427182850896189c2d8865b0b3e364431c807520fa21ac4dc40758b62196c2cf84e30cb21f5c4b6807513ae023c76f80d70a3107ce4b3875105e107aea74853a837f1c5c43c41bd885a1e3c33e814718e506566c9859082c710ac068408b9cee04342d281951cd6022c6ef81631c6e185470882432b1a1dac3928401199a39b20cac08b1bbe114c73b408b821a058c0108e111cee38dc121808b1cd6325c21c876f1cde1f242ce8953191d022e04593531ce5022e73b810d1c6e1854708824302c600840ca8e6b087a39bc200859d011639b20cac44f1ced059e010849c80bf1f5c2d884dd00bd058e73881631cd6111473b416382c639da0b2c2e70875058e7388449089a39cc9a98dde826f1834099814f01dd04ce782801f826651342fd95150eee4bfc6a587132746007c2a586cb11b2157c97f82f5094209fc12c825f04f21fecb6341338266009c25f4135ac5e1eba00fc01f26ea513200fc01f137e18a4a2694670bfa12a40998696825f58a44af401f8742007c4df8358803f007c0974091808a0242097d2ff2a9e04bc2bc8133809a1c4c97f854b1b7216c490e412f8e261b149d18bb6824316a42d2905e81130224a12411d811e0084207411b918a0cc41918b9e822b093c656410da42a043408d87d7242a21a408a843b094e39d408680f30802480c5b48c56822b043408e9214821b045478681212d6e0434786412190d2485208ec4552421046e22991fa821b47ec08680f3894e48540798259023903ce73a811d0452048413f80a120ba16b401a81fd0eda1e4c08d804d0c4e482c08a8e2d2276097c69b82c701e60af490182bb076a01cc2e18287044e2b6418690152116404208ec627023a1ec2090d20b089a3c3208ed05d128e44ea08dd20b088a47ea08ac1150236485402680212416112489c921082370454010920b0f6e485208ad1fb0042482c2229214822334dc06a410d804244ec90a844f242221a405193f7087601042d58097241e133c1f187cb0ee2508c73a848720b904166d880be819300f4b4b8a4105525a5c01e818f020a0324520410980ae046c38f4101863a1a249e0810681ff16c423a40e381c608a40708ec307c22fa43ec84d51e5203f479982fd1d59038e03f8f3701c20f84071824f168a3792071c07f0c4e28fc0f040e19e6e3b0c0708ead01fe038c35a8f391e2a18fc0808f090d6e391c79a41018c7e07ec7618f150b620384756909f16c602ac23a84dd0d0633ac9fc8f2d125e0bb42d985b51da23be444082891e4201cc684939f0d1e1a342ef835e81ff3ce47618f370b523c542d880e11d5a2d8c14282e71dde11d4341938f0eda1dac41287250b522d8c2e640e385ce3bba070c7d71e29034e2c98ecf0b9e207440f87c90ee20f8cac09022819f40b47209171245e454a05fc27505ba11b417782e5206502f6346868f09c616c431e863915924b7c24d40a9853a3fb2052c3a104fd022e916843a810b3b0c844845521090176010808f00ba3864010807f011e56cc042803b004202fc04589030311022e02e808f004202145f487570402130c90f85252ac209fa042c02100fe023cad9808f00ba0084746803b0fb206242d887d726a637fc747854d05da017c730405d8042023c02e841080cf023c010841080bb00ec05f808f00ba1f5c2d88db909ba097c02fc021011e51b4b0c80bd017e103c12c905900ce170c6c387851ae2089a02ec02116c600ec97f81e100fe153402e87d70042017c9a9925c80bf00845b180e32ca205d49a8405d8076) (ReplayFast.packedGroup 6 0x30405180d900aa09ec18e81ed10922584183830b0e9a1e646d1405d8182015402e83a3077e0d1c4b0884880bb01543f280c10146027c04e80d904f6109418e80e900c2197402e93bd0302319c37481eb0ac6017a084cac315fe1b9456740e980aa1f94074951509523c6c35540e98182036402a87e50146368c32e84d901d25afc3058dd081d3059c2cc83f511d5036602a857904f60f7c212838508d61964026810b034a0efc1e083a107360d1c1a6884912c20424074800d025e096420380d9151616c45d9842e825f532411389390b0a0fa440740e9869a0d1c32c8093009a11ac11483df01620a1c0c08c670f3e17c40ff825301d206fa084c055034a0d1c1cd8659013a0efc660846b0af221a4097836481d303a408485a9271e1da43be81db0f2e0b9cb3891a483b70b9cb3890f68213388480d908302ea00cc3cb87830e7238ac61a9089080241e2074c31d01d24ac4084843d03b6099489c901683b710cc2d286150f061dfc3be872d0e4a1e4441082b9057617bc0ed88370f7a1f8c0f780c7196259a423341ef83b62b9420e818703e1042670b901302ea00cc13287830e7230d4715906f080241ea074c5a50c2a0c7401f938f1e261da43b681db0efa1e4c15d80e918be0b9cb3890f481d316949c78769007e18541ea84330bb21b6c41b87030f721ef43d187e301d232c44f18bff175206cca7540e9807e07bc917810901d2119c5ff94eb175106fe23580b1063a257c0df86150b4a08bc1668f771bde10cc9178f751ef10b362ed86c104ca17bc3c1877f0efa1cb43c8876905720aec24381e51bfa32c45ff8ae527fa1072117c5a50c2a4ac47a18f5104ca10cc3bf8f530e4a10046668f4e837f381c7ad8fe71ef63c1c67c41a587be015432c81a504f606fcac8879e837f013453c8b4c834b042c026846b00aa15e421681a507fa05044af91390a1a10c40df8653058506fe18e8f571ff2018430a8c6b1c0648bc7ed41a582160154006842d0cb211ac2bc93530b6211d404e85a12d36155428c88aa821701542898f1b003e196404f80552c5e189c13d809d277a0f7c212840704b20e8c08582cd195501560d2802704f606fc02a85790ade1bc49a987f9081a12fc26a8e9109b257b406d8064834b01540df802704f64d4c20884bf045e06fc02a802726a612fc0f0841108fe1b2c13d80b10736059c0c085870b8e06942f6838107562a7a02bc40f092a015c20642678cb2027c04e846b00ae158c8ef847c845f112c040c18102cd01560138081081a0c9402a85790102009c13d822f0aa21e0425f82d7082108be11d822f17be37c47ae8ba51f1d08be71c909b1ace08ba040d353037d015e32c809f08d612ac0b34055804e15e47a2827b201e0c940df80b126a6382c81184d5204640c481785a50bb632d429f8385108a1f2c39d87c30efa05d400587ed0102002402a805703b216241334325837e009c2bc827b07be109419290311c163d149a985930de2408c7d08c5d09aa1f0c3f38439204e1f3c7488328864b0f7c2bc80270de21fec71983630a2906fe013857907be06fc192857508d61a5c34e824910d214ca34ed6391c891a5e8188ccb205915d637085752062113c8114575958e0d8e12486f10ff60d72192c54d0af206fc01383df084a3e3481691731c8216b4173817522363e8411790a2837f06fc013827b0dc215e4192873506c6424484786150d2d0d8e02181fd0ede1f241b185751fee317491845758aea1a5e25f81e08aeb18542f28c5d1ff10d8e73e8bdf1c050c962bc80270dc2109423586590ec202742ba8363064a380c0f0922d0c4e01ac74143638b52121c3b4876b0efa4a9c392869724a6442c7fc82e70f2e4d041b191b5050e0d6c61f90e28d2f185469d966903c23c3c2d98627277a01ac11190cc8aeb424480b8e1d0b4a18543b981e10c4e40240b6801f277a235c11141bf804e1534299844f087a344c2358869049e090c70b403b807615d20dec03b037d008601081bc81930084064432b80420caa05ec03b01791a5601d86ea83b700840ed468b80421b4233ec0210dc519ee01087088cf300ec84544cd8042133233bc0210ebd105601084148cd7008433e45dd8042177212dc02104b5196601096e28c8b008434e42c380420b0a0ccc021033118ee01086dc81b7008406d44cb8076132a2ccc0210b31131601084c4885f00ec21742d780420b5a2bbc021007615da00bc021002d18de01095168c3f008430f462d804227321bcc03b06f1073601081cc8c5300ec46e461d804226e21f4c03b07d1108e01d84228c1700843ef44ff804213fa1d7c021075d080e01082028c0f008474246038076243a2fec021134110b6010842c8bf700844f645eb804242c223bc02108ed036601d80d88bd3008463d45df8042182a2e6c03b2361171e0108b048b8300ec49142e980420ba22dec0211045168e0108b5e8b4300844a1459f804243022cec021104d060e010818282e300840b8459b80423aaa2cbc021284516360108bfc8b0f00846bc4583804228122bec02127ed15e601096b28a470084291454b804217a22a2c0210ee914de01d88d88a4b0084a6b4519804225b2280c03b1bd5057e010815e89f3008479d44f18042280a275c0212d2d133e01d86788983008449544b5804218b2257c0210b3912b601d8c4e893b))))) (q (q (q (ReplayFast.packedGroup 6 0x11c200bc00f07b201942618027002e11b40ba8e5b1cce320c0364017801e019432985fb268e193432a8b85002654fc0d290c3002e0e3c1d18c8a80cb003c0e480650a1a0f620e4c1c30e324c3c0dd933b18ca3b520e1d347004e003c99d840d081e0b3c86181e1038619d40088c03125a172c27183e702ce170464a41c38b62430c0d487190a3a172c271854d106506a699d8691183a09b422c4121833204820d2c26911aa29b4301812d070505e616982d5003a3692077c0ef02f20ac416340ef855e0acc5f2400f8e2e18942fc85950912053c0d285950e2e18942fc800f091224f40d4860d01de15120d2c62702da24f438b86250bf20694788802322f1069638b8e530b2a1c5c31285f9001e12240d4901d034a24f430680ef069e13e445d8503165d06a62ca871700de06a449e86250de204d49f285f9037e23542448497028a15ba0dfc17f054a28ea0d6c595127a1eca0d4c2af0546189c23f893d051a0cfcb628316834b189c49e847f05521c5c31295150a2e00ac9e081a5063a29820d2c393153d0486225826b03c2043430a808b08960a1c142812120be121c3b4876f254e1f24ac190b90c3e417c045810d23fa21142a684c3242615f4212843b04e60b9c27a91c51a7246120ccc08b049e04320c0c03504fd04ee09d802c82d7074c4308023126104be1248cf9287e1f32085c72b1ba1040e081810b20a20bac82d410b85de0bb48e041039fa23d5c139846c81d3040c03f40cf852a191a05dc035094d010e47e80430c45017670187371fb5008601086a7003e00d4266861f084a0f7c2bd8a1304fe017412c810b06fe41840e180bb12721b1c27b81988177096450993752c76220c964405d804200d48d58a13003e017405d959f069d02ee00f80211426017401a937523560f7c889959f2ce1024e288858c80bb0f7c010803500ba0e74889863d061259c202ec6a70d7d008601a842507be36c402e80930042128413f943b2cbe09e44b2858f06a2088c05d409d95c62f3421d4021806a007c2bc805d012602745a683df1b6202c413f906108ee008204ec0350c3e01742128035019e1364964809c819f0174212801f006a09fc04e96af03310086010831d11c22c24b2384c115c616ec3868bae812701741ef8db1084a00d438a8093068e027625384a104fe343412c40939afa128413f856b0499017602e83df1b62024c287834f0d1a194432586950c8e163c0e484ac812701741ef80350e2a4cf40dc8093094e187c13f890504b20a5c1078537013902961718f96813b00d499e81b9036e0f7c206809d09f6514c4a58de921d9027613b84f30c09024e6be835501d61a8432884fd11221a5202ec3df1b6219fc05d816b0432017438a80a504da0a5c29b86050c8213ea02ec16b0a1e03ac350862880ab016c11d88ec806b017402a82290af200d4306801f0c4e144cb17806b012611ac32c81a504ce027c29d8afb019d024e3068b5b0cba130c76780d30b6a3e72040c52b1e8900d602e80550af209ec1ef8425010211ac32c8093013a069412c810b170210941ef827b0af2015402e846b0cb2024c04e81a504b2042c114803501d204bc8139353087a40b2097c23b271d03a6235822904f6060411d81a91c5e43ac0748433025d06063b787391c16409c3f6843300b606020d4c65901261da43be8d3506b6176c2358229047600fc0d4807f081e34f41d186b50db6184c43441a9880203a49a9963881d300fc3b7873902ea03a461a915481d300fc3b587250ede1ce43b48721114e0b9c88a403588d60c747a28f871f1e03a46f8823b08661da43b7876b006a01fc39087390e4a10044538f84834b11ac18e8061080e08dc03f40e99e8a3e3c0308cf91be10276114828700be02740748f451be23dbc7c7878d19f103a6074900f205e382c8138c5f0b4a00cc3c1877f0fa61ce439288a708660606812812f880201fa074c23b007e07f43b4876f0ed61df439087390e4a317c71790eb21de10cc45390e8813b43c47c8903122c208ec01f95688103017402a857907be020402f8259013a2e0413d81810af2015402e8259013a3d7c222816700fd02761ef87fa8103017402a83df084a0c7404080e9013a042e9948c3e81d30f7c18e903100c21fec12c40d98d0615ca04ec25900f601843f54081813a017402a808118620d1c1a5827b07461ac402e8bb326021d3413e409d80ba01540408259129a015402e808104b20c3404e86cb16f635a4221409d8d9609f2040c31d00f601843f5903080bb015413d83df01b2017400f83a1073e020404e8c3f05a60964183804503da167204ec05d0742007c1ef827b0af2015406c8081085a0e7c3358385013a00341a98de10d55027618e834b07fa111c0a082c102b206b47d28fa301ce185415e4081813a017e1298eb680bb017402280d9082209ec02a80d900ba011402f834d1e3610340408d3c8147368c73c922d243248e421c924480bf017402280d900aa09ec1c280b10746096425f805f0696253404ec1810c6d017e18e82cb2b5a1ac41fe82c3085a05c41fc81410dfa314c0d381a910722faa02ec0d900aa15e413d805d073603a406080a3013a0c740f6884902d60d4c02f829904b2018428995f107fa0504216405f818207b4424816b06a6028c1ef82530a2625340c08a790aca017a074c05d0736) (q (ReplayFast.packedGroup 6 0x194c0b18ad715ea0c7c1c6850314b1006e32886530e22056404e801b02b61b2c08d811102c62f3208dc15b0a7e0274388801b0ca605644b2884302362bd431d95b119fa11fcb5c80d482b70274388801b0ca60564421811b0ca6056404e801b0e221b3437c867312ca210c1c2814f15ea2ba423687c1028205ac3dc8a810f4658f41cf81688223058c0ad401b8ca2192c1f8809d0e22044429f86cd070a194c0ac8b8510960354015966117f2006c2aa846105ca031422a93f48037194c325865110960354088853f02b22e1401583f105ba15045e987451f4e175c20983eb00363f82088c65302b2192c3288b85109610c406a802b07e204440be8bf90bee17aa0bec1110ca605643258651170a212c21880d507e20b9456a8ae10306079438683bb10621ef43f184411f4d0446329864b0ca2212c06a83f102b204441728ad515c2120c19a8a1482f721ec2b84111870a194c0ac864b0ca22e1442580d500560fc41c98935179a24dc16e8bd3091604420b1c8430df2190c1388458822321ec451409d8d4e194c0ac809d02b62f3204ec6530d8a2164329815902221e9c3da86a70d8a02743e093d5063a1d240ca862c8223194c08881598266036a088c6530d4e1b1404e815b02b21ba4b5c8110813b053c04e415988fe194c0a796610ca20f3435286a70d8a1a4c37387110e1e056c0ac831d07721ef44028163040a0c4454141638ca6116c5744159829e10ec0b4836702b2058c0b5d62b149d05a652e81411595058e15f83150426087436a415b870e36020acc4b129322baa09ac50d19c6049e1c38393141d048615684ba81e7189c19540f1802a132a077c00509350036006800e81d7066465640e9891a05a2073c6b52041038614096070c49037e2f68a70817b1824b1d40938cfa0cd41918232810707fc06f406f8ce60fea032d35101d23e3a00dc6730106116c0e0853b084d004621d8bf50489003e00880270036003c25f82848037003c33d4011800a13c40088093054e0a9424e40118022001400c401180221bc40328011001e58bc037871b28863cfcb6d8135036e26ec2fc801b084a5932037c011055e01bc03c8a3a80df004415780652a262db4063800506ee1c1c2428ab480db55fc20387f080cb019400882b3148a001428884f080cb001403284f080230014610400f802201b400782a5000a29041cd95c506aa05f2036c00f002200144094011800a004400cc06504e9004600782a3003200441cd839f011d0046007800500220a8c00c806d06760e14037868b02661c4c1af8233098a0b0454b87a10f5252642318d590de101be007800500220a8c00c806d00de04cc1ac89ef0a0a12d2037c0050d1501b608a81330469006600782a300da001400c8115073608f4037850705e101be11e81d702820db435a85df2cf257140fd4019801e0a8c036838500de02f40a081d70a120ba41cd83430ab6006205ec50504a901be0078511037e0e6c18d8dc32b8a08fa036c011001e0c5c151841507360c5c15184150266038400282010442370c10b821b0a1257140794011801e004400284f100ca0a9c24e40658a220a32008c00509e20acc854400f801e2824002853c801f0e14007806500da04cc1cd806f000a041c00887070a22155c14e8a25135603c432f406f800a041c51a8239197a2cacb259625163e056c4f78b4a80db0014083800f00ca151421a81410a1211b4037801300da5624a8a850080cb0014032835880df1fd41c84065800a003c1aa831d070a04cc1cd8065146a08e4595814101ce056cae28b4a80cb0e6c00281071866001408386fd00220e140328141053a153405c865e80cb00140838011070a153400c401183ae076414e400f800a024c0834005801e0014225871900de07842c680110282075c0328cfb078e161c1cd86ff0b8e155c35e86172a1501960078005089601bc2c6801102820c741a485fd00ca0e141d0839b0b0e2d442e3406580ca003c002844b00de163400881270b0e143432980da80cb003c002844b00de1634008814103c2004ca9f814f11aa0194142827f09ce194c0588dc10b0e546457d91c280cb003c002844b029e004c0a58d9f00de16341a485fd02b20c7400881d7077e0e6c2b485c701860b04b12818507520e42008c00f000a112c03781e1153e0ab41c0400580ca001400880bd0ec61a3432583790ca22e1414189650c7a09ac13686a502c502f6032800f039a004401a8065001e09fc013812080db004ca9f4065800a009c206841100220d243c0948500c9005e01a861e800b00440028349002e003c297806d06f20734090827e80db07841ec892d2592141c0364017802200141a4800f07b219d400b86f10616170c2d88695125a141c07580ee802f00440028349001e0f6462880bc800b001400b40bd8a0e03ba036cb2f056a0e42002c00f00de07849dd800500221f5c03694850c1205e42a680bd237501b6013840f00cb003c0b34005801e00143c094850de2078400b84011d322ce403287d726a101969dd81cb02ea25ac4a2858a802f0d3c008c00f0386019400884e9002e1e04a42829b02ce14641348ba6802f0044861806509d2070c013800f18ca100408e825a80234d1c032865500221c6463281a8802301943268655170a130c013800f07b2005c28e8675002205ac03682ed02f6) (ReplayFast.packedGroup 6 0x1b6030860d016a01b4089811b1c8a050c8ab922f2061046e08d811300da189c03081350b6a4aac03085b5028611048a641438802189a09ac22900c2169430685cf103a1ce440a87210c4e044c200806d016a04d46ec8edd2dd2016c77187ed09be3a7a09ac22900c2169430685cf103e1dc408d806d2aca110481341278b6e297a089c1130237544c3a5411380da0f72066d12d1db21104892406d816a097c0668f1b014201b405a8f1b06a64b24254944d081a545432e84e100520964142828100a209bc82c40cd816a21fc036c627080201b478d80cd18a20282088c53f01ae27fc21f91e4819b02d412f877900db217c03640b58502189c05a9513080e2d6204ec09d05025134b1786272a26101c0468087258230442b28563032607aa05ac09d2a465b6ca2695150c4e544c2028407182215942b194e1014300f48cc84ea812f10a404b8b8704110276140862700c208a43068dab080e02742cc8d830d06145c0a7857321ae249204ec2810c4e36ac1ee409783ee0cdc5344061812e01841a5806d0c4e05b4088406d8b2a23ec49e8627080e09642d8919280c3544c030874b014202d403086210c4e10042c8809d10d201b492385650c56135c8e740618c4e0284203840100c2025a050c0970452033491a8111006a09fc05090930afa11cc5f44111aa261d2c3f840cdaa2621a496082812a2602d42c88bb3262502d6a8980b522ea1d2c43440b5a2ea544c04b80350f5a21a204bc09704bd01b63f8886900da34fc3104097aa2a189c1149513080e4f0404b8591016a01ec3a540b58fe2073c4349255086e1d841b28c190ac9025e8ba914910d2114c03d8ee680c300d430f840c809f009c0044001809e002489080010312474c824844d00c23bca000d04923a2090c8e986151afe474420291c70b6a33349168815103e11b439087712b0200041f984ed09de30948e6404f8012025c02780b50012009c04b804f019a08a408886130c2e44aa088c0090092100c22491390fae47648f5922d08d90336224875b26a6414205ad1e70b4a413c5b187d708da4e3c05a878923cd02d62d886830cca11d425340978012101c00491e923de025c8f290550806476c2da912d19b601ec7804097a3de013c8f48097045241542d4912d2996476c2da8374812f002402787d523d2100c8ed845f0aee42d44478287001e44b2027c407001339a470786f31cce16b408d8e61012e396c0278e310222377402687d71b7211b420084dd271e3974731922d0ed20f4c2da84ef0c2218543be8721016a0fcc97283ed0c6618c400480cd18bd04460898e66809f025c72d8127011604d4088804f05de11b2088c1111bb904d604b8e5b009a097c2a691391cc9049e089827b1bb9044e0898111812e396c89c81108227044c04b8e5b009e11b408d8e61080248b472e411b812e396c734847f08921e6c9a98e64812f39a41f088771cb6025c2278e64812f396c21c84451cbe398404b8e631c1e396c37987d88227185471a411188aa399204ec8690c421d8421f92548073055426882d11ff1006e1a5888c8023004400d8039003600441ce8c65032e0d3400282250742006a01cd3472d3d006e0cb8011003602743628039000a0a1464381128073194404e83cd0d8a00e40cb89bf0022006c3298259041e046c093409d8072004432886530e221b3404e811104be096444d926f09460a02088c111002200e438886cd012a065c00d8653000a04d41a788bb0b961b84378934f09a631f209ac0390ca6365437985ca8223004401c87110d9a1944314837904be06a204ec197137e00e4008801b0226001406e837904bd00e601c933b002200e4325865110962e1400d8653029e0274088812781ba044a088c6532a79037628683fc813b0d3401340398ca654f401c89650ca6053c008801b0ca6116c25c81428073004400d864b0ca6365401c80052a7a087c9b481128073192c32886530cde11649a38039008a152a01cc653011a00443258651007236e42f180d08023192c32881bd0d96129c325865102222e141f886ed013a1b0c36586530e22049c67a80dd167e139412c8010824f192c328811107e21b2c32985e1050649bc31b41118d9619443298111023749bc14241118222194c36187111086194437c86710ce6116408d81272326083497086a2824f1b0c4b2811b04ba0446088811b0d86194438886f908b2210c04e86cb0ca6157c20f8a51029e0042088c1670221046e36584a682230274365801b0ca6053c21d8d371069027608d838d07260444b30864b0ca202744258b8507e21b2c29f946f026a049c53841358a1a006a093c17f1476226444e8a590e1605ea08dc1110ca6053c3258651013a212c5c283f10d9614fc00d842d02361204093850d1422221c444821b1416057409a41278a1a286a08dc2290dda19bc378834f060a0f42088c64b0ca20274376801b0ca619bc1a68111048e192c328809d18ca2e1437686530cde0d349e186f082230e3404e8c650c9619445c286ed0ca619bc1a693c30036044420b81270de2046a093c88310365b6208dc50d1449044604e8c650c9619445c286ed0ca619bc1a693c31705027636586c312ca027438883c6813b194436187110df219cc365801b013a0e1c1c98163159a140c093409d8d861c4437c867312ca210c365801b0ca2))) (q (ReplayFast.packedGroup 6 0x55e00f83d882ab007c3d24151803e51da0a6c01f1c11052600f84308287007ca804137803e106a09ac01f07f904ce00f83f88257007ca764129803e0eca093c01f14c5048e00f8b74823f007c522411b803e29ea089c01f1531044600f82c6820f007c15e4103803e2b6a080c01f17e103f600f8a8c81ef007c52940e1803e286a06fc01f17d5035e00f8b9481a7007c0c640cd803e2ae2065c01f1525032600f88ae817b007c45940b5803e29c2059c01f17c902ae00f8a9a80c3007c5f94055803e2e5a026c01f02ce11a4365867b094e1032014cdbb05023bdc1ee88b50026487c2f380ad19be36ac142856d07de0e6c1b5896506b20d4c4848f92802715e40a784e9009a36ec20884e90052138427388b501a211a406880132b12052c09588f8809b00a427484e709861bc407e8405009a2fa402a405b8e6a1bc40fe8769254e2fa412c8ecf1c72426c030823080ab007c12c86f109ce0784274854d0bc9013600f86f104b2078445a804d0ba641b484989012019013630a81c48053138427384e9005236ecac480d109b614b4140402989d2103200ac037009a32a43eb935300aa00547a28e9f1be211342208cf900fe3e1c3b4840116d21c847c296e91f1500562d8804d09c644e400a8ca926a601542d280ab01660faca9d80b5088202f40148b691c7e016c0ba824918ed00a622080291c76016c47640bda0561f3c81340b3809a44e400a935301663b7477184010f9e305a059c04d22720054226844100fe10048a887cf229902ae00f85b1009a138c654935300aa132406a81f90bda01fc20080b3204a0bbc89882e70156326a059c4c9093e13bc05a80b31c160bbc04586cb0846302205acdd9016a3ae202ac04d178a3b9c4348b6922da1f5c6548f8f0166390a026c0c9009a01fc224843308d64572026c7d70802101c0268e431f1e40bc27f805522a9013606484010fae01348128f8505da0bbc891803522610136064804d080e36e426e84c30fae02f4705902d1e8a40ac08f96e909de1f442a18729094902f6064840708d61a7405880bd150e489c917862f087a077c906945e8193032475c82071dca112403f84011dba1f5c74f8407016a3762064c44d08aa01fc81691710802454c05ec7d7080e39046039226816b05d491340a38c2600da04ec36b060a05e2025c04b0742009c00883590de6007c02583a10022041c04e851107b1027602583a1002210d41ac86cb0a9a44a2025c4cd009601340228011013a1a942ae94530e82224c1ac8435001211b40818175226e06743f0409d899a012c0268045002a027467d801f0022598421a800908da05d41ec80bf2ce2104416b847f140200f427591370a7e0e4c1b0409d8cae007c266804b009a011400a80110822059c04b835505ae280431e830d0de2027204fc40d214a160204ec0111691025e32783f080d7007c06f8a7480af007c0b34053803e365a01bc03700ae452a01bd031006e391402980272a8208a43ec916e80af1f5c029403780a61f5c01b405380a6015c01b8e4480c3373c670405380c23e4402b8e45006640c48ba823b0a6601ac1778b81227a18fc04a80ff0b6219844968683098645bc6759363023e455c04b814900a6016485383051a0a4e7c05e8964812f40c47c882ef227a2e0404a8eff22e601840cd80351dd101ae02b84b280c33e4489682ed2061015e5c0805708063e44013822922ea455c2a49031007e16d4203807f0196007c30e40579f22452c26a802704522fa48184037a29640c42d780571f2231743e58771206216bc01b8077244207f202bc057095e33dc485405799e222d200fc061003d00a627f844102ad007e035801f00ae58bc0148281050a025c002809d137e027a04bc01f00d6015c01482850c4e58bc04b8355212a0d6438d8133073641fc0708f170ac62bec02b86e11691027e04b801f07460dc478b85631c1900a604b801f00ae0f74007800520fe00a4035409d80ae0d2447d81ad026d01ae04b809d013e007c94080572a2a58bc066800f20fe50b4002811300d5027e00f811101ae47b204ec95900ae027404f8251098d027e04e8097003e015c306809f10d218848ba824b01da181a04fc01f0fe10276a8a801f012e018404e88d1003e02d4710409d803e025c030957f00ae040204bd5132582007c14040818aaa03da036c29f0001007e00f806180ae009a00fc01f097d00a602b8358803f005c00f816d0245007e25f801f00ae0134030800f0bfe41fc611951500d600a41fd875d0e6101ae01e84eb055e2d22030c6f3003e189c23f962f0cb2027c23583e100ae183430381eb0fae1ab4a898128803f007c32e405780da189c3068081003e1594a6e83df00d6015c030822904be4604022807b029a028a02bc09700da15e401a8081003e189c03082290c1a544c03594dd0c3e015c13f92c10145025e05d806c810301b42bc809d012e130c036862700c208a4306951300d6101c5ad80c90c4e01b40b6801f016201841148151010205dc3448a9d14fa2874a61823c8193034c1298126812f0274313840700da01aca89816d0952189437d8f1b00ee007ca8a8061045218342cb807b0cc6025c2b18afb0145025ea70809701910276036809d009a097c01a84cc813b12fc036c06d20fe027449e95ac8227158c3ac81c11e2d02d66eb84411c2d) (q (ReplayFast.packedGroup 6 0x154c012408f8452003c00a80f301861a0c04780370bda025c06f83a10dea012c45e40f38d0608a407b80ef0b922904b5780f306aa002207bc0ef0b9208a40078511091a019c3438a3c81e70d1419780f681df144408f40df811e020c38a840b19f61a9c4dd86f08187034c03c811e812f0c3c03c8a48811f00f40418333011e025c247803d001e32e40664097801e00dc2f68097007a003c0478083033203cc061833f1491030e0cc80370d0a11540e740b38a22292204bc08f092200f4041800f06660c0c342802b0a7e04a2047c03d0106034c18b848d1115020e510853d0352003c01b80110bda2c42035c5cd08f501863f48258807b03bc030874f0206023c0f38155007a001404b81772042041c0a98803253e01ac03c8507254a03ec5f180b30162040406180c50bda0f6c5b8841302b101ae01e800501de01843a781c301690186081808f03ce03bc01e8005012e05dc810810700c229d405a806b0049018604781e701de40840aa81770ae2200c416929f0ffa1fcc40087a3007a001404b8079254a03ec05880c3036206cc0628109093e01845f780df16e65abc2ea815917421b646ce832d01060c02084c5d1007901869da85210a3e075c030410782ee015c5b14103807a0014077808f012e05dc0aa8da90206158405c81068207079c0aa8da90ae2040c56f85ed2842175455a86d7270e0e14620866c811f03bc0474107a54a29d2080c69908a62132047c08f020e042401e40ef802200f653f8101012e03bc2e4803d02ba019c0ab8a69022a146a0aec51101dd00f6077851101de1c1c08080970b9259840bb8067022a5b9430d9421007a28ea08ac555142100f60ab806701de1c1c08080970b9259840bb806b009600f4b5783f5271a0d5c80c8413142215540c480b92ab206c477e86d70e0a5842077c101012e03bc08a8a7300f204547918adc82b3182495d901902da101462c412980960732040c1e7010104060808107012e056405a807906b20022084c0050385025e08482d9012d042604b8385025209fa04bc10904fe025c094c8e511d20dec0d48269160e15340ae41098352025c1cf8aa5296a2cd204bcb2103520dec38587231549019e0fd82f502521c2c0f88067012e05fc08492bb05f617cc0c58a13063505fe0f7817f043604a42468135197207040df41ef812e07ec17a821b03ba080409496e50ffa1f7424681f100ce00441d081a3037601fc13f8d9d03de0a340068af70ef60bea0f7c1f103f60bd41d0827f1b3a025c10d81dd040204a4b7287fd0fe6019c9dd92bb0636340c17d40978382025c11e41c183f6004417a4097812e05fc10d8129091a1a0c0f7409783f60bd4008823d038207d418d8097073907d610d81dd040204a4b7287fd0fe61c2c0f88067074e1a7c9f495f90826127c0fc880b0c1e21a20e0c1fb05ea004411e83a100ae086c0ee820102525b943fe87a703e2019c101809706360e34a4c850503ed025e0fd82f503ea0e8438a80570d4e195c0e084e3012e1264102c537094e2cfa101c1fb05ea080410d839d24260e3418d41fb825212340fd41f583e2019c1e181f505ea1a6409486ff0436061c2918558840307c40338547043507ee0f880672926086a0fcc6690cce08fc964825483ef08fcb57825483e3086c0f882f5073252d409441f1825212340f883c303eb0044285823c83e3086c329817302fe07be21496c483db0e5445241eb874219720f0c55d28a6224a063c0c70e160edc34482f683bf003c0e141db855a17d43c590d3107d06b632b864f0c8d067e21a8684831302e40cf41738d4a1574b4f4009808200220a4c0050029037606e814882e307d422a942e82bf0f7c0a5412182be0e84090415f898601041148015006e01fc2048ecf0c261a240a183f50a4904861cd81212c12386c09ec20b02cd04862618041045204ac0d68121252e2fa43598ba682430104095807f006e1014090865d192617b40c7412184ae021c04688d7044e080c7f840a782e205cc1918b9d158901b61768064809f01a403140418082048403b80011872029a020c04f045201dc000812108da010403690550b560f8c3e28725203e11148279053080a1854581404f80ee013a090c02700ee0004036822917d201dc00083e10ace12bc432406d80ee0f5c03640f781ee08fc0908a368147058c19a815e8123186405140698122421c7a980690d1202ec82740918fae06241f081da80d304f40ef8189278e13542d387c50e4a01a48388c392a8d01a6034813d03be06249e384d50b4e1f14392809104520dcc2b941dfa6a642242359085087a41ea0edc4af021507660ba874683af1b5c94841cf88fe1d1c03b853f039e005413e41cf80ae005484641cd802a22d20e4c369098107160d484930701070e2f68036838307049a9807b009a10420e0c6cb050904266ce8aee803f007c08440dd803e03720dfc01f0ced06f600f866a836f007c2ee41ad803e191206dc01f01b5035600f80d48353007c0f041a5803e0b5a0cec01f1875066e00f82aa8333007c2c14197803e28b20cac01f0a4d064e00f862c831b007c1d74183803e0ec20bec01f0bf505e600f85e882ef007c2de4171803e168a0b6c01f0b4105ae00f859e82d3007c0b84167803e166a0b1c01f13ad047600f811c82b7007c1454159803e0d02077c01f01dd) (ReplayFast.packedGroup 6 0x7cc04086890c2a101c20185730cca3e6440a8d990e42001c22e860a8053000c03b83e100020bb461c80ff012a18fc9a3933b125a3bfc9fc8539080e100c03281a904ae00a42cb8afb2d36182c7f54029802a18fc67585b106d60a04a99857f019e319430581371fd213bc7ec40038052004c0148c3900060f5c5f44003805215e4001807700120b7c20c402980b200d402c80030e6a00a461c819103fa1dac392806d17d2130c01c81a9000a1534af691ba807330e400180590052064439a81fd0ed61c940368be90986094c03c86832bda00e40f5819280f330e45f4819109aa3f8c1188e7e80db1cd461c8b0b1c4e18540d48f0f04a63d8202cc00300ee00240f9808305be0bb42298f9b00f63a82001c003025a4b548bc40039872000c5f484c300b200d404a808f0cb9016661c8003192e1dac3928be9098601e403b800905da025432e8683000a021c02c806d0ae60ce44af813908f101b61768c3917d2130c03684050fb212f47fa861506710166261879500723f8c04c85730c2a3292001c089006a01dc00482ed1faa022403c8c3900b23f4c30a857304f6205440f8f730efa1dc4ac080031a6a0d6c1ef8db0811330e40448095011e2ecc32e802506d60a048bc95332d0a04c41a3883c811f14bc683408980f230e403b800905da3f5475385ad1a3a1dac3928fd300b233a203ccc390052011ca3484c317d204b401b8d0118fe0d6c873807925aa3b6a03cc5ad1872347499a8cec805301e401a802900f300dc03b800900f20bb42298e9f00f62c22041c0770fde0002040cce705be0bb47be407980ee00041768f8280b31a247e9403d99022c52019c03305de0682019c0a5087500b63788025805a00f40128c650a79009601280050352070c02c402580f200940198d6a80f300f49dd8019073606a402c86ff004a00b40f18033070222fc46181c502f614fc1e48afa80b300cc0128ab280ab4eec00c40258066009402a8b2b071a00cc01280551656061411c81a90e1605ba02ac033004a08e40d4803d277617dc00c4025807a00b40f1811d0da606a42f68cbb06424eec012403d823a00b4019854d007a0cd434292f702f900ce01680110a7900b60d4870b005a003450493bb144a0614a568066805b00cc008802c8067055c01e81a900ce124c2a6819e805b055c01e875300ce079451a81a9032a1534248810e801b006400681a900ce17dc504402b8156019c093819701c24ffc0b196af0285003600c8067018a00ac1d081a304fe07540dd8261001a1244156828f006e1e2c402874301f2115499c400d8022006403380c5076a044c070848f0e0e142c0c48555066200342b881730ffa367406587dd1a16141408d84f701f900ae033802d0156123c015839b024e542c070402b84fe09840e381130156019c247852302a61ffc3aa87fd26421c042a980bd019203140708485073200ac0198089016e04fc36b81b500b20a4a016c067055a00dc2f685f7143d00ae05c855b0732069a00cc02b00320e1401682fd02461c2c03c8055011d01e6015802d00222de417e8ab50da628ea02ac39f156a1c8c04b402d805a006603c8083003202040e38285003200ac51d802b05fa048c24980b10e5e2ad200cc02b00aa2de4008801880ab01e404181c7018500b61cd80b2805700ac00c808e8057015406982b503ca033400880d70926037c3d586850f7a14fc402802b0792015446988cf172500ae06f80cd0022035c03c8083005619d41a58c150d221194261807924f600b41f396450c01037e06980550926004415a833503da2922015c05501a600ac06f854f072a33f206fc0110056143452440d383d20044187805500ce536c3de8805113d0336066802b070a01540698cfd0a9e14340088a4881a70334015850d00cd03361c28653019a015467e82b50aa60bfc55e40cd870a194c02a830f296a0c5a02ac0cd00aa0044066801900a90336066811f1192034a06bc0d7012e02cc0b48b79157a0154187849307120b1206bc0970d3602cc06b80d305fa148c1c580e881af02cc0f380d70246123c0a988090f7e536c08f40d783ce025c34d80b301ae506c07440d787160ad445840b3812e035c06f408f8166023a06fc0df1492047c033903f1415037e00880c281af035c061c0c30032023a06bc01100f2020c1cb8b8f012e035c34d80790106148c04081c7070a03a206bc0d31896033204bca55012e00445b54097874a035c5b081bd012d035e51c80790106141c1cb8b64811f02045cc401981ca0064061808e80332aec06b870b01ca2ddc52380df003205042838b8d074222f40f08b910a8e061c50b40e581de2aec1da80e501ad03be288811f076a282c072c6a9112d037e24780188167020405940c3810202cc38a870700320e8413f82610a22047c505850b092600ac0b98a4301ca1ff43d380c314720e74353827109c60812061c38d27d502060408018812f0e54458408f8a2228ea040c08115761444505408183ce123c0a987ff1052020404786d3148d023e2f6855719dd020607780d680f308a400780c3011e004403c8055012e3c8c55e407980f203cc08f40798452003c06180790386003c380848f01020332047c229011e030c06b8a4700f2003c06f40f38452077a06fcf231575030e291808f04ea08a4008830f01a60096007848d0bda)))) (q (q (ReplayFast.packedGroup 6 0x184c342850b230e29dc22880c68017002c00a80370112111403f84390086013402ec44f00f5016e26781088073114c036400b80e6004c01b809d06b208a41a982f3098602040058dbb00ca00540448445013600ce03f840500b9002e1a98359013a08a407982cb04b249cc0ff821107a201e404080370b4a05d400a8089088a002c0ee83a300c202c462280ff0b72246c26c813a8013002402080730106025c3dd825f00b5000ea99865d01a2000c01c84d1006500e626a84d30071018603380c501f21cfc1de9321052202d200cc06100310036143800c822306b400c40dd850e0372027c28703910006000804e80d30004034400f850e003a085c0010215033e067801880bf017c00c401b80360062087c0012be102160008084821b0a1c296410982c20062083c7630031040e143819a8203000448840ff8002402a07ec287026103ee143918c81ef3b3400c40f3ab5a0062077cc67003103b600083ac81d30a1c6e040e5850e05e2071c287185d028614380a081c30a1c8c940df850e05aa06cc28702d1035e1438d3c81a70a1c0b340638002018a068c0011f9d03364b5801881971d9400c40c98fd20062061c3cf003102f60008d828173136c00c40b7a90a0062059c287026d02ae14381348153205c00c40a580024a5a04fc86100310276000902e8133000482140978002414a04ac20f0031023e14a8018811709b400c40898002408a041c00120a902060008f4480f7000481640798002382a039c001203d01b60008eb880cb00047fe405d80024092022c2690031010e0009026807b082c00c4039800241a2019c0011ead008e0009084804300040b8880c803b00042f6905e8007103402b86c70d861094010846f0c72027a000c003003a004c000401d80460092000c0010482090c0224001803a0004692803c80630a1c4a640238002097c0118031003a004c03e4031802600e401a8023003a389c0198453006100f600e835c8073004c01a8023006616b400e804506ba00c40768c89178900ce00e95108063007411640238452008c33d80328047004c01a8229000200e402195810eda1e4c3b787c900460ed42d4801d0062103469e828718c60adc30a8b0b00ca31746db40318002010cac0876f0f9216a400e8f5f006e114c0188dd88073008c1e08035004616c40008a8f04b200541ff8f050079008e114802300ba00ce1428579003a00041e880330072010c0398c9700da1dac5f486150e4a130c09781d10ae50176011861f00b901ce171816480db00748c282ef1f4901761428023802600d411480010046010cac0876f0f92017403c80650b4e114c26a8dd480bb000412c8023045216a402195810ede1f24018840d0b8601cc028828100ba09b41358b01107a0004028801d01a24b8421583cb096d0176000840d04b25324635830d026a04cc1ff8b7b0cba142409b92c92d5e13646084031803a3d7c01b8c5d2081008e0098035000209641408023163a083c14b837d06a5008e114800124d656043b587250ed2045c01782590b5200c4173805d00ca37c46ea806d0c2a110431a81251bfa32441ad82c905e65324666802280bb08a4000926b2b021dac392802f0b521cdc03d80811fbe017430a80d9116d020600082592992100463592c926a21d9c09a81330a12044202ec5a90e6e00047548fdf08aa017203dc001006e31f474f8401089a01fa018c001003a376c114800124d656043b58725003a00c445b868318d65b742b991150c2a4672018c01d00f600c40ba8134806300740188fa480f700dc76b8455223500c60188ea080f3007400082f880db00740008e0105ce3942032c01d0002550a022c01d000206aa01ec6390cb500e600e800101160bbc1718df2804700740008dfb05ce392a00ec01d000200a400e8023003a00f2011c039004600b201fc03f069d00f604e802c803b000412f8259003a008e3fd80230cb200f200ec285007a000412f82591a0a0c1431f85b1012a03fc3fd86610d1e259400e896b231100f6000803d0006004c02282290de203ac99282ef0ade31f2022c025008a00f40008b1d063254ca02dc61503510116022800300b60194016405b8006004c022800f00060004021805b2ac600743fd404580060114032800104b101962618305185e0166a6280111de9011601e8045025a4b5414240458002010c1148003007a096439a893f03fa1dac5f48725008a0bbc7c184711f923f54b348fd2808b0004045810d0a6247f4b3491f0807b000c01e804508ea27740164045807a000c31f8001007e59c41b78417003a42944b2403f860a00b201ec0030c7e000412c8d051a1200f41cd82ca807b000412c87fb003a192431f822b12c9000e0018039800200a637980248007097c000c003008a00042664003850a000600187d7000200d4014402f88ae00444964029800600040038c39080e100c014803900ca06a4129802f1ff61edc054402f80ca30e42d4803d005e5634226876b04c63f62017c5a900ca30e40718e9d1d523c3c6cc8815005e1c8422b8c84807b3ad47f78e8b1fbd00e601482e700723bc401891b680730b9c01f8c390b5256043b58725007218540d4922d1e1e094c8554039a35a348c8ce4029806e01fc22692591d3d001e07f852f2a6600d41b5400180060f8461c807700020b7c1768029007a) (q (ReplayFast.packedGroup 5 0x32431c40018002053c00081d302be0004273800700410006018800101ba008c0058031000a097c99d808d00120004016803d01de006c049815b080a0ad40378aac8003002c01880050046097c0048007006602ac072833502ee00040d280188067002c0188005004600cc12f808d267603bc060403380161934011865500620014016800700120a0406780e504264e04403403180161a0c0038023005f00dc8618735013a02040448b5b004a097c26a85a70f8a1c941508cd90065008e01780390062008c00380350942037405b80b900ae042a01cc0310046002c346868f005e00140038dbb21da10344aa8193021d00c6005868d0d1e001c140803100c602f46d591a319bd00c600382810046002c00892df005e00141a58dbb274200c40288d8d013e01140578cc525c202f2017c03700460c74003800b013a0204044801109aa035404885ed08a606340c181d91511008e003800b00461044204806300d2060414483f70c15008e0058023000a001c346802f006a09fc2508289233e15ec6dd84050cf2171401d80cc805f002c346800705020a2405e8dab1d2a55346dd85c48047130c003800b0d061cd404e808916b60f8c3e28725004600d413f83d1051216cc9ad8229007d008e0038089007200da003c7d7000d006e00480a502b5001e003800b002216c4011804900160054002802304fe001c2d8802f268e0044016864d09c6033c08685350035012677a80be8047002c00385b1005e4cec0088015000a008c77a80092996460412f8327009201ac051402380160054003802f0022138c189801b801600140049181014a056c00d80ab01b20cd407381770045014e0048d75010100ee05580198a0e02ca003c67b000e54f4003803500161a3c00885b10cc218e496f814904b20d2c0708018800f002c1f283e7006a014c2018407005e193427180070076182c0424053806a0a041f3800b029209643478011005e0a2432684e3012a085444d80e90d01010e05f886d01fa0412005c00b0086037c01b800b00860c7401681ff086a097c04e80770d1210a402980c50bea184c03f81db05b6101c3a18a730112114c07a404380160c740168435007a4a32016c2570059002e004804306b20d4c005810301e600f46e6805e8087004c00580430cf609fc1ac835300b636ec6a385bf036d016e16580f71d2a0344055810f02ea0402021c03500860d641a98281004202f426c80ad1d2a36742948f93010e02346dd91111211010e1a9800b07ca00d401792c9008501362cc863880870a0405081070116016a005c07306a6005400580370112053c04e8081033a13045718af30a22) (ReplayFast.packedGroup 4 0xc00280410002015401380a92a66014c0f98007025653dc1cb81bb01860532003c0ed0c2a0b8404c40058006097c00190c30049000e000800700060014007834d02a2013c07640058006001c000800504520d340068ee1010100160018007000a009437883d100b20c140714005800e00041cd80088007002c0008007000a0d340f5865d0e2a4cf40dc80031b76032c03881510dda4aa40524003800201540028007069a07ac14281190cba004412c834d068e43b40018151035e3b840764011a6a616c41e68740800b002c00380050022009401383550de215bc1828af3033a172403e40118016001400381eb0001002e0008055000e002c1a3834d03d60892005c00100aa001c004c081001200441a480db033a13041128147028a0e1450f9345141d002604e808103962bcc2e4819c800f001c05d8008800f005412c80010012001c208840d01ae015423f834d068e00d413f954d011e015c088810f07ea002c0c783c50039005601286f10012012c013800700021044206878108424c94802805508fe00d407581a5078900260038001050a0e6c14080091b76337c05e4009800e0a0420880090819002e0158141003d0026aa680bc800f005c1f2831d00020a1478283bf0782005400394f70cb6013403a4007804a001400786f10cb6))) (q (ReplayFast.packedGroup 2 0x22005c03700ba0222004c787014d001e002825f005200160098003800600040028007004e002438c8c65268e03ea004c0050002000c013808d010e095c67d800711ae2eccad28009008609fa004c003000a00040138257010e001c67d88d72b4a19740208229001a0cf41cd81212c12101c069802e800f) (q (ReplayFast.packedGroup 1 0x1ca7b814f01f606ec0614007804e001a002c007094e000c0a784e7000a00040038c9d19f63b4c023814b04ae01041cd812108fe1014078800b027a) (ReplayFast.packedGroup 0 0x18001000a1c646328013268e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37509 : (runProg 6 (evenMask 217) (s37509,get4 s37509 0) p37509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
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
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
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
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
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
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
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
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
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
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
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
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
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
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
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
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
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
  intro h26 h38 h44 h48 h76 h78 h82 h86 h88 h90 h100 h102 h108 h112 h116 h118 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s37509 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R Z7177 u82 82),(R u1 Z3 1)⟩,⟨Z922,Z4896,Z7701,Z922⟩,⟨(R u100 Z1845 100),Z5837,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u127 Z2846 127),Z6742,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z166 u36 36),Z4042,(R (R Z7269 u82 82) u116 116),(R Z166 u36 36)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5036 u76 76),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R u48 (R u38 Z2032 38) 48),(R Z6094 u118 118),(R u48 (R u38 Z2032 38) 48),(R u48 (R u38 Z2032 38) 48)⟩,⟨Z3068,(R Z6846 u118 118),Z3068,Z3068⟩⟩,⟨⟨Z383,Z4348,(R Z7451 u118 118),Z383⟩,⟨Z1366,(R Z5192 u78 78),Z1366,Z1366⟩,⟨(R u48 (R u44 Z2243 44) 48),(R Z6284 u116 116),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z6980 u118 118),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4746 u76 76),Z7581,(R u15 Z619 15)⟩,⟨Z1497,Z5488,Z1497,Z1497⟩,⟨(R u49 Z2522 49),Z6534,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3521,(R Z7084 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3810,(R (R Z7204 u82 82) u88 88),(R u65 Z27 65)⟩,⟨Z965,(R Z4922 u76 76),Z7744,Z965⟩,⟨Z1913,(R Z5898 u88 88),Z1913,Z1913⟩,⟨Z2885,(R (R Z6762 u82 82) u118 118),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z226 65),(R Z4092 u76 76),(R Z7313 u88 88),(R u65 Z226 65)⟩,⟨Z1181,(R Z5060 u78 78),Z1181,Z1181⟩,⟨Z2093,Z6146,Z2093,Z2093⟩,⟨(R u127 Z3151 127),Z6888,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4464,(R Z7502 u88 88),(R u1 Z421 1)⟩,⟨(R u26 Z1396 26),Z5247,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2318 u47 47),(R Z6368 u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3318,Z7002,Z3318,Z3318⟩⟩,⟨⟨Z693,Z4771,Z7606,Z693⟩,⟨(R u86 Z1541 86),Z5603,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2540 113),(R Z6590 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3574,Z7103,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R Z7223 u82 82),(R u1 Z44 1)⟩,⟨Z982,(R Z4960 u76 76),(R Z7780 u118 118),Z982⟩,⟨(R u38 Z1934 38),Z5996,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2952 113),(R Z6802 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4122 u78 78),Z7356,(R (R Z295 u78 78) u102 102)⟩,⟨(R u26 Z1236 26),(R Z5120 u78 78),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2135,(R Z6190 u82 82),Z2135,Z2135⟩,⟨(R Z3203 u58 58),(R Z6909 u82 82),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u26 Z471 26),Z4542,(R Z7523 u88 88),(R u26 Z471 26)⟩,⟨Z1412,Z5296,Z1412,Z1412⟩,⟨(R u48 Z2349 48),Z6412,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3395,(R (R Z7034 u116 116) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z747 79),Z4810,Z7639,(R u79 Z747 79)⟩,⟨Z1645,Z5685,Z1645,Z1645⟩,⟨(R u113 Z2635 113),Z6658,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,Z7122,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3982,(R Z7248 u82 82),(R u1 Z104 1)⟩,⟨Z1023,(R Z4997 u76 76),(R Z7837 u116 116),Z1023⟩,⟨Z1983,(R Z6046 u88 88),Z1983,Z1983⟩,⟨(R u122 (R Z3016 u90 90) 122),Z6822,(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨Z349,Z4202,(R Z7392 u116 116),Z349⟩,⟨(R u26 Z1291 26),(R Z5165 u78 78),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u122 Z2172 122),(R (R Z6226 u82 82) u118 118),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u127 Z3250 127),(R Z6952 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4686,(R (R Z7544 u88 88) u118 118),(R u15 Z531 15)⟩,⟨Z1465,Z5443,Z1465,Z1465⟩,⟨(R (R Z2397 u78 78) u112 112),Z6460,(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨Z3462,Z7057,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z764 15),Z4853,Z7663,(R u15 Z764 15)⟩,⟨Z1712,Z5737,Z1712,Z1712⟩,⟨(R u113 Z2739 113),Z6721,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3684,Z7146,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R Z7184 u82 82),(R u1 Z8 1)⟩,⟨Z941,(R (R Z4904 u76 76) u78 78),(R Z7710 u118 118),Z941⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z5842,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R u127 Z2852 127),(R Z6748 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z179,(R (R Z4051 u76 76) u78 78),(R (R Z7276 u82 82) u118 118),Z179⟩,⟨Z1130,(R Z5041 u76 76),Z1130,Z1130⟩,⟨(R u48 Z2039 48),Z6110,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u44 Z3091 44),(R Z6860 u116 116),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z394,Z4364,(R Z7472 u118 118),Z394⟩,⟨Z1371,Z5215,Z1371,Z1371⟩,⟨(R u44 Z2252 44),Z6314,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3271 63),Z6985,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4751 u78 78),Z7589,(R u15 Z630 15)⟩,⟨Z1503,Z5493,Z1503,Z1503⟩,⟨(R u113 Z2527 113),Z6548,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3540,(R Z7088 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R (R Z7208 u82 82) u88 88),(R u65 Z31 65)⟩,⟨Z970,(R Z4929 u76 76),(R Z7751 u116 116),Z970⟩,⟨(R Z1920 u102 102),Z5958,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6768,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4100 u76 76),Z7322,(R u65 Z237 65)⟩,⟨Z1190,(R Z5066 u78 78),Z1190,Z1190⟩,⟨Z2108,(R Z6160 u116 116),Z2108,Z2108⟩,⟨(R u127 Z3162 127),Z6892,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4482,(R Z7508 u88 88),(R u65 Z434 65)⟩,⟨Z1400,Z5256,Z1400,Z1400⟩,⟨Z2330,(R Z6380 u88 88),Z2330,Z2330⟩,⟨Z3324,Z7009,Z3324,Z3324⟩⟩,⟨⟨Z697,Z4778,Z7614,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5629,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2545 49),Z6604,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3591,Z7108,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R Z7228 u82 82),(R u65 Z65 65)⟩,⟨Z986,(R Z4965 u76 76),Z7799,Z986⟩,⟨(R u38 Z1938 38),Z6008,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2958 113),Z6808,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4138 u78 78),Z7362,(R u15 Z315 15)⟩,⟨Z1261,(R Z5127 u78 78),Z1261,Z1261⟩,⟨(R u44 Z2140 44),(R Z6198 u82 82),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u122 Z3216 122),(R (R Z6914 u82 82) u116 116),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z481,Z4552,(R (R Z7528 u88 88) u116 116),Z481⟩,⟨Z1427,Z5301,Z1427,Z1427⟩,⟨(R u38 Z2357 38),Z6424,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3413,(R Z7041 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z751 79),Z4831,Z7644,(R u79 Z751 79)⟩,⟨Z1655,Z5695,Z1655,Z1655⟩,⟨Z2665,(R Z6668 u118 118),Z2665,Z2665⟩,⟨Z3639,Z7128,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4004,(R Z7253 u82 82),(R u65 Z118 65)⟩,⟨(R u86 Z1051 86),(R Z5004 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2004,Z6056,Z2004,Z2004⟩,⟨(R u63 Z3025 63),(R Z6827 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z359,Z4211,(R Z7402 u88 88),Z359⟩,⟨(R u26 Z1299 26),(R Z5172 u78 78),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u122 Z2182 122),Z6242,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3254 127),(R (R Z6957 u88 88) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4704,(R (R Z7550 u88 88) u118 118),(R u79 Z556 79)⟩,⟨Z1471,Z5452,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6472,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3488,Z7061,Z3488,Z3488⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4858,(R Z7671 u118 118),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1763 u102 102),Z5742,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2750 u118 118),(R Z6728 u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3699,Z7152,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R Z7192 u82 82),(R u65 Z19 65)⟩,⟨Z951,(R (R Z4910 u76 76) u78 78),(R Z7727 u116 116),Z951⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z5854,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨Z2870,(R Z6753 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R Z188 u76 76),(R Z4064 u76 76),(R (R Z7288 u82 82) u118 118),(R Z188 u76 76)⟩,⟨Z1154,(R Z5046 u76 76),Z1154,Z1154⟩,⟨(R u38 Z2046 38),Z6122,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6866 u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R Z402 u88 88),Z4428,(R Z7490 u88 88),(R Z402 u88 88)⟩,⟨Z1382,Z5221,Z1382,Z1382⟩,⟨(R u48 (R u44 Z2261 44) 48),(R Z6350 u88 88),(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨(R u127 Z3291 127),Z6992,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4757 u78 78),(R Z7594 u116 116),(R u79 Z658 79)⟩,⟨Z1510,Z5501,Z1510,Z1510⟩,⟨(R u113 Z2531 113),(R Z6562 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3546,(R (R Z7093 u88 88) u118 118),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R (R (R Z7213 u82 82) u88 88) u118 118),(R u1 Z36 1)⟩,⟨Z974,(R Z4934 u76 76),(R Z7763 u116 116),Z974⟩,⟨(R u38 Z1926 38),Z5968,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2926 49),Z6781,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z247,(R Z4110 u76 76),Z7333,Z247⟩,⟨Z1200,(R Z5071 u78 78),Z1200,Z1200⟩,⟨Z2115,(R Z6172 u82 82),Z2115,Z2115⟩,⟨(R u127 Z3166 127),Z6897,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4512,(R Z7513 u88 88),(R u65 Z446 65)⟩,⟨Z1404,Z5265,Z1404,Z1404⟩,⟨Z2340,(R (R Z6394 u88 88) u118 118),Z2340,Z2340⟩,⟨Z3328,(R Z7014 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z732 15),Z4783,(R Z7620 u116 116),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5640,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z6620 u116 116),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3596,Z7112,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3883,(R Z7234 u82 82),(R Z87 u82 82)⟩,⟨Z990,(R Z4985 u76 76),(R Z7812 u116 116),Z990⟩,⟨(R u38 Z1942 38),(R Z6020 u116 116),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u122 Z3002 122),Z6812,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4166 u78 78),Z7370,(R u79 Z331 79)⟩,⟨Z1280,(R Z5136 u78 78),Z1280,Z1280⟩,⟨(R u44 Z2147 44),(R Z6206 u82 82),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3233 63),Z6925,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4644,(R Z7533 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1442 u90 90),Z5306,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u48 Z2361 48),(R Z6438 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3434,(R Z7045 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z755 79),Z4838,(R Z7649 u116 116),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5707,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2671 u36 36),(R (R Z6702 u116 116) u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3647,Z7133,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4020,(R Z7258 u82 82),(R u65 Z129 65)⟩,⟨(R u86 Z1058 86),(R Z5009 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2015,Z6068,Z2015,Z2015⟩,⟨(R u127 Z3049 127),Z6832,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z369,Z4242,(R (R Z7409 u88 88) u118 118),Z369⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z5177 u78 78),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨(R u44 Z2193 44),Z6250,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3259 127),(R Z6968 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u44 Z575 44),(R Z4734 u76 76),(R (R Z7561 u88 88) u116 116),(R u44 Z575 44)⟩,⟨Z1481,Z5458,Z1481,Z1481⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6486 u118 118),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3496,Z7069,Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4883,Z7688,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1788 u36 36),Z5750,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2806,(R Z6734 u88 88),Z2806,Z2806⟩,⟨Z3729,Z7159,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3795,(R (R Z7199 u82 82) u116 116),(R u65 Z23 65)⟩,⟨Z961,(R (R Z4916 u76 76) u78 78),Z7737,Z961⟩,⟨(R u38 Z1880 38),Z5861,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2878,(R Z6757 u82 82),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z211 1),(R Z4077 u76 76),(R Z7308 u88 88),(R u1 Z211 1)⟩,⟨(R Z1176 u88 88),(R Z5054 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2066,Z6132,Z2066,Z2066⟩,⟨(R u63 Z3127 63),(R (R Z6881 u116 116) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z406,Z4448,(R Z7494 u88 88),Z406⟩,⟨Z1392,Z5241,Z1392,Z1392⟩,⟨Z2303,(R Z6361 u88 88),Z2303,Z2303⟩,⟨(R u127 Z3297 127),Z6997,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z688,(R Z4765 u78 78),Z7601,Z688⟩,⟨(R u26 Z1519 26),Z5508,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2535 113),Z6578,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3564,Z7098,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R Z7218 u82 82),(R u1 Z40 1)⟩,⟨Z978,(R Z4954 u76 76),Z7772,Z978⟩,⟨(R u38 Z1930 38),Z5982,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6796 u88 88),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4116 u76 76),(R Z7351 u118 118),(R u38 Z262 38)⟩,⟨(R Z1204 u22 22),(R Z5099 u78 78),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2130,(R (R Z6180 u82 82) u88 88),Z2130,Z2130⟩,⟨(R Z3198 u58 58),(R (R Z6903 u82 82) u88 88),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u65 Z452 65),Z4528,(R Z7518 u88 88),(R u65 Z452 65)⟩,⟨(R u26 Z1408 26),Z5289,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2344,Z6406,Z2344,Z2344⟩,⟨Z3357,(R Z7020 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z743 79),Z4805,Z7633,(R u79 Z743 79)⟩,⟨Z1629,Z5657,Z1629,Z1629⟩,⟨(R u49 Z2610 49),Z6640,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3616,Z7118,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3974 u76 76),(R Z7241 u82 82),(R u1 Z91 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z4991 u76 76),(R Z7821 u118 118),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u38 Z1946 38),Z6032,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u122 Z3012 122),Z6818,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4180 u78 78),Z7379,(R u79 Z341 79)⟩,⟨(R Z1286 u90 90),(R Z5143 u78 78),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u122 Z2168 122),(R Z6218 u82 82),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u63 Z3241 63),(R Z6947 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4668,(R Z7539 u88 88),(R u15 Z518 15)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5432,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2367,Z6452,Z2367,Z2367⟩,⟨Z3455,(R (R Z7050 u82 82) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z760 15),Z4846,Z7656,(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5732,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6717 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3671,Z7138,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z158,Z4030,(R (R Z7263 u82 82) u118 118),Z158⟩,⟨Z1075,(R Z5030 u76 76),Z1075,Z1075⟩,⟨Z2027,Z6080,Z2027,Z2027⟩,⟨(R u127 Z3057 127),Z6840,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z377,Z4322,Z7444,Z377⟩,⟨Z1356,(R Z5185 u78 78),Z1356,Z1356⟩,⟨(R Z2237 u108 108),Z6264,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3263 127),Z6975,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4740 u76 76),Z7571,(R u44 Z583 44)⟩,⟨Z1493,Z5463,Z1493,Z1493⟩,⟨(R u49 Z2514 49),Z6504,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3505,Z7075,Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4888,Z7693,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1798 100),Z5820,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2834 127),Z6738,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3739,(R Z7168 u118 118),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,(R Z7178 u82 82),(R u1 Z4 1)⟩,⟨Z925,Z4901,(R Z7702 u116 116),Z925⟩,⟨(R u100 Z1848 100),Z5838,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2847 127),Z6744,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z167 u36 36),Z4044,(R (R Z7270 u82 82) u118 118),(R Z167 u36 36)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5037 u76 76),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u38 Z2033 38),(R Z6096 u118 118),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z3071,Z6852,Z3071,Z3071⟩⟩,⟨⟨Z386,Z4350,Z7453,Z386⟩,⟨Z1367,Z5209,Z1367,Z1367⟩,⟨(R u44 Z2246 44),(R Z6288 u118 118),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3268 63),Z6982,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4748 u76 76),(R Z7585 u116 116),(R u15 Z620 15)⟩,⟨Z1499,Z5489,Z1499,Z1499⟩,⟨(R u49 Z2524 49),Z6536,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3524,(R Z7085 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3811,(R (R Z7205 u82 82) u88 88),(R u65 Z28 65)⟩,⟨Z966,(R Z4924 u76 76),(R Z7745 u116 116),Z966⟩,⟨Z1917,Z5906,Z1917,Z1917⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6765 u88 88),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4094 u76 76),(R Z7316 u88 88),(R u65 Z227 65)⟩,⟨Z1187,(R Z5061 u78 78),Z1187,Z1187⟩,⟨Z2095,Z6154,Z2095,Z2095⟩,⟨(R u127 Z3152 127),Z6889,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4468,(R Z7503 u88 88),(R u1 Z424 1)⟩,⟨(R u26 Z1397 26),Z5251,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2319 u47 47),(R Z6370 u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3319,Z7005,Z3319,Z3319⟩⟩,⟨⟨Z694,Z4772,(R Z7609 u116 116),Z694⟩,⟨(R (R Z1549 u78 78) u90 90),Z5605,(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨Z2541,(R Z6592 u116 116),Z2541,Z2541⟩,⟨Z3575,(R Z7104 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R (R Z7224 u82 82) u116 116),(R u1 Z45 1)⟩,⟨Z983,(R Z4961 u76 76),(R Z7791 u116 116),Z983⟩,⟨(R u38 Z1935 38),Z5998,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2953 113),(R (R Z6803 u88 88) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z300,(R Z4123 u78 78),Z7358,Z300⟩,⟨(R u26 Z1238 26),(R Z5124 u78 78),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2136,(R Z6192 u82 82),Z2136,Z2136⟩,⟨(R u122 Z3209 122),(R Z6910 u82 82),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z472,Z4544,(R Z7524 u88 88),Z472⟩,⟨Z1413,Z5297,Z1413,Z1413⟩,⟨(R u48 (R u38 Z2350 38) 48),Z6414,(R u48 (R u38 Z2350 38) 48),(R u48 (R u38 Z2350 38) 48)⟩,⟨Z3397,(R Z7038 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z748 79),Z4811,(R Z7640 u116 116),(R u79 Z748 79)⟩,⟨Z1648,Z5690,Z1648,Z1648⟩,⟨(R u113 Z2636 113),Z6660,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3632,Z7124,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3998,(R Z7249 u82 82),(R u65 Z115 65)⟩,⟨Z1037,(R Z4999 u76 76),(R Z7838 u118 118),Z1037⟩,⟨(R Z1998 u47 47),Z6050,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u122 (R Z3017 u90 90) 122),Z6823,(R u122 (R Z3017 u90 90) 122),(R u122 (R Z3017 u90 90) 122)⟩⟩,⟨⟨Z353,Z4206,(R Z7393 u118 118),Z353⟩,⟨(R u26 Z1293 26),(R Z5166 u78 78),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u122 Z2179 122),(R (R Z6228 u82 82) u118 118),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u127 Z3251 127),(R Z6953 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4688,(R Z7546 u88 88),(R u79 Z550 79)⟩,⟨Z1468,Z5447,Z1468,Z1468⟩,⟨(R (R (R Z2398 u78 78) u102 102) u112 112),Z6466,(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R (R Z2398 u78 78) u102 102) u112 112)⟩,⟨Z3463,Z7058,Z3463,Z3463⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4854,(R Z7664 u116 116),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1736 u36 36),Z5738,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2743 113),Z6723,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3686,Z7148,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3765,(R (R Z7185 u82 82) u116 116),(R u1 Z9 1)⟩,⟨Z948,(R (R Z4906 u76 76) u78 78),(R Z7715 u116 116),Z948⟩,⟨(R (R u100 Z1867 100) u116 116),Z5850,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2855,(R (R Z6750 u82 82) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4052 u76 76) u78 78),(R (R Z7280 u82 82) u116 116),(R u100 Z180 100)⟩,⟨Z1141,(R Z5042 u76 76),Z1141,Z1141⟩,⟨Z2040,(R Z6114 u88 88),Z2040,Z2040⟩,⟨(R Z3093 u58 58),(R Z6861 u118 118),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z397,Z4366,(R Z7484 u118 118),Z397⟩,⟨Z1375,Z5216,Z1375,Z1375⟩,⟨(R u48 (R u44 Z2254 44) 48),Z6316,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z6986,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4753 u78 78),Z7590,(R u15 Z634 15)⟩,⟨Z1504,Z5496,Z1504,Z1504⟩,⟨(R u113 Z2528 113),Z6556,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3542,(R Z7089 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R (R Z7209 u82 82) u88 88),(R u65 Z32 65)⟩,⟨Z971,(R Z4930 u76 76),(R Z7752 u118 118),Z971⟩,⟨(R Z1922 u102 102),Z5960,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6775,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4102 u76 76),Z7323,(R u65 Z238 65)⟩,⟨Z1191,(R Z5067 u78 78),Z1191,Z1191⟩,⟨Z2110,(R Z6162 u118 118),Z2110,Z2110⟩,⟨(R u127 Z3163 127),Z6893,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4492,(R (R Z7509 u88 88) u116 116),(R u65 Z437 65)⟩,⟨Z1401,Z5257,Z1401,Z1401⟩,⟨Z2331,(R Z6386 u88 88),Z2331,Z2331⟩,⟨Z3325,Z7010,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z726 15),Z4779,(R Z7615 u116 116),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5632,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z6608,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3593,Z7109,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R Z7229 u82 82),(R u65 Z66 65)⟩,⟨Z987,(R Z4979 u76 76),(R Z7800 u116 116),Z987⟩,⟨(R u38 Z1939 38),Z6014,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u122 Z2992 122),Z6809,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4140 u78 78),Z7363,(R u15 Z318 15)⟩,⟨Z1273,(R Z5131 u78 78),Z1273,Z1273⟩,⟨Z2141,(R Z6200 u82 82),Z2141,Z2141⟩,⟨(R u122 Z3222 122),(R (R Z6915 u82 82) u118 118),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4628,(R (R Z7529 u88 88) u118 118),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1429,Z5302,Z1429,Z1429⟩,⟨Z2358,Z6426,Z2358,Z2358⟩,⟨Z3418,(R Z7042 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z752 79),Z4833,Z7645,(R u79 Z752 79)⟩,⟨(R Z1656 u88 88),Z5696,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2668 u36 36),(R Z6690 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3641,Z7129,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R (R Z7254 u82 82) u116 116),(R u65 Z126 65)⟩,⟨(R u86 Z1052 86),(R Z5005 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2006,Z6062,Z2006,Z2006⟩,⟨(R u63 Z3031 63),Z6829,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z364,Z4226,(R Z7403 u88 88),Z364⟩,⟨(R u26 Z1300 26),(R Z5173 u78 78),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2184 u108 108),Z6244,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3256 127),Z6961,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4708,(R Z7553 u88 88),(R u79 Z557 79)⟩,⟨Z1478,Z5453,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6478,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3489,(R Z7065 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z792 79),Z4877,(R Z7682 u116 116),(R u79 Z792 79)⟩,⟨Z1765,Z5744,Z1765,Z1765⟩,⟨(R u38 Z2756 38),(R Z6729 u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3703,Z7154,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,(R Z7194 u82 82),(R u65 Z20 65)⟩,⟨Z952,(R (R Z4913 u76 76) u78 78),(R Z7728 u118 118),Z952⟩,⟨Z1871,Z5855,Z1871,Z1871⟩,⟨Z2871,(R Z6754 u82 82),Z2871,Z2871⟩⟩,⟨⟨Z194,(R Z4070 u76 76),(R (R (R Z7290 u82 82) u116 116) u118 118),Z194⟩,⟨Z1155,(R Z5048 u76 76),Z1155,Z1155⟩,⟨(R u48 Z2050 48),Z6126,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3124,(R Z6867 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R Z403 u88 88),Z4438,(R Z7491 u88 88),(R Z403 u88 88)⟩,⟨Z1388,Z5235,Z1388,Z1388⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6352 u88 88),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3292 127),Z6993,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4761 u78 78),(R Z7595 u118 118),(R u79 Z659 79)⟩,⟨(R u26 Z1512 26),Z5502,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2532 113),(R Z6564 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3547,Z7095,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,(R Z7215 u82 82),(R u1 Z37 1)⟩,⟨Z975,(R Z4935 u76 76),(R Z7764 u118 118),Z975⟩,⟨(R u38 Z1927 38),Z5970,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2929 49),(R Z6793 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z249,(R Z4111 u76 76),(R Z7340 u116 116),Z249⟩,⟨Z1201,(R Z5072 u78 78),Z1201,Z1201⟩,⟨Z2116,(R Z6174 u82 82),Z2116,Z2116⟩,⟨Z3175,(R Z6898 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z447 65),Z4524,(R Z7514 u88 88),(R u65 Z447 65)⟩,⟨(R u26 Z1405 26),Z5266,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2341,(R (R Z6396 u88 88) u118 118),Z2341,Z2341⟩,⟨Z3351,Z7016,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z735 15),Z4800,(R Z7627 u116 116),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5650,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,(R Z6622 u118 118),Z2594,Z2594⟩,⟨Z3613,Z7114,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3885,(R (R Z7235 u82 82) u116 116),Z88⟩,⟨Z1004,(R Z4988 u76 76),(R Z7813 u118 118),Z1004⟩,⟨(R u38 Z1943 38),(R Z6022 u118 118),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u122 Z3003 122),Z6814,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4168 u78 78),(R Z7374 u116 116),(R u79 Z334 79)⟩,⟨(R Z1282 u90 90),(R Z5137 u78 78),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2149 44),(R Z6208 u82 82),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3234 63),(R Z6929 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4650,(R Z7535 u88 88),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5310,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u48 (R u38 Z2362 38) 48),(R Z6440 u116 116),(R u48 (R u38 Z2362 38) 48),(R u48 (R u38 Z2362 38) 48)⟩,⟨Z3451,(R Z7046 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z757 79),Z4842,(R Z7650 u118 118),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5725,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2672 u36 36),(R (R Z6704 u116 116) u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3649,(R Z7134 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4022,(R Z7259 u82 82),(R u65 Z130 65)⟩,⟨(R u86 Z1059 86),(R Z5010 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2016,Z6070,Z2016,Z2016⟩,⟨(R u127 Z3050 127),Z6835,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z372,Z4246,Z7413,Z372⟩,⟨Z1341,(R Z5178 u78 78),Z1341,Z1341⟩,⟨Z2229,Z6252,Z2229,Z2229⟩,⟨(R u127 Z3260 127),Z6972,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u44 Z578 44),(R Z4736 u76 76),(R (R Z7562 u88 88) u118 118),(R u44 Z578 44)⟩,⟨Z1482,Z5459,Z1482,Z1482⟩,⟨(R u49 Z2509 49),Z6494,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3498,Z7072,Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4884,Z7689,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1789 u36 36),Z5751,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2814 63),Z6735,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3733,(R Z7160 u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3797,(R (R Z7200 u82 82) u118 118),(R u65 Z24 65)⟩,⟨Z962,(R (R Z4918 u76 76) u78 78),(R Z7739 u118 118),Z962⟩,⟨Z1885,Z5862,Z1885,Z1885⟩,⟨Z2882,(R Z6758 u82 82),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z213 1),(R Z4078 u76 76),(R Z7310 u88 88),(R u1 Z213 1)⟩,⟨(R Z1177 u88 88),(R Z5055 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u100 Z2075 100),Z6134,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u63 Z3128 63),(R Z6884 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4452,(R Z7497 u88 88),(R u1 Z408 1)⟩,⟨Z1393,Z5244,Z1393,Z1393⟩,⟨Z2304,(R Z6362 u88 88),Z2304,Z2304⟩,⟨(R u127 Z3299 127),(R Z6998 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z689,(R Z4766 u78 78),(R Z7602 u116 116),Z689⟩,⟨(R u86 Z1528 86),Z5591,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2536 113),Z6580,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3566,Z7099,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R Z7219 u82 82),(R u1 Z41 1)⟩,⟨Z979,(R Z4955 u76 76),(R Z7773 u116 116),Z979⟩,⟨(R u38 Z1931 38),Z5988,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6798 u88 88),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4118 u76 76),Z7353,(R Z268 u22 22)⟩,⟨(R Z1205 u22 22),(R Z5100 u78 78),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2131,(R Z6182 u82 82),Z2131,Z2131⟩,⟨(R Z3200 u58 58),(R Z6905 u82 82),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z455,Z4530,(R (R Z7519 u88 88) u116 116),Z455⟩,⟨(R u26 Z1409 26),Z5290,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2345,Z6408,Z2345,Z2345⟩,⟨Z3359,(R Z7025 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z744 79),Z4806,Z7635,(R u79 Z744 79)⟩,⟨Z1630,Z5660,Z1630,Z1630⟩,⟨(R u113 Z2632 113),(R Z6642 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3617,Z7119,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3976 u76 76),(R Z7244 u82 82),(R u1 Z92 1)⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z4994 u76 76),(R Z7827 u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨(R u38 Z1950 38),(R Z6034 u82 82),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u122 (R Z3013 u90 90) 122),Z6819,(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4184 u78 78),(R Z7380 u116 116),(R u79 Z343 79)⟩,⟨Z1287,(R Z5145 u78 78),Z1287,Z1287⟩,⟨Z2169,(R Z6220 u82 82),Z2169,Z2169⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6949 u88 88),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4676,(R Z7540 u88 88),(R u15 Z519 15)⟩,⟨Z1447,Z5436,Z1447,Z1447⟩,⟨(R u38 Z2368 38),Z6454,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3456,(R (R Z7051 u82 82) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z761 15),Z4847,(R Z7658 u118 118),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5733,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z6718,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3672,Z7141,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4032,(R Z7265 u82 82),(R Z163 u36 36)⟩,⟨(R u86 Z1110 86),(R Z5033 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2028,Z6088,Z2028,Z2028⟩,⟨(R u127 Z3061 127),Z6841,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z378,Z4326,Z7445,Z378⟩,⟨Z1362,(R Z5186 u78 78),Z1362,Z1362⟩,⟨(R Z2238 u108 108),Z6268,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3264,Z6976,Z3264,Z3264⟩⟩,⟨⟨(R u44 Z585 44),(R Z4743 u76 76),(R Z7575 u116 116),(R u44 Z585 44)⟩,⟨Z1494,Z5481,Z1494,Z1494⟩,⟨(R u49 Z2515 49),Z6512,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3506,(R Z7080 u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4891,(R Z7694 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1799 100),Z5825,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2837 127),Z6739,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3756,(R (R Z7170 u116 116) u118 118),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R Z7180 u82 82),(R u1 Z6 1)⟩,⟨Z926,Z4902,Z7706,Z926⟩,⟨(R u100 Z1851 100),Z5840,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u127 Z2849 127),(R Z6745 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u100 Z174 100),Z4048,(R Z7274 u82 82),(R u100 Z174 100)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z5039 u76 76),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u38 Z2034 38),(R Z6102 u82 82),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u44 Z3079 44),(R Z6853 u116 116),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z390,Z4358,Z7461,Z390⟩,⟨Z1369,Z5210,Z1369,Z1369⟩,⟨(R u48 (R u44 Z2248 44) 48),Z6302,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨(R u63 Z3269 63),Z6983,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4749 u76 76),(R Z7586 u118 118),(R u15 Z621 15)⟩,⟨Z1500,Z5491,Z1500,Z1500⟩,⟨(R u113 Z2525 113),Z6538,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3525,(R Z7086 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3813,(R (R Z7206 u82 82) u88 88),(R u65 Z29 65)⟩,⟨Z967,(R Z4925 u76 76),(R Z7746 u118 118),Z967⟩,⟨(R Z1918 u102 102),Z5954,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6766,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4096 u76 76),(R (R Z7317 u88 88) u116 116),(R u65 Z232 65)⟩,⟨Z1188,(R Z5062 u78 78),Z1188,Z1188⟩,⟨Z2105,Z6156,Z2105,Z2105⟩,⟨(R u127 Z3153 127),Z6890,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4470,(R Z7504 u88 88),(R u1 Z426 1)⟩,⟨(R u26 Z1398 26),Z5252,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2326,(R Z6372 u88 88),Z2326,Z2326⟩,⟨Z3320,(R Z7006 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z695,Z4773,(R Z7610 u118 118),Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5606,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6594 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3578,(R Z7105 u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R (R Z7225 u82 82) u118 118),(R u65 Z62 65)⟩,⟨Z984,(R Z4963 u76 76),(R Z7792 u118 118),Z984⟩,⟨(R u38 Z1936 38),Z6000,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2955 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4124 u78 78),(R Z7359 u116 116),(R u15 Z308 15)⟩,⟨(R u26 Z1239 26),(R Z5125 u78 78),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u44 Z2137 44),(R Z6194 u82 82),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u122 Z3210 122),(R Z6911 u82 82),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u26 Z475 26),Z4546,(R Z7525 u88 88),(R u26 Z475 26)⟩,⟨Z1414,Z5298,Z1414,Z1414⟩,⟨(R u48 Z2351 48),Z6416,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3399,(R (R Z7039 u82 82) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z749 79),Z4812,(R Z7641 u118 118),(R u79 Z749 79)⟩,⟨(R Z1653 u88 88),Z5691,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2645 u116 116),(R Z6662 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3633,(R Z7125 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4000,(R Z7250 u82 82),(R u65 Z116 65)⟩,⟨(R Z1046 u22 22),(R Z5000 u76 76),(R (R Z7840 u116 116) u118 118),(R Z1046 u22 22)⟩,⟨(R Z2001 u47 47),Z6052,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z3018,Z6825,Z3018,Z3018⟩⟩,⟨⟨Z354,Z4209,(R (R Z7395 u116 116) u118 118),Z354⟩,⟨(R u26 Z1294 26),(R Z5169 u78 78),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2180,Z6236,Z2180,Z2180⟩,⟨(R u127 Z3252 127),(R Z6955 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4692,(R Z7548 u88 88),(R u79 Z551 79)⟩,⟨Z1469,Z5448,Z1469,Z1469⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),Z6468,(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,⟨Z3465,Z7059,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z766 15),Z4856,(R Z7665 u118 118),(R u15 Z766 15)⟩,⟨(R u100 Z1752 100),Z5740,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2744 113),Z6724,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3688,(R Z7149 u116 116),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3767,(R (R Z7186 u82 82) u118 118),(R u1 Z10 1)⟩,⟨Z949,(R (R Z4908 u76 76) u78 78),(R Z7716 u118 118),Z949⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5851,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2859,(R Z6751 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u100 Z183 100),(R Z4054 u76 76),(R (R Z7281 u82 82) u118 118),(R u100 Z183 100)⟩,⟨Z1142,(R Z5044 u76 76),Z1142,Z1142⟩,⟨(R u48 (R u38 Z2044 38) 48),Z6117,(R u48 (R u38 Z2044 38) 48),(R u48 (R u38 Z2044 38) 48)⟩,⟨(R u122 Z3101 122),Z6863,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R Z400 u88 88),Z4424,(R (R Z7486 u116 116) u118 118),(R Z400 u88 88)⟩,⟨Z1376,Z5219,Z1376,Z1376⟩,⟨(R u48 (R u44 Z2255 44) 48),Z6326,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨(R u63 Z3273 63),(R Z6989 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4755 u78 78),Z7591,(R u79 Z656 79)⟩,⟨(R u26 Z1506 26),Z5497,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2529 113),(R Z6558 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3543,(R Z7091 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R (R Z7211 u82 82) u88 88),(R u65 Z34 65)⟩,⟨Z972,(R Z4931 u76 76),Z7755,Z972⟩,⟨Z1923,(R Z5962 u82 82),Z1923,Z1923⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6776 u116 116),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4104 u76 76),Z7325,(R u65 Z239 65)⟩,⟨Z1192,(R Z5068 u78 78),Z1192,Z1192⟩,⟨Z2112,(R Z6164 u118 118),Z2112,Z2112⟩,⟨(R u127 Z3164 127),Z6894,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4502,(R (R Z7510 u88 88) u118 118),(R u65 Z440 65)⟩,⟨Z1402,Z5261,Z1402,Z1402⟩,⟨Z2338,(R Z6388 u88 88),Z2338,Z2338⟩,⟨Z3326,Z7012,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z728 15),Z4781,(R Z7616 u118 118),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5635,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),Z6616,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3594,Z7110,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R Z7230 u82 82),(R u65 Z68 65)⟩,⟨Z988,(R Z4980 u76 76),(R Z7801 u118 118),Z988⟩,⟨(R u38 Z1940 38),Z6016,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u122 Z2994 122),Z6810,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4148 u78 78),Z7366,(R u15 Z320 15)⟩,⟨Z1274,(R Z5132 u78 78),Z1274,Z1274⟩,⟨Z2143,(R Z6202 u82 82),Z2143,Z2143⟩,⟨(R Z3227 u118 118),(R Z6918 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4630,(R Z7531 u88 88),(R (R Z507 u76 76) u78 78)⟩,⟨Z1438,Z5304,Z1438,Z1438⟩,⟨(R u48 (R u38 Z2359 38) 48),Z6434,(R u48 (R u38 Z2359 38) 48),(R u48 (R u38 Z2359 38) 48)⟩,⟨Z3420,(R Z7043 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z753 79),Z4835,Z7646,(R u79 Z753 79)⟩,⟨(R Z1657 u88 88),Z5700,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2669,(R Z6692 u116 116),Z2669,Z2669⟩,⟨Z3642,Z7130,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4008,(R (R Z7255 u82 82) u118 118),(R u65 Z127 65)⟩,⟨(R u86 Z1053 86),(R Z5006 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2007,Z6064,Z2007,Z2007⟩,⟨(R u63 Z3037 63),Z6830,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z365,Z4230,(R Z7404 u88 88),Z365⟩,⟨(R u26 Z1302 26),(R Z5175 u78 78),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2189,Z6246,Z2189,Z2189⟩,⟨(R u127 Z3257 127),Z6963,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4728,(R (R Z7554 u88 88) u116 116),(R Z562 u76 76)⟩,⟨Z1479,Z5456,Z1479,Z1479⟩,⟨(R u48 (R u44 Z2465 44) 48),Z6480,(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,⟨Z3491,(R Z7066 u118 118),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),Z4880,(R Z7683 u118 118),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨(R Z1786 u36 36),Z5745,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u38 Z2767 38),(R Z6731 u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3704,(R Z7155 u116 116),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R Z7195 u82 82),(R u65 Z21 65)⟩,⟨Z953,(R (R Z4914 u76 76) u78 78),(R (R Z7730 u116 116) u118 118),Z953⟩,⟨(R u38 Z1873 38),Z5856,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2872,(R Z6755 u82 82),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z200 1),(R Z4072 u76 76),Z7297,(R u1 Z200 1)⟩,⟨Z1167,(R Z5049 u76 76),Z1167,Z1167⟩,⟨(R u100 Z2062 100),Z6128,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u63 Z3125 63),(R Z6878 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z404 u88 88),Z4440,(R Z7492 u88 88),(R Z404 u88 88)⟩,⟨Z1389,Z5236,Z1389,Z1389⟩,⟨Z2295,(R Z6354 u88 88),Z2295,Z2295⟩,⟨(R u127 Z3294 127),Z6994,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4762 u78 78),Z7597,(R u79 Z660 79)⟩,⟨(R u26 Z1513 26),Z5506,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2533 113),Z6572,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3551,Z7096,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3837,(R Z7216 u82 82),(R u1 Z38 1)⟩,⟨Z976,(R Z4936 u76 76),(R (R Z7766 u116 116) u118 118),Z976⟩,⟨(R u38 Z1928 38),Z5978,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2932 49),(R Z6794 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4112 u76 76),(R Z7341 u118 118),(R u38 Z251 38)⟩,⟨Z1202,(R Z5091 u78 78),Z1202,Z1202⟩,⟨Z2119,(R (R Z6177 u82 82) u88 88),Z2119,Z2119⟩,⟨Z3177,(R Z6899 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z449 65),Z4525,(R Z7515 u88 88),(R u65 Z449 65)⟩,⟨(R u26 Z1406 26),Z5267,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2342,Z6402,Z2342,Z2342⟩,⟨Z3352,Z7018,Z3352,Z3352⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4801,(R Z7628 u118 118),(R (R u15 Z741 15) u47 47)⟩,⟨Z1606,Z5652,Z1606,Z1606⟩,⟨(R u49 Z2597 49),(R Z6624 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3614,(R Z7115 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R (R Z7236 u82 82) u118 118),(R u1 Z89 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4989 u76 76),(R (R Z7815 u116 116) u118 118),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u38 Z1944 38),(R Z6024 u118 118),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u122 Z3005 122),(R Z6815 u116 116),(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4172 u78 78),(R Z7375 u118 118),(R u79 Z335 79)⟩,⟨(R Z1283 u90 90),(R Z5141 u78 78),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2151 44),(R Z6210 u82 82),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3237 63),Z6936,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4652,(R (R Z7536 u88 88) u116 116),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5311,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u48 (R u38 Z2363 38) 48),(R Z6442 u118 118),(R u48 (R u38 Z2363 38) 48),(R u48 (R u38 Z2363 38) 48)⟩,⟨Z3452,(R Z7047 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z758,Z4843,Z7652,Z758⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5729,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2673 u36 36),Z6713,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3651,(R Z7135 u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z139,Z4026,(R Z7261 u82 82),Z139⟩,⟨Z1064,(R Z5011 u76 76),Z1064,Z1064⟩,⟨Z2024,Z6072,Z2024,Z2024⟩,⟨(R u127 Z3051 127),(R Z6836 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z375,Z4250,Z7415,Z375⟩,⟨Z1343,(R Z5180 u78 78),Z1343,Z1343⟩,⟨Z2230,Z6256,Z2230,Z2230⟩,⟨(R u127 Z3261 127),Z6973,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4738 u76 76),(R (R (R Z7564 u88 88) u116 116) u118 118),(R u44 Z580 44)⟩,⟨Z1483,Z5461,Z1483,Z1483⟩,⟨(R u49 Z2510 49),Z6496,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3500,Z7073,Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4886,Z7690,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1796 100),Z5752,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2815 63),Z6736,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3735,(R Z7161 u118 118),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R (R Z7202 u82 82) u88 88),(R u65 Z25 65)⟩,⟨Z963,(R (R Z4919 u76 76) u78 78),Z7741,Z963⟩,⟨Z1897,Z5872,Z1897,Z1897⟩,⟨Z2883,(R Z6760 u82 82),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z221 65),(R Z4079 u76 76),(R Z7311 u88 88),(R u65 Z221 65)⟩,⟨(R Z1179 u88 88),(R Z5056 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6138,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u63 Z3137 63),Z6885,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4458,(R (R Z7498 u88 88) u116 116),(R u1 Z414 1)⟩,⟨Z1394,Z5245,Z1394,Z1394⟩,⟨Z2312,(R Z6364 u88 88),Z2312,Z2312⟩,⟨(R Z3316 u112 112),(R Z6999 u118 118),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z690,(R Z4767 u78 78),(R Z7603 u118 118),Z690⟩,⟨Z1530,Z5596,Z1530,Z1530⟩,⟨(R u113 Z2537 113),Z6586,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3570,Z7100,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R Z7220 u82 82),(R u1 Z42 1)⟩,⟨Z980,(R Z4958 u76 76),(R Z7774 u118 118),Z980⟩,⟨(R u38 Z1932 38),Z5990,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6799 u88 88),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4120 u76 76),Z7354,(R u86 Z276 86)⟩,⟨(R Z1208 u22 22),(R Z5101 u78 78),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2133,(R Z6184 u82 82),Z2133,Z2133⟩,⟨Z3201,(R Z6907 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z459,Z4532,(R (R Z7520 u88 88) u118 118),Z459⟩,⟨(R u26 Z1410 26),Z5292,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2347,Z6409,Z2347,Z2347⟩,⟨Z3378,(R Z7031 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z745 79),Z4807,Z7636,(R u79 Z745 79)⟩,⟨Z1631,Z5661,Z1631,Z1631⟩,⟨(R u113 Z2633 113),(R Z6644 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,Z7120,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3978 u78 78),(R (R Z7245 u82 82) u116 116),(R u1 Z101 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4995 u76 76),(R Z7828 u118 118),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1977,(R Z6036 u82 82),Z1977,Z1977⟩,⟨(R u122 (R Z3014 u90 90) 122),Z6820,(R u122 (R Z3014 u90 90) 122),(R u122 (R Z3014 u90 90) 122)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4188 u78 78),(R Z7381 u118 118),(R u79 Z344 79)⟩,⟨(R u26 Z1289 26),(R Z5146 u78 78),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u122 Z2170 122),(R (R Z6222 u82 82) u116 116),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u127 Z3248 127),(R Z6950 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4682,(R Z7542 u88 88),(R u15 Z524 15)⟩,⟨Z1452,Z5440,Z1452,Z1452⟩,⟨Z2380,Z6456,Z2380,Z2380⟩,⟨Z3458,(R Z7054 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4851,Z7660,(R u48 (R u15 Z762 15) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5735,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z6719,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3680,(R Z7142 u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4038,(R Z7266 u82 82),(R Z164 u36 36)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5034 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2029,(R Z6090 u116 116),Z2029,Z2029⟩,⟨(R u127 Z3062 127),Z6844,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z379,Z4328,Z7446,Z379⟩,⟨Z1363,(R Z5190 u78 78),Z1363,Z1363⟩,⟨(R Z2240 u108 108),Z6272,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3265 63),Z6978,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z586,(R Z4744 u76 76),(R Z7576 u118 118),Z586⟩,⟨Z1495,Z5485,Z1495,Z1495⟩,⟨(R u49 Z2516 49),Z6520,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3517,(R Z7082 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R Z887 u22 22),Z4892,(R Z7695 u118 118),(R Z887 u22 22)⟩,⟨(R u100 Z1800 100),Z5826,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2840 127),Z6740,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3758,(R (R Z7174 u82 82) u88 88),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R Z7181 u82 82),(R u1 Z7 1)⟩,⟨Z940,Z4903,Z7708,Z940⟩,⟨(R u100 Z1857 100),Z5841,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u127 Z2850 127),(R Z6746 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z4049 u76 76) u78 78),(R (R Z7275 u82 82) u116 116),(R u100 Z177 100)⟩,⟨Z1129,(R Z5040 u76 76),Z1129,Z1129⟩,⟨(R u48 Z2038 48),Z6106,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u44 Z3088 44),Z6856,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z392,Z4362,(R Z7466 u118 118),Z392⟩,⟨Z1370,Z5211,Z1370,Z1370⟩,⟨(R u48 (R u44 Z2249 44) 48),Z6310,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z6984,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4750 u76 76),Z7588,(R u15 Z622 15)⟩,⟨(R u26 Z1501 26),Z5492,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2526 113),Z6540,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3536,(R Z7087 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3817,(R (R Z7207 u82 82) u88 88),(R u65 Z30 65)⟩,⟨Z969,(R Z4926 u76 76),Z7750,Z969⟩,⟨(R Z1919 u102 102),Z5956,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6767,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4098 u76 76),(R (R Z7318 u88 88) u118 118),(R u65 Z233 65)⟩,⟨Z1189,(R Z5065 u78 78),Z1189,Z1189⟩,⟨Z2107,(R Z6158 u116 116),Z2107,Z2107⟩,⟨(R u127 Z3154 127),Z6891,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z429,Z4472,(R Z7505 u88 88),Z429⟩,⟨Z1399,Z5255,Z1399,Z1399⟩,⟨Z2329,(R Z6378 u88 88),Z2329,Z2329⟩,⟨Z3323,(R Z7007 u118 118),Z3323,Z3323⟩⟩,⟨⟨Z696,Z4777,Z7612,Z696⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5607,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6596 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3589,Z7107,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R Z7227 u82 82),(R u65 Z63 65)⟩,⟨Z985,(R Z4964 u76 76),(R (R Z7794 u116 116) u118 118),Z985⟩,⟨(R u38 Z1937 38),Z6006,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2956 113),Z6807,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4130 u78 78),(R Z7360 u118 118),(R u15 Z309 15)⟩,⟨Z1248,(R Z5126 u78 78),Z1248,Z1248⟩,⟨(R u44 Z2138 44),(R Z6196 u82 82),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u122 Z3215 122),(R Z6913 u82 82),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u26 Z478 26),Z4548,(R Z7527 u88 88),(R u26 Z478 26)⟩,⟨Z1425,Z5300,Z1425,Z1425⟩,⟨(R u48 Z2352 48),Z6418,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3403,(R Z7040 u82 82),Z3403,Z3403⟩⟩,⟨⟨(R u79 Z750 79),Z4827,Z7643,(R u79 Z750 79)⟩,⟨(R Z1654 u88 88),Z5692,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2654,(R Z6664 u116 116),Z2654,Z2654⟩,⟨Z3637,(R Z7126 u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4002,(R Z7251 u82 82),(R u65 Z117 65)⟩,⟨(R Z1048 u22 22),(R Z5001 u76 76),(R (R Z7849 u116 116) u118 118),(R Z1048 u22 22)⟩,⟨(R Z2002 u47 47),Z6054,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u63 Z3024 63),(R Z6826 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z356,Z4210,(R Z7401 u88 88),Z356⟩,⟨(R u26 Z1296 26),(R Z5170 u78 78),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u122 Z2181 122),(R Z6240 u88 88),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3253 127),(R (R Z6956 u88 88) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4698,(R (R Z7549 u88 88) u116 116),(R u79 Z555 79)⟩,⟨Z1470,Z5451,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6470,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3467,Z7060,Z3467,Z3467⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4857,(R Z7670 u116 116),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u100 Z1753 100),Z5741,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2745 113),Z6727,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3697,(R Z7150 u118 118),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3769,(R (R Z7188 u82 82) u88 88),(R u1 Z18 1)⟩,⟨Z950,(R (R Z4909 u76 76) u78 78),(R Z7720 u116 116),Z950⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z5852,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨Z2860,(R Z6752 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u100 Z186 100),(R Z4062 u76 76),(R (R Z7287 u82 82) u116 116),(R u100 Z186 100)⟩,⟨Z1153,(R Z5045 u76 76),Z1153,Z1153⟩,⟨(R u48 (R u38 Z2045 38) 48),Z6118,(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,⟨(R u122 Z3110 122),Z6865,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z401,Z4426,(R Z7489 u88 88),Z401⟩,⟨Z1381,Z5220,Z1381,Z1381⟩,⟨(R u44 Z2258 44),Z6336,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6990 u118 118),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4756 u78 78),Z7593,(R u79 Z657 79)⟩,⟨(R u26 Z1507 26),Z5498,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2530 113),(R Z6560 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3545,(R (R Z7092 u88 88) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R (R (R Z7212 u82 82) u88 88) u116 116),Z35⟩,⟨Z973,(R Z4932 u76 76),(R Z7757 u118 118),Z973⟩,⟨(R u38 Z1925 38),(R Z5964 u82 82),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2912,(R Z6779 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z244,(R Z4109 u76 76),(R Z7329 u116 116),Z244⟩,⟨Z1199,(R Z5070 u78 78),Z1199,Z1199⟩,⟨Z2113,(R Z6170 u82 82),Z2113,Z2113⟩,⟨(R u127 Z3165 127),Z6895,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4504,(R Z7512 u88 88),(R u65 Z441 65)⟩,⟨Z1403,Z5262,Z1403,Z1403⟩,⟨Z2339,(R (R Z6390 u88 88) u116 116),Z2339,Z2339⟩,⟨Z3327,(R Z7013 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z731 15),Z4782,Z7619,(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5636,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6618 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3595,Z7111,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R Z7231 u82 82),(R u65 Z70 65)⟩,⟨Z989,(R Z4984 u76 76),(R Z7806 u118 118),Z989⟩,⟨(R u38 Z1941 38),(R Z6018 u116 116),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u122 Z2997 122),Z6811,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4158 u78 78),(R Z7368 u118 118),(R u79 Z328 79)⟩,⟨Z1277,(R Z5135 u78 78),Z1277,Z1277⟩,⟨Z2145,(R Z6204 u82 82),Z2145,Z2145⟩,⟨(R u63 Z3232 63),Z6922,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4638,(R Z7532 u88 88),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5305,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u48 Z2360 48),Z6436,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3432,(R Z7044 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z754 79),Z4836,Z7648,(R u79 Z754 79)⟩,⟨Z1659,Z5705,Z1659,Z1659⟩,⟨(R Z2670 u36 36),(R Z6696 u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3644,Z7131,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4018,(R Z7257 u82 82),(R u65 Z128 65)⟩,⟨(R u86 Z1057 86),(R Z5007 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2009,Z6066,Z2009,Z2009⟩,⟨(R u127 Z3045 127),Z6831,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z366,Z4232,(R (R Z7408 u88 88) u116 116),Z366⟩,⟨(R u26 Z1305 26),(R Z5176 u78 78),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u44 Z2191 44),Z6248,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3258 127),Z6964,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4733 u76 76) u78 78),(R (R Z7555 u88 88) u118 118),(R u44 Z574 44)⟩,⟨Z1480,Z5457,Z1480,Z1480⟩,⟨(R u48 (R u44 Z2466 44) 48),(R Z6482 u116 116),(R u48 (R u44 Z2466 44) 48),(R u48 (R u44 Z2466 44) 48)⟩,⟨Z3495,(R Z7068 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4881,(R (R Z7685 u116 116) u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1787 u36 36),Z5746,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2775 u22 22),Z6733,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3706,(R Z7156 u118 118),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R Z7198 u82 82),(R u65 Z22 65)⟩,⟨Z960,(R (R Z4915 u76 76) u78 78),Z7733,Z960⟩,⟨(R u38 Z1879 38),Z5860,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2875,(R Z6756 u82 82),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z201 1),(R Z4076 u76 76),(R Z7307 u88 88),(R u1 Z201 1)⟩,⟨Z1168,(R Z5050 u76 76),Z1168,Z1168⟩,⟨(R u100 Z2063 100),Z6130,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z3126 63),(R Z6879 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z405 u88 88),Z4442,(R Z7493 u88 88),(R Z405 u88 88)⟩,⟨Z1390,Z5240,Z1390,Z1390⟩,⟨Z2300,(R Z6360 u88 88),Z2300,Z2300⟩,⟨(R u127 Z3295 127),Z6995,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4763 u78 78),Z7599,(R Z669 u78 78)⟩,⟨Z1516,Z5507,Z1516,Z1516⟩,⟨(R u113 Z2534 113),Z6576,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3553,Z7097,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R Z7217 u82 82),(R u1 Z39 1)⟩,⟨Z977,(R Z4953 u76 76),Z7769,Z977⟩,⟨(R u38 Z1929 38),Z5980,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2935 u58 58),(R Z6795 u88 88),(R Z2935 u58 58),(R Z2935 u58 58)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4114 u76 76),(R Z7350 u116 116),(R u38 Z256 38)⟩,⟨(R Z1203 u22 22),(R Z5095 u78 78),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2122,(R (R Z6178 u82 82) u88 88),Z2122,Z2122⟩,⟨Z3197,(R Z6901 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z450 65),Z4527,(R Z7516 u88 88),(R u65 Z450 65)⟩,⟨(R u26 Z1407 26),Z5285,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2343,Z6404,Z2343,Z2343⟩,⟨Z3355,(R Z7019 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z742 79),Z4802,(R (R Z7630 u116 116) u118 118),(R u79 Z742 79)⟩,⟨Z1627,Z5656,Z1627,Z1627⟩,⟨(R u49 Z2598 49),Z6632,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3615,(R Z7116 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3915,(R Z7238 u82 82),(R u1 Z90 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4990 u76 76),(R Z7820 u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u38 Z1945 38),Z6030,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u122 Z3008 122),(R Z6816 u118 118),(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4178 u78 78),Z7377,(R u79 Z340 79)⟩,⟨(R Z1285 u90 90),(R Z5142 u78 78),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2167,(R Z6212 u82 82),Z2167,Z2167⟩,⟨(R u63 Z3238 63),(R Z6946 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z512,Z4662,(R (R Z7537 u88 88) u118 118),Z512⟩,⟨(R Z1445 u76 76),Z5312,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u48 Z2364 48),(R Z6444 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3454,(R Z7049 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z759 15),Z4844,Z7653,(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5730,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,(R Z6714 u82 82),Z2700,Z2700⟩,⟨Z3668,Z7137,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z141,Z4028,(R (R Z7262 u82 82) u116 116),Z141⟩,⟨Z1065,(R Z5029 u76 76),Z1065,Z1065⟩,⟨Z2025,Z6078,Z2025,Z2025⟩,⟨(R u127 Z3056 127),(R Z6837 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z376,Z4318,(R Z7421 u118 118),Z376⟩,⟨Z1355,(R Z5181 u78 78),Z1355,Z1355⟩,⟨(R Z2236 u108 108),Z6260,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3262 127),Z6974,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4739 u76 76),Z7567,(R u44 Z581 44)⟩,⟨Z1490,Z5462,Z1490,Z1490⟩,⟨(R u49 Z2511 49),Z6500,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3501,Z7074,Z3501,Z3501⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4887,Z7691,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1797 100),Z5817,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2826 63),Z6737,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3738,(R Z7167 u116 116),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,(R (R Z7203 u82 82) u88 88),(R u65 Z26 65)⟩,⟨Z964,(R (R Z4920 u76 76) u78 78),Z7742,Z964⟩,⟨Z1911,(R Z5886 u82 82),Z1911,Z1911⟩,⟨Z2884,(R (R Z6761 u82 82) u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z225 65),(R Z4080 u76 76),(R Z7312 u88 88),(R u65 Z225 65)⟩,⟨(R Z1180 u88 88),(R Z5058 u78 78),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2083,Z6140,Z2083,Z2083⟩,⟨(R u63 Z3140 63),(R Z6887 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4462,(R (R Z7499 u88 88) u118 118),(R u1 Z415 1)⟩,⟨(R u26 Z1395 26),Z5246,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2317 u47 47),(R Z6366 u88 88),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3317,Z7001,Z3317,Z3317⟩⟩,⟨⟨Z692,Z4769,Z7605,Z692⟩,⟨(R u86 Z1535 86),Z5601,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2538 113),Z6588,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3572,Z7101,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R Z7221 u82 82),(R u1 Z43 1)⟩,⟨Z981,(R Z4959 u76 76),(R Z7779 u116 116),Z981⟩,⟨(R u38 Z1933 38),Z5994,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6800 u88 88),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4121 u78 78),Z7355,(R u86 Z285 86)⟩,⟨Z1235,(R Z5116 u78 78),Z1235,Z1235⟩,⟨Z2134,(R Z6186 u82 82),Z2134,Z2134⟩,⟨(R Z3202 u58 58),(R Z6908 u82 82),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u26 Z465 26),Z4536,(R Z7522 u88 88),(R u26 Z465 26)⟩,⟨Z1411,Z5295,Z1411,Z1411⟩,⟨Z2348,Z6410,Z2348,Z2348⟩,⟨Z3392,(R Z7032 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z746 79),Z4808,Z7637,(R u79 Z746 79)⟩,⟨Z1644,Z5662,Z1644,Z1644⟩,⟨(R u113 Z2634 113),(R Z6648 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,Z7121,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3980 u78 78),(R (R Z7246 u82 82) u118 118),(R u1 Z103 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z4996 u76 76),(R (R Z7830 u116 116) u118 118),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z1978,Z6040,Z1978,Z1978⟩,⟨(R u122 (R Z3015 u90 90) 122),Z6821,(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩⟩,⟨⟨(R u79 Z346 79),Z4194,(R Z7386 u118 118),(R u79 Z346 79)⟩,⟨(R u26 Z1290 26),(R Z5147 u78 78),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2171,(R (R Z6224 u82 82) u116 116),Z2171,Z2171⟩,⟨(R u127 Z3249 127),(R Z6951 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4684,(R (R Z7543 u88 88) u116 116),(R u15 Z525 15)⟩,⟨Z1464,Z5441,Z1464,Z1464⟩,⟨(R (R (R Z2396 u78 78) u102 102) u112 112),Z6458,(R (R (R Z2396 u78 78) u102 102) u112 112),(R (R (R Z2396 u78 78) u102 102) u112 112)⟩,⟨Z3460,Z7055,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z763 15),Z4852,Z7661,(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5736,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),Z6720,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3682,(R Z7143 u118 118),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4040,(R Z7268 u82 82),(R Z165 u36 36)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z5035 u76 76),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2030,(R Z6092 u116 116),Z2030,Z2030⟩,⟨(R u127 Z3063 127),(R Z6845 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z380,Z4346,(R Z7450 u116 116),Z380⟩,⟨Z1364,(R Z5191 u78 78),Z1364,Z1364⟩,⟨Z2241,Z6280,Z2241,Z2241⟩,⟨(R u63 Z3266 63),(R Z6979 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z618,(R Z4745 u76 76),Z7578,Z618⟩,⟨Z1496,Z5486,Z1496,Z1496⟩,⟨(R u49 Z2517 49),(R Z6524 u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3519,(R Z7083 u88 88),Z3519,Z3519⟩⟩,⟨⟨Z917,Z4895,Z7697,Z917⟩,⟨Z1817,Z5835,Z1817,Z1817⟩,⟨(R u127 Z2841 127),Z6741,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3759,(R Z7176 u82 82),Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37509 ok37509)
