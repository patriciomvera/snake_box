import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s33119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 129749620686884) (lf 57349)) (node (lf 26940786647049) (lf 1116978477548142616) (lf 26940786647049) (lf 26940786647049)) (node (lf 134705007206611) (lf 927843784262795322) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982748884) (lf 101165002326024) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1155085) (lf 878304192388087836) (lf 990907372917112880) (lf 1155085)) (node (lf 3691405331) (lf 6715371533333206204444) (lf 3691405331) (lf 3691405331)) (node (lf 68725718605853) (lf 111057050353672) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 945863679390810120) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 117108525670533) (lf 1135002774548742190) (lf 990910678565617734) (lf 117108525670533)) (node (lf 1532077) (lf 954857690277511208) (lf 1532077) (lf 1532077)) (node (lf 1892455) (lf 122609103093796) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 7231952416195958210572) (lf 3457297) (lf 3457297))) (node (node (lf 221199) (lf 8855139796094808195088) (lf 221199) (lf 221199)) (node (lf 14698504331) (lf 1116994973712973882) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 1004423676336767044) (lf 7584211047) (lf 7584211047)) (node (lf 3162439) (lf 107762072485956) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 3506559) (lf 118758664699946) (lf 1597575)) (node (lf 1400875) (lf 102266124582936) (lf 1400875) (lf 1400875)) (node (lf 9003002018649834406036) (lf 8043735292514105196622) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781943) (lf 108856349065224) (lf 16577781943) (lf 16577781943))) (node (node (lf 11611021453) (lf 878301994170105896) (lf 882803390479368242) (lf 11611021453)) (node (lf 169332575764516) (lf 981879287236476956) (lf 169332575764516) (lf 169332575764516)) (node (lf 1135028616763703452) (lf 122604942032908) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1007711) (lf 115455700910088) (lf 1007711) (lf 1007711))) (node (node (lf 12282159239) (lf 981897981551394894) (lf 1062964968028962898) (lf 12282159239)) (node (lf 2105505) (lf 819747497601056808) (lf 2105505) (lf 2105505)) (node (lf 7584161893) (lf 122606687420454) (lf 7584161893) (lf 7584161893)) (node (lf 3490079) (lf 9003001976861882023948) (lf 3490079) (lf 3490079))) (node (node (lf 1318945) (lf 819749699845537808) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 1117012565899018330) (lf 1695823) (lf 1695823)) (node (lf 62129856913457) (lf 945866978798223434) (lf 62129856913457) (lf 62129856913457)) (node (lf 3539279) (lf 120956212019292) (lf 3539279) (lf 3539279)))) (node (node (node (lf 107762072780933) (lf 981891930814890000) (lf 1062942977796407338) (lf 107762072780933)) (node (lf 11611234445) (lf 1135002771930857496) (lf 11611234445) (lf 11611234445)) (node (lf 8191327264458147414166) (lf 9298239993616737894484) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283577) (lf 909820588183601160) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11745222795) (lf 107214598930486) (lf 882806689014251576) (lf 11745222795)) (node (lf 1107986675685277862) (lf 8855256896282189807644) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 942187) (lf 122604942589964) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 118757189058572) (lf 2105473) (lf 2105473))) (node (node (lf 6107389979) (lf 1135026965952036954) (lf 6107389979) (lf 6107389979)) (node (lf 1026937276495052932) (lf 9298113868637915480104) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726059) (lf 120952655151152) (lf 15906726059) (lf 15906726059)) (node (lf 3244331) (lf 1098969578476568614) (lf 3244331) (lf 3244331))) (node (node (lf 1466531) (lf 9150404794865009737744) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 9297996778346138517550) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 120960775348316) (lf 16577896691) (lf 16577896691)) (node (lf 3277149) (lf 111055640854564) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1677860873) (lf 117660831105048) (lf 909834881834975280) (lf 1677860873)) (node (lf 130853629149350) (lf 116554675683352) (lf 130853629149350) (lf 130853629149350)) (node (lf 104576584825608357357961242) (lf 14967046207) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 882803388063301640) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805715085) (lf 131954482970736) (lf 972888583340376132) (lf 10805715085)) (node (lf 16711622839) (lf 963856088607408156) (lf 16711622839) (lf 16711622839)) (node (lf 8929278100447367282850) (lf 122609640570962) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 747674507178983436) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 954842291477086224) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294601) (lf 981880387821846574) (lf 4765294601) (lf 4765294601)) (node (lf 16175177963) (lf 1098976173398679602) (lf 16175177963) (lf 16175177963)) (node (lf 3408183) (lf 891810592686915634) (lf 3408183) (lf 3408183))) (node (node (lf 8486322024707362447522) (lf 1116971880478933008) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8043744303020015894674) (lf 9298239972726016966702) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131093) (lf 76968229961736) (lf 8121131093) (lf 8121131093)) (node (lf 3244397) (lf 118760409694244) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 90119) (lf 3506553) (lf 828753594659766310) (lf 90119)) (node (lf 57727112224777) (lf 819747494782369816) (lf 57727112224777) (lf 57727112224777)) (node (lf 134704470319253) (lf 9298113878533520130106) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147447) (lf 115458653700104) (lf 8121147447) (lf 8121147447))) (node (node (lf 1206973497100812292) (lf 85768349704220) (lf 14496366640) (lf 1206973497100812292)) (node (lf 133603213631667) (lf 7895963154052764991516) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718556701) (lf 14967046152) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050869) (lf 1062957271447273480) (lf 17249050869) (lf 17249050869))) (node (node (lf 116558232961156) (lf 963877534855512118) (lf 990900776652734534) (lf 116558232961156)) (node (lf 16980074669) (lf 1080958479844114472) (lf 16980074669) (lf 16980074669)) (node (lf 7047274535) (lf 120952655151140) (lf 7047274535) (lf 7047274535)) (node (lf 3408153) (lf 828739304229896204) (lf 3408153) (lf 3408153))) (node (node (lf 778255) (lf 6420223621556246741008) (lf 778255) (lf 778255)) (node (lf 1941707) (lf 1117005968829251662) (lf 1941707) (lf 1941707)) (node (lf 16175194347) (lf 1062972120760156228) (lf 16175194347) (lf 16175194347)) (node (lf 3457353) (lf 1098987170662613062) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597587) (lf 107212047581200) (lf 7305793452179133595690) (lf 1597587)) (node (lf 10994736881380117200906) (lf 119858310889496) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1761367) (lf 1117005965339394126) (lf 1761367) (lf 1761367)) (node (lf 66528440393785) (lf 6979616776) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 6346382602072256233604) (lf 963877533915988008) (lf 891810589734125618) (lf 6346382602072256233604)) (node (lf 93694038668630720082395158) (lf 1135001674567352348) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778327) (lf 828739303625916428) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 129756868476936) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330428900450345598984) (lf 1135020368882270286) (lf 1098999269853921372) (lf 10330428900450345598984)) (node (lf 581699) (lf 7822257249148155150376) (lf 581699) (lf 581699)) (node (lf 7584161833) (lf 990885382885965866) (lf 7584161833) (lf 7584161833)) (node (lf 3227941) (lf 9932505124) (lf 3227941) (lf 3227941))) (node (node (lf 2214797329) (lf 963864887921655824) (lf 2214797329) (lf 2214797329)) (node (lf 13893198023) (lf 138550008840288) (lf 13893198023) (lf 13893198023)) (node (lf 13577380161132323242088) (lf 990902975072010314) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293523) (lf 1099008061383540844) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2617368583) (lf 107212852920344) (lf 118759201587248) (lf 2617368583)) (node (lf 129753983303820) (lf 1116992771199516696) (lf 129753983303820) (lf 129753983303820)) (node (lf 136903762043093) (lf 1135024762163822678) (lf 136903762043093) (lf 136903762043093)) (node (lf 1153058410315284664) (lf 97859890708488) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13892968591) (lf 113262785298510) (lf 891813888269008952) (lf 13892968591)) (node (lf 1515577) (lf 837755299040804892) (lf 1515577) (lf 1515577)) (node (lf 1990885) (lf 9932890148) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 76969035464716) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111123) (lf 136347495694403) (lf 14698111123) (lf 14698111123)) (node (lf 5302181895) (lf 9298140890235679752232) (lf 5302181895) (lf 5302181895)) (node (lf 16846250155) (lf 129757338239024) (lf 16846250155) (lf 16846250155)) (node (lf 3440943) (lf 118758665519146) (lf 3440943) (lf 3440943))) (node (node (lf 30239724216359) (lf 9150422809263519252496) (lf 30239724216359) (lf 30239724216359)) (node (lf 102158438020456222141603906) (lf 7896161322331974303790) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880275) (lf 129756868477023) (lf 16577880275) (lf 16577880275)) (node (lf 3440993) (lf 6979715108) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1138699) (lf 136352529055768) (lf 107759119401008) (lf 1138699)) (node (lf 26941189333009) (lf 1080981565829988376) (lf 26941189333009) (lf 26941189333009)) (node (lf 138003407790235) (lf 9932890120) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250203) (lf 97863514603528) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570256915) (lf 136352529481848) (lf 990910678431400004) (lf 5570256915)) (node (lf 1531963) (lf 9150566931048665137180) (lf 1531963) (lf 1531963)) (node (lf 7047258181) (lf 9932963935) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 801717702841729036) (lf 3293443) (lf 3293443))) (node (node (lf 10805813397) (lf 1116971880478343184) (lf 10805813397) (lf 10805813397)) (node (lf 180326886850568) (lf 1135002775152721966) (lf 180326886850568) (lf 180326886850568)) (node (lf 139104396091621) (lf 1004413779926663224) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359035) (lf 1098976175546335282) (lf 3359035) (lf 3359035))) (node (node (lf 1384489) (lf 9298275985030361579536) (lf 1384489) (lf 1384489)) (node (lf 1744981) (lf 927841585239539766) (lf 1744981) (lf 1744981)) (node (lf 139104933028083) (lf 882782497342062600) (lf 139104933028083) (lf 139104933028083)) (node (lf 3285391) (lf 1098986069003108388) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 9002812839971183280166) (lf 1106053)) (node (lf 57728185999369) (lf 963862685005709336) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311307415701) (lf 9150566947541339553850) (lf 119311307415701) (lf 119311307415701)) (node (lf 113038991888536552793096246) (lf 129752305074184) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 86321394720907) (lf 1116982328255512604) (lf 1098999263142838320) (lf 86321394720907)) (node (lf 1089973376418857106) (lf 9150341751067296202780) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12839492372788973043740) (lf 14966128648) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980484317) (lf 108858631045128) (lf 16980484317) (lf 16980484317))) (node (node (lf 3691192343) (lf 1135014320695902262) (lf 118760812642378) (lf 3691192343)) (node (lf 2072733) (lf 6862972514117985091624) (lf 2072733) (lf 2072733)) (node (lf 16040911015) (lf 129749620613156) (lf 16040911015) (lf 16040911015)) (node (lf 3522841) (lf 882782499758440460) (lf 3522841) (lf 3522841))) (node (node (lf 1319055) (lf 7822176171160722800656) (lf 1319055) (lf 1319055)) (node (lf 1810629) (lf 1080980470345105492) (lf 1810629) (lf 1810629)) (node (lf 16040943823) (lf 1004413780866187334) (lf 16040943823) (lf 16040943823)) (node (lf 3260747) (lf 118761349873746) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483101701) (lf 94568939913232) (lf 7453376411968333201450) (lf 2483101701)) (node (lf 102815948431499) (lf 138550008840216) (lf 102815948431499) (lf 102815948431499)) (node (lf 12618104422856248573974) (lf 963886874932985940) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515448) (lf 828753594659684360) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5301739535) (lf 1080956277062172707) (lf 990910677223440434) (lf 5301739535)) (node (lf 101717107957927) (lf 7895990175650529263644) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 909804096918732812) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 129749620686856) (lf 2105567) (lf 2105567))) (node (node (lf 10330428900450345598984) (lf 1117009268907638868) (lf 1098999263142936668) (lf 10330428900450345598984)) (node (lf 1630403) (lf 9297996775047603634216) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 1062942977796333610) (lf 7315742795) (lf 7315742795)) (node (lf 3162407) (lf 108861583835172) (lf 3162407) (lf 3162407))) (node (node (lf 1319069) (lf 1116987275252531216) (lf 1319069) (lf 1319069)) (node (lf 13893165199) (lf 7822239238048180518958) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161132188991536) (lf 1062972121162809418) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3359063) (lf 91266444738596) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208417415) (lf 11543273496) (lf 1098976173398310960) (lf 11208417415)) (node (lf 61026049810471) (lf 963872580610506776) (lf 61026049810471) (lf 61026049810471)) (node (lf 136354006221012) (lf 1135026961187078234) (lf 136354006221012) (lf 136354006221012)) (node (lf 1153058410180837560) (lf 111055640854536) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 26939175854093) (lf 117660831809622) (lf 1062968271664152632) (lf 26939175854093)) (node (lf 31339772715033) (lf 927827291588378652) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990887) (lf 97866467762226) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 891789696731217932) (lf 17249050865) (lf 17249050865))) (node (node (lf 1286173) (lf 1135039060579942512) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 9150666016837537234984) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930661) (lf 1004410480989077554) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211569) (lf 108861583835184) (lf 3211569) (lf 3211569))) (node (node (lf 96218610196615) (lf 8855391997673941401616) (lf 96218610196615) (lf 96218610196615)) (node (lf 133605092925651) (lf 9298113871936450363438) (lf 133605092925651) (lf 133605092925651)) (node (lf 16309182643) (lf 122610311299164) (lf 16309182643) (lf 16309182643)) (node (lf 3539297) (lf 118759201587236) (lf 3539297) (lf 3539297)))) (node (node (node (lf 5033517067) (lf 756694358065217564) (lf 118760543928368) (lf 5033517067)) (node (lf 1369121227842846736) (lf 131948912312344) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9224371956933029609626) (lf 93464864047112) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084829) (lf 891813885987192840) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12013707411) (lf 878301994572759086) (lf 990899677141106756) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 1134992876326617116) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315693605) (lf 134155385077876) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 118756651433996) (lf 3211529) (lf 3211529))) (node (node (lf 14832345237) (lf 6420169578360718196752) (lf 14832345237) (lf 14832345237)) (node (lf 12175256455500754599946) (lf 981884785868357686) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091565) (lf 1004411581708681284) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522875) (lf 990893083024130104) (lf 3522875) (lf 3522875))) (node (node (lf 57727112241189) (lf 819740897712504856) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327672045637) (lf 963870382258569270) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028053) (lf 76972793364488) (lf 139104933028053) (lf 139104933028053)) (node (lf 3482023) (lf 1062958370958917668) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 118758396723238) (lf 1597573)) (node (lf 1384614) (lf 1116985074618007576) (lf 1384614) (lf 1384614)) (node (lf 134705007206549) (lf 1135009369001033786) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130743) (lf 3221520392) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321394720901) (lf 94569275613224) (lf 7231952437086679138354) (lf 86321394720901)) (node (lf 7852154917) (lf 837764099160358940) (lf 7852154917) (lf 7852154917)) (node (lf 16980353243) (lf 134155384815624) (lf 16980353243) (lf 16980353243)) (node (lf 1056879) (lf 111057654333448) (lf 1056879) (lf 1056879))) (node (node (lf 3691175943) (lf 1116994970222805027) (lf 1098989367538286666) (lf 3691175943)) (node (lf 516151) (lf 9297942731852075089960) (lf 516151) (lf 516151)) (node (lf 1108016365720617126) (lf 882796792805621798) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490077) (lf 909804097522712588) (lf 3490077) (lf 3490077))) (node (node (lf 1826971) (lf 8855193839290336739344) (lf 1826971) (lf 1826971)) (node (lf 1810573) (lf 1080981569856733270) (lf 1810573) (lf 1810573)) (node (lf 16040714415) (lf 108858631249990) (lf 16040714415) (lf 16040714415)) (node (lf 3408207) (lf 120960775782492) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4630814725) (lf 878304191582781456) (lf 909820590197129258) (lf 4630814725)) (node (lf 8633913991695816810658) (lf 981880382318559256) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 119311441649815) (lf 1080980466318442580) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554777) (lf 1062940778772611080) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9731956875) (lf 1135014319756378152) (lf 9003074055346641010738) (lf 9731956875)) (node (lf 135802102669479) (lf 9150368772665060474908) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450695200) (lf 122610043158540) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023663) (lf 747678911399510028) (lf 2023663) (lf 2023663))) (node (node (lf 1946378251) (lf 119857706958938) (lf 1946378251) (lf 1946378251)) (node (lf 6778691653) (lf 7896161319033439420456) (lf 6778691653) (lf 6778691653)) (node (lf 7181262891) (lf 122608700391472) (lf 7181262891) (lf 7181262891)) (node (lf 3326247) (lf 129752305074212) (lf 3326247) (lf 3326247))) (node (node (lf 352291) (lf 783705506442493968) (lf 352291) (lf 352291)) (node (lf 1695889) (lf 7822257252446690033710) (lf 1695889) (lf 1695889)) (node (lf 1990771) (lf 990907373118521426) (lf 1990771) (lf 1990771)) (node (lf 3539287) (lf 97859890708516) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1677795335) (lf 107214597963800) (lf 990893079265738800) (lf 1677795335)) (node (lf 131403384971431) (lf 1116994970222805016) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133398278219) (lf 1135039055815114848) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 6979715080) (lf 8389615707) (lf 8389615707))) (node (node (lf 10035244966473436872716) (lf 11543511107) (lf 972886384317087812) (lf 10035244966473436872716)) (node (lf 8120639529) (lf 954848889352650780) (lf 8120639529) (lf 8120639529)) (node (lf 1925315) (lf 122608701046852) (lf 1925315) (lf 1925315)) (node (lf 2105585) (lf 990868890009763852) (lf 2105585) (lf 2105585))) (node (node (lf 1279072873855819802) (lf 94567663861776) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 1035941177349128326) (lf 837765199745728558) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1639378441600868458) (lf 122610043469874) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3391797) (lf 129752305074224) (lf 3391797) (lf 3391797))) (node (node (lf 127004935774343) (lf 9298122862643030704144) (lf 127004935774343) (lf 127004935774343)) (node (lf 133605361377491) (lf 1080959575597514798) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389566579) (lf 134148204068959) (lf 8389566579) (lf 8389566579)) (node (lf 3309923) (lf 990893079265738788) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11476787339) (lf 94568469520412) (lf 118760812396592) (lf 11476787339)) (node (lf 11216124826914795094032) (lf 1135039055815114776) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 68725987057755) (lf 101161445556232) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619436) (lf 990893079265738760) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12013756563) (lf 95668451147822) (lf 1098986069003403332) (lf 12013756563)) (node (lf 12550758555) (lf 783720904437121064) (lf 12550758555) (lf 12550758555)) (node (lf 16443613413) (lf 122607492284452) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 6789203536828359393292) (lf 3326221) (lf 3326221))) (node (node (lf 270359) (lf 7822122127965194256400) (lf 270359) (lf 270359)) (node (lf 14698537163) (lf 1135007173199233078) (lf 14698537163) (lf 14698537163)) (node (lf 16980484269) (lf 1004418178778546244) (lf 16980484269) (lf 16980484269)) (node (lf 3227973) (lf 891820488291565636) (lf 3227973) (lf 3227973))) (node (node (lf 31338833174537) (lf 963856087935844376) (lf 31338833174537) (lf 31338833174537)) (node (lf 121510599237843) (lf 1135007169977778230) (lf 121510599237843) (lf 121510599237843)) (node (lf 1135043461982863588) (lf 91269397528584) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3309941) (lf 14496366628) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 134148204068900) (lf 90117)) (node (lf 57727649128485) (lf 1134992876326060056) (lf 57727649128485) (lf 57727649128485)) (node (lf 121510330785941) (lf 9150512904345811009594) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023543) (lf 107762072190984) (lf 2023543) (lf 2023543))) (node (node (lf 15944059559947) (lf 927848736091652124) (lf 115455700910128) (lf 15944059559947)) (node (lf 7717969971) (lf 6862945485923151052828) (lf 7717969971) (lf 7717969971)) (node (lf 68725987057749) (lf 122609103093768) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599029) (lf 118760409694216) (lf 16980599029) (lf 16980599029))) (node (node (lf 85771907383428) (lf 878304194132918326) (lf 118760544206918) (lf 85771907383428)) (node (lf 1532061) (lf 963864889532268584) (lf 1532061) (lf 1532061)) (node (lf 7449944167) (lf 122609640030244) (lf 7449944167) (lf 7449944167)) (node (lf 3490065) (lf 7305739392490930634764) (lf 3490065) (lf 3490065))) (node (node (lf 778267) (lf 9150287701274697891856) (lf 778267) (lf 778267)) (node (lf 8634058124478159274122) (lf 954876382243618894) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 107759119622212) (lf 7584211023) (lf 7584211023)) (node (lf 3293511) (lf 1062957274131955780) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204363) (lf 3539327) (lf 7453286339975785627690) (lf 1204363)) (node (lf 32438747488267) (lf 113261241024536) (lf 32438747488267) (lf 32438747488267)) (node (lf 9002984002601856041108) (lf 9298113889528636407886) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577650871) (lf 111055640756232) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537246853) (lf 837761900606865448) (lf 9002893911361545863218) (lf 10537246853)) (node (lf 1499191) (lf 94568469757980) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 1004393985764278284) (lf 1826911) (lf 1826911)) (node (lf 974959) (lf 1098993765584617480) (lf 974959) (lf 974959))) (node (node (lf 14429642887) (lf 113260637192270) (lf 1098993765584797778) (lf 14429642887)) (node (lf 17181376672) (lf 8855256902879259574312) (lf 17181376672) (lf 17181376672)) (node (lf 8121032805) (lf 882798991828877354) (lf 8121032805) (lf 8121032805)) (node (lf 3522847) (lf 1062926485121990668) (lf 3522847) (lf 3522847))) (node (node (lf 2214830105) (lf 837764098355052560) (lf 2214830105) (lf 2214830105)) (node (lf 61028197556295) (lf 1135026964408533082) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722695729) (lf 1004418179181199434) (lf 62129722695729) (lf 62129722695729)) (node (lf 3162451) (lf 1098999265290518620) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1105927) (lf 107212048171024) (lf 828760191729549360) (lf 1105927)) (node (lf 15906218155) (lf 837769590141796376) (lf 15906218155) (lf 15906218155)) (node (lf 9076798002144061571222) (lf 9298276022413756923988) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641107641) (lf 118758664650760) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 13892706443) (lf 102266125443130) (lf 8707746009480191049784) (lf 13892706443)) (node (lf 1107986675685277846) (lf 9150404801462079504412) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 106994141370981130044981282) (lf 1062926485121916940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 990873291277959180) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361555) (lf 131954482479200) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 963862685677174824) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 6979838000) (lf 16040943819) (lf 16040943819)) (node (lf 3309867) (lf 93468420866090) (lf 3309867) (lf 3309867))) (node (node (lf 2751766533) (lf 9297978747454954586128) (lf 2751766533) (lf 2751766533)) (node (lf 50033618231379) (lf 7822347324439237607470) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 122610312216668) (lf 16846332147) (lf 16846332147)) (node (lf 3318163) (lf 115454224236580) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2751602697) (lf 119859854393368) (lf 945863679390810160) (lf 2751602697)) (node (lf 130853629149326) (lf 1080980466318344216) (lf 130853629149326) (lf 130853629149326)) (node (lf 104576584825608357357895706) (lf 14966128703) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 891810587452260360) (lf 16980599003) (lf 16980599003))) (node (node (lf 87970662170764) (lf 136350985551907) (lf 909834883848290372) (lf 87970662170764)) (node (lf 136901614297257) (lf 9150548916650155622428) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876069) (lf 14967046292) (lf 1876069) (lf 1876069)) (node (lf 3252619) (lf 972868788372684812) (lf 3252619) (lf 3252619))) (node (node (lf 10537361557) (lf 963849490866044944) (lf 10537361557) (lf 10537361557)) (node (lf 7047012361) (lf 95669055127598) (lf 7047012361) (lf 7047012361)) (node (lf 132507057873069) (lf 882806688410271800) (lf 132507057873069) (lf 132507057873069)) (node (lf 3424567) (lf 118759202390066) (lf 3424567) (lf 3424567))) (node (node (lf 8486285992611741450374) (lf 1134986279256850448) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8929188018558074372242) (lf 9298276001523035996206) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389566565) (lf 747674506507681800) (lf 8389566565) (lf 8389566565)) (node (lf 3260781) (lf 990899676335603748) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 882796790993518630) (lf 155659)) (node (lf 31339370061833) (lf 837761893560287256) (lf 31339370061833) (lf 31339370061833)) (node (lf 134705007239381) (lf 963872581281824826) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986896983) (lf 14496727048) (lf 7986896983) (lf 7986896983))) (node (node (lf 1206980094371930122) (lf 107212853477404) (lf 129756868476976) (lf 1206980094371930122)) (node (lf 837769598262853778) (lf 8043537106642709839900) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12839492374438441861204) (lf 120952655151112) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17249050861) (lf 1098986069003108360) (lf 17249050861) (lf 17249050861))) (node (node (lf 954848892909928580) (lf 981891933365026870) (lf 9003002008747719229510) (lf 954848892909928580)) (node (lf 16980074653) (lf 1116987276863143976) (lf 16980074653) (lf 16980074653)) (node (lf 7986798631) (lf 122610311200804) (lf 7986798631) (lf 7986798631)) (node (lf 3424537) (lf 9002839847275296391180) (lf 3424537) (lf 3424537))) (node (node (lf 86441664369572614215221262) (lf 6715371526736136437776) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663117) (lf 963886880033259604) (lf 1663117) (lf 1663117)) (node (lf 16175194343) (lf 1098986069003329604) (lf 16175194343) (lf 16175194343)) (node (lf 3490121) (lf 118760813002826) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7158066364012550996100) (lf 878287698908119056) (lf 7453367404769078444074) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 11543511064) (lf 102816082665643) (lf 102816082665643)) (node (lf 65426781003799) (lf 1135020364117311566) (lf 65426781003799) (lf 65426781003799)) (node (lf 70926621122617) (lf 129749620129800) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1171471) (lf 981891932425502760) (lf 9002902918560800620594) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 6715398554930970476572) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778319) (lf 882782499154460684) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 134154915053576) (lf 2105595) (lf 2105595))) (node (node (lf 1261025489527685128) (lf 981901273039798307) (lf 134154915053672) (lf 1261025489527685128)) (node (lf 614467) (lf 837761896110571560) (lf 614467) (lf 614467)) (node (lf 8121032745) (lf 1004423674591936554) (lf 8121032745) (lf 8121032745)) (node (lf 3260709) (lf 97866467393572) (lf 3260709) (lf 3260709))) (node (node (lf 6509830169) (lf 981879286431170576) (lf 6509830169) (lf 6509830169)) (node (lf 16040714443) (lf 1117024660526923888) (lf 16040714443) (lf 16040714443)) (node (lf 13577312605488510992432) (lf 111057654505546) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3342675) (lf 91262686642212) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4765048839) (lf 107213658325016) (lf 990889780730806320) (lf 4765048839)) (node (lf 1433647) (lf 1135007169977434136) (lf 1433647) (lf 1433647)) (node (lf 136354006221012) (lf 9298276023513268551766) (lf 136354006221012) (lf 136354006221012)) (node (lf 9445854497302812229816) (lf 101158828245000) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7600842263877932630150) (lf 116559776604244) (lf 972888582535069752) (lf 7600842263877932630150)) (node (lf 3825655849) (lf 8855274910680699322396) (lf 3825655849) (lf 3825655849)) (node (lf 1876163) (lf 14966489124) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 801717702841630732) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111115) (lf 136352529055840) (lf 14698111115) (lf 14698111115)) (node (lf 6912925767) (lf 1080956277062631464) (lf 6912925767) (lf 6912925767)) (node (lf 15772246187) (lf 134148203995184) (lf 15772246187) (lf 15772246187)) (node (lf 3506479) (lf 97866467393584) (lf 3506479) (lf 3506479))) (node (node (lf 88859811084653856798556166) (lf 9297996761853464100880) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438020455122562727954) (lf 954858784957300782) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880243) (lf 129757339123820) (lf 16577880243) (lf 16577880243)) (node (lf 3473761) (lf 129749620228132) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2885787659) (lf 138546786885656) (lf 1062957271447273520) (lf 2885787659)) (node (lf 62125695688745) (lf 1135024762163740696) (lf 62125695688745) (lf 62125695688745)) (node (lf 9224371956933029675210) (lf 14966489096) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 1062947375842476040) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570453523) (lf 138550009159804) (lf 118760409989188) (lf 5570453523)) (node (lf 11584834533905444192282) (lf 9298140883638609985564) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7047258149) (lf 14966489192) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 828739301008605196) (lf 3318163) (lf 3318163))) (node (node (lf 10805813389) (lf 1134986279256260624) (lf 10805813389) (lf 10805813389)) (node (lf 180326886834184) (lf 837769597792239670) (lf 180326886834184) (lf 180326886834184)) (node (lf 16175177957) (lf 101162049855544) (lf 16175177957) (lf 16175177957)) (node (lf 3391803) (lf 882806691967041592) (lf 3391803) (lf 3391803))) (node (node (lf 26940786663461) (lf 756690501989793816) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132995625029) (lf 7896161326730020814902) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641320661) (lf 891789696731021320) (lf 136905641320661) (lf 136905641320661)) (node (lf 3375473) (lf 118760543928356) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 828753597881057318) (lf 1138821)) (node (lf 89464347826477860678582280) (lf 981877083783626776) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 134704738771093) (lf 9298140900131284402234) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130803) (lf 134150351650824) (lf 16712130803) (lf 16712130803))) (node (node (lf 95117487743115) (lf 1116978477548462108) (lf 129749620686896) (lf 95117487743115)) (node (lf 8929061901273685835922) (lf 9297915703657241051164) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832853205) (lf 129749620613128) (lf 14832853205) (lf 14832853205)) (node (lf 9445872513900345131228) (lf 1062958370958917640) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5838675991) (lf 981891933633462330) (lf 1098997069891141706) (lf 5838675991)) (node (lf 16979959965) (lf 7822203205952626606120) (lf 16979959965) (lf 16979959965)) (node (lf 16577781959) (lf 129757338239012) (lf 16577781959) (lf 16577781959)) (node (lf 3375389) (lf 972886380558991372) (lf 3375389) (lf 3375389))) (node (node (lf 1826977) (lf 7895963147455695224848) (lf 1826977) (lf 1826977)) (node (lf 1941701) (lf 1117009267364134996) (lf 1941701) (lf 1941701)) (node (lf 16040943791) (lf 118760544133190) (lf 16040943791) (lf 16040943791)) (node (lf 3293515) (lf 990907376675291218) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630585349) (lf 94567664214032) (lf 891806191687614506) (lf 4630585349)) (node (lf 129204227498123) (lf 819750793317302296) (lf 129204227498123) (lf 129204227498123)) (node (lf 119311441748167) (lf 981901273442500692) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543863466164280) (lf 118758396182536) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5301723147) (lf 1080956277062393896) (lf 118759202029618) (lf 5301723147)) (node (lf 101717107957911) (lf 8043564128240474112028) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585337444088922204) (lf 945832893937762316) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056439) (lf 134148204068872) (lf 2056439) (lf 2056439))) (node (node (lf 1261038684137005064) (lf 1135023667417153620) (lf 1099008059235991656) (lf 1261038684137005064)) (node (lf 1663171) (lf 7822347321140702724136) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 122607492284464) (lf 7315742763) (lf 7315742763)) (node (lf 3211559) (lf 111060607123492) (lf 3211559) (lf 3211559))) (node (node (lf 1319057) (lf 1135001673762045968) (lf 1319057) (lf 1319057)) (node (lf 16040714383) (lf 819750796135940142) (lf 16040714383) (lf 16040714383)) (node (lf 16175194349) (lf 1098989367538212938) (lf 16175194349) (lf 16175194349)) (node (lf 3424599) (lf 882798990016725028) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355901063) (lf 13087637528) (lf 882806686598234160) (lf 13355901063)) (node (lf 91277957943850287122169870) (lf 981886979388424216) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16644776150) (lf 9298239996915272777818) (lf 16644776150) (lf 16644776150)) (node (lf 2056315) (lf 115454224236552) (lf 2056315) (lf 2056315))) (node (node (lf 26939175854089) (lf 119859855065178) (lf 1098997068683182136) (lf 26939175854089)) (node (lf 66524279136297) (lf 9150512887853136592924) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892547) (lf 122607493087282) (lf 1892547) (lf 1892547)) (node (lf 2105597) (lf 909804095509135372) (lf 2105597) (lf 2105597))) (node (node (lf 51129237069837) (lf 1135043458626453624) (lf 51129237069837) (lf 51129237069837)) (node (lf 127008023109831) (lf 9298239969427482083368) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314408036) (lf 909824987639660594) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244337) (lf 14496727088) (lf 3244337) (lf 3244337))) (node (node (lf 127005338443943) (lf 9150539902853831098384) (lf 127005338443943) (lf 127005338443943)) (node (lf 118211795902611) (lf 9298122879135705120814) (lf 118211795902611) (lf 118211795902611)) (node (lf 9224480056519836713138) (lf 1062970465587028060) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3162467) (lf 1098976173398310948) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9597722763) (lf 878294296783290396) (lf 990900775847247920) (lf 9597722763)) (node (lf 1369155862660497448) (lf 136347495694360) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 9224371956382669815962) (lf 122606955347976) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889558109) (lf 909828284765110280) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14161191059) (lf 837765199141748782) (lf 8707854102468317904964) (lf 14161191059)) (node (lf 12550824107) (lf 9150666010240467468316) (lf 12550824107) (lf 12550824107)) (node (lf 7852564549) (lf 122606955348004) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 990868890009862156) (lf 3178765) (lf 3178765))) (node (node (lf 14832345229) (lf 6715317483540607893520) (lf 14832345229) (lf 14832345229)) (node (lf 12175328513094792527882) (lf 100067101638710) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177901) (lf 909834883244310596) (lf 16175177901) (lf 16175177901)) (node (lf 3350935) (lf 101165002719288) (lf 3350935) (lf 3350935))) (node (node (lf 31339370061863) (lf 837755296490422296) (lf 31339370061863) (lf 31339370061863)) (node (lf 1531287651155091538) (lf 981884780768084022) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 136905641205973) (lf 1062926485121237000) (lf 136905641205973) (lf 136905641205973)) (node (lf 3506545) (lf 118760812396580) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 801734195516145706) (lf 1138823)) (node (lf 12349415590) (lf 1134999473395925016) (lf 12349415590) (lf 12349415590)) (node (lf 134704470204565) (lf 9150666026733141884986) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880279) (lf 97859890610184) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731940485) (lf 107213927809064) (lf 7305793456577180106802) (lf 9731940485)) (node (lf 7852204069) (lf 927836091707932700) (lf 7852204069) (lf 7852204069)) (node (lf 14832853149) (lf 81373256474636) (lf 14832853149) (lf 14832853149)) (node (lf 1056863) (lf 1062960569982205960) (lf 1056863) (lf 1056863))) (node (node (lf 5838921751) (lf 1116994970222878778) (lf 990910679370924114) (lf 5838921751)) (node (lf 516143) (lf 6863008542915004121128) (lf 516143) (lf 516143)) (node (lf 7584161895) (lf 1004410480183771174) (lf 7584161895) (lf 7584161895)) (node (lf 3522845) (lf 972892977628856332) (lf 3522845) (lf 3522845))) (node (node (lf 1237135) (lf 9150341744470226436112) (lf 1237135) (lf 1237135)) (node (lf 1941645) (lf 1117010366875762774) (lf 1941645) (lf 1941645)) (node (lf 8855513644349823500462) (lf 122608834904134) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3440975) (lf 14496727144) (lf 3440975) (lf 3440975)))) (node (node (node (lf 10000375941) (lf 927848735286345744) (lf 8707773023381373927466) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 95663954444312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135804116164807) (lf 1117009263874277460) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 93461709930504) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731956871) (lf 95669055676462) (lf 7305793459875714990136) (lf 9731956871)) (node (lf 100617327796375) (lf 9297942725255005323292) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585337444088922144) (lf 990868890211549196) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023647) (lf 81373256089612) (lf 2023647) (lf 2023647))) (node (node (lf 3959660571) (lf 119859854442586) (lf 3959660571) (lf 3959660571)) (node (lf 11953940565910645915652) (lf 8043735271623384268840) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 122608834625584) (lf 16040960235) (lf 16040960235)) (node (lf 3424553) (lf 134150351650852) (lf 3424553) (lf 3424553))) (node (node (lf 417827) (lf 9150368766067990708240) (lf 417827) (lf 417827)) (node (lf 16174932113) (lf 837765194645454894) (lf 16174932113) (lf 16174932113)) (node (lf 7852679251) (lf 115455701016658) (lf 7852679251) (lf 7852679251)) (node (lf 3359067) (lf 101158828245028) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1140924421) (lf 107214866432024) (lf 101162049536048) (lf 1140924421)) (node (lf 131403384971407) (lf 1135009369000722456) (lf 131403384971407) (lf 131403384971407)) (node (lf 67626206978123) (lf 1135043453861691488) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615675) (lf 129749620228104) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035244966473436872712) (lf 13087637600) (lf 8117459212916736180292) (lf 10035244966473436872712)) (node (lf 8120639513) (lf 8855392004271011168284) (lf 8120639513) (lf 8120639513)) (node (lf 1990851) (lf 122608835264582) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 76972793561100) (lf 3162371) (lf 3162371))) (node (node (lf 10478164982626875817996) (lf 783705503086870544) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1035945575395639430) (lf 927837192293302318) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1639378441399517284) (lf 990889780932476978) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3424565) (lf 134150351650864) (lf 3424565) (lf 3424565))) (node (node (lf 100617059360903) (lf 981863890047156240) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410953375891) (lf 1116988373153349678) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867093) (lf 134155384815720) (lf 68727597867093) (lf 68727597867093)) (node (lf 3342691) (lf 101162049536036) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11476885643) (lf 107213927710748) (lf 111057654333488) (lf 11476885643)) (node (lf 1369155862660448272) (lf 1135043453861691416) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 53332555816989) (lf 107758515421192) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227619420) (lf 101162049536008) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14161240211) (lf 107214061436974) (lf 9003074065242245660740) (lf 14161240211)) (node (lf 16845856939) (lf 819749701456150568) (lf 16845856939) (lf 16845856939)) (node (lf 15906676933) (lf 107758515421220) (lf 15906676933) (lf 15906676933)) (node (lf 3375377) (lf 972875385442549772) (lf 3375377) (lf 3375377))) (node (node (lf 270351) (lf 7895909104260166680592) (lf 270351) (lf 270351)) (node (lf 15772278987) (lf 954865387127341114) (lf 15772278987) (lf 15772278987)) (node (lf 9298240007368016167084) (lf 118760409915460) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3260741) (lf 945863683820109892) (lf 3260741) (lf 3260741))) (node (node (lf 57728185999399) (lf 981870486713761816) (lf 57728185999399) (lf 57728185999399)) (node (lf 119311307530437) (lf 9150666024534118629430) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135043461982863572) (lf 93468420816904) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3252619) (lf 129756868476964) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 1099008059235991588) (lf 155653)) (node (lf 31338833158153) (lf 94569274605592) (lf 31338833158153) (lf 31338833158153)) (node (lf 134704470319301) (lf 8855392020763685584954) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147507) (lf 108861583835144) (lf 8121147507) (lf 8121147507))) (node (node (lf 15944059559941) (lf 963877533110681628) (lf 1098993765584617520) (lf 15944059559941)) (node (lf 3959840787) (lf 7600815248872875294748) (lf 3959840787) (lf 3959840787)) (node (lf 53332555767837) (lf 122609640030216) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599021) (lf 990899676335603720) (lf 16980599021) (lf 16980599021))) (node (node (lf 954848892909928580) (lf 927848737836482614) (lf 1062968272603676742) (lf 954848892909928580)) (node (lf 2072763) (lf 981879288041783336) (lf 2072763) (lf 2072763)) (node (lf 7986815079) (lf 14496292900) (lf 7986815079) (lf 7986815079)) (node (lf 3522833) (lf 972878683977482252) (lf 3522833) (lf 3522833))) (node (node (lf 188431) (lf 9297861653864642740240) (lf 188431) (lf 188431)) (node (lf 1663173) (lf 113261241172046) (lf 1663173) (lf 1663173)) (node (lf 7584210991) (lf 122608700686404) (lf 7584210991) (lf 7584210991)) (node (lf 3375433) (lf 1098986071150985284) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1597579) (lf 107214597963811) (lf 7453313361573549899818) (lf 1597579)) (node (lf 58827831894059) (lf 116559775957016) (lf 58827831894059) (lf 58827831894059)) (node (lf 9003002017000365523092) (lf 963883576398102606) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9150697582724241866934) (lf 14495809544) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11610988677) (lf 927848736896958504) (lf 972886383109128242) (lf 11610988677)) (node (lf 31339772796967) (lf 1080958479038808092) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 122604942131212) (lf 794719) (lf 794719)) (node (lf 974943) (lf 120960775323656) (lf 974943) (lf 974943))) (node (node (lf 14429905047) (lf 113262784675918) (lf 120960775422044) (lf 14429905047)) (node (lf 1597507) (lf 9150404808059149271080) (lf 1597507) (lf 1597507)) (node (lf 8121098345) (lf 1004410480452206634) (lf 8121098345) (lf 8121098345)) (node (lf 3178789) (lf 1098955282677825548) (lf 3178789) (lf 3178789))) (node (node (lf 2214830097) (lf 927836090902626320) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339945998) (lf 131952938975328) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 70926084186161) (lf 118760812568650) (lf 70926084186161) (lf 70926084186161)) (node (lf 3227987) (lf 129752305074280) (lf 3227987) (lf 3227987)))) (node (node (node (lf 2617319431) (lf 1116999919636250640) (lf 882803388063301680) (lf 2617319431)) (node (lf 130303739125901) (lf 100062001020952) (lf 130303739125901) (lf 130303739125901)) (node (lf 9076798002144061472918) (lf 981902372954128470) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956054201) (lf 93465468026888) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11745222791) (lf 107214867365946) (lf 9002893914660080746552) (lf 11745222791)) (node (lf 1107986675685179542) (lf 9297978754052024352796) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1892581) (lf 1098955282677751820) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 81373256548364) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361547) (lf 136347495694371) (lf 10537361547) (lf 10537361547)) (node (lf 5839118407) (lf 9298122875837170237480) (lf 5839118407) (lf 5839118407)) (node (lf 16040943787) (lf 14966128688) (lf 16040943787) (lf 16040943787)) (node (lf 3326251) (lf 882798995385647146) (lf 3326251) (lf 3326251))) (node (node (lf 10773348921001831055364) (lf 7822257235954015617040) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 63228026216531) (lf 927837187193028654) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662547) (lf 14496366687) (lf 16443662547) (lf 16443662547)) (node (lf 3375457) (lf 14495907876) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2751668233) (lf 13087014936) (lf 118760409694256) (lf 2751668233)) (node (lf 130853629116558) (lf 1135023662652096536) (lf 130853629116558) (lf 130853629116558)) (node (lf 138003542139035) (lf 76972189384712) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980598971) (lf 118759201587208) (lf 16980598971) (lf 16980598971))) (node (node (lf 1204243) (lf 136350985904248) (lf 972892981386952772) (lf 1204243)) (node (lf 16711622825) (lf 981870487116922908) (lf 16711622825) (lf 16711622825)) (node (lf 7315726437) (lf 120956211945564) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 765688905688498188) (lf 3260675) (lf 3260675))) (node (node (lf 10537361549) (lf 79171279847440) (lf 10537361549) (lf 10537361549)) (node (lf 7046995977) (lf 1080959579624177710) (lf 7046995977) (lf 7046995977)) (node (lf 16980484331) (lf 891813887665029176) (lf 16980484331) (lf 16980484331)) (node (lf 3506487) (lf 97866467835954) (lf 3506487) (lf 3506487))) (node (node (lf 8486322021408760414342) (lf 9150666003643397701648) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8929206032956583854226) (lf 7822257256844736544822) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389566549) (lf 76969035268104) (lf 8389566549) (lf 8389566549)) (node (lf 3309933) (lf 107759119400996) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 286739) (lf 3219847) (lf 91266444820518) (lf 286739)) (node (lf 57728186064937) (lf 927833887449874456) (lf 57728186064937) (lf 57728186064937)) (node (lf 121510599237781) (lf 9298122885732774887482) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798647) (lf 120956211920904) (lf 7986798647) (lf 7986798647))) (node (node (lf 1206980094170578948) (lf 1080971123422527516) (lf 134154915053616) (lf 1206980094170578948)) (node (lf 1089973376620322978) (lf 756690505747988508) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12839366271999406669852) (lf 122610311200776) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980549869) (lf 118760543928328) (lf 16980549869) (lf 16980549869))) (node (node (lf 116558702747780) (lf 107214598307894) (lf 1062958370959196230) (lf 116558702747780)) (node (lf 1417373) (lf 1135001675372658728) (lf 1417373) (lf 1417373)) (node (lf 6912794663) (lf 6980100132) (lf 6912794663) (lf 6912794663)) (node (lf 3473689) (lf 7305793435686459179020) (lf 3473689) (lf 3473689))) (node (node (lf 1319067) (lf 6862945479326081286160) (lf 1319067) (lf 1319067)) (node (lf 13624713357) (lf 981901278542774356) (lf 13624713357) (lf 13624713357)) (node (lf 16175194319) (lf 1099000917779185732) (lf 16175194319) (lf 16175194319)) (node (lf 3162443) (lf 111060607369290) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 878294295977984016) (lf 972885283060613162) (lf 1089541)) (node (lf 96218878664843) (lf 131952938975256) (lf 96218878664843) (lf 96218878664843)) (node (lf 65426780905495) (lf 9298276019115222040654) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528306077753) (lf 134148203511816) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1140973579) (lf 92369916264488) (lf 8117477217419641045042) (lf 1140973579)) (node (lf 93696104730989123407855638) (lf 6862972507520915324956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 1004410478438940684) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 120953259130888) (lf 2105591) (lf 2105591))) (node (node (lf 1261038684137005078) (lf 981901280086278228) (lf 1099008065946943596) (lf 1261038684137005078)) (node (lf 680003) (lf 8855274917277769089064) (lf 680003) (lf 680003)) (node (lf 108807751488355205487820840) (lf 93465468461098) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309861) (lf 101165002326052) (lf 3309861) (lf 3309861))) (node (node (lf 6509830161) (lf 94567664451600) (lf 6509830161) (lf 6509830161)) (node (lf 13893197967) (lf 1135039059036438640) (lf 13893197967) (lf 13893197967)) (node (lf 13577380161132323242032) (lf 122609103339594) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3391829) (lf 828753594659684388) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208351879) (lf 11543011352) (lf 97863514603568) (lf 11208351879)) (node (lf 26941189349415) (lf 927843783054671896) (lf 26941189349415) (lf 26941189349415)) (node (lf 14564376788) (lf 1080983764853325914) (lf 14564376788) (lf 14564376788)) (node (lf 1121531563521802424) (lf 107756703318024) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187857) (lf 116561320181844) (lf 990910677626093624) (lf 1187857)) (node (lf 3825655833) (lf 9150422815860589019164) (lf 3825655833) (lf 3825655833)) (node (lf 1876131) (lf 122606956216362) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 828739301008506892) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698373275) (lf 138551552344160) (lf 14698373275) (lf 14698373275)) (node (lf 5839052807) (lf 1116985074618466344) (lf 5839052807) (lf 5839052807)) (node (lf 1941613) (lf 134155384815664) (lf 1941613) (lf 1941613)) (node (lf 3522863) (lf 101165002326064) (lf 3522863) (lf 3522863))) (node (node (lf 88859811120682653817520134) (lf 9298086833846011674640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102158438020456222074355730) (lf 8855392014166615818286) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315731) (lf 134155385634932) (lf 16846315731) (lf 16846315731)) (node (lf 3490145) (lf 134148203610148) (lf 3490145) (lf 3490145)))) (node (node (node (lf 5033271307) (lf 138546787147800) (lf 1098986069003108400) (lf 5033271307)) (node (lf 62125695688721) (lf 119853210615832) (lf 62125695688721) (lf 62125695688721)) (node (lf 8191345281055680184474) (lf 6375637000) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9298289549712696230074) (lf 1098976173398310920) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10134659219) (lf 138551552737404) (lf 1062968272469459012) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 1080949679992864796) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7852630117) (lf 129752305074271) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 882782497342357516) (lf 3326211) (lf 3326211))) (node (node (lf 10537312397) (lf 6198808649475800924176) (lf 10537312397) (lf 10537312397)) (node (lf 1663051) (lf 954863188104085558) (lf 1663051) (lf 1663051)) (node (lf 132507057823917) (lf 122607895380024) (lf 132507057823917) (lf 132507057823917)) (node (lf 3440955) (lf 909828289731313720) (lf 3440955) (lf 3440955))) (node (node (lf 31338833174565) (lf 94568469200920) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327672045651) (lf 954863183003811894) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664576213) (lf 909804095508938760) (lf 139104664576213) (lf 139104664576213)) (node (lf 3441009) (lf 990900775847247908) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 972885282792177702) (lf 1204357)) (node (lf 12349415590) (lf 92365419511832) (lf 12349415590) (lf 12349415590)) (node (lf 134705007206597) (lf 1080966172667281466) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130791) (lf 91262015537160) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940491) (lf 1116999920441557020) (lf 134148204068912) (lf 9731940491)) (node (lf 3825623077) (lf 783720903631814684) (lf 3825623077) (lf 3825623077)) (node (lf 139103053766869) (lf 129757338238984) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056891) (lf 1098987168514752520) (lf 1056891) (lf 1056891))) (node (node (lf 3691175955) (lf 107214866743354) (lf 990902975675990090) (lf 3691175955)) (node (lf 138550948757660) (lf 783718700582027304) (lf 138550948757660) (lf 138550948757660)) (node (lf 16577781927) (lf 134148203995172) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 891789699013197836) (lf 3391773) (lf 3391773))) (node (node (lf 1269911) (lf 8043537100045640073232) (lf 1269911) (lf 1269911)) (node (lf 1613965) (lf 1135023665873649748) (lf 1613965) (lf 1613965)) (node (lf 16040911055) (lf 122610043633734) (lf 16040911055) (lf 16040911055)) (node (lf 3342667) (lf 115458653880402) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483134469) (lf 107213927612432) (lf 8707755008982864412714) (lf 2483134469)) (node (lf 102816082649227) (lf 837765192095219736) (lf 102816082649227) (lf 102816082649227)) (node (lf 119311441748119) (lf 9150566961834990714964) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710259417144) (lf 990883183660941320) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5301723143) (lf 1080971124227833896) (lf 1062968271261499442) (lf 5301723143)) (node (lf 135802102669491) (lf 783712103512260636) (lf 135802102669491) (lf 135802102669491)) (node (lf 1585320401457348640) (lf 1004418175020449804) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2056431) (lf 1099008059235991560) (lf 2056431) (lf 2056431))) (node (node (lf 1269787) (lf 981902379597906006) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 927833888658145320) (lf 1728707) (lf 1728707)) (node (lf 7449960523) (lf 101161445556272) (lf 7449960523) (lf 7449960523)) (node (lf 3227943) (lf 14496727076) (lf 3227943) (lf 3227943))) (node (node (lf 303139) (lf 6862972500923845558288) (lf 303139) (lf 303139)) (node (lf 8781650092016033906830) (lf 9150404811357684154414) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952557) (lf 1099000918181838922) (lf 17248952557) (lf 17248952557)) (node (lf 3473751) (lf 891806189405683748) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13356032135) (lf 95668450738200) (lf 891813885987192880) (lf 13356032135)) (node (lf 91277957943850287122137102) (lf 102261024309272) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16644776148) (lf 9298276025712291807322) (lf 16644776148) (lf 16644776148)) (node (lf 8389615731) (lf 14495907848) (lf 8389615731) (lf 8389615731))) (node (node (lf 26939175837705) (lf 11543511075) (lf 1062950674377801784) (lf 26939175837705)) (node (lf 66524279136281) (lf 7896161312436369653788) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892515) (lf 122607895740472) (lf 1892515) (lf 1892515)) (node (lf 17249018097) (lf 945832893064970252) (lf 17249018097) (lf 17249018097))) (node (node (lf 1279039888305635340) (lf 702640708586242064) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1035945575865442498) (lf 9298275998224501112872) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314408036) (lf 1004413779524010034) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326257) (lf 120956211920944) (lf 3326257) (lf 3326257))) (node (node (lf 100616656707719) (lf 9298113855443775946768) (lf 100616656707719) (lf 100616656707719)) (node (lf 133605361361107) (lf 981880382721572910) (lf 133605361361107) (lf 133605361361107)) (node (lf 2007157) (lf 129749620686943) (lf 2007157) (lf 2007157)) (node (lf 3228003) (lf 882806686598234148) (lf 3228003) (lf 3228003)))) (node (node (node (lf 10403029131) (lf 94568469258268) (lf 108858631045168) (lf 10403029131)) (node (lf 11216124826914795094032) (lf 138546787385368) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1810525) (lf 97862910623752) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 945857082320945160) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013723795) (lf 963865988708352046) (lf 9003002007648207601732) (lf 12013723795)) (node (lf 12550824091) (lf 9298239962830412316700) (lf 12550824091) (lf 12550824091)) (node (lf 7852564517) (lf 6375735332) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 76972793659404) (lf 3244301) (lf 3244301))) (node (node (lf 8117288054694580748428) (lf 6862891436130552741904) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12175328519691862294538) (lf 1080963977670688822) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484325) (lf 1004413780731969604) (lf 16980484325) (lf 16980484325)) (node (lf 3547567) (lf 1062950677062189112) (lf 3547567) (lf 3547567))) (node (node (lf 26940786663433) (lf 927827290380009496) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531287650685304900) (lf 1080963973644025910) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 139104664461525) (lf 1098955282677071880) (lf 139104664461525) (lf 139104664461525)) (node (lf 3539313) (lf 111057654333476) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 882798990016774186) (lf 1204359)) (node (lf 12349415590) (lf 95669054717976) (lf 12349415590) (lf 12349415590)) (node (lf 9003002018649834406084) (lf 9298239979323086733370) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880247) (lf 101158828146696) (lf 16577880247) (lf 16577880247))) (node (node (lf 95118293082253) (lf 783718705078321192) (lf 972885283597484082) (lf 95118293082253)) (node (lf 1387172460663029796) (lf 954857689472204828) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 16980353237) (lf 122605479755788) (lf 16980353237) (lf 16980353237)) (node (lf 1007735) (lf 118761349333000) (lf 1007735) (lf 1007735))) (node (node (lf 12282159251) (lf 1116999922454822970) (lf 1098997070428012626) (lf 12282159251)) (node (lf 1515681) (lf 7822239234749645635624) (lf 1515681) (lf 1515681)) (node (lf 8121032807) (lf 1004413778718703654) (lf 8121032807) (lf 8121032807)) (node (lf 3359007) (lf 118756651892748) (lf 3359007) (lf 3359007))) (node (node (lf 1826959) (lf 9297915697060171284496) (lf 1826959) (lf 1826959)) (node (lf 15906414733) (lf 119858310938714) (lf 15906414733) (lf 15906414733)) (node (lf 1974385) (lf 1062958370959122502) (lf 1974385) (lf 1974385)) (node (lf 3457359) (lf 129756868804716) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221601413) (lf 954870333050617872) (lf 9002920928561263624234) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 1080959575597105176) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 118211661586583) (lf 1135023662652194900) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775325369) (lf 882798990016725000) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11745239183) (lf 107214062059566) (lf 972885284000137272) (lf 11745239183)) (node (lf 135801968418983) (lf 7822239228152575868956) (lf 135801968418983) (lf 135801968418983)) (node (lf 876645) (lf 1004423672578670604) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 801722106928054284) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 1117012562409111587) (lf 6107144219) (lf 6107144219)) (node (lf 15369674949) (lf 954855486422417448) (lf 15369674949) (lf 15369674949)) (node (lf 16846266603) (lf 122609640030256) (lf 16846266603) (lf 16846266603)) (node (lf 3162411) (lf 801732003069575206) (lf 3162411) (lf 3162411))) (node (node (lf 1368227) (lf 9297942718657935556624) (lf 1368227) (lf 1368227)) (node (lf 1974417) (lf 8855274920576303972398) (lf 1974417) (lf 1974417)) (node (lf 7852679219) (lf 122609640210514) (lf 7852679219) (lf 7852679219)) (node (lf 3178845) (lf 107756703318052) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1677795333) (lf 113262784528408) (lf 1098979471933243440) (lf 1677795333)) (node (lf 131403384938639) (lf 113256140750872) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133398212635) (lf 9298276037806919712880) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255135803) (lf 134148203610120) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035244966473436856328) (lf 131952939393136) (lf 8707755023276515573828) (lf 10035244966473436856328)) (node (lf 66524279021593) (lf 9150539909450900865052) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990819) (lf 111060607295562) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 1062926485121433612) (lf 3187075) (lf 3187075))) (node (node (lf 1279072873654468620) (lf 819734300642705424) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8486466157489704943750) (lf 954858790057574446) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441600868452) (lf 97863514972210) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3506485) (lf 828760197903614002) (lf 3506485) (lf 3506485))) (node (node (lf 127005875364007) (lf 9298140877041540218896) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605092909203) (lf 1135002771931267118) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389599349) (lf 1099008059235991647) (lf 8389599349) (lf 8389599349)) (node (lf 3211625) (lf 1062950674377408548) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13624500363) (lf 783715955829489692) (lf 1098989367538040880) (lf 13624500363)) (node (lf 1466419) (lf 774711505353768988) (lf 1466419) (lf 1466419)) (node (lf 68725718605909) (lf 122608700391432) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025499227553884) (lf 1062950674377408520) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14161436819) (lf 1116988376039227438) (lf 909835983359918150) (lf 14161436819)) (node (lf 16845856923) (lf 837764099965665320) (lf 16845856923) (lf 16845856923)) (node (lf 16443547845) (lf 122608700391460) (lf 16443547845) (lf 16443547845)) (node (lf 3408145) (lf 8707664920497642422284) (lf 3408145) (lf 3408145))) (node (node (lf 778273) (lf 8043483056850111528976) (lf 778273) (lf 778273)) (node (lf 13893197963) (lf 102266124894266) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 122610043617348) (lf 1957999) (lf 1957999)) (node (lf 3293509) (lf 118760410349636) (lf 3293509) (lf 3293509))) (node (node (lf 57727112241161) (lf 85768349646872) (lf 57727112241161) (lf 57727112241161)) (node (lf 134704738771155) (lf 9298239977124063477814) (lf 134704738771155) (lf 134704738771155)) (node (lf 1117027414004498644) (lf 9932505096) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 3277175) (lf 134154915053604) (lf 3277175) (lf 3277175)))))) (node (node (node (node (node (lf 548869) (lf 3473785) (lf 7453250308979743342630) (lf 548869)) (node (lf 57728185999397) (lf 783718697226534936) (lf 57728185999397) (lf 57728185999397)) (node (lf 117112149942421) (lf 9150539925943575281722) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147479) (lf 111060607123464) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887580933094851559428) (lf 981891931620196380) (lf 120960775323696) (lf 9887580933094851559428)) (node (lf 7718002739) (lf 7822176177757792567324) (lf 7718002739) (lf 7718002739)) (node (lf 68725987057693) (lf 14496292872) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719085) (lf 107759119400968) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 116558702747794) (lf 954870335600754742) (lf 1098997069622706246) (lf 116558702747794)) (node (lf 12550774941) (lf 94569275064360) (lf 12550774941) (lf 12550774941)) (node (lf 7047274567) (lf 14967046180) (lf 7047274567) (lf 7047274567)) (node (lf 3375385) (lf 8117396131735627300876) (lf 3375385) (lf 3375385))) (node (node (lf 778263) (lf 774711504548462608) (lf 778263) (lf 778263)) (node (lf 1810635) (lf 1080977171810222158) (lf 1810635) (lf 1810635)) (node (lf 7449731119) (lf 1062957271447494724) (lf 7449731119) (lf 7449731119)) (node (lf 3424585) (lf 108861584113734) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1335443) (lf 13087014947) (lf 828755796904312874) (lf 1335443)) (node (lf 10994736874783047434250) (lf 117659287601176) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9003002018649834291348) (lf 981897974907617358) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2039929) (lf 120952453365768) (lf 2039929) (lf 2039929))) (node (node (lf 11611119757) (lf 954870334661230632) (lf 8117459203021131530290) (lf 11611119757)) (node (lf 30239992635415) (lf 1116987276057837596) (lf 30239992635415) (lf 30239992635415)) (node (lf 778331) (lf 801717705861644300) (lf 778331) (lf 778331)) (node (lf 909407) (lf 14496366600) (lf 909407) (lf 909407))) (node (node (lf 963870385950048390) (lf 1080977173353726030) (lf 1062970472834891868) (lf 963870385950048390)) (node (lf 565315) (lf 9297978760649094119464) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 122610043404330) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195173) (lf 9003074034455920082956) (lf 3195173) (lf 3195173))) (node (node (lf 6509830173) (lf 954857688666898448) (lf 6509830173) (lf 6509830173)) (node (lf 12322920488879339913230) (lf 136350985551968) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 70926084153393) (lf 122610043666506) (lf 70926084153393) (lf 70926084153393)) (node (lf 3277139) (lf 134150351650920) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4764803079) (lf 1135014318145765392) (lf 909824986230177840) (lf 4764803079)) (node (lf 15906218125) (lf 1080963973643681816) (lf 15906218125) (lf 15906218125)) (node (lf 9076798001593970114710) (lf 1117010363385905238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284696) (lf 1062942977795899400) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 13892706439) (lf 113261241720910) (lf 8117459206319666413624) (lf 13892706439)) (node (lf 1107986125593821334) (lf 7822257242551085383708) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1925349) (lf 1099000914021089292) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 1098959682335047692) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698127515) (lf 136350381572192) (lf 14698127515) (lf 14698127515)) (node (lf 6912860231) (lf 981877084186689576) (lf 6912860231) (lf 6912860231)) (node (lf 16846250187) (lf 129749620613168) (lf 16846250187) (lf 16846250187)) (node (lf 3359023) (lf 909820593149919274) (lf 3359023) (lf 3359023))) (node (node (lf 1368103) (lf 837748701971038224) (lf 1368103) (lf 1368103)) (node (lf 50033618214931) (lf 9150512897748741242926) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662515) (lf 14967046248) (lf 16443662515) (lf 16443662515)) (node (lf 3408225) (lf 120952453464100) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79790579942186610048679940) (lf 131954482479128) (lf 990899676335603760) (lf 79790579942186610048679940)) (node (lf 1071952929991475342) (lf 117654187327512) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 138003407855819) (lf 122604941836296) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 990889780730806280) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570224147) (lf 136350985551939) (lf 945863680867319876) (lf 5570224147)) (node (lf 136351858475176) (lf 8855419025868775440412) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852597349) (lf 122610311659612) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 765688909446594572) (lf 3285391) (lf 3285391))) (node (node (lf 88521223348365) (lf 1080943082922508304) (lf 88521223348365) (lf 88521223348365)) (node (lf 180324605132808) (lf 1116988376643207214) (lf 180324605132808) (lf 180324605132808)) (node (lf 15906726061) (lf 909828286174543928) (lf 15906726061) (lf 15906726061)) (node (lf 3522871) (lf 1062947378527305778) (lf 3522871) (lf 3522871))) (node (node (lf 8486322024707295297670) (lf 9298239956233342550032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929206034056095482002) (lf 9150422830154240180278) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582389332) (lf 828739301008310280) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3342701) (lf 1062957271447273508) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 1098969576328527910) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 954855485616750616) (lf 57727649128457) (lf 57727649128457)) (node (lf 134704738771141) (lf 981886979791339578) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986667575) (lf 9932963848) (lf 7986667575) (lf 7986667575))) (node (node (lf 1206980094371930116) (lf 1116978477548199964) (lf 120953259130928) (lf 1206980094371930116)) (node (lf 1089971177395601554) (lf 8855193845887406506012) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12839492374438441861148) (lf 6980100104) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980549853) (lf 990900775847247880) (lf 16980549853) (lf 16980549853))) (node (node (lf 1237015) (lf 1080971125167358006) (lf 1098987168515031110) (lf 1237015)) (node (lf 2072749) (lf 6715398561528040243240) (lf 2072749) (lf 2072749)) (node (lf 16040911047) (lf 14966128676) (lf 16040911047) (lf 16040911047)) (node (lf 3490073) (lf 972885281047347212) (lf 3490073) (lf 3490073))) (node (node (lf 1319063) (lf 7600815242275805528080) (lf 1319063) (lf 1319063)) (node (lf 15906463885) (lf 116559776055380) (lf 15906463885) (lf 15906463885)) (node (lf 16175194287) (lf 909835982755938374) (lf 16175194287) (lf 16175194287)) (node (lf 3244363) (lf 1098989369685868618) (lf 3244363) (lf 3244363)))) (node (node (node (lf 872488965) (lf 94567663951888) (lf 882798992432857130) (lf 872488965)) (node (lf 129204361732267) (lf 136350985551896) (lf 129204361732267) (lf 129204361732267)) (node (lf 12618104422856248672278) (lf 8043744303011894837332) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515496) (lf 91262686642184) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3154255887) (lf 107213658783784) (lf 9002920932959310135346) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 7822203199355556839452) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 891789698409218060) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 1098999263142838280) (lf 2105583) (lf 2105583))) (node (node (lf 1261038683667218440) (lf 116561319559252) (lf 1062970465587101788) (lf 1261038683667218440)) (node (lf 1614019) (lf 9150422822457658785832) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 122606955855914) (lf 1925227) (lf 1925227)) (node (lf 3326245) (lf 107762072191012) (lf 3326245) (lf 3326245))) (node (node (lf 10805813393) (lf 1080958478233501712) (lf 10805813393) (lf 10805813393)) (node (lf 16040714439) (lf 1135043457082949752) (lf 16040714439) (lf 16040714439)) (node (lf 13577380161132323209264) (lf 1062960569982378058) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3424597) (lf 118758396182564) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355835527) (lf 11544059928) (lf 1062947375842476080) (lf 13355835527)) (node (lf 61026184060971) (lf 954865381221548056) (lf 61026184060971) (lf 61026184060971)) (node (lf 136354006221012) (lf 1117012562409160794) (lf 136354006221012) (lf 136354006221012)) (node (lf 1153058410315055288) (lf 108856349163528) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 9346855575561) (lf 117659288232022) (lf 118759604682808) (lf 9346855575561)) (node (lf 8120639543) (lf 9297996768450533867548) (lf 8120639543) (lf 8120639543)) (node (lf 1925351) (lf 14966489136) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 882782497342259212) (lf 17249050873) (lf 17249050873))) (node (node (lf 8043618171440365453450) (lf 1117024662070427760) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 47834057990151) (lf 1134999473396383784) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930667) (lf 882803389875388466) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178801) (lf 107762072191024) (lf 3178801) (lf 3178801))) (node (node (lf 100617059377319) (lf 954842292282884112) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410953392339) (lf 9150539919346505515054) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315699) (lf 120953259155548) (lf 16846315699) (lf 16846315699)) (node (lf 3514795) (lf 882803388063301668) (lf 3514795) (lf 3514795)))) (node (node (node (lf 5033385995) (lf 138551552344088) (lf 909835981346619440) (lf 5033385995)) (node (lf 62125695639569) (lf 1135026961187029016) (lf 62125695639569) (lf 62125695639569)) (node (lf 9224371956933029675162) (lf 122606686879752) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 882806686598234120) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 819750800632234030) (lf 1098997069488488516) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 1116978477548699676) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315693637) (lf 129757338566764) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 891789696731316236) (lf 3350935) (lf 3350935))) (node (node (lf 121506572181645) (lf 774704907478597648) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175328519692063694914) (lf 963870387358842934) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980517101) (lf 891820484734795844) (lf 16980517101) (lf 16980517101)) (node (lf 3506491) (lf 118759605043256) (lf 3506491) (lf 3506491))) (node (node (lf 22542605918217) (lf 783712100156669976) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327135158341) (lf 9298113876334496874550) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028069) (lf 118756651139080) (lf 139104933028069) (lf 139104933028069)) (node (lf 3457393) (lf 108858631045156) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 8117450189224807006246) (lf 1335429)) (node (lf 12349415590) (lf 1080956277062172696) (lf 12349415590) (lf 12349415590)) (node (lf 121510330671253) (lf 1116994970223116346) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130775) (lf 93461307228168) (lf 16712130775) (lf 16712130775))) (node (node (lf 11610988683) (lf 1135014318951071772) (lf 1099008059235991600) (lf 11610988683)) (node (lf 7852204083) (lf 819749700650844188) (lf 7852204083) (lf 7852204083)) (node (lf 121510733455517) (lf 134148203995144) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056887) (lf 118760812396552) (lf 1056887) (lf 1056887))) (node (node (lf 5838659603) (lf 1080971125435793466) (lf 1062960569982451786) (lf 5838659603)) (node (lf 516155) (lf 9150368779262130241576) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 134155384815652) (lf 15503777959) (lf 15503777959)) (node (lf 3440925) (lf 8707754992490189996044) (lf 3440925) (lf 3440925))) (node (node (lf 1269903) (lf 756683908678221840) (lf 1269903) (lf 1269903)) (node (lf 1941725) (lf 117659287683158) (lf 1941725) (lf 1941725)) (node (lf 16040911023) (lf 990900776048754758) (lf 16040911023) (lf 16040911023)) (node (lf 3359055) (lf 1098993767732379730) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630618117) (lf 878301992559493136) (lf 972888581595545642) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 954858784151683096) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 135804250415303) (lf 9298140914424935563348) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710125199416) (lf 91266444738568) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5301985295) (lf 1134999476013858856) (lf 1098976173398753330) (lf 5301985295)) (node (lf 101717107859607) (lf 8855220867485170778140) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450695200) (lf 118756651819020) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056415) (lf 81373255991308) (lf 2056415) (lf 2056415))) (node (node (lf 1946378259) (lf 117660831187030) (lf 1946378259) (lf 1946378259)) (node (lf 1613893) (lf 9298086847040151207976) (lf 1613893) (lf 1613893)) (node (lf 8255266891) (lf 107758515421232) (lf 8255266891) (lf 8255266891)) (node (lf 3309863) (lf 9932963876) (lf 3309863) (lf 3309863))) (node (node (lf 319523) (lf 7822203192758487072784) (lf 319523) (lf 319523)) (node (lf 1974479) (lf 9297978763947629002798) (lf 1974479) (lf 1974479)) (node (lf 140753663541484) (lf 122610043732050) (lf 140753663541484) (lf 140753663541484)) (node (lf 3490135) (lf 909820588183601188) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1140924423) (lf 107214061027352) (lf 118759604289584) (lf 1140924423)) (node (lf 96218744414351) (lf 1080966172666970136) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794139) (lf 1117024657037197408) (lf 1794139) (lf 1794139)) (node (lf 8389615723) (lf 120952453464072) (lf 8389615723) (lf 8389615723))) (node (node (lf 10035172900632860393480) (lf 11544060000) (lf 7748524331441874059332) (lf 10035172900632860393480)) (node (lf 3825541145) (lf 8043735265026314502172) (lf 3825541145) (lf 3825541145)) (node (lf 1990891) (lf 107762072412228) (lf 1990891) (lf 1990891)) (node (lf 2105593) (lf 118756651335692) (lf 2105593) (lf 2105593))) (node (node (lf 10478164982626875817996) (lf 756683904919994384) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 963883583311200390) (lf 819750801236213806) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1639371844329750628) (lf 1004418177570586674) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3375413) (lf 9932963888) (lf 3375413) (lf 3375413))) (node (node (lf 127005875314855) (lf 963849491537641488) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410819158163) (lf 9298140893534214635566) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121131123) (lf 129757338239080) (lf 8121131123) (lf 8121131123)) (node (lf 3260771) (lf 118759604289572) (lf 3260771) (lf 3260771)))) (node (node (node (lf 11476770955) (lf 94568940011548) (lf 1062958370958917680) (lf 11476770955)) (node (lf 1369155862660497424) (lf 1117024657037197336) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 53332555817045) (lf 122607492284424) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419804) (lf 118759604289544) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161207443) (lf 963877534318641198) (lf 1062957271447568452) (lf 14161207443)) (node (lf 16845856947) (lf 9298275991627431346204) (lf 16845856947) (lf 16845856947)) (node (lf 6778560549) (lf 14965669924) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 1098955282677366796) (lf 3293453) (lf 3293453))) (node (node (lf 270363) (lf 7600761199080276983824) (lf 270363) (lf 270363)) (node (lf 99740291233317385788735498) (lf 1116992774689718326) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 945863680263340100) (lf 15906676909) (lf 15906676909)) (node (lf 3178821) (lf 1098979474081218616) (lf 3178821) (lf 3178821))) (node (node (lf 57727649128487) (lf 954848888546885656) (lf 57727649128487) (lf 57727649128487)) (node (lf 1531287651155091524) (lf 1116992771199860790) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 9298276040563618513108) (lf 9932406792) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3277173) (lf 120960775323684) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 909820588183650346) (lf 1335431)) (node (lf 1507497) (lf 100067101294616) (lf 1507497) (lf 1507497)) (node (lf 8117540287063797563540) (lf 9298276008120105762874) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577781975) (lf 107756703219720) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537279629) (lf 878297596123529256) (lf 8117450195821876772914) (lf 10537279629)) (node (lf 169332575764530) (lf 963864888726962204) (lf 169332575764530) (lf 169332575764530)) (node (lf 14832803997) (lf 76972189581324) (lf 14832803997) (lf 14832803997)) (node (lf 1007727) (lf 990907372917112840) (lf 1007727) (lf 1007727))) (node (node (lf 14429642899) (lf 1135014320964337722) (lf 990907373722501202) (lf 14429642899)) (node (lf 2105529) (lf 7896026211044618059816) (lf 2105529) (lf 2105529)) (node (lf 7047274537) (lf 122610043371558) (lf 7047274537) (lf 7047274537)) (node (lf 3440927) (lf 1098997065730392076) (lf 3440927) (lf 3440927))) (node (node (lf 999887088542466190) (lf 783720902826508304) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1062970471896088716) (lf 1080983768879988826) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 62129856946225) (lf 1062972120894373958) (lf 62129856946225) (lf 62129856946225)) (node (lf 3490127) (lf 134154915315828) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13221666949) (lf 963877532305375248) (lf 118758665158698) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 1116988373152940056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9076798002144061571270) (lf 9150666041026793046100) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283609) (lf 891806189405683720) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13892722831) (lf 100067102187574) (lf 8117450199120411656248) (lf 13892722831)) (node (lf 828762948696850582) (lf 819740900531290140) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 876647) (lf 76972794044428) (lf 876647) (lf 876647)) (node (lf 1153058960071049438) (lf 828743704692326412) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 3959644171) (lf 1117012567442522202) (lf 3959644171) (lf 3959644171)) (node (lf 14295801989) (lf 9150539916047970631720) (lf 14295801989) (lf 14295801989)) (node (lf 15906726091) (lf 14967046192) (lf 15906726091) (lf 15906726091)) (node (lf 3195179) (lf 91269398069286) (lf 3195179) (lf 3195179))) (node (node (lf 1400995) (lf 819734303461523472) (lf 1400995) (lf 1400995)) (node (lf 16107815056) (lf 9150422825756193669166) (lf 16107815056) (lf 16107815056)) (node (lf 7718199347) (lf 1062964968028889170) (lf 7718199347) (lf 7718199347)) (node (lf 3244381) (lf 108856349163556) (lf 3244381) (lf 3244381)))) (node (node (node (lf 22541666230281) (lf 117658683621400) (lf 891820483057057840) (lf 22541666230281)) (node (lf 96218677297294) (lf 1135020364117164056) (lf 96218677297294) (lf 96218677297294)) (node (lf 67626072629275) (lf 122607492390962) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980599027) (lf 828760191729549320) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731956877) (lf 131952938975299) (lf 9002902928456405270596) (lf 9731956877)) (node (lf 12416639145) (lf 9298113862040845713436) (lf 12416639145) (lf 12416639145)) (node (lf 1597603) (lf 122609103700042) (lf 1597603) (lf 1597603)) (node (lf 3219847) (lf 1098955282677268492) (lf 3219847) (lf 3219847))) (node (node (lf 1279072873855819788) (lf 837748699420622864) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 7047012421) (lf 963865989312331822) (lf 7047012421) (lf 7047012421)) (node (lf 139104396091627) (lf 122607492726834) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359031) (lf 882803393432158258) (lf 3359031) (lf 3359031))) (node (node (lf 6715398561535624495238) (lf 1080943082923098128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8929206034056162730178) (lf 9150666020136072118318) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121131109) (lf 81373255794696) (lf 8121131109) (lf 8121131109)) (node (lf 3178861) (lf 891820483057057828) (lf 3178861) (lf 3178861)))) (node (node (node (lf 7453250302387237781643) (lf 878301993364799516) (lf 118761349333040) (lf 7453250302387237781643)) (node (lf 3959873587) (lf 6420223628153316507676) (lf 3959873587) (lf 3959873587)) (node (lf 51133398294557) (lf 122608834625544) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102025498824900700) (lf 1098979471933243400) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 117108525670547) (lf 1116999921649516590) (lf 8707773038774536716358) (lf 117108525670547)) (node (lf 1126002723126591642) (lf 927836092513239080) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 134156258156740) (lf 111057050353700) (lf 134156258156740) (lf 134156258156740)) (node (lf 3440913) (lf 9002812825677532119052) (lf 3440913) (lf 3440913))) (node (node (lf 221207) (lf 702640713149677584) (lf 221207) (lf 221207)) (node (lf 15772377291) (lf 1080966176693944378) (lf 15772377291) (lf 15772377291)) (node (lf 7584211051) (lf 990899676537126980) (lf 7584211051) (lf 7584211051)) (node (lf 3342661) (lf 990899680093896772) (lf 3342661) (lf 3342661))) (node (node (lf 31339370061861) (lf 1080949679992307736) (lf 31339370061861) (lf 31339370061861)) (node (lf 119311307530389) (lf 9298276005921082507318) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041812513980628) (lf 97866467393544) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 3375481) (lf 120953259130916) (lf 3375481) (lf 3375481)))))))
set_option maxRecDepth 524288 in
private def p33119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eca3c3c8050f0d1fa640988108f5b204c3d6476b90261daa3acc8130eb11f5640d87d48ddb206c37647bb90361eea3d8c81b0f611e5e40d87968ed3206c3b4475f90361d7a308c7e90c211fde3f487f68f831fa43e047bf8ff61efa3a9c7fb0ea51bd63fd86f48ea320343a8472390161c8a36dc80b0db51e8e40587a28d53208c35447db903a1aa23ecc8210d511f5e40f86a88fab206435446118ffa1842261c7d709851f4e3ea84c28e471f4c26147218fb6130a38fc7d90985062e390818a8e3b1c8c0c547158e3e062a376c71d0315003e376800e8dd31ba400746e58dca003a370c6e1001d1b6e36d800e8973069c25284b90f8e204c38a91f6a42f0ea41c142eb862e0baa177c31705dd0bc618b82f088c3129c230442f895210ba218c4a908610e9e25583a686e30cac1b8437586560dd21b7c32b06dd0f2e19683caa42b129425b44b3894a12ca25ac4a509690436256810ca3cb0cd48f251a98a2e46a28dac1ad236946b62e891aca2db07048b6517b862e45ea8c3c4ad230d0ed625883b4846f06fc11b423b837e08ea11cc1bf047111ae256846a87070ccc1c14601838218020f2c1bd03c907860de81e083cf06f40f3423d837e08f2145c1c105150a3e0e0828e87cf0cd41f343e1866a0f820efc1bd03bd0d6e198835a888f12bc2234445895e1112221c4af08850a4e0e08292851b0704146429183820a4211fc1bf047d0d76198835c86b30cc41ac435586620d521abc33106ad0f9619a83e4887f12bc21f4441895e1102239c4ad08e511be256846e88db12b42364471895a11c28ffc33123fd0f7e19a83dea3b306fc8ec51e789be479a8b5c4af22d5434e0e090d2a42704b4908c7c90e172014385520f83be07942888262a41b3f3433a8fc6a41703cc0855209833a1afa903c4d10bf11cee402873a8f6f1f3c3db4763900a1d8a902c58f0b6d480e28a8648a4031afc12e819ea3ff015428b835ca3fb0314060802aa3f7134c01081e29f233e441f78f7c87c70cd41f151f9817a45728fbc13b02b147d60a580b9033d47ce365848523d6069c8f8c7d102b21c6e3ba871a8977129425d51ef8b16162427051ed8f92200e4028802a3d712940d38485096d47a635686b30d250f8e2e880fd07c5479e269802103c91d163b98744a3cb03cc1f251e3895e113a1efc4ad095e0f7a8f0c5150a221afa8efc33501e60f8a8bbc6d122ed477619a83e2a3b702bc12a51d98a9601f411e51d78d86177433d51cda39a08a28eac26123a7165c2c984e0845306e40358228a3a34744875836321b147461b283612205473e1d58382a39b1f7437951cb8d661aac32751c98d8a19ea8e3c5c30b8e0bfa8e2c037238713bc19d473d89de14cc19381b900d600dc114873d06751df63e1877ca383190c8dfc413020e0c442fd51bd89f21a342fc51bb8d1e102e20585fa9d3f3a7c75783ef1d0946e626784d10cd9451628b9144a36f161418d826d015e094a8dac4a50d9a12e28d9c65f0d9e1afa8d8c331096212bc1ae51af80e2089a87dd1af09ea13c487d51af9fce13b47f451ad81fa0f9a156c319055946ae198804f01920d728d4c2b12289469e25791470056050c0cf474790361d1a0abc4a50972055c8d2c7c72347204c38a465f8cc2197c27051a18a86166a0f1c1bd03c545160de9144a33b1b5c1708322a337161413585aea30f199c1ea846e8f9b1f3c3e6517b8cba050417751778b121afa8b8c4ad0cd61afa869c5d101fa0a3a866c0bd0fc306cc07146f18986461c2ad46e38e4e20343784555a19e39dc7eb8209233645dc86584e3233a13ec8688531038a1ca437187e1219a45c42aa50cda33a13ec868917b21a619d41c890cca33f00ec0b68102a33b464c73b46518cca1afa326c6510d5a19328cdc0311fad46663688692a2ef45dc8cbc385217946568b98728a3270d9485e5191841207128c7c6750ab5463610181c4a317155c8c4c4c3230f1f7c40587d2a30b168c2ab51838a62155a8c0c5330aad45fe17c819ea2fb1de48b9c7fb0fc11cf68b9873ca2f713f48bcd0bd219e45de1b28e76a2eb188c09282c28f1b1e348b9c80b0eed45c62d19056a2df1e344058724a2db173c3358290a2d7188c0928442a2d3069c0c584b70e3a206c3e251678f1a202c37951658226181c09891638c6a458638787cf1011457e2098106a2bb163c132515b8632044430482af0c6a15763af881b0ffd0436331846e820f043400a81068ab3157425e8558a2b3454c08151578a62156a8a9c0ef01da067a8a0c4b10b320ed239cc1c12281001e003800322a51bbe37787388f071f0c3c151558d5216bc40c881b0fd51e06405878c8dbb1b743c047dd90161cf23d3c0a90046040a373c6e70f4d1b7e36f87dca2a714c41b9478f8f1e1fec3d251518ab6453e3c6880b0fbd1e4e2ad85570d8a16ba399c80d0e651bae3758792a29b10441a0473190161cc21a0c32f06811d063fd8740a29703cc1ff810aa2931f2c380c7f10e01451e08f812300550476090811d0055451602a81e4a2871da440d880e8c0303c414745fb8c0213242fd4f079e0e035473c514181e2171c147513f837a008426981e69d1b0d7c1b28e8c838b06d40e2513d837a134414481e6a2770134028819ea2731ac4355814d08dd44de01d810aa26b44d401780311d6d44d66fb80351bbd) (ReplayFast.packedGroup 6 0x2eaa037c581090e2f9c136826f034e20843e391a30bc61f24385806f06022c2c5b3891b05920b7c517891916ed246e0d388210f8e468c3e487af090e0c8c355891b172617940ac83f3026a04f45d083c1257644e25f3c69f0b3e473a48dc6ad0d5e4af45bb86ab034e20843e28797123619645d0814d09264ab4238925b1711246e18c88e711c6121c0d388210f8e1fa495491a3026e1f1436384a5239e204c3ea854f0c1a183c3908b9b02be0c640418085001e04643768135027a2e8424983cf08dd01be13781a710421f1c8d187c90e161b1c24384b9165e01bc16482df14b22f9c48cc11102be0354094406f8d8e121c25c826f165e069c41087c72346178c03783228caf4ab41df45e3830203440ad406f8d8e121c25c826d177e1ab435792bd17ce246448d81a710421f1c3f492a90f961fbc8d187c50f2e1f243c392a30d3e195c32c8c11251e19fc2d485e50bc6301c9568c03074a49e4037808302b54ab624986af0d5603241bc8265076a11ac0e981d1255949e61d383a50a0e49e41ba528f8cb230441368bbf0b464a3a95dc38708e54a3e95d83bf01920de494752a3890e069c41087c70fd24aa43e5870123461f243c387c50d8e12e48e791c91026168c2cf854f0bca4a8a95ec1cf04ca066c16252a39232246c0d384a506321f5430687230eee4a8c95dc0d502bd4a8e48d81a701ae47141b54581a5462bcc4c18581154d4ae639d8212a56b145c02a835a8b0306b43638301159a160425d52ad879e0d6a953c27d04fe2b0c0e782c0a48704fc11345818cb606b436387c50ed21604548927315724ad40d687cb0e02490a2c0c6c70b020c8c952c2df14022b0c3c9c111254d16063e587010f8a1da43a3865b035a224c44786c70d5e0c7c9508ab90b62036495686f30b024a943c945818f961fbc3e387e90b5a19e42bf85810bb2178c39147938de61f743e587ef0f8a1da432d83170d8e12942a8854f0f26089c14382eca56f0c0456652b5816216c42cc8ad2a55b1f2c38087c50ed2036c06c802f011a4a9609f806b05e11e4e37986f70e461f942c087930a0a1f52951d2a52545486e064921aa553176432a91c8a547069c24388210f8e468c3e58701255226c49518b0aa5531b1c24384b925524ab2959c52923354ac637c877ea553069c41087cb0e021f1c8d184870d8e12e41808b2f2547018c95152a5890e1b1c25c92a5255226c419192af85920b7c517926516ed4aa695492ad86022722954c6c725514aae2cc83bea5530c8c18082c905be29649328be6a54f0b3493152a5863e087a951c0db03020562950c585253f1f3c94ec1c704394a6e8e19214a513069c94491eaa533106c1a0529781e2042294ac7c50975469e04c91a6828b050c0a2802aa527044409852918d4610c2947c36906860ed215dc2bb051d4a360e382c4a43314a40319218a51712ec944d21102654a1e2ad92858df21f9a941c13505e14a0630d86bea4ff161c1d2527d8b961afa93dc58704a549e6375871ea4ef152411f52758d8e4852939c7cb0fde1c043e2874704de02bc2c2919b0f9e07f406d52718276196c178526f8a8208e2308c4fd0681130e30884c28f131e243e5526d8fae49ae3d98430a4d3018406d45b1815606042d85241828e4902913d2270b59499e2a6839ea4cb0444931c1ad00c2498625d92110261497e35586af08e211bc8ec83d723fa098a92ec0a3020205d28e7c6cd239e46d292dc36d0749491e12f82650b2608f237fc70b0dfd0376030924701b949663a386faa4af02dc1d352558cd611ca09bc13702b1494e2b684e0a4a30d14927c60f023610c240bc70b02591c6e38d8816a49b0884124524b8ede1f3490a524981b6491e38087cb097549160898130a487018c06d524186f211c291fd1950ab548f61bc923b829a19ac23845b185e2088413145ab8b621a642d55239834e485291bc0bd04c548d61b6839ea46715d4918c5f50d2548be05e921ca45b160c1a283a6a4571b6c3bb5229a3461c22913d221097548961a28368a4474854910c7cd0fe51fd63fa80daa43f1e5c37d521d8b1e098a90dc59904c5486606d87f50b5d483e373877aa3eb196423051dba42a473e33e91c38fd21f1a8d7c1fd1f91463e05780daa31b103408351778dda1f128b4c1b106451f660c587d88feb1c143fa515b8162036a411cfbd09e63f32410c6c7090e485240fc58f04c11dc63b887d0903b03f440dc5d105212066008801d0215204e33d84ed0cf9204619991ce901b12948b4480b837a483a402c1a702ad12de36584b68ffb13b48c747fb85aa456a3f8c4ad23e9198633091768f9f0c6c8ed47c3864e470a3cfc539235d1dd6275918c84a70c6c12942278372089a1bbc32b06ed0abe18c82ae839b06dc0e641cb836e072a12ac31b04a90dce195837285570c6415542a986320aa2176c31705d90cee193833a86a30ca41a843c9865a0f221e6c32d0799118e2538462874b12ac1d2471d8eea1c723b8c7750ee11d9e3ba87668e9b1dd43a647118eea1c42382c7750e09062e3e7818a8e331f3c38c478b8f9e1e7a381c7cf0e051dce3e7878a8e1f1f3c387400f8ee6003a3aac7730ea91cbe3b9872e8df31dcc37c46e98f861ba237bc7c30ded1ea63e187a88fdf1fc43f7479d8fe21e723c4c7f10f111ebe40287ae8eb720143ad47b3900a)) (q (ReplayFast.packedGroup 6 0x1b1c60352ff8356018494552fd817202ec01552fb82764be632d82eea5ef188416352f58d8e11e490a52f3835a12ea978c1b325df0b9497252ed8606491a975c76b0fb51c863978720a0eb41d41b09068a5d3121c5a052e7840a3f2233fd1c30cfd4b9636b8322a5c74b8c9728fdb0402416a972c20f04123eea971ce4b1cf6080c70e52e18f921f2c40187ef0c6a1a8c2d452df89764b5c96ec7670fa14b6e1fe8446a5b3120423f8c3c82af069c09e847b02ad03ee16a80faa5af0b540888609055d4b565158ba516e614943fd52d3a5a22e8c23d8aa8a5a311e42438aa0a59f14945aa52cd824a111a965c47914054b2632c8892a58f06ac09852c58c0e18c2961c34522054ade088811316dd03ee08892b681ef03ec07b819ea5832cb45a99271151d4afe2948368a57b0f3c21f52b78d9649860d59260a527018494942bba27a0aea957c49f24ba050c015438182360e02956c16922a54aa603b92a78a8208ea143c5c70bf9076e06281db04c90a1614382850dca1b9c1e55249835a49228bbc3cf0885034e252811322ee12ea068c13b062e0694069815501a2035438ac7150e1604a2069c7170e261c2c37680d3025148a6914814905154a9627c85f8a54701140e647a18b321e82950c061026148a6869922905194a462a4823ca51f05640bf8128a4d7068c0ac526584da2ae292fc13124b71c3c3b2422585323972037c22500dd48a62e7846e98230e944e9c79d0f95050e0a180ff02e908961128c1113ca274c18189c9245225a2921c27f22f5490613f82eea453196c2f286c513c2472624181ab180d30461818c10978f046c5e34c11844a3044362830d2391476e078828aa39f04942224c1198ae1b1c60851c9974e2e4c5c085e50906196c33d91c3236946de1368b66a27309bc5854c1198ae306c61f81ad0cb6120c2f28c07a42a300e8e1867a978f12a418b860f04fe252615689458ece1aa248dc0b1015e2f1a382c7970f624a441d34225844a1c12449c6c723b51c1618689b0844b224c1128705128a11e448d411982320f3c359846e928f0cd4199846c92371b141868ba1255e2c2c24f814724ba239447481ad05ce251c48d8b6724e612ea48dd1fd1235251e0a3849f01fe0f5c0ba838b08d9246e256819f023a0adc2f186b504c91c16112830d0e0a2e9a3d0c0c904c91c161918303061a1b140d684790e091d362e384248e0b1aac24f88e911ca2e840a3891b2482497492f87a10f2e2e245b387050e9a1fac058858304da4a843e780db0b5e07f45854225844a25161868ba6844b1b1424f8945128e0b24186926516ee0b7c585826f0449251e1868a2e928b46d43e387e90f8a1e5c3b481ad094a1b1424f8323061a0c0c35686af1702196c33d891b174205048bd829704fe41645bb826d0b0216c45b3491b91ca23a4355849f028e4904238925d24be2e241b68b67016249fa449c30d1755204e098818501b50e0630782ac82330f3c23684430702451a037c06f15de01bc4f0806f0232224a2f1c381029611c2153c01d0205046608c82a6885717947d142a7834a30ec244842b054d130e9148154845b49ac3cd42259cae018c0308a188233046423a8481189e246c08c8481189e11d43628c170cb60efc0d28c17027608944a5894706f208b45ed80af0b0a48645a684c3034a0c8c16482df14e62fdc030811101b61bfc09444c3982e0c5c35686ab063e11c4235819502920f541e78291188e0b0c2548bf70236183c3ec422d86f2486c064859904ca0ed402a851706b60f3c235846d0cd2052c116823c844b252c4a3826d09862f6c5d38bf7045a30a40588812823310ac60b85e3077e305c32d8ba7129225144a589470d8a06941128c4f06f2300c6a0822d17b602bc2c2921902322d345fb82df06461ab4355847108d606540a483d505220b0a116c3790962486c0648599045a090c1208265076a0e7c02a8517067e0d6c01591470292067a601c13b034a130c5fb827f17ce0bba112c13b0cb606941128c0317b5178e0d28493189e08945ed8c07077d08962f18224980f196c09d8c03a43608841788be78ede1c640ac45e3894e196c4a489450d8a06942618bf704fe45ec3b787690e32203c2f1867d0b3e0462261c26f04da2d342618bda902712ac18b827f05de1dbc0c5811114e5046632d813b062e1b140d2827f05de1dbc3b4876b0e32062c40787db026e056c08c92a90cfa204c3068083010a003c2a7872089870b7c19186ad0d5e4af2230c71b02b510ae1808ba6854f30ec60b85e50276196c0ac871b2391089609d8949128a069425381590b0a02bc32d83170d8a1c4c38c87470ed21eec37687d5102a46dc3e782ef08c20a9c28592a91026089421584c2912701bc62b488f8dfe035a3e9c70b0e291d0601d80a88973121c25c4657845a098a2c0c3170ed21bb4177810f0aa309f4161406f8b0201bc55392b713062bcc136826f15221b1c2a8848308f22b7457492a51572195c19145518cb60c5c1378a91035a09b4449888f0d8e129490a8be7239e1f143e387d50aa2153c3b487e92552300c16f8ac304fe183417687d30e82490c1774c038c062ae4449888f06464a9c35782ef05da4af409f822715861d0430687d280df1b1c24384b900de272418089b0923748f41df4919822204b2037c6c7090e12e40378c1b0602) (ReplayFast.packedGroup 6 0x1be42f380691ba205c48c68dc680d312b42588459090219d46d68dd7071e14fc1c18cc100d20232005c00b0dc336f46e38ceb091b0ffc9d3400b9bb613cc19d877b0fee1ddc3d185bb079233ac0058dd118c612342f386270dc1318e35886bb05921924370cdc7081a478a246cdd119d6376c37086b10d7612b42468c33081a17743238c4e891b044c0d586c70147484c90a400b9bb613cc19d87770f4616ec1e58ceb01d2039400586e10792044c3bd87f70efe1be463186b109461aec25684b1091a30cc6108dc70356478c31386490bce0b24243812d020e042438380a31b3512366ed83c108ea0cdc20e8c9109e60cec3bb87a30b760f2c07286e10792044c3bd87c1275a4e7c339848c9b371bb466080b1010d123667586e1095e12c49dc848d02a20d846cd8102a77306ac9dbc12d0e161f2425d539f8fee13cc257939f0bcd4ec63c687c2816b0fbc05a8cea87c319d461b43df87c20f7c1a0c01509920d029d0c4fd081e4c426cdd3b11b354c7620393a69adb12b456f8c3708f630f26afc4ad0962351603e854b070534be34784a094a3171c14846e18dc2371c975840d19d528e600d80a88db712bc22640b5a74e36f2059c0b3016a1b6a3fcc8030c691b865288a390ff2374453a84ad14de11dc53293b50dc129463fc8a391ba212b44fd8193033205d40538a309473374425687f913f60c3452846e19ba21fe46ed8ceb0dc219d46eb8d0f0532357c25689fb1ada2944183824323b60ac451c4a51895a28a423c8a2a947334bc35e819d1a42099c51c847914a228ea51cc4ad147229461268d448dc333ac6e884ad0ff227ec0b68cc11bb6054452884b114de21ac4368a5f14ea11dc53280ff1a1e0a6401a8d5f274236f41e384591b5a4edc14884d109ae0e0c034801b00fa46c46978d9b263a0d3c37053b79ba21fe425689fb060e28c23fcc7f919d54ece257862727654e8625784ad27414c9e25784ad09620d541ab84cf00360e0a3fcc30f0ff237444f6932708f628aa993c4ad1451206e01c93268ff3343c3fc8d5f0626374425682991bb6206c51584771451206e18993b514491fe60b68cc1061619bc6e886b10d7603c4148881b0b72171c6de8ddb07da343c27a8035276e189c32385e70ff21df419d8d85007e104408453b7895e4eca9dac4131b8d4ec600883569adb4ec46ed93ad1ad927ee4fd93b514da121c53753b588f6120453a53b388a6371a9d8cd6d1ba212b49d993b11a1e0a546758d5f0b8e03c41488307145628a423c8a30a7670c449d8cceb22be371a93dc0b724f54ebe2b783bea75b0a6c68752eb895e11346e3522181c60efa535c56f0b6d29a691085ae8deb0224370c6f50dc1299e32e92eb2485294635e86b1095e29442db8573144d29462578a6714d21b345138301061a0c3c52889f9097229aa9d5c0cd077d1bbe25784ad0962371c644851d0a460d941b18d7d1b2a47fc1ab83551a3e010c00d801d099e13440db838307ce369c6db839107260e541958dc31b9632e422c8531005e01b41ba87950dd61bbc007871f254603ac2dd82a319c6356439c8dcca73b4e7466053a9849a072a9d3c4af095a4e8a9d2c5c507bd4e8e07983e0a7430cd48d6539f8c4e114a9cec36518cd2b5e56f847915ad4e6e298935589de4d529ccd1ed24294e5e0de8216a72b129424185db096e4b2e8f6863093f727ec96589fca7271b5432746518da219429c8c2b1227a0a3a9c7c04b039525263048948a71b1dac177538b9bfe0a646fb538985e60ac414553878a7201ac1ba87950e8a1be43978227011209a40e253858cc611aa9c1c4d103c94e0611d84cf03c54dfe1078fcca6fb0e849b9537b80da02229bcc45526ee1b5435f537788aa185c226537585e60a429b9c06d0a620dca9b8c53304514dbe15881e4a5471424951536d85620a3a9b5c62325994546036853122a20dca9b4c035006237a239ac7530e694d9e907833aa6cb07ac0e247338e661c9a9b1c03909ee0cea9b0c64323754d7e07585bf07954d7627c85fea6b714cc2ad53598c8617ea609cc13183211ec56753578e62072a9aac33b22fa155a9a9c3ef06754c9e99381c4a6a3008c1455327a64e1cb29a7c5330ff94d36036845906e94d2e8ca8556a2af023424091568de71bcc3c08372a6931d0c37b931c8dbf17148ee452d8dbe14b29a3c0eb0db54d1608992c526874584096534189ae17e299fc011003a042299ec28d0516134499dc01d03cd4ce60358088a66f133c0f353358a9601f411f53338a661c8a998c53906e54cbe25580b703154cb628b805503cd4cae3138454a64b01b4992532980da0232993c77d06754c9639686f701194c8e1cd85b6a64313948c2531f8b8e0a3298ec06b01194c6e20c816f020d4c6637a8728a53300fc94c53178e4e1b7c394917309d6168c2ab84bf0a594c5621991dea62703cc084529989fa4a62988c03f068147962e291e49f6b0c5c32d87d49f673ecc1af8fb487bb13441ac83dca61f06fc0de826087bb0f74223530d8daa16da93ec5cf24f90aae304827f059e0aaa985c65b0cf9195e01591fd0cad074e1318265045e074c270527f816e49fa984c6ad0d7216da983c4790cb24c1636381a718062082608c1ad0162304425d469981621ed43d8879d0f8a0e9c34c92f2a6070534335846ea6031b3c2f8864a980f))) (q (q (ReplayFast.packedGroup 6 0x341c0058d5f19e61b84685808d01ca33f2046c53300d6139419380370d76345c683848d1a060fac8e2873d0eee1dfc3bc82e90f461be48b98c63011a156c67c848126bd1b864958d068d770c9c1f8934f22fa4712338c5e11881105e005800f19de4c9c6cf835f1b9603946c440b5801e02d40058417264e34ea20bc38506be34e21efc29f0eb61db208bcc5308f6316205ac00f0712002c3ba872922e613ac0078d5f022e333405a8cee822f357c04082490d7a1ac42db800b0eea1ca48b984eb070e045c1ef8416822f357c04082490eea1ca48b9872d0efa00d427583e91abe0cec08b84111b960f7e25685a3230a15645d28b9f0a6611e469541179b12349405ac5332309003e005800f016a1c8c2758035072e1b843ba811707be105e36d8dca87bf002c0da84eb006a1dd408b86bb0ce1045e396877d07be105c20c840d022d1b8600783970dde352235dc53100da0f7c35d83e9082e1064370493d81e2040a3bac0350ee924ae20686da8fb30cec3d5d2b101191c8e00786ef072e344a377c6b10d7a15342db80810dd706740c984b124411b8619587250e5a1df419d8d791b1a0d3c2dd87228d7712b439687290dee45cc046855b02a21ade33784a08ce31b6c6d345b98a1201140fe81ca8a5f13ac8c8450589d60712251c171095a106469743e18a8208f21efc403274d045e6be8dcd26a636da05ac0b5001d039e2ce83be816b002c635839106ca3362007c00b001e02d46738cdf01ce3364074c36518d5039e678800b19c6139c0738ce10b760fb408b8cdb0a0e03a208bc4af09620d5428080e9801a0e4c2988cee81cf12bc25683fb07bd02d600780e7016a03a41f080e5263a002c35886bb0c8e128c2568c611b9a36dc22c893d0a5e045a1f0c0e7001e02d4074931d001614141f08dcd09ce36dc2dd83e900161474006852f8a620e4c6e543e19b9a1adc35884ad1b6e0fb422c83930d260f846e545058c4e10448f140e99b4e039620886da816b039c007800b01d2123405a832709d200dc07285051b4636d41f585bb06761ddc2978723036a3402297c4af096214242838d1d23fe3642282c00b09d214bc1b285048a5f00dc1f5934d0f1a0cea282c48d19090396073800f01d202d4005848d01ca0d9464240e581ce003c07480b50016039467545038fa604aa072c4c1001e039c07480b507d600dc00584e906761ddc3d184590796039403687450a7214c43bf86f90a5e0d9463b8c73192a140c1798243002608f2281c10302a2023222ec0b1249102d605a8d74801b1164195934d0f221bac373871f001a0f2a1a7c4af0962142428381b79a3647fc6b8411787da11642dd84e706564d343c886eb0fee1b9c38f85e707920f2c28185050a0e19c4339811724d902d66c6848d1af20fb400586b10d760d3c32480b51ae20d8c63e40b5891a35e422c806d095e12b425891ff06aa0d5c68d84d10022010c00e81b718fa00bc0fe80b51aa20a44300810305c60c1c58240b586561d1407580b481d303a46be445b88ba116c3ec40e98d76003c358864701ce002c07485b9191207f437745b98016124429fc3631911124625784b11a3e47fc6ca40e99b9a00dc27484ad07e20cec3bd87f701d2107461a8c3b08f211ec2f38c4315ba16e42de85bb06161b946ab40e9895e12b419a91ad1a0e0a646ac40e781ce002c0748d8106ca32321a7c4af08a503a62088dc2801f14fc00586e11922003c073c6db1b85003e00780e707d61b6c6be40e7a74a12bc2268db6801f02041cf8cc100da4e9400784591af213a401b833b0efe1be404681510902349a043c5410af5003e660806d274a003c6bc84e9006e0cec3bf86f91a7a0232007c081073e330404384ad095e30bc49584b1184213e4036832b0d1a33f42ff803509a2171c6a8874501d61eac0078043069e46c46b84087896212b46108c3301020e7c27c854d198201b42ea84a309d200dc19d87770efe1dec3c087a30df21f049a68745098214dc1e580e701d234f424880870cde1b1c05881ad0cf217fc40a85c718be062a69ec4ad186602041cf8151090e349e3468d6c999f1b349134cc19982333a687c68d0bfd333e6678db099d70d946414ccf89f21a3468085ff0bf6171c6aa82951ad2190c6d34cc18102499a648c4fd26211b8636d8ce28a7f002c1f4853f19ce337c3708cef1922101466c84e9006e0cec3bf872f199e1dd46654c9199ce02040c9819902ea338422c8c91199613ac01a8243199a4e1c6674c91895a2e74968868d17451d1622c935e8dc301b41f4800b09ca14c43a28ce1080a336401b833b0eee1dfc3bc87810df245cc37083748e8b14c4005934d0f021f7c29884e5230a333a29fc4131b86002c1f4841b0812104c29f8d271b4e14e46488d7908b24d343ca87910e8a1b9c9af8d5118c60ba41144c918a7213a401b833b0eee1dfc3c0872f269a340c3ba8d3c98c7171c372c0f105211b8603691568a7f102420d83e9001614fc67e8d0b1a0634042748037067611643bb87a326be33e42e380f126e914fe209841b07d2002c27580351afa0cec3bf872f038a080c69f400ba5d6002c9da8cea871f171c9ba400b801636146e386db082233aa05ac6e70dc9002e6ed800b07d202d2005c00b0072343a034d1ed0c69002e9d98ceb1bb61b842dd800b09e60cec3bd87f70efe) (ReplayFast.packedGroup 6 0x166435e84391a4e006c062917e99b73e046858fa684ef1784150406f80de09dc10f86af16124aa44d7826925562d9246fcbc71731147e36185dd0c6109ee5d586cb059228b40d5916517323554173427780de0c74164827703d20b7c1728219145a09ec5d5429d8d960a0e0d584ba84f72dd40e392d70ebe1ffc3b087590eca1c3c26384c51b4626bc13d91e50e9e4e747c49137098a4e7430488df04b23f742ea84fd053a18cc141851d016a3eca13bc31d04ee2eac28f91e5161214ac66d8e288a3f2eac584851f135d28e60088a388a3f14ac0318e2884ef2c2418e84c505c22dd4516827716ca07840e48fb1041e385213bcb751612237c264824b2556033405e8277263a147c3a74dc3841e3fe228fc0651c5638a470d81f70a3e0a0c70a80b51b86385a7eec39509fd01be0378fdca6a74a4c16d93749fbb087c7ee86af25520efc1d793271f124d4c2d18e28a74b4e94135826f133d1e9e01d87a6a77b28741358a04a777044493053b592b226b40d59226a73f09b40308a1ca48f014c8bfd24722fe097a692cd2706aa006c0628d25248e0be412f406f80de4e7a9d6c1cb270f1cd4138406f85ca0b7c18e82c9098a08640e3939d275a168c7148fef06c23f949c385a30b4a01bc1df859926be1fec9ba53ad898a08649ce8f88a73f0c749cf85a31c524eb48f28cdb99b60e547f253b3856e079266dc0df098e131435e83611fde3fe41d7939d06aa166c8e2843922fe336a9d6d39f0b4638a49759326a74b261c1368af8a5d70184975539f898e13148008e2b041e3e2429283af273a0d541ac8b0b1ff6166c224801b018a4bb40838f38a46348c4580539d875e4e5602a8358a70f0e548f24f89a0023e24715537592b24da61368a1ca6bf2d5c13689a0a6a7082c0308986a44b38947f083611fd51e161a2922508621ec43c24fdd9fba168c7ed47898f1212ea2d4c6c90b514d3617c823ca6671b2c913532f9e4a0354759532792b209bc502531d8d7a0a3c14682f501ea067a98bc1a7244d4c561a28430a61f0c1414852eb80ca261a89cd13913614b9e096817f02a94b662958b08a59b05b408352c98d7a05b48ac406fa526166403751e5a3ca4ac60cd80e2a1bb0d8c1b290dca55306cc19150c3a1860d9473e52a38a4a4a4e8db89b080df26c45178b77171201bc08884ab06220c1455380d117014a2e5b4826d136501be0378baea4db2e542ee8b928f4f05b43d35267804602a292ec49d0d25384670883651f0548ce05f80e2a44f01a425d52218dee4dea8ffc26f12dd479626384c52322038c67980bd0b35478e3218454811f182431a408b811e000c04551cfa3da12ea8e4c1af013e038a2d4c6090b5218d440187eca38b02f412f51b18f961fbc2d451ad84b2166a6ebcdd7161146460c6819701c546160899260a2af166469351378772166a7f8c3af1a4d3e261b18ff09bb70ee4125859a9b87131c2628dc29baf14945854dd1835e038a1a7c2b1069e4dba6e5c7d51b8f1ffc3184dc384b2078c6dec01b0475195e987865683a7474c0e94db783564a2a069c1ab01a503760d480dc9023150c4084db58d864e526d8c203262d36b623c92c88577014415d4da78d8e47226d1c1a9252510ae244842a99fb03e467e4d9f806a07126cdc0370675365618d932e9b2311ec96c4d89893e49726c2c49d246512de25284b69af31b641914d1d82423472430c62310c114be018852e9aeb07f49514d7180724da26b6c3ff262920860d388208f3f0c9c8e241b983721e7a122c2452551348620491e48f071e0c6904d6984d222626afc5a31611355e97181ff041a38a2113c06b0a66089a085d1530215355631191ce9a7f125c69f4d518c120ab26a4d21513a60e9a69fc3cf1a7b051c2374d3b80ca0b449634d398d721ad42e991ee9a57199c6954d2f80a60d5a695c14707b2126c23743dd803a047c1ee4d278a1e0d62692c6b9095e048c2228d1f809e067a68ec1d50589346e105821125cd344e0d780bb033d342e1f88fa09a0f3d8414c8f889a073d9414c8fa69a03437c14c909a99fb066467cd27d052133ce25880bf033d33be0de83310a2e197a430d2cd024a0ff4222485f90be21842704ceb8f7e1e92673c4851f31338613f829e99bf164427046e38162160c1d340e7a6e614c41d080e70aad019e01a820101aa0714371806699b701dc11e4cd98d5e1ad43494ccd8d9e191a660c13b0d9632e60d3847b194747c490a4c9d9602017c4d34c91834e056263fc1ad25e9056e0d3815a95bb1b2c962441795ba105c63bc00f1971105e1ca8add082e06da639c16d00ee09043a04c6f900618c2635c26f01b531862e3936c95bb12bc56e80e898bf171c2fc4ad795ae2b62610c6cb02ad1e0e0db8783001e0e54651400d8a6200323c1c35f1a351b6e3c1872c836f1b6c6108365092206dc20880e8836f12bc25881b698a705b461dc0f102151b6e36d849081cb142428380e5184130d639681c4869f007414740e58a0e142424880e506ca0d3a072c0e501d130be1f4844c984312bc2588c7f23fe31ba56ec413089924ae2568b05160e11ec53e472382da44da377d39d19591aee158828c81d3002c0078c9d01d20e5466c448d8a0e1bc220bc35f1af9045e0b88106816b06e42729332811b045c57a400f801e0e2404680b51995023620b80b5001e)) (q (ReplayFast.packedGroup 6 0x3a6e74d91e527bd500e2ee8ba8a8031abc35c82e50c914ffe4d6826d16c54ff604c8b76a7f738a414c8e68a3cb000410f82e51d36153416482df0432071c8f289b1174e2ddc0308098a3cb15f472389a116e606a478b4e9b80021ee60d9839b23c908b611683a68f6b06ac74d479d820e4f02388c111068a183c21887b50f721e74388922d02f604c29dac113276920160bf8804a7f33f941008e86a7ef04446a853f38d964d5a9dac345271f181c218535783564b7a98cc6cd09753cc636684b29a07340c79b4d079a0e3cc2261c1a3098604b2964c185074d3a368e88e8c9c8f14947234fdf86ca0d8c7ef52a380720cea92fd153024d46c601d92c8a1ff026c08e4f178a4a3a6a773c60905aa18d274dc6cd236212ea71cc7ff25891f4e3e9812c8eab1abc95443ab81f2067a0dcd16102610266088806f8d9a4982000c755000213341d580988003133400081b900de43326edc455079e114a3aac4cd043e02620dcc4c7098a133489b8000821710a4229406f80de026400084c7098a376c10c81e9098e131489b838b098a4e7427182590216168c3aa8031038a1c943ee81b920660d841ca902e837306e487e8361072a438a3aace451d3206e43ee8725038a00e41ca8e8682170e2c271810b1d263ac41af83951d11042e01881c50e4a1f743aa81b902151d5688b836321fd010e365813122c218c2000c06f0132000402143ab945a0b2416f82e516ea2eac6928ba48087010c4d78a2d0352018410c821f038e0b2416f82e516ea2eac96b811124bd072e09282c480cf103408b404383d2131c27184c5043e086416f82e5038e072c2d285a30eaa1c9439487dd0f021d4c71c8e9b0b36079c9af92930742010c9b985a30b4a138c1d587fb00ce3a6274dc24b04b209c411380d51c8938e60e384c51be24e7478a83611e2238e42cc938e9c73131c262859b0496096471c41cb8432071c10f82e505be072c7588f2301aa25644d089b11c8f1b243fd41cb843e0b9427181cb254538e6773838503723c62447d3570e491d560e28d9f006237c20e5c599049607a410c81c704b2074469381cb0eaa042c71c4755806a071439287dd11be03547588e9306be06e474483851d35072e7918df306c63c5a000c09900de4c6404081e909c628b44d781a900c200045b280af043e28b403081a905920b7c5ba8111111e04c2000c9af010215f4125859904e62e1c3a787550ea202c43ee87310fce1c9c06b81c50df600043cb83a7074a0d1c0dc81cb230638e672382591c714da613f89a2a6334c642d185a52556087c10c82c905be0b940e3935f252618243fd936927694fc6304811122fd4e3e9cf935f25261fec4ac5319a556087c16482df05ca4d7c94986090d921494758939f2769443675890f706c244328a4c1ad0976452406b50418a1a4e3a04cd3df0132410213cc279039545be16482e116ea28b40888d3b24c21c1c34b91058ebe0aba820c1b323c9385e07c8e16a06b1d4439381c491bf00d40ad9338811700d4045815ba63207120abcea921da0d84882410ba06a0d8c8204099a7be01bc0ad8201040602640ab80bd0d5e06cc18886b50d7a026c6c2810a81334f7c04c8157898e131489b409982ae2e949ef806f02b607fc5d686c701322a9410081eb04064fc204cc1b30996131c262857d0606024404c816516fe45bc32d859b19e604748a388df16e94e2e9c58e1282af1abc0ab831102b609ac037820103fe1ad46c293f3152a2d8c5ae86cd25124ef29f9c1570d6a1abc6c293df013606cc188806f02b6080410186bd017a042e0858e0e82af13149ef84c7226e01bc9ef815b013e08040f5820301021ad49f9839907164fc49fa8ba917461b340ab53f1862a1ad41cc838b27e24fd45ce84811d594fd67d98470a7e701bc9ef815b013e0c5410081eb04062a8c55493f18d5e06cc95484c50d6a0e641c593f127ce11c49688e34a7e305349688eaca2df06cc35792a9017a4f9c9764177a2de0dd20adc15b160d05760ae817702bd056e9ef80811612027c53e81a727e20c1457e813b27e62c2c918815b23461f1c25b52318d6a1abc23a848524614fce1828afd02761b342f78cd908ea20129f8c08114fa2c349f7c1a727c104ce31b88090e1e04be0998179025d4fb609d91f2a51f0694243882127c21f243e380d50e16468c94753eb82fe05629f4c44707820fca77ec2991df94f9e35a86bd0d5e1ae49d99200a7cb38447d253e3901e19e29f0c487104246940af53dfa5564e929eec6cb1b6d47fe8ff8a7ca74b4e9458489af04d22d929edc6c709714f661ac80c504bd455e9e4805522ad0fe622a845307f2111a9ebd3d705b60b3c4ae53d793820b344b453d585b6255a86acde71e120d9478050c380a2079239ad0c321a909e639a8278a7a70cf427f53d1903a0b1a9e7c1ab1b594f3643082e6a79712643494ed186c63b4217fc14d05fd4f2602a81e2a78f38540fb8e28a76701449d953c59ff2168c7fd51638c12458c6d153c38eb21d829e0c5e11f3d4efe755912b06ca43ba98ec5dd259612ea923c5dd258919c62ee86709d1b3a9c7468e82a3573a54759835f1d1545fe2ee86c303523f769a186309f6705340a383149f13014c21c835a9c2f0bd41484d258356044436593b69a17349468585990d7a0d748d5801b248d34962cc8d249a17) (q (ReplayFast.packedGroup 6 0x4f9e00086af25564aa416485970366342c17394770b1e4f9c5d2946917214f9e2cb86af255606cc68592a905ce115400082c927ce51de2c78b09140a2c1ca2f8b0b0a4a1b340d592270c0e2c0c6aa936b28eb0f4422a5473816208b2955c58f25554b6629292d8a8e3163c7988b08a8df28bc293946d9ff20804753546b837e06f48e24dc39b861b3435792a9059236daa31c58f0d5e518c95454698b1e28b435792a905922eac79885550d964a24a30546783561abc95482c9276d3cc60d980bd1e614f9e35792a905924f9c5178ba70d9a36dc6e1c2011b854f9e35781b32552165c2938ff903d640649f38f9b02c6041a798c201041e43348d88f368eb317142fe42778d92149c2f08633101220043e6870f0eb23cc45158277040204ba798d3191e6247ac0d5848313da0c4451846378622041a319c6370d2e18caa32c68f0bf5518e0d582c905c22dd408894231b6a1214a30cbad06222a92418c83510621382a2fc8991136474a89cd1391755355e6ab820b25c5032e065819ea8ab17743659454a8bb12642384c6f8f921784637545b8bca0fcaa2cc609011e09fc91387ff02f21d7c6a848518c122142a2bc5e10bba2d02a0bd417160d4c5e3659316a8ab514c2594e9b9d3629f2a29c7c90f8e200c3f486310d3a475aa28c9a704d22c023dcc7b91619513e1e08472a89b0d145cb544b80f208eaa24cd25152d511e2399445832a111aa21c1111a7551060d5943f8222508aa1ed1a3192150ee05b822d823608b2637c60918dd50e633d94378e360562a1ac65b05d94a6e94d930aa3cb17748f2422d868a183c11654338ec60ab232ac4530caa1152a17c3c126d5509e11d807901c5508671282031d4d507e0888db4a7d3080c0f58e36a463044c6dac6c724c10a861fd844680030a841de80008cab0f3c9b545db841e07d41008fb08aab06ac6da85db0d3a369a150c0010b3a163491882a127d226942aa942d136115564ac89ad035602dc417883309c61ad4357857d0c4e0b6c4268d250f8a1f1c4d087970fd20b7c93f83a7064615541a381b108aa25bc6c2865513654fa6000858f0542267a8c5cbb304fe2eea6e3c2db0d96503a426c6cb09750a8691880010b1a1abc2be82a1144612ac4268303062206c45108a3106464bbc16482df145e287c30486c30bba21467da8dc6909b00042c682a1283e02bc918859d14562134a168a2e909b27b4511857d0d721b2c60892f30f921f143e387af0f2e1fa41d38343068e0d14513918b10a2213427186b50d5e361432a8a30a317189c5128455090a17841f983c1087d195633f848723ae14c432a918a8543507c91893e905425082a12c75f28495086a168ba685430c6c000858d0d5e15f41508303062206c419182df0e130b6ca1342a185b6189c03081a9015e00042c684e30d6a1abc2be8b8511b2235409787070e1a1e5c380927f074e035c1a382a1175236145c7810708aa4f047cd84fd06be3df2150c2db025e1c3c40487090eb21b0c2ee813305424f3c31887750a62181439053e9a4621abc9f4831103620c8c97782c905be50a45d78b770d8e1e4a9f4d41f000248c40d480af0b1a1ad4357942b27d250bc6c29421154e0c14a18cb931702121409d91f1096950be5d7942d85ca087a9f4c06103521abc2be86b90d8e506c9798a9b154e1f243e2940105ca4bbc32787af0f2e17542f9818f089a0e9c54e834309064fa2a15c2db28531b2c97f5427975225263618b8516fa2dcc255865b04fe04444a454258ed20aa412682eca847484c25a4805890a06a416d86cb100a0354944541fa46200042c78a1d00c206a42c786af16c6507c54a81b106464bbc16482df16ce34945ab541fa83e506c16d8b6916ce50862f79400900b0b6c3658805276d507609282c6a4631abc91881b106460b2400083110b1e50749f187b9282e1b1c9758db6a83b0b241888a05130e2c3458386c725fd48c6000858f24624f8c74d942125d6068c16b80010b1e1ad43579417283604bc4d9870b1b0a1f24a0e89a6a84300042c793e31d360b5c134805f282e507e0d186b50d5e506c0978b690e1636143e48b5d283b121425a52318002163c502898715f24bac0d480af140a29f42c68aff0ad61ad4357857d160e506c58692311b0a12d408387c51c1a383c3cb8391074e0d7c701541b9042121c3e487c70e16468c095817f192150661008f36a82f26b41348b62a7c725641348a1ca64f2c2c4d8826916cd3a6e4b7826915291ee64d9826916d119fe36585dd0cfd000674d8001145916a66818d0706c64e2a000c00109f21ee4a0086af1d3615342be8a2f264e4aa416482df0b52287a993c7b91d36000427c9401145e1b244ac826d143a1664a068a1f0c12288c255854d14564c9c2ba8a30a64f15f42ee867f13da0c0c9f18a208cff121c33f88208f7300043dc8e9b264d5056088870b100604c4107808ea827017c07d5411974e0b545b94945928a35429f1c65b1f6a4f8aa07c1ab09761f1c8d193b71b6e05fc06a815494cf0c645334b1f8222044c58f540d85be073c10b540b85c21922a04c1ab0352265aa03c6cb16a150161078d02a7bf2db46928b8ea79f177436187090e1e1fa440491e58cf21a743184d0ba2ae342a261c13b09853a6e0008e9b0a9a1ad41c483970aea4fd45d28b9f279e2eb22d4c5250b51) (ReplayFast.packedGroup 6 0xb2413b86b903464b7c2ea85f9268a0c14a088125279a0cc428793c9058e070414884e1003a164469352df81661abc0af827b255247c4164929303461b24059857d280a4b7c9f5847526a63362a08cb5f04d62c0a9f5c1a3242a1f243e3870b23464fac0965405890e4f062ee939fa8a648529baca7d04d62a529afc1ab02b205fca1153538a9a3c5a96fcb0d04d62da213bc15f01661abc13d827725252f9e97d813b17cd4ade693936aa5272c1c1358b62a5171494319522d88aa4f0213dc2df255109de36692a9059209ec200827723e32d9c1358b0a84ef155413b879d961a0c4453e440183561e1424291eb02fe47c213dcb5d04d62c020afc59d01661ae49d2827b25de0b940c7840126be0b0c0af85c72801100605993751c8e4ffa0afc0b30d5e16749d2937502be4adc089827b25de06849ff82e50d9a12ec3e287970f921c2c0c780010d6a1af435c82c3058a07048f0879d0b2204ac9cf899f134a02dc916415f81661abc2ce93a504f64ffc0af82e525de06c496f818f0d721124325844326021024200928b090e3e6213dc0b326ea4a4c9ff827b26a54aae8c389aa84f702cc357859d274a4dd413d929327fe1b2416f92aa84f702cc94993ff26ea09ec9a9ccdf26bd09ee059827b02be0f44268859d09ae166c1d7936aa56f2d7c13689a884f702cc94986c90d5e16749d2937527fe337c9af82df04f64aae19181b125be4d4c0d5940f1352044c9db4cdf85aa34922dcc59519bd09ee05986af0b3a4e9400086b50d7a1ae416f81cb037a4aaa0afc0b30b3a4e949ba86b904f616e497782e50342063c0d893ff0d9a4b7c24291eb0f921f1c38591a31922057c09d92b702fe1e1409580d513460b349af828905854b7e54a826d12dd4ade059859d274a4dd413d85b927fe4bbc0d881a100024adc9af811125be0efc2ca859110614b7e136806127ce2a5295bc59d01664e942dc92ef0d5e0b940c780010d6a1af435c82c3058a0704955d1e10f3a16441df479d9062138413688bc8b7302cc949827b0d5e16749d286b927fe16e495b935f05be4aac191844f031e06c416185c70f394ade9ba81ab0d924b7a955c12505be0b0c2e8874f88aa45aa2dcc0b326ea4ffc0d5827b25261b243a785b9256e4aac9af45b981661abc2ce93a526ea000435c82df0646063c2dc474f81664a4c13d93ff0d9206ac3a7935f25bf0444955c2d5244f1824930474f816616749d280010d72049416f85b985864d4c949827b0aaa4a2c98780f10bfa17847bb427b96ba09b44d340b3849609ec0f480b32556033413a874f0e624bc42c78ba50b1e28b40d5858f17561b2c125940d16ea4b7c07d82d50c1216e49135295822602c41a28699074e10c43cb869725294f9e24293ad896a4846908812aa7573e742d18f9aa587044430481a324c317847ee50418d6a15f40c08135027a0e94514836d07b211ca46ac44911a9391e36688d9822206ac16693b691ab0f44140c443087e048c1ac422d866a0cc421f417b83820cd42e884e0816709ec0f485930b2e1664000857d0d7250340bd8a2b170a2dcc7f784ab0632044405992f125de0b944d681a1031e06c403080b124c22a8c140822d172d0a0622383d9173a04f428140b394562dcc08888d511b2092c5d394110a4a1b24723808f10121ffc38787730f161d7c6d18d5104e21d3c398904105020e9c1b4805d016505ee13d858f0b3205ec97883be868f0b344d0417b8d5e09ec2c785970b3205ec1aa8453068e288c5178a270a4a4b0a1a3c453281a4adc1a391d1a5520efa1a3c6cd0592498c037935723a20e54866417b8b1e165c00086cd04f6503435781e90b26166412586b50afa1ae49f382c92756288c5178a1f0a4a1824047922710121ffc0bd8179035a1e2c3af83a7055e0d241a393aca7cf0c8c9cb818f24c2111c222833508aa0f4427053ab83561b3425d87c91006503416493ab26ae51ac9f38111276d4f9e4608b7709c214941ee86330baa17842ee8b6d16f20f44182828b0ba54d5e4d88d251341117e25286b50afa288c50f8959144e0c6408d8609035a02c425d8c110f921f141b687b30faa1bb4217845f026a0f0494ec473145149861ac81d10429484e94e9356a363213c42984e0a207239447484e0918f231c46484e09fdf235c46d84e09197232c46684e09e6350149c54dc38b8e19223fcc607022606ac25d92610f92083c3fc4d0b83562134a0a87c88f0b06ac90991ea8e233fbc1b08fe484f7165c35792ab0366342c95482c928d6163c2cc827b05c2370c3888a2d170e2c245d2947116ea06ac08881312842498438384490d2e1ec498a8b988e2300042cc86af0d723cc4294871110a6288c50f91d30bd6191c2248a27068a183c08d8fef04021e12388c59900ca508422492b700de2e145cb871116e53cc62cc86af0d7228145838aff28be2bec0d585eb2632191c3e484490f6649445814dc384f64aac2c78dc3145a2e945c8947128c5370e95586af255209ec1708dc30a52440c79892aaa20702f40d990cd2362383a6e1ca05160e2bec366811128cd09ee2cb86af255606cc685946b2552163c00082e727ce51a42298dc3174a2eaca3892d904f5370e00092ab28d6165c35781b31a164aa417393e728d2114c164947728de14a422985991b86440ca268b84a8d34dac19a83d123a5))))) (q (q (q (ReplayFast.packedGroup 6 0xc441818708909f0b7c5b98609145604441648143174a16345c284ab03522a8c22fc0d116fa0c145d494030d863f72155c15d08be0aaa402c6cb24250aae3578323031e06340d086cb0286000435a857d0d7220145168959109e214c2c4858d0b1647bc5118c1109760aac1b687c5059e1da450f82c304fa05ec1448473144245ec51442ab828628b42c68a2301662874057858b0b121abc19181b113da063c0c681a10d96129400086b50afa1ae460884bb16c20db43e28a31060a288409d82ab143e0b0c2c0817b0cba4a72402c6af064606c40c686cb0286000416d8a270b12162ca15896f106220149f54b618d961ad42be866f02be2a6c608945506da11d49fa92d0944f0b6c36589af281e2a92402c47508f64aaa22fc15d08be0c0c18882c90d96129405986b50afa20146e58a3114420b7c32d8a1f178e18245138a671a7e28a2402c30306220b2436586b5100a2d8416f8b6a96c317740d580b300024e942c4858b16c2268c418865b093e301c23c89ab028e461a5b0c0b3274a00044a48d6923de17740d5884d28aa1f2423c880315ba2d841348b051a562c0a5b0cb611a562d7a22fc15d18de117a6b4c8bd04d2226a4a4cd691175117e36584a5028602cc00086b50d5e28b44ac8a1d109e214c4f68dcb0b1a06b405791ef05be288c22f83d120821f144109215146211d44a45041863615f435c879724ae41041a186ed021e111a637c2c9016631bc74d82df289131be0d582c90d960574a02880518de0b7c97f935698df0b2405980010d6a1abc9d285890b164fac23a940f106225262f688518ade1a4a402c2c901661ee416f8d2516f105760ae83110606201496f8a2e900b1abc0ae81b106460b241818311028602cc2be8805174a2d8c51594171752163418d82df129120164028959144a28c451081ad0906196c2f08c06900b1b2c164885105be48cc2aa87b882bb1abc4028323034231bc4d88a2f17262e9c5538485096a50c43e3830523462ebc0ae8c9d81aa506a637c805193a31bc51551f1891250e264ec6af100a0c8c0c686cb02861ad42be8c6f145a256451289ed0b1a12142f091eb23e6288c3e4813d18221ebc514836d289e0fca637c10705b611547b74805993a0b7c1648805136228bc5c98ba7154e2ddc0d68485287d201664e82df059202cc40289ad16c628ac5518b73035202bc18d922702221a6c361812d17521c1c376813b060a2df2402c2c90d9620144f68a9d152e06ac8f848058d960b244028a25143e31bc8f5480585924f7c4029356a46751445ae4c9d8166372c99394171d360b2464e4dcba7c6281264ec1a70d9621346db87c9193a200c40285e10c66083c4c3415f8d8648ca0a1cdcb0166057c0a186af25524dd416486b50afa4a4c1888303279a09ec5158a1f145e28c451084a50d9a182432d8a67178e28a469f8a26a52702cc0af81430d5e4aa49ba82c9279a09ec5158a1f143a27b451786cd034e4a4c5188305144204ec15584baa5eb065408642ab84fe1f243e287630ed20aac12682ea9b9702cc0af81430d5e4aa49ba82c90afa4bd41888303279a09ec5158a1f144a28c45178a21094a1b3418c86090bc2196c6e552f58166057c0a186af25524dd497a8305145628944f68a2f27da28829e6c0b302864ef29bad2f127794bd61648a2b13da28c451792938d9a48ce0d39404a26f0d649b540a38356120c05141438166050c0af92f12526050c059815f25e21b3435792a905920b849198111277135862f686928287057c059814309a2167426b913696df09fc096925b1aa125161ea837908d51006292863482871abc0af92a90592050c05980010d6a15f42008d6106220c0c2fc828d128a2d9c5d38b77175e2e0436681ab0222196c13f8bc7284a2e6c3e28d3f25ea2e824a2c6af02be0c0c18892a9059202cc2be86c9128a1b24357815f06060c4495482c90d6a2dae0d584bb1a4a1f245bc8b6b1006177469f8add16dd2dae5bc8b6b16e2177432d8479180d35860a18d61174e391c5bb523396ae09ac57d4d6188021abc0af81b325520b240a180b31ac22d8c5518b73034604449ba830516fa04ec13f8d510eca1c646ca8155170a0204919537582861004357815f255235845518b730c1204440d186c90592500c7ee53538076040a8d0c53b0af53586357815f25520b24a248d610d5e057c0d586c925520b242ce80b30d6a1ae49f5847508f64d4c2ea934526ea2dc45b783cf08de11ac0ca83792342143c22353538d5e057c95482c90d924fac23a81ab0d6a15f49a98692a6eb1b2446c4d61a8921b246b088d916f135860d586c928091006357815f25520b240a180b3000215f42008311060617dc1468d6125bf2e9c5c98baf17024b0e2f2865b1b4d35863648851128b2d8c5be8b731752500c18d827f0cb604443048d61128921460d58851172a47c45bc4851894a17742aa8b6d10a22dea200c6af02be4aa416492c3174e2e4c55386cd08014b0e36486af02be4aa41648143244e06ac9618a9d23e22a5a961c6af02be1b2495482c908024f7a913cb8f15464b0c5b951f18222489a8e4c1bd03820b0213bd1ed0c65050e13b815f01661abc0d9827b23e24dd418180b302be027c24f92b10d6a1af435786b9013e050c14882c723c2078c02691c8a3e302cc357815f04f647c436492a90002) (ReplayFast.packedGroup 6 0x484a5b7c8cf034604445b789ca93834b244e08983139227a40d1827f28234a6c5f3540585aa233a5e2c0b1015e2f123fdc7fb038e0862a01c26d17954fb6030812ea7c7068c92e53df83561b2ca028d2513854f363f48676a73f0c3450086c7273b12e41808a58a6eb09b44f78a350972290294ed29d17cd2ed61368bb4a6bf03c49a945a58b4a12e2034c6cb00d14d5e2ee8632a68703f41f253279b2a111a975c6c71a914b9e0d69332a5bf068c97352db97b609b462b52d18d96018493181852291291e4f18965137e233c4bf4a33948e09b451952c994ee28fc136896894e328ec538826d12c94ac6079841ca5570c8c0c782c49ac31ad43578d60a53b315c62e848715e54a6e4f089e9090e260a949c4531d194a3e4ed8c4d04da2f52930c6b50d72511a92ec27f17cd48ce55f8bf923fe2fca916cf35006a3b02913c4872535484e32d94250ffd0eae35e80f5075547fe0d188ca9e8301ec8a147898f120da2021c1ab0085372e7a085b30a76372a8f9c1110551471e287835c91af235c68151878b8e0a3a7b3c2991ecd45be1e98442a13b43bc14c909ca287151411f513d835e027407151098a1e0d52820c18f2561370e2628dc29fbb34ac10c4f41816602847a0417b8d7205ea7a0c3bd016609242a28dcb8772372a0bdc44702f60cd42dc4b6b88aa114c35c817b16d6111c1fd84ff23dd3a6e0df82489b97166c28882189b87131c2cd4dbd8bea3362695c6b50d7a1abc6954075a2120d84878407380ea01cc0cf42f581f20bd41454d95809e0d62218c607068a4b242184d698a8a08ea1c0c27f070134ee03d819e9a5747840f34ba181e6040a5b5d2db08a52d8657b8ac3283e2bba5adc3651bdd288e249846a92930b6c0af48e18d8e4faa46bc5d50c652356242942291a31c1c6d148cf83461b0c2ee88da91971964240813d1291231e9168bec90631774365939e901b11ec09e880c8f73124c981464ba286490a2cac1130c0e164616d92608a07181c08993430c690abe1cd90cc8557069c09d93190ee20baa0bdc2ab088d0576088881680d321343038068828747fc55241218d720494090936b0662474c0de81c1058d04862c985970d720cd40bd91d3037a0b1a059c15d028604840598001055d0b4635c8d1d22ea0494693817b088d0abe2c5858d0b121abc2be86b925e24bbc17294010342193c16885eb089246c44188fef118e4a5415742d185ca1abc35c864f272e4bbc0d8818f031a5004978844d0a06232c1688fee8a071ae42f485c5062a111c8e38dbd06b10b468d8883109c22f1c43d412182420ef40a142af91a2233c8f741218166505c0a188d70166372c2c5858d02ba15f435c812116d60444281923311aa288c5d0860f1a760b44383875f0f620abc92881c916b5140e0598b6b022206ac35792eb0a064f9c16491691d35140e0d592eb1b6a4f9c3dc83111d350486059814311ae162c0ae86af0d720b846e181208287057428192f10a06050c51680b316ca05743578b0925520b845ba81c900ca45bc5d2450382862d8451688e111ba02cc5b2815d00021abc35c93a5135e06a4057806125de0b940c781b1174a2a9425283bf0b2a164427085eb0c9611245cc81130a062dd425281a9059a506c0688bad18df0c145bf450396ca0c6c68e82c5058644f45bf813b0a052d860a18a2d17222d846374c7f8a1e4e724e9c34513a612ea5b0c0b302862d940ae86af25524bc416482e116122dd40e48ba5022206ac09687070e161d7c3e482af05521a5c13f91eb16c131be0a18b91145a057405993a5135e4bbc0d88ba5154a2f1e24281a900c212d49f387c702fe50f24e9c9d324ad007e00f835897432be4a1d8afe8abb15740474b6b96ae2bec13489a090a31ad4357847510a12d86552830316fd28a60578b5a944f134426b859a91af00042c4858b106202cc6b488d6944726a4581826916bd25260ac871b8e36475a474cd27088d236e08886091fb9235e2c5858901660004418894923dd213e19a833126d6234222fc3650c65048616182c10242078a144c6b50d5e117a0aec289028628b41de815c81471b1c0514289851205740a183bd17551fe6363848727d51c2679d81eb1e810a260ae828902860ef45d2428982ba0a240a186af25520ef45ba82c91a49117e2b7925c85131abc0ae92a9059209ec1de8288855751d42224289835621343e287970d96050c059857d16ca2c243fc8b9905124dac1a19257075e2e1a144c1ab109a1f1c8d182ab154a0c445d6855528aa2e4423c828885574d7c242847b17220a261e78b9e82bb050c05980010d5e1ae40ae82ab264e2d9c5d588e511d226c45178ba7015e16242c6858b23de06b43848323031e06c4553828916ee28bc166845e85132e2418d8d1d058609f40bd8289170204ec89b8b9b0226034c6ca86950ede0bba384cba7145e02cc5b386b50afa0b2416f8b770222117c1888303175e2e04363865b04fe2f1ca128b9b0f8a34fc63f8ba088bf28bc5bb8111174e129455380d117020c149478bae855702cc15589ad1456505c38486af064606c4551818f02862e942c68b85095606a416d884f16e60444304845e909f050c5d2858d170a12ac00088d711b647bc2c585890d723474161817b05122df40688113226e2e5a384c0b316c60c6c0a18ba50b1a28ac2be82df109e)) (q (ReplayFast.packedGroup 6 0x20e059830d01660c3c04141158ed249341784083830e16346e580b301060454539896513fa297451d8bc5034a12ac18d830114ea27f435a86af0afa1ae452a813b0cb60a7c52282df064616040c6818f101e0b0c8eb881d08ea11bc4fd429f8cb61b0c304827f0fb61dac97d4115830e020c168858d178a0d241d286af01661ae408a829f157e0b7c68e83230602063c161881d074e23a457043a785b6181c089917e853f0b6c9f84115830e020c168858d178a0d241d282db030e020c16883490b1a2f141d286c303521abc059857d0d7204542ee934507be0b7c1918301031e0b0c13e881d053e1d743ab878b0ed20e9c97d834326d6302a1efc18701060b441a4858d178a0e9436180b3035204542ee9345119e48cc5f883df0ec21e6c3cc870b23464b7c06a812e87bf0f3c08385fb118d045636181a90d5e1ad42ee93451196309461388cf17d20b7c19191750602063413e881d022a30021d2c1a915de0e9405986b50d5e1ae416482cd06462fdc180818d031e305c161827d103a2f9c23a848108de313a1d2c58d185212ac35780b303521ae41d282df06460c040c78c17058604ec32d80d104fa2074177811317ce1dbc62384810f161d8462743a58b1a30a425580b317ee04440688301182d0d26059858d18b62bc461582db09560d2416d8bf9022203441808c18869330ac2558af10d5e1ae416f8d1d06460c040c78c190586034440e8113256e3122168c0830166372c4f089e312fe1b0c16d85dd0346232c9a289db13ae291c0d186af0d6a0b7c19191750602063413e881d138204565f3847508dd020e0c380b305a2154404181150d8e1abc2c686b50afa1ae41a489f50bba4bcc60883a50f8e0db416482cf0fd20c8c4f88301031a063c4f982c30cb6207433d847313f50e962ee80b10d8e15f497987c90f8a200c3cb8add0a3e0e9c4fc8609068627c416f936b07be45d21a4c6c70d5e1ad42be86b910421f143cb85dd09724c1c1a480b1074a0db40af82c9059e0c8c180818d031e294c52182c3103a11ca1a4c3011499045636380b3273a2802041c5510d5e02cc0c3858d0d6a15f435c8a0314f6290452f86cb063602bc9798c1101061f141b682c9059e1da419181151495020e365886b10da1abc35a857d0d724bcc60887c506da1da40418a4b05be0c8c08ac301031a063c52d82c304fa20748bd847314dd020e36592f30f8a1e5c1d387c9100630442528609011e1f5431885070a6e175c2ef871f06920d8c8a4808501061ba493c8115101915460598dcb12aa25a44b586cb09720c044af42d185a21b2c2a882db1b6e035496843df86022072168c55103561abc05981870b1a1ad42be86b911c21b1c0dc8ab915a612ec60882d10f8a0db416482cd0ed20c8c5618301031a063c56682c304fa20748bd847315d10b462c680b303722b4c36381ab0afa12ec3e2879724ae0d0c44a858d15a622440d5858b0b1215f4030926313a62d840878ae305be0b441ef8d54837306ac0dc48e18b1a246c35780b30d72238416482cd06462ffc180818f1a3a0b0c40e858d185a06ac2be8d2726d64a5462548e195ee163461681ab0afa018409787070e161e5c3e483a7096a0d14242847b1896310c62a83cf0ec1154605981870b1a372c2a888e1129225c44bb80b70bba0b6c0d5857d109a1f243e288030f2e18cc1d3836327b923862c689bd139a02dc16d86cb035615f435c884d1a4a4edc3e289c3021e044c3cb82df058627641d3834306021a9640e936a8aa306ac35780b31b961ae44c189e92536238416493d706460c040c785510d491d862be83a7074a0d0c1b692608adb012c0e643df8ada2daa0dccc9d27c1068608981b92589061e059830d1b9602cc35a86af0d72061c16f832306020c3c0d0818d031e0b0c13e881d0ec20f7c9648a710d964dd44ff8a57097229e21efc3df14662ed41368af515962bb42ee865b180e11d423c846f15cd2ed655a8abb05b620c423a847908de2aca519d26515e50f7e51983df1b8e305462c8be7119611d4237928e87bf09b416d8bb517ba2eec2ee83df25f52ed616d86c9281d28ce96d8a3318364a7462e4a3384da272e3668bbf09722f8a3b0c761259225544af896b14e2177432d8487180d1d864e586a50ec2279c4a489de9397260c4c2897f05b620c423a847908de25f23b0c6a50d920b6c3b0847508de272c4f188cb13b5272e3fc847b13b927064e58949138d1d869f589e317ce271a352c9c9282227a20c3cdcb016615f4180830f13821a943b08a33063218241678bb513fe295c53c827f0cb61b0c0c34bb58d924dd453847618ec22ed45608bfd12922fd25dac26d15562edc4a48bb28ec315f418c82d50c122ed45fd8af515961b0c13f865b27ee1d843b1876b0fae060c1774bfb85aa2dbc6928c1496df044416a8b6e976b0b541368bb51a4a2ad25dac26d05aa2ed469285dd05aa2eec8c58ce127864fda5dac11105aa2f045b7c27f027603449fb86a1271a1d82352d2c90d4a2ed45fd46a583521a941368af31836317413f929c8d4b04441668bbf15722f8c13f92fb01a21db43529432938315f49eb89c116de259c4ae895512be25ac36483190c1209fc32d8187a5f61db43b587630fb6061c6a84b6f93824f5c5b7897327be26fa5b7c111138218249eb8b6f12e226144ba851f04fe) (q (ReplayFast.packedGroup 6 0x1eb239fc22f23a909d639f875104e9505e1d4913aa82b0ea41ac46a58d4a45d2893d1250b46449a20ac41528c950461f88d9aa50312bc9404a658da229923dcc3cf0f714e7e9cf8a72a81f0fa40838bfca73f503c53d939f145d503e1878a2e85db088417642eb82760baa9fbc6d10b6d05260a483d708d934ee8a9810894d713dc6cd47ad8d9a51621fbd21507ee1eb43e34a658b1e29aa527c65b260927de69d89f7144a0c3c5278a64a7e314ac31953e98f9a4c62530ce5d212a0d948364a4f8602293c9ed8a60a7bf1b1c9795259898a13442ff4d3b861a289211bc23700f234ea804c0af0b0a1f3c92c80da83db07b40f78e4a949b293480453d785c2186432753d184da16149e4c6cd14d246b292fd25f033d4f1e35984469fbf3f7c7c253c389ee13ac86053b789de13a4279913294a713a45294267837e099a9cec61905854e3e8f785b6a71b0354044537589e24d2c6255221a4421cb29b2c023220b004c0814d818b0e50ea0bcc179220932f6212844c991b32f464683951b0132369b28c8c997b003c65e536586ca002a9afc6bd0d620e4c2db534392ba09fc4af488f911e071214fc2cf04fe182432d829f0ffe147a998c54d0b6d4c7636c85b6853f1d7c3b4829ea60f311c064913aa60b121c98252fb80c204aa96dc18f06454b2630b843ea56f17cc2f584e0a543165c35f4a238296288a230c4610cf54a76207845494470524015437f86fe288a8b1c2d522c511ce3318472a4ab053492a529b8cce19a42705291894e12a42528c449b8312ac25484a506f2309229ccd7324ca1e54397929119f50dde1f88dc080e312ac25380710a720dda6a3c7751a8d1ef693c87bd24f54a5636a86170c8d4a463ba8d36a51f17948a8528782da4d7a932c4ab094e499293dc4a7094a49ea1e4c4a7095216ec1e44ceb894e12a42dd83ed250e33ac1e45287894e129433a83ed0915483e25384a907de16ec90787c2a4f719d4245520fa41e0f2293cc4ab094e14c41b7526580da0dc23dec7810f790dd62988374a4c313dc9b24ea3816e3a8a92bc5e90bde16e2929c6190d7d158e2b19252a2770154930502f8c2e1922814d13b03cd3f7e79782991ebd38f6814902f06c638f2388d2571fbe1c42930c51706b1495e7148e1f06be388281ac2fb252103062c7915d01820982499d27d051924c649889330bc2254a498c5e50bba24c22e6c26104c603140f245c98b9a172435f40c1818208f2139d03504e517062e185c10d7d251633389448cef196423e8676a49b03fc08091fc98071b1c24185e50cb6300c25952338c2a184c27052238c2e11243235213a6f6459c9b9521182264e3a8ebc6d7255146be0d492a080df019403751ad8d9a4bca8c5c6cf0d2521ae278886a999b17a4666517f8c2e11128abce5521120d94832512386aa4424887c5130d7d2cfea2b8b3ea20f4ad41328599221143fe1f583f122452cfe59f85e516a941d60f581ff2025099e0de8266a0e30ccc197839e8ee71b243b94ea38b0e49fc7518254a0ab15ec1cf47ed8b061b2429285af0fda1fcc3d98430a01b13442fe44318f1610c200fc4d5003d3ec62688d9497fb2ff47aa4f93898a133c2bd4f7fa0ce0d9472b47998d921e627a0c1251aaa45ac62393d09e2b1ad435585b69e1749ec93f8ea38f161d2a20bc4170015393e1008c4a9c2b14c49904deba2560d8c8834c2d866230b26f1cc4d18b212045764dcb969e12045464dc78a5216aa15dc0f505752f162a28bc493fb13dc4fe4d5185aa4fda64ec58724ad0f7630d83dc989713c46cf41cb8c46072a623c5172791116e253845a850b0cb41424119928e0462406c80d2631144628891569887111c2294c2d8a1e138260dc1ab2421302e0ca846e97ff122c3bcc7bf0ef12ff67ad83f11e9d2fee05e80e297e314440f0491b8d9a488c2d645db8bb6246a5e2c51123592ed67538e3303e238925b5cafb160e281407d8b0a91ab069c46a4b618a1e0ebc2cd4ae38356508a570d05b20a60d94725413180ca04c256ec3f106752b4e6f5835f1be129c61b28361221d29be038933094bf0fc41f58ea294af378c0f88df08bb7176c9f493c694a713cc8014a4d840a38ba523c4f5212d28ce275913293b328cc4ec8e291c2a07ec70e49d993b2081c0f68e3693b3276473d4a33946608440fc82051f6128ce5198fad03fa3f6a519c20903de404a4fec4ef09d240024fcc4eb09e213dc87b49f58a22078a4ecc1f11c61208e41184f509ee41b24e6ce031c120fbc709491b939a396448d8e18939b27348d78faa939b08240f7900c938339641038e18923708240f88e2e8e4314e439048e9a0e239541b1908891c34dac22948c7918e3964727835f1c99231e83a836306ca417a448ce551f8a0824844486d8ba24d0a435c53300d64a1c044480fa0a641541b08e4a901b1b3453442a188aa0a8422947db85aa236a3ccd3190a4a29a23b9c5250b5d0a0635c850f050244223b8cf9307de3dfa3b7d07121120d7c832476b827a11ec648476180ba04c23aed057211218b4846475786c23c5233ec09521fd177e22a83d308a5154632d813b0aa1175e3b9876e8aa350dc33e450781e6174a25cc8210ee249c21efc4f918bd0e9e73f80d51e150e96365931c86930d8478742d18d7a151411f8f4100f2067a14fcd5102fe0bba0c3c4950d25) (ReplayFast.packedGroup 6 0x111a38ac0a9035e02f426d84cb004a1364197833506221fcca44830d25da1fac8f3830325de08f42fc87148fd70c343f994890622136c265802509b20cbc19a94790bf20c0c11e8715a45e48dc38a80b3084a24c43f547f382e64332054c0a90fe6523a41dc1a900be31aa41cc2b903c920c60d892ee9057218c92a885a8fe71b641cb92048f0b0cc419a811102260e8e486936b126d03060d58830815302a4060830d106903060608845074620a4a06882d05ba0cc419a936b107e044c42186cb00520cbc00c882b0f0a20f40818453083d0e8e41b87f30182211430488430d96494441d84ab09b600a419883330622192c415884108f64c3c182883904fe299c85383a321591fce42380c1108a210c19983350fe6495418188411056069c46547f3906e0a7c41c40c1a91e1fcc06082e5105a17de8f385da8183523c421858f004a13646bc819103624874415930d0bee1534121946b018208f23f9c6d90b1e136c01484d905c218648ce818d031e06440c98947273a487435f930f05e619b22fbc333066a194c23588410cba196441c80c1860a211a054c0a9062203020cec19d12961b344a7419d8d921b2c4a140c1a4a2522406085f7033a0efa38ac4cb09b20cbc199830d0fe506760d892ef281a0b2426d802509b2163c36c830d060608f4336920504c615340ce86bf0c061c544a68953285221ba38ac715122a252c14f890c8e2b06b46d683a5127d03062fb948909b6008401284d909a6523c2c786d9061a0c0c11e866d0182098c0f282b9241108b6224822c8bef17dc0d88d7909b6132c26c832f06660cd418687150bf210943f9c16d20a91c560d892e48bef17dc18694890362136c010802509b2134c188948f0b1e1b641818323047a19b406093b304c607940cb819d0e2917de18681b106224bbc49884db09960c440d892ef0bee52240148019021223347d188ed08fa234a3f5c32f06660cd45fe907d2122421422c892c8f1711547464153915611ec45740a982a6009400c80a924a20efc36c947e8b5b1b64902418b90fe4dac442415382a641c40c5887b24a2220c439854d0ae622341378583111606b4667418b919241c40a981a5031622e42a68333066a22bc6d6946b1156194c235418b919241c40a984db0042132c26c84d3031615cc2ed81e5085a355c4768fef109e214ca0e82c9246110b61978331118d062e0d288c920e2153492884cb09b215ec1808243085a2204137891b031510b61998335128e11ac0cb86b504c5062e0d28331066a24944a68915095602c42c186c5062e04ec2d687f30fd61e2c0c58fb50dc6043c301842d2919246e48d89291b5a248248dc5831236121c23d8940922f412c84882991f8d2326838856f291d1c5615c92008c970ccc19a938482a70cbc199839f0e2a192ca06925102a615bc44bc4db0052132c00c8331051e040c10f82e50bf216a20a9c0290996136400c890f124e22342bd84ab060a040c4338153122d1c5632583010e2a41c42b9888d1103245c4a893db12851c562bc90708c975034928832f0666192c38a8301073e00a426d82930e2a15e4494891f122212ac13f889700520064437810302220b340688f4a8e2b167426584d920e215ec18280190052040c46088c910a621ec46284ab02a70b3408880d1034a0cbc1988ebb118223244298319095602c416681111eaa3d3c7a8815306c21c52325c59d0996136419783330cde41541978333066a0e7c2a688810c96251c23581970d6a090c131464b86021b14a069497034a526449d8915121a192c9855499a42a1f1c3f4930b1b5a244aa4bc88b110e06b46d6488186025034a4b888b110221fc23c829f110e22544a3818d25dd525e2408487127624544868947053e0634977894a9e433c8475780d5212108b630b822ca92b05b421254938daa4812a48c5e523e1523e1df92518b32523a34cc3450d324942a47c331066603241da5101a20243a41af9124a237446c87483ef225152362238936a9170fac7015489828e251aa43c36321b545060649140a90b0b8430c82c3031e4672a41c4c509a24e3a983d30704c552061db913aa8ff15cc9024467893a10921f2c6bf08ce0f92a3ec4f928a951ee1dc913aa8f306cc8ce43e58b920f9217ecfb305fa46e229ec53d16951e2636685250f1151de9ed8b54a8eb2a0c549829f150151c65be829f16e551be2958788a8d7121c0d388928133026457d54698d9e192432785f10899519e2a482fb047d046624981188a7b265c1368b148a7714ec29e86bea8cb044416a92c6819701cc0655463940e09b44ab545f8b8a17fa7b1cf9f1e6a0a647b154598aee159c2705455a3a613842a08262a8a718649805341898e4d02a28d035063e1afa8b7c11f28713f9e30b916e93fb1ae4357864e93f327e44fe8fe709ca3f92a27c5e90bde13827fecff90c5a3ff29ebc6d727ad513614f8c14a89345141324b17962e09b44cd4f1b9e360fbc78f54478a26185c1ae543fa2e61562a1ec49d084d50e630b8442a86f09948ae800180024682a18c54128611cfe26b873e9f5b3eb40fb8fdaa0eb080c83a54338b1e020aa18c3e1047201e4132542b817a099295fd3190f921e1c95f5423a56e488a426c1ad1099508605985b6a83b50744c3806512b15076031806114094d26311941c8f5b4d249b847518a4a)))) (q (q (ReplayFast.packedGroup 6 0x41608287f31095041603281048fe7018c4144767848240d2384d0bb21820d8c73746fd9ce20d7c73d46a9804a0cc426fc36106ca4322042c3010109117e08586d70152087c8fd92db080110b61da83be874712148fb4025885a0094164810b09b6132c26c84d301521b5c954882910ae09a442591b106020874042913e850b1b543244025804a0b2422f41ed83da2932082c0611059009605481050049088e1b29032820b0414042c10b09b600a41489484804b0414166802109a6079c01484db0526009426c823f12060e8c41b88f10d52137c37e91a310fe04ec0d4882500520cbc00c833106660cd40818dfb24d637e47038e091c0a37fc0aa822329161164025808505091aa618688c089bf02bc0d480290032040c6fd8df9049a036a200c61905890416181830110f60cd41999255066202a4164830506060414180840126d624b422f88d311da068c09e848124d61c4c8d187c724ea1e14415445fa3ae042a200c401059a068c3f9810b1222241c48588f1090208b4253813d05ae242493588a102261c4c97886ed015e20da200c2cd10fd04161828335066210049b5802907d20064082844d1079100616684db00520a3c18283e9099617fc00c8105122217947b482951e7509461288477090a221a128c88b08fe24ea0cec1ab0fb505ee364852522c5042e0858455084505ce7428e8f06be3ab2085c10b02e6136c26584d909a60c3c881410b821624a40bd819d04a20ef4198833526d61b2c1d1811105aa4ee21d1c061106d09460b9810b06620cd4494936b02f6067407d83bd076e20dc365832f0666241424e856f073e02c40409148833b042c198833512524dac0bd83bd1052094442c82d3033a212a169c52b05a64b9a0cec10b06620cd4494936b02f60ef401084010f961c0441481ad09a60674928830b83ce08620cec82902e61b44197833310ba12742b780b1073e020442480d882f70cc419a892926d6042c365817300520cbc00c845f06160efc0bd83a308021f24401819d0baa1094188810288030a74426882887471b4c164832282f7137c26583310666063c0c8817b07690c2e198833512524dac0b9802109a602a40f386d325520864173419d8c6218cc304890e82830b6c097410b821605cc1988335074624dc9b5890d10ca0b544298141033a250c466830b11161aa4387880908011aa643281a306620cd49b5891912190c2e48687091276129c48f83a30616245432e827f0d521d9c6a841418282068c42f41418776249416a81110e1224ec253891f10c61d7c96b81c723f223ec05b86ed027a0504427888a90c71c1c096485f8622222a429c86506620cd49b5890d05aa0444384893b108606a446888431196129c48f86ed10560504427c30b12292126a1985b69057222c48f8843027a232c3764709892a192a360c6d32551117e24e81728217042c211417382e6254c211886f08a60b6c198833526d62444692894c83170a64811417382e620ac0c5886910ca094428f88090f9a1b0c0af88491262218c23c84b2831705cc41584db099617e419786c10e121b0c2ee884f0356062c498849f11b611e490a90f50f921c2c401845f025d062e3618029065e006419a81030316109428f84752731213e360888b061a05ca384c30d11291b0626d84cb0bf200640148151020605cc41587f90d82092c42791fb129617747bb80190052054408181a305ce0a8c36185dd1eb64d143848926909f1fe442782df1296233c486484f9eee17744a5482b86660cd44158869061a252c44a86c70356121c90a87c723461dac8fb88969057177416d8865061a2124982865b0cb220aa360c6c10152215c16d88fe8d831b0405488fe8d8302a447d80a910ae108c22984291a4a23da128c4db099613642698331066a181c304885f26d621620b9c4db09961364269817310a6440c43d89491fdd05ce12884cb036224c426d85f902e6136405484cb09b6134c19186c10db215ec48e88532206234c0d5847905b64f02128c4cb09b202a449884db0bf2134c16483031226440c45e88d3118a1b0c2ee84a7053e050446082df109e47ec30392c50ffe1da47da82f1049e09448074173865e0cd40b99494927f161c4e9493584de4862498c49729110e8e19883350c0e18241d1492d8952129c49a48cb816202bc465482b86660cd4415492988a6108a487c525121d23de198833511e24dac47b492786620cd4454936b1141062e19883350c0e18240c548db86620cd49a288db126a4dac4854921a79a1f1a489c65b0cb2244a48fc31b015223ea48ec4db099613642698fef004a136448dc249060208fa466c5830b0a232e492925111f5232613680a910ad22ae13680a911ed225e48e9255127d221601c84f71109223678d8f0e910b4d9c3a248838c320b021e6c4a9094e0f32440c4f7103520f626d84cb07d217fc41e485ba2da11aa423c03109e24d2c0e2442386620cbc746441f88461a3c20f484588320e7a2b6c4f703891436286856c907b0cbc19a8f911f3d1fce18c831b11e111ce199833508e51c5609d865b292102a641e80a90e2a1fcc8664841a34649aa3f9c0a10fe6503444b47f3804202f43f9826509a60794a3c8331066a4dac1979292907f3f7c683835f1a0520f60548305004a1364187823d246e1fce19783310166231a3f5c44d26ee) (ReplayFast.packedGroup 6 0x319c1c98385192a003464144af801e071c00581b706c60d7c63e4417838e105a007c00b001e06640748413083635f41b28c8883ef11e4545400f8016228c37581f7103612bc0078ca0895f12bc0078cac895f002c0cc83e925461dfc39787750ddd07de25784b103ee33dc14c8d33250e03a2258c6bd0d624c8a0fbc783001607dc25883bf0142027c10c892a8dd70e54375481b801e3292375d35f0dd512be00588a31a9a345c2578d8d072a003c66344af840606641f4881a895b26144be847912fd0f0e292852915210c4e05087e08333066408380e883330c4c25784ad08fa22b423a8193033205d4053831117510c4e456816d274e22ac18983c3115d22ae9d3816d095e12b423e88ad115622be0078cb4895b22b4256830d173922b625784ad090611dc188830d174512be25684af061a2e32257c4af06220c345ca44af88f20c345c743c3895e12b45cb8b9d07862e3a455c4af095a312462883c3187922a608993b8914f33c4665829919a522965a785dd1699228e27384eb1a2d228624e85f123d1227e3639262913b3d9c79c489b8ac215ac27048978aca15d441b4895988e355213ac275023e1102445c66327950cce09e833284a30c44186830304a121fe7648ee905323bda438d05d1f760a648214335866a21c41878331113121c619a8331113222dc1868301115a21fc4384751859e1d4206cc1ad01b1089670c82251c91221e9a4835c910b1614667487fa7b6228a43ecf5b1e960a64794487b8d8e12ea128c8eb04a222fa439c4f91a1d21be0298d1e84771b3491c407d80fa152c11d4869818e00aa24ac3cf22ee125497a461b81aa00c49108e4e84eb10fc6aa861b051d089e13a822690cf3f8471280331ff64e6c7f948658d4a44ec0e547f58d721abc3244773835201843fa877290c700fc07984070211143e287910e80330064a2a485f803251f242ec019289d216600c945890af0064a41473f80321cfa42ac0192845214e00c92b6909f006494d484b80324e3a424c0191445210e00c924c907b00648d341458032051241bc019246520d600c92568ac700642b1467d803219f22dcc0190b7120b600c8d388caf006432b482b80324bf20e9c01903a520a600c92ae904f00648e94825803247ba40fc01923a9203e00c91b28cbf006432f411d80320472400c019228d00ae00c802a89c3006427047f38cea15623c2c259049202ca3b3c111065d11fe0d3847e878f1b2c1e343a3834e0e8a382c3eb11090b4e30482d2830f198c0c346ed807249821ddc3d1077515b601c856c8d5311247f3464b8cc651722fbc4f32821146627b8a5289b7184c66644d98926251203bc0770ecd134e00c824b03fa47f2265c6c323c9130e0d38ca288ff1b1c913447383464f9a22fc2cf02b9108e0d3941a878f0b5468543bb89a244da1a6c1a327c10d1616a8da2866b06f410c4333890249aa128c8e5053e230a0fec1fd037a06fc8e28250866306f42ed432584be1abc133c191064509460fe825104ce0efa160d2dd0701099e0de81bf103d0946064859904cd08b602f812e83fb22ec0fe830f120107f645d81fd061a21f20fec855034608b447781fd11e60c9492e422d91760b0417088fd04a22404361822d03fa23cc32d82c9038206f49a488f50c0e215428f88010fd219e42a68113061a3a6c43e808109850b060e081bd057f0b0415f86ad25b50cbe0d4805f025108b6116887d061a22ea116c22d1202094618788ba845b05440138017045a21540818250864b121c47c425183fa23cc0e081bd04a20b8417288ef113a09fc7958f3d03d63d2a128c1c1037a220c47782cd04fe3d72116c5dd11f907f618088ba83870d14382408f8d96023a0a9c4332569046e0fe82091f5d042e224917e820b18e431f86be815316cc2da85c0813b13dc2748fc8810b1ae435786468053185428c402588fe12242428c5080431b349dc40198846136c01484cb09b2134c00c80851fde02a44328021013a040c082811a80431e14010859d004a210c1df88cb00c206a48d792510e1a23ec380826d01b5027649789311276042c432822d126e209c0108325065e0cc41998335035e02745fd8153115e47ec29480650e22295c74c8e911d0e3a840e18a6b00da0d341e3922a82a74bbc08540a987d2042c014801906620cd405489370c2e21940848447031e4bbc08dc021115e14a40328e0e81530fa4214844c810b00842ce80a9077e49440a9808523f6008436680250bb6212c97f882c810b008492886cd004a042c197833106660cd4172808525de063c0c883b50d72203c223825104da22ac46488f10236498a128c0210d9a20a446c883682a70084366802502160cbc19888bd106a1614057826d27a246b40d692190f96226c38082e501b61aa41b190ba8153042c05492f123f6054c2ed889a82a7042c9788025061a0c3c2ed887311721fe44254105a5e2042a010c10508be042c01084d30152079c172821c820b117c2fb81050042117c26981e5116a2284128882d004a212c08891af03521c2c3e488af004a36d425a88b908ea0c44325815310e509468fc889f0846212c08883bb114a02dc2c384ab0632009408588af258e06aca1d8db50e0e1c2c45488b90dda1f242248311026a12d4453847304a1041608283bd0fe5117e08582e108bd1fce43380651169)) (q (ReplayFast.packedGroup 6 0x29cc52a8a4514e93ba69bd928523053a8e5908b4f169a0a7c5954ea195e22b2655f829f1591089e12682269d330a2c1ee828c9d272f745d98bdb053e2eea748d32d04313a3e400844290af1b4442b85b70b12217404242d185a20922494d467049124269cb89291212085a494d3970da24c2442b89250a7e2172484c6d10ad2157c4848928973724fc5cd461f8c3e10ba744c6d510ad3a163fc8b0687570eac14541ed83da3eb47dd41eda0ea07b2738c837107a1a042174e4585ee0a32721c8bf03c538fe10782031c4938f6229845507fe4daa704c6cb0bc209dc8f54bb58cc610ba08dcbb5023640640f78ff89c0f114c31182a09b7b3f5c86782091ced10f621e841c9ac336f46b04e05896207826b0cd61104937ee6978dfa9bff4d24623936a9bf7311c97b8354912b22549a44de9a03a0d9471d4849909211b26e6d2e9150d01fe0ca807f02392b9e08880a28d7f1afc5734d8d9b1a423a6d6c48509062a4a20bc41725c5363672b836320e535f67de906d05324112575c47715d5356620785fa9223002c488819e9a9b245481786ee9a771b5432392950d661bba69cd13b269134ce50d82db16a934967fc82111c49347e1b28e5a9a3738647df83611f79291614f8a4489d313a4272906a948f13c45234d17835225fa689c2dd05aa262a03dc07b2699343e030896c9a1701844cd4d07853a1f24401935699f306c46bc4cf79656196c5a74cf18d9218d2671c6cb0d8631621a4cdef06923c4a573c0b910510236046848708f22b9a41ec8370c8d0246048883c85ff19ac17f4cd589f202a42ff4cd398361b82667c4f9268215ea529c5750aca294a666c5c12549332e4c582cd12ad251e00d8946998f11b43364cb9a2ea4ad245ac6d7116932d616f821e995b2c6453f87f91629315e62b944d17e9329645f81de994706bc0ba4ca18d660bdc1634c9989621baa64ad33b051d32260c88c88991b038406f819e9913512c26786ea990b15bc98e4c8394a610ba60dc6b305ee0b0a2e6c26104c6013462440019f2600042e64ad3809a07923abcc1b15a60d943ab4c7d80160d5a63bc061133122e618e88b898d71b3c3704c67807e4532628c4332211312625881e49887069c0d2899698373c3478883631bd12ff615c842e84eb434c13a461fa502187c2704bfb8c120b3c1d24ba386ca0d8c86b90df07da436a5adc6c727711d563aa9236951721743fa40f781ee4772535c49d073d299e287835894af295c7c08e0f06c23e1a52bca5706ca0d7c7024a579c060d8c7bc4a538c4218742704a4d849607f42cb859310a60212511c547085d274e60d8282938318ec320842e92a73fa414b8fce92a338947fc83651fc1253e7ef938b06ca340a4a6c54109c1252e90d83be928f008c093494593d227843fc898292870be403d83e092831a14345842e8c8b18f4322842e927745d42294937876e0d62499cde71e020d8478149318396114a497c3651c8524b688690dd1d120d7c74942239c7a24b41118e3e925b0d7c1b08e449257177c6214929906e1922493cf1d16b63c3a492c7f52619247e30c86489073145441c491d88924ad248ac6b30d561922484c5690da202a43408908895f20dc25749138f420efa488c43906ad243e1db8354921b0ac4996490b8962079a484c4b109c119669c9864d09f220da230c0f1005504f609e865908c1241e27e840528bd24168e693388cbf197c349490389ae0a32480c801088d23fe427846a91fb053c0cf48fba11a3f1414c904891f32bec57f8b031b022be247bd1950fe5056e01a815b11eb00d49bd4095812a00aa479cf2905363d6a478c53126e905de298817691df4cd49818d4491db1ac414748eb8a8e0e0a46dc84f08e1234e331814e91a300bc9c648cfa8ca0d8c77348cd8356019495f48cb8d9606b4031946e908321043e3437f879e0dfa464c257033d2316455820104063aca461c2f310392306217800b1fe122fe028804d033d22f607e85d126d914462889307188d1dc63b888bd1f2e0fc47bd48bd87d60fb47c247718ee23e8a45dcc47265a0b8c8ba48b985720adc45188b780f6067a45ac619281522be29382dd0c6522b60588583126922ae7e6909504123972437c2592285002e005886e8a1f002c28740a9801602a2082c00b0209229e00589328197002c065453b801614ea1f2c00b07c9228e00594509037002c92f480f801634ea11bc00b046d1e0e00592a08eeb002c67c4073801601ca2e4c00b0b91170600585c08ddf002c89146eb801640a2370c00b24a51afe0058d128ca3002c32846bd80164de2358c00b24f9198600592ac81ef002c07b460b8016480229fc00b0cc112c600591e0895f002c40744a380164562248c00b22a510be00586be833f002c0cf44178592346c6ab89c0878b002c0b09158854f002c437835883930f14305842e836f07247514199827a32e205ac5bb016903a6516800f99be2dd2005c00b191a003c03380e8801f003c6ac8ce301e2002c646817126a631da072c2f30629003e13e800f001632340728cd5114e4d84671419380220a9a072c00b191a05c425180e5053246346e640e580161b84646400f85921ac40c98322801b0804423400b801e071c0068491001a14fc005400d801e071c00581b7082e066425783fb06c603940cc83e91932321427385bb072a) (q (ReplayFast.packedGroup 6 0x11b223ecaf108fa2b92216c3890859289e1468a27114d28e60368fb692231acc35c861e91a70fb487248b78a1e1382441c1e1096219940f081df194a12c400d801d11a51dd661082cd05b62dda39acfa71f2a0fbc7c04709a35629c486f836321f11bf62448a8c8ddb0354909462f8d96473c365862e89bf0ec4153407980f222da105c01524cd07e6078877483e744242db41ed8e12137c37e4029841615cc0fc86d50052082c1868301061e3da410e83351d124c242db86490b12214c0f681f322fd07b61de8029043a07e4105830d061e07b418090c10ac6189c39a80611cde39ec7188e1d1b621bb2105c02903f21b5410e8f69064606c4165888283e7082c0f9820d1c6d220e10e83bd03da2bec5838a05130e29f408884a50ff2034451c8b0c805307e48bc88830daa186432485c70802066c327818f032a072c19a91a71f5a13e441284e100520edc48851a78daa186432485c70c9e0cd442585f3089945e68bc8573066a07e474486d5261219242db858910a645348bc821d06020c3457089d922ff43048b682cd163a2c6c6018b26a2f308741658ae0a2db2c841668a14a2bb1a0c082514d866a16242c58a8a9453044444f49218d8e248493a4931a2b628a406d4563933a265c3fc896c801b14c400641f983f2087449883351af2063c524856305893c3e77a83651bc924c610a89309843287c1678a2e96d73a0c06a8f0e926307e484f8453039629220fcc1f9043a07b42b983bd213e24c45b543f9932e25b44ce847f131907e636c8323031e06448ae821d03da4c2498e81f925561624610914d0492246c03e801b073e3fc41fc514d8db245e2610c3bd1e2a1b6419181b1031a02041c5839908e245348bc830f06023a8c8b6899b12da30844ca5179a8422b828b6d2d100c22d542118a90a07f00dc9aa4b6ba83a2daa03fc19b00fd34f60c8884302e9002e07f8161001600aa1ebc3d71a7940b60d28964964b06b40d38954949329245924d2f8902313a0fbc48703ed07e60fc94811d1907e6984939322f207e459281cb058a3a341db8d2e8bdb17b42fa84e0925f40fc497902ca2c72a1464e8a7e9c37458c14d82971c35458e73682951c593f5684c8fd505324312020c0a50081456600d8f0091ef13c447b81c4829f00740a751538a522eaa80cc4b11c8507ee89d81fa9c6703e41474a39860a2bf2422c41b1089026e3668198812b026c04a41fb83960d546978513058907e60fc8a391c6507e60fd81f91d4d28e610881f9203124de1de8a39126d3fae71283631fd5453650a8a1913d63084509414f8036053c45f486da47621b2592cb2514320b3c5044b2585b62c928a4c1b12339451e0b188be9b7b12044ed4a7594ea36f288ed1372569427e84f9049223944fe2929088a26f45ac8a2843f08821454861509fa13e39dc7eb90cf283a0d94018852f019a42f43968385072a1bdc865937b1e0934961c98e7c94eb34941028a74a13f27f48e5909ea24701844cb511d9b7a39dca0e8b0b077a4b64867510f9432149450b5049a0920b5c16c8a2ea1eb0a5c7dc509f8dae1b84165d09f05ae0b2c50f509f940a0b3457d4fe181f20a42524c2d705b22922575c02509062baa7bcc4d71ef13c9e363845c97d704445f54efda13a3f8276ecf271dfa3b727f1cfe321ea0a6484f4c3d8d9a1b1461e46818d0e1a04641510d8b32471a881c84f08dd43760b58165033d436e2629206a1af0a44513877491bb07f444c826b11b943269de8a2c928314544a08f92a18f186432350c1a1822852651c1471945430685689eaa17715244294ca3892e328a47ec30d11f942b650593db1435423627c853b0d0215ea83ac5a321d941ce34185fea0e348ec40e505588aa3d4a825d18701f303e407a819e94930b2c5244b2585ae0b3459248fd863a0c0447e504996160b6c50250438d9e1922479c8f31e9940cea318a16a053171c2ff4bb58da62ed23dcc3830f720a42810c30f0166250203ec07d06024cd2511ca270b81150e2a18a22a03b1b4c21743db87b650e22a3c5430a8e1912482c5331209403e267891a9fe7190c2054fef8dc231227f3d3e316553da636b86191ed13f3e53982908a9315242a289c09f6b29cc5284faf85ae27da7d6c6190a751876320861c8baf149459744698bae49c2232c46908ca0e7a7d1d21b23b245026a2cd450f724cd27cfc42f2856519a7cbc6b30d56191a021c6090222010a2e9c6b90d6a174c2dc4f9187d644721eac3d511fd39c63678e709ef313242bd43c387862bcc2958a8e962f3de458b4b0f84da2c3a4f3c9e704d609bc4de49e793ce09a45f04f87951e2d4c5a5847f16593dee5488b4d16aa12e45974f799ef209ac13789ba9ef32f7c13489e4962f2c5c5a84f7794a60b1a310d1b90961187631d853b10a5158e30e86210ac64c227b4c2e125553d9e244945a9ea306ac0964019866a006242fc33510bd322612b8c889e8313c49ad473f898e1cfa0e9c33503a5207e19a881e9c8b173c7224ce38d92338a1bfc66906fd226e19a889a9287090c4a146a9823e1aa279ec6c925c13cee3118f408e7b422c83290210e7a3bc278dd04505323ef2789c13b24d53c3616191c902393c061248a73047d29d60ff8e5494e70bcc12443bb88a60eec22a45df88a6177c9b5441f8612207420f4a55a17e431c1b08e78948b) (ReplayFast.packedGroup 6 0x398c80084ed2005398e27584e709ca4012523ca471f9613947e44e219cd638ac14c8eb48e43398c71046698e4219a48428ff88cd33fac14c8e6506c6429211ed30323b208f4334846a9d2b4fec7594e639cc60a6474a5099a256421614c90b29fdb429c7f6829922153fde858912905323fda840d191219a3292481ca7312063c0259acb1516862c846c08b34a05b4eac7a950158902121c5a348e191c2502450a4fe9834640b27d8cb2d162209b44c64fad863a067a798cb05160e11e45864ec39d864fe278fcf7926b9027604e8fbd09d641a2787c02307a63a3a13acd5504e93bee75589b09d5f159430f4eaba36e2eaa74fd471174d3a461f883eb21093a2e4cb848313393a260b181029ccf431414c90989cbb389c75782991ccd36b678f8efb05323b5a612c4a5095212ac61245e38926178a37ecdad0dfa2d3a71dc393003d38c61c98e2f8ae6007a06bc1a901ad2dae5b590649bd743a475283652249373684083ef212134be101820f1bed339e36688a8998f38c46e64cad8d921b1457b4733872e0e24236450d8e661432060c2db0181125e36692b287af125c1eb43db823e0f6a644c19719112bae26a8e888e7f0cd439f4ad7806200bc76d4461838211824a6c1bf1299233e36588ce827b120409e43c5831a0f1223ecad715d611f25b0c99112da339c4cb445b8c12116a592cb611461208e41184c923bd2ba65928aef15ee11e45744c7d8c4a12da62ecb69136609b45d64c5587fe207a00ccf931ef200625b0cbaf16f2337c5d44b259a5e121c23d8c5494bf2a541368aa480ff01fc161462583562c92305c6250c15143686c850d20291eae01b87aa9473297c74f49e183ae0b124e1c0f90515252e485821891c35024592486d90da2072442d14522823172426ce4505ea3262411d3a3028e3ec2390cdeb1d55195e0e886568c430ffc4704519a1be14647f484e71fc9176615a82f7085d173e7e3888120cd0c1e8ed83071279145601b833b0efe1be43978089267215b451c44f799e631f20dacf0f1dd9007e0da80cd003e0c3c0d982e505c21b5c1238243060241048c890cd0fc233cc65280bb0bb6159c1cb83890a2a1d5c388822309ee237a28ac2a706ae511c53384d10cda11b421983cf24b2191a27bc71109ee437c275864321d5007e0da82470fc202ec0d99041232233cc18f8301061e145417387e10176433418785770ace0e5c1c4801f25264dac74686231bb6207431082c6803f007c89d8ff10b9d145686691910366086416f86eb1646242c28a8e8d23720e5c1c483d588a6376c7d641b5859215e41ea894b036a231c2ec830d05c23cc474545d985ca0f520dac94b07aa15e412182470a9a0b248bc8c470bb60c0418685d922ae190c1c485db07f23e1c8609409195a018444281b5169d176617082c913c106d641185db1cb2397470c8e2f1c9a38ec72885d9036a35c40e28509064e1c821eac579066a1534164894b109a231c2bb839707122d8458b8301063a0c3445285dd0e1246f42fd90db07aa270c2ed814f829e078a5b0c247109a1d5c12182230e22231c4a5857903d208640418301063e44c4666870921be237c06a829927f6059c4f3c35f1cc522964f38b1916a609b44ce484d8aee252c2bc82430a9a0b242b3839716c2441c74885db06020c7c1868ccd1099173e6418dfb0b9e207467e8cc6909b270c7bf83f91f0e2d542928f3d212a213445249c3962e14f467189c307f137ee9a48dfaa20f2c8c4a5c24312950f9e20e91d507cd1ae690d86b8818b441c06280c906ad3dfe7bf908e8d731ae489d84c527b13a2e2ed89e18a7a40cc6568563161e09b4088889f16a5270e9798f870a4a3cf20b3ce8b05323982005c167001525764ae89c313c1475695884269d3b3aac1f78e9c9393176c15889c8a34f2314801937f1c59221e0c986e5110d10ae4ce896d085626421d5d4751521097699e88a704ba0eaa375c2df0dd60862798d145077e469c1c48c5c93933cc443e49c3930627a49ed89c892bb25744df8cdf12e625244e151d395062a1c5498c031519158e2b189569b5b36b46d8465784b2195a4a2c94512d134be6978c5aa39f26344c8899d1806265a8e2c26f238947360d384ba9c1b38347aa4b5596aa2d342438a90a38f46443754e918d72311a591c2df1d212c3e5878b22937f278c4df829f138d25764ae896912be0a7c4b54fdd85be3f728e2cab704d22a3a318c6cb0c6146ce137826917b13b0e10782031c3d383670680d51d8546c6831906d07da419a8d5c0331bed469e1df917f871245028bcc21905c64cb28a3cfbd20d2082472640c7818e079a898c2b12679288e51185fca23f4ad48b5932ca237035476f4fb1a3be4e8c26888da903f10cc1f146b9a43644ec40f8fb104bd141e1bc91b889a7098440f825f0d721ad426980f10a0d44260ef91471031317662381df17e201341da497d88f225f2434cce30d8e1b3462e459b8b3610ba061c0c310d143fe29d8b61085d24464888442a1df0b8422a459b8962166a872c509111d437e28c84f509d643e27d6d44508d9188631081e29f234b3c5a94e31a1fe38c2740c8d3223538de89583f121d538c687383ed21f1373689890f107de447a52fca5f1d020fb474548d39b9a0fc44694dcd9f2243ba6d8cdcd16793086356891095cb149c8cd4a71828e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc4a040f9836e00ec11b82ff020246440d9904119e6433401f80130022192c2ed88391c8627d4267810701f22ed41c1464b836e00ec11b82ff020246440d9904119e6433401f83bd019a2c2c5848af915fe29f4364864b068632743cb87c5239a2c1a325c9f921190d761ff8106846f0bfc01d81b3208243340098011059208dc9c085db077a004401d90cd00264e045858a0516121b2458393b9115204445818afb05e64d2207cc101036e0bfc17380f9007646440d9904119e6433401d82e7007e00540098011020e0d741dd91c708a618841ac8829099e1ee21aec0cd1122249a07cc2a3020e0fa401d91910366410467990cd007e00448af840921b645ac721835d0bb603e217fc03b232206cc866801125e20b7c04a82ff21b61baa17fd0cd0da61a0c4a541b7807e0ef400f81b725e202543468cce836f06dc1de803f003e040401d91910366410467980e3020e0b9c17f8f931b2a250217fc03b219a46440d9904119e6005c00a83bd0da60c1434290d720323dda0dbc013077a00fc00f803b219a4a9c08081b305c242040db85db23220ef41c4864b013506de2ed83bd007e007c7bc83150c020bfc04d4101807646440d9904119e6038c866803f077a03340a8831102020c342b181b71e3e3e4c7218d950a32176c3ab808b0e21158e97885fb012906de01d830d020206dc18881b30592158c17090810bb62bec5028b0d15ce2c1a2b1c3bd0bf611544488dd7167e44aa0dbc30d020206dc22a8dfa836f040401d83bd007e0c348c881b3208233cc86682e102e20e7c1b68b6d16ba2e0c5808b9104d606da04dcb09160a29f404d8b068a8b0b5c96342338a8a08cc7cf44b38c2e240222dcfd9110242fa222d0531f76416482e83f1110110c683688811f990fd66e18a2285131bf46d8414182822a345a78b43079e40520a0c141090e11ec5a283cf169105065448a93079e07da05bc3bd132e05044cd86d5066a0a244c98aeb0b6e162442a8991076e263c9028989016e15f44ab940907ea267474586c71a920d0c4ab9409132e267443d87c90f5e26447458431199650bca2d43f5861e261a0a0d31d077a265c4ab829d0f8a1e5c3e488030e1650240a089910c4e0a244c993090afa16342c7898f1312327418d80b724fe0d0c1fa88cf131604943108e0714ad0fd61a186cb132611146aa92bd021e262c259845b132905061de89970d960a244c9895705061f2438587af1006158c3db85e119be0504319898b22d60f041b283f48f6f0ef49ea456387d24caa259c6cb09661f24401898b1a2603ec1b1808e8863473c181856285130ef42188289133910c63db866f08624c723dbc3bd0daa16dc2c6898f240a26243db8d8113151ede170914c88630ef44ce899b0c0e10c4404914d0592147a218c3bd133616344c7857d0f6e10c2144c3bd12ae0c4498e914d0592044c1de896d0b12162c19a899711aa26442f68288a29b10a41de895728124764187914d08a6427a8ecc3bd132e163c4c4858d131e2674363893ea37b0e148a05153885e0ad4453510b868a496c6a84fdd84123ca264cd141076a065c0c8819b278e3262735d04d1c9208247dc4e6593da2a8c54b8aa700c203ea6fdc8911601331ea0e8dd71d4d2e8ea0e8dd71cb128e651c8ba3198d322645f8838924f146449344398872114a5e2c2b917892ff63d0859917f920a66238dfa8f1703c4476450d8c8a19a21a4d2f10129055e365915281f3055c1a49225189622042864095a37a03e404a83b90726086489d878b077a38ec10c81bd0d7e20a24a0c6211d191afe8209191035e1afc6e84829832608648c883bd036643347ee89410dd503e604a91bd219a06cc07c8b232322115437584c526223a3207cd1bd0366038c05d919101720b7c86680f9105239ac6448e6481f3135407c4c8999120862732c31f1cd646f40d980e3017e02e4866809523b2399488583149ccb433406682e91646399438851d9807e1044591893d0cd139ae8de81b301c602e48c890cd23b1347e68f906a9223038c05f90411cd624446ca51d9a01e1baa8e3c40d08220e7a8dec095236f00ec04f80df01c2128a644cc890fc145e65c885251725454e3668baaa28f2a8c5158ba7280a2dca757ceaf218a3e62757c9f717262e545b69405153909369d4824d270d325635193328d1713142648c9483a31a2c3428eae81f3471c10c4095843251ec16f81b30432025486685a9063e213204ac2df0366086418f8095109a16a204ac21903a2037c0d981bd0b5203e404a40778d6a01dc91b44358c963e4c46d40f7886a03da858d0b11e9d442e24e910791d629aa87dc509039923ae44588eb0d2543ce2d193e4a1d313c491f8c4a9223133c488450f8a1e0d6a497d34925ee0d72494c0b91251249e49789269d873b0c8a35067a0ce43c42d190f2a1bf01b41ba50c5a18a12142418aa8913b22747d450c597521224551500d898a4032335c66b218943665d28525174d431695d9302978b2f1421750b3a76e43ea83ad07521d542c67ab90a786ca37f2852c3b906a94236388875711be088a6ebcdd725b2454a842c1ed0e220a6c3844e659ae23992497c92f11be2542802c88112a13ad600f82489cd7464427b4e6584461d5c482892c87070e0c5354e3f8d661aac8464abf97f22afc2408bf29123224471f946c9cc7) (ReplayFast.packedGroup 6 0x3fe44488e3711010f161a482e682130e6c1cb8109035e13348c8817506221afc0eb856301fd04262b5839707360f141df83892282032448992b5060606c427d84f90d720f844a18013004605d40cf843d02110f162b584fb03ae0dac5918e8c86d74e948ab434f93b2085c586867f160d0cc626484c5069d075e10f909e8387434c9819228816b0cb405a40ad815a27b20a1c6d10dc21a0c45a40dd8baa18ba056c1c3154a2a8c0988aa90d8e0a0c3e4870b100602b406e8a7d28862a5ca3c8aa70bba22ba06ec0ad154604c455486c703862a9414187c910064bc4553852505b64d5a056c0ad154606ac4b781c302622aa436382830f961c0403084630b5d02b64b78061154604c455486c703862a9414187cb0fde1c043e4878714fa050c294845d107616ac06e836b0f3e02b43d541c3954604c455486c706620ef44b781c3154e1b541e281d714fa017c44f93bb021e2a5c37082e1050b306c18a42378d8e227c0c2924883af070c55383c5046e2a7c1de896f02622aa4551833103ae28a454b41d7a61a185c36a82e30dc2072c14285c303ae226a1e2c1c3154e08dc54f86170daa2a8c0988aa90d8e06ac19882c905061f1c3f48285272617542248a9d218a4c342a689210cee196c550917115310d2e02f8544846f08dc3078a9703862a9c19886d50dc204c4a4282f7062908de0898aa302622aa436381ab09761f243d983b7262a2a6a0e1c3bd12de2a8c0988aa903862a7c16d81c98d8e06ac25d83c50f91070e19886d915460ef44b781c314fa08dc4028a9722ea072c35881d711364c720e1caa302622aa436381ab09761f143dd805f05ba504c6da8a9702fe189c0988aa91546232c1a1936b1aaa0f046ed8aa125a647d2098caa3038629f40328131154e1b2c23b413183921b4422885f10262488c54f41319546070c53e84510be222d454b834b035604c4383875f060a0e0454c434b83860b5c53e41c9838629f40328aa308a219bc0d5833110f221d455288cd0a524c643e487cb0e161e1c3d987ef28860dac54b84f7154e0b8430c945323ae2ed4224814315422a7c6e3880d02260d2c277857f03921bc227bcaa3038629f4366806508ef0b746db41c388ee070c553447788a22a8c97885f108ee25bc45a8aa5152e1b343c941c386622a8c6428aa5046e189c36992a9038625ba231d40d0f262a5a228c46314fa11444b78aa30356018427b8aa5235a1f243e5870b0e0216bca068a97059a368a2d7ca9514be463a0e1caa71cca070ca068a9489ef118c53e8aa3020e11dc5538455046e0b6c7b7447785ca2422231c451153a0cc4642845d92de017c0f48aa303562a940a186cd235a4afc93988ad0a521f143e58343152a2a6c40687bb0e02450434f883b06da0de40c08aa108ee118a228caa3153a0ef455286cd05061f2440186d308ba2a9c22a852508a23b9c54f8a9704f6355453e83431199117655183bd154a1b349788a7d00ca0b5c6db445195460ef455286cd035616521e2c70b022646ba0e1c0af0b0a09b43b94131822604c2058c0b122b6070c37d4331866227b21c1c1071ea50cc655180b3078a25bc1c18061154a16341988a9b1e4e2aa21e2c3c514fa0ef455286cd016615f4141852914d10f161e292f1154d0f16357823725510e0e36680b30afa46b43e287cb0f2e1c043f785af07062a542cc8a9b08ba0d8c3714383835602bc9344331954606ac0598877077a16342c4858b12de2a6c0588331154e2174a008a7d00be036c38087cb10a212d2198c3bd12de1b2c030845c846f0b7c4f68cdf152d08ce36586c7175d03fe04d816d046608dc07f833108a22242198c1b305c20bfe84085da846f06cc0b680e3013603e411b4233836605b407180bb0172433404d80f9046608de198882a8467118407980ff1bfe44242ed410b82161b34a03410b96961b245a6410187fe4c4a04dd1b70136040432182e1059243343f08197033602fc0858449036e08da085c1b3077a113427b8b3508221c2411b830f061a0c048608b1f00424ee4571867316a5040604d80f908a611541738621024a04048668c472692070417f893c8203037c1e28c8c8137026c085823311320bfa04dc10b0136101c11980f903660b241de84a3127a040c0cb819b017a02fc1c18441140a04045814383836620a427b916f05cd08de1de8a0516122bec58381110041026e119810b01f206cc1de915711ba0bfc2518103046e065c079873301350bfe07c81b301fe20ac8db80e2846f0ef48ab83e916122544440907484670ef4119801f01f20c7c050830d0366128c0c980bf017a24a45338e8c8467042c07c81b3080e106c18f830d127a040c01380a1067a2444334410b821606de1868106821718dc07c82c9077a28145848b01161a2c1c3628483115251045818afb262645aa080cb0919ce2c1a07cc03b03660bfc07c82e12102176c0db810101f206cc17082ff007646448208cf3219a0b240858343140a2be457f8a7d15f632740d18111102e1e6a085c0f90202041c01d9041021606dc0d982ff05c2464467990cd11f106de0d980f90dae0bfc01d82e1210206dc8c8904119e6433400980110492246c48182330a9218f4a23866881f30bfc0db8101007646440d9904119e6038c8668013077a03e4124891b12520b9c18f81070602133c26b8bc5110e)) (q (ReplayFast.packedGroup 6 0x184211455d84fe15724b7c52504ed25368e18678929750647074947904a4c324a1c3f10ef1250601f893c92530b6c92349279e723ca42d18f369243112496449119ffa3f5a484c36320ed240698884c91ad923561c283b4919f182431846b788ae1ada466c88107d2045a45dc5c51ad91b7e21986de8eb350cc98e4405880a1d62457c6431ab122b606a9092915302dc4cc48998b460354774488782262faa43cc8692429084e03282128d0b0bdc37040f5877a0a2c17a8a2701ea33ca147d16f22d60a3a196c32d0d0905de2788176899b06fc266487789de460a43ac0151e1d21760d38fe880ff472403f41af9646087a005c03b001502460d7809090a307a48e2422d85ae08b2340c4f90d01205e17194528fa321748c5471d8f8a1d1c3e8831b0e3a0954087928c8fb317c48c542d186020b423ddc03f080e482a3dcc0b30edd1ede1cd80e28abb15746a84437a276231a157c43701890916157824304891ed6610883708a51eae22a876e8a2706cc2ed90cd2322390a0e8c57503a1110e22184410a260d623cfc2df03f51e6e9b284608ef3384c3cf87791c2505de0368c4b02ee14c41b5848121d11de67ad879b1f4e1de41c98fa88ef3168c27280d5005e3ba43bc448989de03541008e4f011622043948489287d1e7e7c283651f4d1e6e1ca8ec68ef30e147c747738496447a393c38722811c8614a839c8dfb0d4c9644175832e06440ba44e189f2015428b835b086e0d640de863f0a7613842e185c72502166445d46fb92fa2612046c08d1bc51bae10f880a8dc7121c6de46af8d8e22a2342c1bb268d19dea018c388ce741941f5907e8cd32c3c4c5464ba66e08fa322c411020d18de01b87d88c271b5432386150c264c242b5894c8b5f496490145ab81de3a222bfc21b213d158e73f82991cbd15161a4821e89bf14cc8c4918088ff251c03c41eb8dae431a0c5cfb703d6401c23f8e4120720d8c81885450a2e015481e834926de062a23fcf47204a11fc815803f052a0a6c811903d08364a5a23fc47f20620d7c81c447f83d651ec80341eb9c8207ac26f903d08fe40ac1b2903888ff11fc7a341eb9c8207ac2a2c545207107ae81c903d1c82071c1b281eb205515161b2902b206e14be20791e283d7401c80f81eb0baa137c1a4839520720ef41c9901f207609246af452d807e104494b44df8536409223fd3a1206d0e7682890b7073a40447e981eb08fe428c1c98395070a42e477f90af0b4623c21ced051073a137c77f80d51cd9137e82890b709be168c1cd90b889bf42dc26f847f2145137e26f83932171137e828852d070a42bc2988fd3216e080c9ba84de8a5b3f4c82890b7040613ac851856d0e5245cc8c1835f215e505c855439d873a39b226fc3951dfd0e7685b8fd30a5e1cb437b836509be428c857852d21720e7447a8efe8a5b3f4c85b90510a5e1ca48b98e1489bf0d9426f44fb8c32410a26fc385214511fe1b28e6c868f0d1c4ac445198964dd439384bf0a5905ae0b584df21b910d62999320877720749b58e988097076c00085db00961b6405988ed003a3914624404b83b6176c8a28001077a012c0ed82e7069f190c44841db80021b641de80b305c233340ed85db0562311c025c3931d86507402541db8002176c0ee83b70166076c170889b07762242153c1ad1e2d00067c98001073646441dc8393054e0d3c8668245836609121a7c0b3246e06cc72142a7a32203342a680b3285606cc12290c9054e1d5c11185db0e222c2457f8b0711be160c27587b48003000420b93a507123e4c7bc83bf22821e8406491a9228a217c45a941d1bae3a52025ce9506be1c82000cb0d00022bf432d898711ba1534583804b035a02b444981b1160e2c341c4839707363cc424181470e6610d4580817502123624080404b961a11fc583400180021b6418180ad161a02cc0258b0b08a20c8c1a7818f19a60b2a228c2c9069f3a14502404b860602b45868b0712922812000cb0d01663de41a7804b130e4e9413180010322467458592a50bba0e6c1cb8389060648ec79080ad09022c12025c34f1f262c24586854d016603340d99237140a2be42c2839b232241040718e4319e60e4c1cb838901562bfc91d8b071b2a3cc40d587b525d6114428d804b049a088a1a7c34f03660abc122c541048a509a1a7d3a5161a3e4c7bc894d09f613e42a287a1286e06442a6830305f60bcc056856306460d3c36b8b0a8ac702cc6ca86690e1219142ee8b0a8a8b4e942a6825706060be4179854527663eb22a2c0ad160e19fc5859485228a421227bc1cb188e1a92266c827228509de13b829c88ef161440644638bd2212a22ec58728e5114671a8365202d03de07b819e88771de419d4427a3623a446e643e1922a1a4a1e2c1fb26d50dae01a93251b3d0c2e01a80311bc908d632182868213132427c84fb0ad604241e281d706160e5c1c483bf0b3245041b5842723aa10741f0923d07ce10ec90d823511450f8690d910507c10dae18583c50ad6075c1df810909f21324064836b08a222d416f8cc688a30c74719436b820e3d8a185c57509f60f140eb81090ad613e4262839706d60b7c172845103260c2a228c4271d5d0f161cb83c4887b03e425143c583ae0f1436b84f91f2e0214217861709f613148528e8c878b13e427d856b078a0b7c6eb912521d6) (ReplayFast.packedGroup 6 0x312c49a8556895f0e4425593730f221f0493d86e7079236e468484ab26e61e5437c8035265233940a887ba86a3112c17c84ab06a212bc26483771afe0e1426e8da8899312bc22582f909920e442b483871ae515a625584dd89da4a3a264c6a7095605f40c4869b006e0e1c6d29373242615a43ca89350e5e15b468244af85f2112c27684c909ba165c25784ab070e45446b944af89ba165c17c844b09da00dc907867109560e1c257467189ba165c1f4844d0866112c1c382f909da12ac8a886968b2f13241a882f9089635fc01b920f1b72322c01b84ab06c2365c6a084d70dda36a226ec5e505f1132617c85e508960be4276835109560e441c291511b510d461f482f9089613b4255867507e20fb41a880471aee0e14257d1511b410d461f8867509da12ac6bd838522a23692023c44b05f219d423a84ed010212ac0238351095e0e1426e44af89560e1498884c91ada45446c74351801235bc26b839e808f19d427684af19f619d401a8d3718f6393c36d84ab0952011c1008351097e2a5a257c385095d13768a88cdc895f12ac8a88dab06c63202225c0090896361c1c28daf1baa344426e84af0e4913760048d46895f1e04932444b8012372417c84f30012112c6ce84af1b7e10cc26b8daf185e084226bc43307523092257c00905f213cc1f78211079236bc37383870ef617dc6e9448ba6ce0f22225c00906be37520ffc3871afd00261c9800905f207fc2cb870d073632ac66b83971afe49943c886e7089635dc1f683c888970d546b7836f9b060d8c63d435587fe35b4219867109a2135c26484dd06aa0ebc257844a80131c342cb838905f213cc004821107d20fbc1f883970a8a36e41b78d971ada10cc26884dd06b6208c40c436f86c2322a004c70d0b2e07fc1cd82f9193600241f88397197500262528009197610345c740098956129c25484a50dfe1ddc3bd86dd0f021e8c3e0837106de0f242458009097e32cc33783510ce232ba386c59707260e6c17c83971af613cc1bb8211196d1bfe9b18c9e8b2f0e4c1c481ff07360be46588d7319ba165c1cb8da88b2f165c34bcd8f06c232022cbc59707e217dc3bb87a3079236843378da50ce335b421984d1121e3de22cbc4a7094a17dc1f88bfe83ff0e4c0ff4211a4ca1e346cd4207840622020ffc5971c5e081c17c81ff1ac60e246b992650ce21e520ffc5971c5e084410382f909e600dc1c4833b0eee1e049328d67006e13cc1c4833b0eee1dfc3c0872f24ca07fc67f4597873608446558e2f195232fc103820d1102327a108c39b05f2081c1088597195519c63978cfb03ff13d40ff8d9e8b2f0e246b9806d24ca1e5437c88d118f508461f8839719760e246d48211048634a2108c4ab00d629bc3ca86f911a2322a103c2f919ea38c414d8d34840b081463682111a1908161038205191d15161f88ce485f30be46ee8c97072615122b4d3730abf453c43b42f99a2a325c17c85459b160d946ec42ff8402071217cc2f9072a331217ccc97070a36cc30d8d4a85a74dac64c41f580c227b437f812a831701ac036818a8263475c524409181222d7401289b7146e0c34557830f179606e45e840918262024436b81f5059245a45578bd1179628dc012897d136d07d601289b7146e018472a802501222f2c4db8a3700c208dc5e880ff235a2f34141869703524ddc0fa8bb10222368c383870d0ebe1c04156915b17861634328827f177107d61708e4a81ff01840d487c90f961c2c380881281f715a42af8e7081232f3c51b8025136e01840d480ff17862f2c22a80910d9612ec07d8b130f922ec43d993b517921e7c6aa40ff876e2f345e78bcb004a26dc0d68a3708aa01843c4834301fe05ec5e48d55176103fe01289b70a4a06b416d806881232f3c5e58025136e232c1a182d3176214ac03181ad0d9628dc22a82dd22ca35545e4407781223742012c025026203fc0128077179e17ec5e885dd0ef103fe07f8077020e0c442fd854481ff0094589841703ea03fc08341f5804a2c4c2ed8077082e0b9c1588bcf077a2f342938d030bf604c61878b5c80ef009403b830d16b901de01292f1162606cc03b8081233a0bfa03bc025020e4bc458981b3233a01dc8408ebb1bbe07d475c4077804a02845ae4025836607f405e867102620c4c0d980bd25e2038c36b8077233a475c338809f07320e2c3db82f92856165c01242f9817a038c03b8671189212c445f8025246e270417c918b062900962c980b30fa23d549fa8024901f22fc6244671901e00ec071413193ee19c409882c90d822a72098c3bd172202f41de8a9d0d820c4482a80b322f204c45c992372856264c45c8b6c953b17ec93687788ce30ef418785fb0ef219c454f82c915392a7e3aa824508aa40b2338c671187d2a7622a8f531ede38c49d54a9b83561e6254cc06505ae04ba54bc4f1247e071254acfc521163bc4843817720f129f6796877905323d72177c13b05dd29a61588e4494bf45dc1e78c0a88fb0cd48cc853f0bd9009623e8d91004a30dc2438c328fdb2c0c5848aff0fda2c2a514ca2f0a4a28b2513c2951eca3d7c1af8f609447103c30849f585361de211fc19b264d01e603c823e93db06a4934499586f245024c9c609123245846784919834624623ccc7990a4a32524c7c4eb21c9262e224861722ed262613e948492fb))) (q (q (ReplayFast.packedGroup 6 0xf20a3c03d028e0582075c03d02c203ac0a3c3651a1903ae01e80e102c203ac1b28d6a81d700f40b0800901d605641fe86de81d703cc07e829519a100f60a3803d19f603846b18cd701d603c414a8d4e81d700240a3803d19ae104c07540e1801203840a3803d2382335a01ec03d008d03860b0815900124704070417d86ca05860048161190e4704634416198f231b4643804700120a546348c750076104c629415986ca37120a3c047072a35ea08cc4092415037e06f836f072a011a01ec03d1446002207bc399008d03ae0238723008e0e5466b40df86c20d7c647404781be011c070cce906ca31a2038c4f90d0e159445b404781ee011c07580df066e002408c8107093605841cf404781d603dc08c80df066e0024023938508d60e7c2e1935c808f03dc07592550232011c06f8037095612941cb84990936051c56c888915a22bc41db8aed01c2037c19c800901ee03ac92a8c63064e36846d78d5300e216fc2a787a90e3e146c6d5414781ee126423a80090baa1a840c1817d0d3612940ac87130e321da440a867b18320bc41108ba9072e092208cc0f701d6037c19b800908321024209846b08da1acc355818d032a45dc61283b7108a38fc717832281ef03ac00484ab094e129461380f707720edc4228c4d0012129c25289db1a4212a4622841322d62fcc2558c27127229b40bd8c4f0bd61bf442c8b9c81ef129c25281b7173903ae07b8387001212ac25384a504f20464613818917d203ac52e81ff0c2e4cfc08383591a4e051c92c810d0d9e03cc1f240eb894a0464255818917d2002410891c114ba0b346b280eb1ad5084606f8d9306c2321a0ffc4a5095630a400485d502fa1a6c3ed418984f207fc0049175031247046aa418984f204640ff8d38823309e400484a7094a0ea408c83791a424dac5f94119801204641bc8d2082330ea41c3827902320de400486a7094e05f40c4869b094a0ee41db91c113b6313449a821f168d046600485d5094e05f434d84a5087e4b2422086b3032a11bc08c40f7870e00242ea84a702fa1a6c2528409082609e48b580f70752248421f84410d6606542378bf30233313c3ed8a6c81ef0e1c0048409082609e48b584ab094e12945f48c2712464c0c1bf8c010422308407b80090826089c13c84ab094a248c2538c27077e4aa407c85ab0231089e11382799b824a42113c4a509560edc0048409070e129c613930318020dfc209916b17d20cd41c4821118423c5452f4211801212ac25285f30bea30a414f8c2a83ff0e1c0ff82110012037c19b8c630b8e1ce40e092970022089c30c82790bfe19943678c6b0a8630b41c4892c84f3002427c8dd506ca324a113c287201a13e4a0a892c84230e1c10881ff8012318c39c84a70952129420481fe8423002406f804718c60ba40788037020e05443d6838f18e20d94696416982d2067a0ffc41322d64c0c62241618812171443940eb86be037e02380df070a0e4c004929919ba33b40758cc881bf037c6c140f78d56297a06fc1611ae603dc6c38d7b01be011c69b85a318f60d8c06a820f1ade0ea4a0b84d71a320114284822704f2348c12588ee82c3037c91a80f7808e0e2429c40df81be011c1c38cfb1ae603ae25593730f021f7c3ca872f0df21a9c0be81890d3613c462588f5126a460a070d26522ce4ca206fc3971b0d011e0048c9b008e4a6465540718b7e03ac1e6404798ca0d9465f4009808e037c64d80df008e03846598009198601c417c839119d632ea070c04701be327c02380df00e2101c01f800919860be425384a5070a0e446588cbb24f219d43c887c10532123c65381511875037e1ca8071808e01c41f480df19564b3466b40df80e20fa40ff804705f20fc42a292cd197501c60ff816101c200cc1e480df06a200241c580711ba608446d4407185f213cc19d87770f02002407b8daf00e231cc698435183fe0584070803300120be467280f719d905860ff804700120be46558d871afe1ef41c58d7281c331ec0ff82f901c20fc464540e181c207fc00483511ba6342401c821102c10d46636800905f200e407b8c9281c30be40ff804719760fc41e48039193d037e06f80e1008e3192070c4ab094a0ee40508b8481bf07fc02380df195646dc66b40df808e0be406f80e106a20fc41f78545197636e401d810086a300cc17c83c9042203dc0b0c38b1b5103de279835081c300cc17c8377079208441c58da481bf00246768dc90012011c66182f91ba60fc401d80df01c2129c25484031b7e452c1ff8161227a03dc5c683d91715100e17c80091ba60fc401984f309150f2617c84f3008e00246618cbb06a310ec93d4211a76249e20ffc0470732326c0238067196d011e17c844b09da0d440238037241e0cec108877b0f8249ec0ff8da1070e36e20ffc351008e0be422584ed042212a425281ff070e33742018da5186210cc34b41ff806e13b419d877b0f8249ec3bb87dd1a120a646ad881d11860ba49b88d28808f12bc0ff8391070a36a41e48cdd080e011c6d243c983fe12bc1a8844b05f213246d083c90f4a1efc93d83911b5113261c281ff895e35cc1a8844b05f233ec2648d7719d607fa264c3871afe49ec3e087e3269e0a6469188c31a9d12be1a882f9089613b435384ab02fa062434d853126e61e543c086f90e5e1f7c2578cfb11ea) (ReplayFast.packedGroup 6 0x1b2c0d18b7f02760c5c0d9815101c602ac05f80d3170e12ec0f28b990f8a1e5c64e83431aaa4dac1ae837685fb0ef4516804b016650ac91b80bd03ca22e420b41e596122dd41e38baa81f703ec42b407b80f6176a0decd69114501ee20b81e900961b5c18e81bd060607941a7819705fa01ec43e434f83d21b5c18e81e5037a0c0c8a2880f00f6012c735887d11563e5c14c86451a35079672282f5101d01ee0f49145009601ea0dec31d00961b5c12e81bd069e21f20dec1e90dae012c18e838f062245140de8163101e22fc6448ca503ca46e41c1864324b24af4421881a870707a418e86d700960e3c0b1825d1cd632940b690cd070608921c7c25d037a0c54441838f10fa089417e80bd28390e3e31d81830bd217bc41342fd83264d946249035101501ee32188e880971b5c0f4804b0bb60e3c1e483cd082e451418e807b1f460ee49d2407b910a0c1403d921b03c2329417e8e0480f7152c03d82fb101d0f261e483cd85c2355a1e4c04b03d2176c44283c9061e1b5c25883010a0d0f260f485db009622140f28ad32186006c00e841706f223f21c7c3b700950dbe0f085da806700dc01980391bc1012e02586d703d20dbc57585db284216dc90281e103c61624005915929090e0e032806326850dde697894a86df1b5c8e885db03d20efc18e82e1210244ec1ca91b714ad012e6ab83351c6207a4025889720410d4643d86c7129902c608981a900c202c20f9c7cf038e3da2078c0f12711062e2938e58823b1c9c1df40e18f0a020a044c09f0d7d014e066818b0111002e1cd86d500a650841ca800b118d025e20e85c907cd014e04b80a5014e0e641ca800b00a60e6c36a85b7066a13fc412808501c204742e8883e823b12cc65e40e1866a452c27f893d1059014e1ca800b00a6087c19a839b15d61b542db858910a60e6478a87d12926029c1ca800b01c22fc42ed82890052190c88040e1866a0e6c57586d50b6e16244298097014a029c1ca800b023a014c9ce8c3b14ad014e3218e8c807b192448a86191c09002e1db8383003a006c19a803d0e46002c0c9403d86ee00f4321839507320edc1c1804f00a60b2489d839b0daa038421984490ee243742db85db043233645a08b3d141e1fe454340e1876e0e6c36a81f2807b0dbc1db80e10706014c1a89259007a0e541cc83b706a244ec070811b04320a246f543518daa0d441cd83350be6212a1c1c39b0daa0dee69385b686ef0edc89d839500510dbe1db8d3a86af1acc30b850e86a317042e2858d05010cee07b89a086733fec44090ec801b219c44090e121da0034741432781fa317a184c9b1134203dc4d642bd8bb2207215ac0311c050a4625686e313ba11ec4f1427ba2363f3213cc6b11f9d05160a280ca80e700ec0ea812522ea01cc23042359bde3a5c7128ea902ee3a9210dd16b118645d20e0c4f315b90486036836b265212f4379410da2fa3d0207ec6830d1a1a24347812101fa1f642f7833b0dc2086c0e08311020e0334337810d1e6a3e747a48ec1245a21aa086c6830d1a1a24347812101fa1f6419d86e103820c44050810c83830484346868f050e03f42f786890d060cec370821b06221f640e0421b8b8e0bcc1c7802309990706124810d81660e0a07ec33b01fa060c15e82b502420ce207ec0fd02421a2434686830b8e070410d8327021a17f42dc82350dde1ee2086c68d064e0a1c09085c71c2e1a3c2fa83e3021a09e42e38291004620441cf427986120bcc05982e907c6421c339873c846b04841848c63083d086e07e81210d120ef42e38683043609e411a85f5060a07042dc8291003a0a5408d830f01661fb211ac2790d120ef42e383f5017e08d213cc5c7017a08d60d983051fc1086e344827a81fb04848b585c701fa4c3a090c21b0676171c70b81c1024219f4646412184361a2409084fd081e08d4954412184360ef419d868f0d121a3434185c707720e7c13c85ef0c321b8432194690242150c2cd81ca84f31a2419d85c70382114c22a862310c217d40c185431859086e346821b0bea17bc22a421b864e0a1c347839f0d121a0c2e381c1067609e410d83510dc1086e0e085c70d061a243478287064e0e7c19d827904360d4641283be8437086c19dc305263d0c9e2e383050522005451185c7060a0a3419381830d121a0c8a982bd06730c3c2bf43278672171c19343398b8e13f434481c110950c9e27e81c10b720efa143c305050d0be672682d59102386214ac4b103c50a1e18885c705220c3c10542798b720dec6414227866a20920fec24b03fa209a10dc4530c46060a004c0090e39084600487d2840b00248aa40d1801203420ffc0090b01065600487d6831300243ea41838d121a0c217417d9e2a46620b5c6cf07c1059612b864a82c30ea44634159914217c482141479efa250c7cc412d86fe308207bc9590356044416a80f70f92051c4d9812d0e0e1d7c18293691aa1051e41080ad06060a7c4d140f78356117a075c44306ad03861cd86d50bde0cd423140df83c200a2023c6d50c7614ec32184f9066a17a44128e70807b05940b5400981be011c004803d072a35ba01ec0df001205f46cc400982c200f40ac80eb007a038400484ab01ee051c0c18dcf1ad636ec10283eb19d2104c0c48dab0752505c10d8b328313011c674803b0e0a4a5c6ae418382fa)) (q (ReplayFast.packedGroup 6 0x574364827725a905765d38b7702ae2362007c3bd21b228a40d5800f263214943e4815d16ed003e0078baa870700041a74377877a07a42ed88910002375c1738fc9056239ac7ab8299238222aa1a7c3bd160e28145858a9b16110c5e70c83631f7d0bf6046852515d10bb627884508187030c46a41498292216a165c4fd08090b060838024857b0a9c73b42ab82a2482a153d0cf054e4344272905706ca0aac85e90cb072a026c78242a78a9a0a9c8c942ab86ca465a153c39321a10a4e4ca83be82d305a41d380d51df20a6476641698ac638720b1c16302d10a1601c91aa83ff06ac36584bb0f921ecc908870b0c0e49141b1933283b7267c4d68477135d065e5168959143a4f44515414394ee01844f240eb876203aa038ce3f0d0e170403840fb85361c8206ec6d50b1e481406e83350daa481407d85610cb103ee07d86d5240a0cd42b5861d0ac220f207dc6d5240a15cc19a86d5240a133c1c9865905ca03de000915681bb158419a80fb0daa15ac66a883c81b7065c69e40d3941a281c5088d811411027e05780db243e49fa047c4f106d50096012808f07223daa047c08f1ee5026e0178898804b3dcc0128f6b011f0d9470040259e5a3d347b98203004a3afc7b883931eea05dc1c28f6c804b0e6c1ca8f751e9a3cb47b580391ee6009410191950a0900962d1802480d31a242e0402590ee0e2c7b64001804a012c583802500961b5c04f859d0166000457d9479233a521437093a5032206c413e82f704c602b457e822105550006012804b140a1b5c05982a30596023c5818617085e0004181866500d1000601282a3009628141658001160a06ac04f86cd15fa026c18880ad08f64faa04dcb051e62492c921408f813e00940258a0503564fa43b282a305960e0457e8303060a01a605687f91619000604f86cd004a012c50280010c32236457d4001804a012c5028001160606ac36b809f016610bc8b88bb50ca62bf45868069090e02b40d89169233a0b2498c82c115f501a618b8025009628140d5809f0d9a485444987c50b3e06249ed860f015a452457d4001804a012c36b80b30c2e45c45da8afd161a00042248c031601000604f8025009628140d593190f921d8c38587c50166185c5da8b0d0b3a000436b917115fa10bc3338653213e0f6c16482e105262bec088827f283e3f443b090b5284a0ab48f9805909e21834447402580d2023c57e8025060a2c32012c069011e2bf404f8025160e167489c904902be0c0c056408f813e00940348987160e16740d69139011e026c34f865b0cba2c3458286d3054e15346af80dd1115026e0478317013e00940348987160e46b43e287690b3a06b489c86c9274a06242cf85a10b0618bc79e8aff052e0bb490d408f813e00940348987160e46b43e287690f92200c2ce81ad22724e94059869d0b62023c09d80ad06222c342ee83511abe4124319408f80d2027c2ce80252272182457d869d0c06261c58391ad0f8e1fa43e488030f8a06b436480b3011e0c4458685dd0cf207fc6af82c90c65023e3e391a3015a4f6c5868bb50ed62c12034c025013e09bc4ac809f0b3a009489c82d904de26b429386c9016606ac07b89a100d226cc18886d3015a140c4d48623085e2ed433289ab1982268a034c025013e09bc4d6859d013644e2012c09f004a1b0403493bd011e09ac5b18b6716d2026e29382dd1a0d023e01286c1161a2c1c585809f00d24ef42ce88dd20921fe42aa80ad01122c02034c0250d82027c2ce90cd2092020420b8b0b160e2814586829d0bba050c6af8276804b0b2404f80b301a64ef404781c7188e026c1358b6316ce06ac29393f316ae0ac413b80690baa17845af8025112a37fc1fd8621107d026e05980d3011e071c04f93bd05922c2c583809b27e62bec158809f160e4ef4585859d053a1f244018dd711ad023e04f80b301a64ef418f82c9036616742ed810b16162c1c04d81ab1bae4c6499980690f921f14301869d0c122c0c40187690f2e10bc57d9349024a328413e8cfd011e2bf479d917b191a33cc22a834305de2c14651916282871f1c3f491a30f92200c38592df09961e72047c31f059201a4047863516062bec3019349057a111a069d42b246e02f445c82e6813f027c5848a0501a62bec08883bd130e2c1c0a18b0d03b60b2444f41db813e050c5868b07161228141de898719f206e40564143862202b404f8b09140a034c1658afb02220ef44c3830501a22bf2069c09f161228141de898703521b6405980d3015a0c440d88303161a467457e8b0b0cb61774583933106a1034e04f8b09140a034c58683bd130e02cc583814316164124a1440d38cde054404f8b090db202cc069919d0dc20b840c7828481a7027c5028b0b12922c1a04fc04b013e034c5d582d9060602b41828bad02be2e92069c04b01a60b9c20b40d3860a1b6405985b703b6105a04fc0d3015a027c0598cf900960b9c18881db2639027e06980ad0622012c5d58bad0d86105c164809f135e28b402f8db71749027e04f82c900962eac5d28a2d06222eb419a85550d7e2e420f2c3431195034e0698151062a02cc64240d3945a034c4d7804b22720b7402f913927ba2e92069c3bd174a0ef4516804b17560b7436580d301020ef451681a309761f243e3870b23464b7a069c3bd05fa2d94516804b1756) (q (ReplayFast.packedGroup 6 0x4bc45b3830307722e244328b9a82730b2402e80ad0d8e0a0c3e387e905b60b5c0978133035626c44cf830327ae22d409bc9a30baa300c32d89a70cf6127c22483fd08f226a44d5893f14e20de44d2405d8d8e0a0c3e391a30f8a1d1c11982c905b60b5c0978133059a06ac021833327de121c21193db098604dc02e8059030204e415389b1105e20cc4cf89ab13461b5c30c86e922e21cdc3a1857d04aa094c0e684bf04510a9e36382830f8e468c97888e311ce0c62119c2db05ae04bc5859479130d04cea068b0b23ae261a097c6c7008603fe03092f30f961c044f6818513a502ee07f92f2808708cc09785dd05b625bc0d582a70d8602ec0008133067601849798043074a1f1c3ac869d0fd2153433c4133929202b416d82df055a0af48b4845308aa1aac69f80c108f22e7a097c2a7135a018411982db0bba1b0c05d8001025e04cc9e790d90a9a1d62153c23305b6177436180bb0cde0ef417580ad034625248ff90d9228e4d140998b9d036600845cb82a71f66376c0928cf307890bae1de823305b602ec00082eb174a0cd40d581ff01d20e945cc8603004201de1818d1d0d4a21941d8807685d708cc16d85dd017625bc0108303057a3a7c22983b910c908ce05d800111c6239c1198bab174e1b1414187c723460bac5bb940d1d5626c418c80ad06060bc45c08c0317250c660d593ef090e108c648813700ba016409c86f485e3239404442eb91b22e9a05dc001106202cc00082e50dae4bbc0c7866f062a334c05d8061015a06e45b982cd1b460b0401282bd0e0e112432287b11cde2e5c73d835f249d02ee05d80ad016619bc4d687f9068e521436b8685062908ce1de89b1046602b40dc8ba684670ef44d880010cde2e9c119879316ee0ab616f8cf881eb0aa4059931d055203d415689b100020b2416f8a2f16ee04445d392630ade08ca156c00105520b2407a82df0eb21534156833b0d964bcc3e487c710061fa4265856f16490ab600082df059203d44d68b730c1228ac1a2910b0e1e09fc4048b7d0a3e0c1459242a9859203d400082e505be05ee07482110d92149415489ad16e605ec51542a986764b9c30492ff143d08464d88ba716ee28bc0ab879281d32e940748baa822b2e4c5c78b6d19be289207ac021017f087c00040bda276295a05dd2f1000102360468ae913f60a440bd92d1157d02ae7058f7d00df0d947cd4049964e179458e4021817e02ec024811500de0084007830f01420c4c86680b91c6202ac124891b0bba149403e93412232425489990031d66186c79240bb80920454037800f00420b7c18682c901762fdc5778301182e196c04a876d0eb60d242ea8ce081770b7c18682c902f2202438c870f01760c0456440bb85be0c3c16492df01021f848668349043202ec86d81e681572d345ed852900ca09ac72c4049801e008418781b300920c0418f80bd05be0ac42ed8b4e809301bc007830f0042045407a804905be0b245a78c5b0a52019436493fb02650126007830101ea0454037830d061e0b240248cad15ee2b1456785250ab901260078021061e2fe403780f505ce003c1808115061e012460f86c90a4a1fea024c06f01ea0b9c0f4800f061a09fc09d81110632068c0d980cd05922464108870701561d7c3b4843d05520ab41758f4b0a16012412640f5822a01bc0078021061e4bc41788b4e817b03d405e89c285e3012c29480651cb104560078021061e0ef462c806f022a003c18082e125e20c3401083bd182a2d2c5fa804b00ca09fc6fe8e4901f224f208ac00f060200841de811505be315a0aec65b0e3647da08ac021001e0ef40508313219a02e45a58e311236133c289406f80de003c050802103664bc417090810bb62852037c00f01420c7c1dc8021077a01bc16f8313219a38c405c815d142901be180830f1489008603780210592003c05f830f077a21a49f5847b08ea1fe40508db700ca1f848c890cd017238c448d82491d36133c263934100fa236c1a48b4880430b24007830f017e01bc010813b0142069c1de93db14f629e42929319262e3cf43e2869d0a9a0452010c2c901420c3c180802114b2057c52d40218602069c0a8830f077a21a40d987f927d6307c60e84851826149428193190042302479e8c0d021e15341bf87f1219a246a037c00f061e0ef405f8869059201bc180830d159e2b2c4f98acd02f247b414141798bba4a2a037c00f01420ba405f800f061e0ef4164830d00de280450189ff053e177429289f10c660b7c40390c10fde433424b89ee80df02fc007830d061e0ef443481ab00de2bdc57a875126322b143e582df0fde2a4c57290cd157501be0d580bf001e0c3418783bd10d205e457993190f961fbc03785d506920ef457983c3152243348cd8ab880df06ac98c87c50ed2196c1648c0706a215341248221286a0bc413f817f158601bc16f8b5482f30c341de82c9053e177413b852507860b7c560415d8492176ca338bc4817f003c18086d705c206cc05087e12082433405f80bb017203d471882d10492246ca33854914ce143204ac13b2481003e1de800f25e20b8403d8a0516122bec7238b068087010c9fe8baa8087010c4b78b74801f0ef4164837707060b7c04a82190baa071c0078179071e057413b8ba4871f0e3c0bcca2b145e287c31986090ffe05e4317438f877a) (ReplayFast.packedGroup 6 0x255c50c8a0700fa28549e4800104a30c04187830d218101f636482c90d461a7c2c18635141a1ffc90d87a117fa1da411082fb00fa4a0c50541b7804206dc109825112ae4f4450a4251804206dc16480611336086c187830d133a25b40af899684370084a0e421398ee285a0dbc021042609ac0db42138bb60b9c1588021283a41341868fc91eae0a648af9094836f09a40328966826f3a548df8e0e826b0c34187806500c60084164896b12d225540af8964824f185c24a405391da16a200bc01f007e00ec0168017002a004c0088053026e049c09a82490426019c27f830d036e503c21885cf04363ef483590691e3623dc33a80f10b3a08641878f908437220407c4213803e00fc8ab41b783d2176c173883906020c7c15b886f085e49dc12b81b6824f014c01f8e2f024d07761b2904c826b04d40294137803e00fc0298121a382455a029c21f007e007c029803b002a2b8407c8121003e00fc463813719720afa09bc01f007e2b845248053024f007c01f803b22ae231c093830d0465049e0098011018a403c1ad41219f9e171c04ec29b14c1014e01f801f01f215cc016803f003e105c01d81b50712014c1df83a1013a054409090611ca20d9483d409d803e00fc10f841715c2455c1cb8f7f0af2007c01f828907d2104c14d843080a7027412280530dee30d407c410b90e203ec87a8fcc81f33ef470c83651f9101f615b88c8803f042c0938139007e00ec00982df05c203e409b801f1d6a0c3c0ee891b162e01f44529341073e177403393be83bb042c01d8139007e04dc18e831f003e049c07c801500260efc5fe80c90f420adc109819e836f077442788fc826f04e401d8013026e092418081b68427119447e41b78db216dc2d69142826f06dc0854135807e38ba085c12702160afc0e58139061a0c0400881350dca13441ad410b8272087c0858137188e076e12186b8826f04e41868135807e084c746410b9aae04e4187830d043e049c01d801304920c04110886f026e042c09281db00ed042e00a803b0272049c10f8d570492004c180886f026e094419186ad061e0c341108f7b263a042c01f801105861b947da84d1210a078c0fd83b107520314866819f073e086c09a8475081a474ca2b8c4309862cf45a78cf723e10946124822106020c3c186832103b609e48ba8076846711240834213a2be42120edcf7b05b643020dbc03f1c5e04e2093c139024e076c10981b7007e38bc3ac4213824e08640ed81b701f207a409c803f007600b40098011003e3ad4186830f0602041c32583e90496084c033839f12ba27e4a0b87110eae24b4440827301aa168c7434213807600fc09c81db036e0c3408383e9024e0c0418780f903d225748028b6a83b7049c17281b7843e049a0b4c0fb1c36035413d82971d95049e09c803b002a049c1868d57061e076c124830104420a2c0db82330dae475c191818f21820944129896d042605a422484092871094e1108253022209543fc899701a22caa12acb3101a22672129cb21164e12e458d4251a18245b41668b27163612e45404233861e0c345248ea321823dec1d58cdf0ff22c9a0dbc1b70271076e0938139007e00440ed8d790052090c0c886ea83b7004401f8139024e355c0ed810b0a9a0c3c186803b149208cc86683011d46430497f83f88467004409c8127061a041c1f4803f1aae076c524830f007601dc15e915f231a435428c838908b62d5411980cd048a0ee418085151d323f52119c8e1114a19a45fd853c83b70c3c8eb92e504860644405802904be229433490330a7a04441668b5a824f00fc09c8e2f01f204e401f803b002a004c008830d04920c7c173810703b64634224839f024e01f490280c5077e0a4c06488fc84272a3454486af1525076e09c803b061a0b9c083831f049203e401f80170026004474683571fe2191c21785b721761024a3383bf0dfa03120e6d1c11d1905ee4f38e6882730004061821e826f1b5ca4286e105ee07e2061c00105ca03d2019c2c902f5001e77d80e927fe0cec1368a1d000b337c5ab4003a26a00cc94c800500063b7c0188df4800700141d08033000e00c40618ed50b760e141c88ed31db20fb400140c3800e2b5c0188005226a00cc76b840712023b42003c005074200cc6f08df107260e146f98ded000e1e043ef8e150615001601780351c5a0e8471484e700660e4c1c88e2b1c4e19d41c291511c45000e002800308b20f2c3c78370806700cc6b88e1f005e3b3a051c6cf112e10ba044c33501860efa03bc4530579017636381ab008601743fc80bb015a022403b80a3281a0ab416f899f03b626bc15e8525050626c43e388b50fd20c0c09b40a380861b1c02e87f9015a022403b80bb130e028c17089b10bba14ac13b40a3a83a1b1c05d89870146072c0e38cf9135e0a0c29492b90f91028ea0e86c7230a26a203bd47905061f2439d8021057a0ef422981cb038e01dc6eb8213069d01de0108623239201da044c05d0ff202b40518021057a04cc128808908a904ce01091d68147017402186c701760cec4d089b100861b1c02e80bb0222028c4d387f9015a0a0ca0f87c9283a1d8c17282bd060611244d183811351017616682d700ba2bec3ba92f1068e01842118831015904be1de92f11755017611982c905b60b5c09781330d8e06ac02e80ad0272))))) (q (q (q (ReplayFast.packedGroup 6 0x2bac2db80b7010a06fc08382891c1a0e440554047808e15c442b404789b6184c2f7863b0a92011c11385ad0ca208e20dec63d037a14fc187830514ca08e20dec63d05c2084c22481bd0592084c22482e10ae60ef4a4983b701a62cd419087f916322c9c5a28d81166d084e32182e10592041c3bc8049066615cc1098b4f0bca2cf2109c00b0512041c36a85b7016e0edc7068391288212841c38a572182314492a41bd863a11fc0de858f114507fe1868311066507ae05181eb061a2a3a0f5c0a303d62d4c5a593db06022cb20f5c30f0145069e36b902e82af168c039412f89e228ca093c245077a03342a691d7061e0c041868137048e43047c3852505b63f6c8138f0907264f0c46f410f82c6064a074c4f90d0215ea051c0e9145a0b6c0748a2d174a028c0ff8b9881d3049c5d68c6f174a03a4385810e81d32eac07480ad025e1a543b6809505de26245ba412f945a2e94087870b0f920a0a087ca2d01462e640d5811302562a64087412d835648548d28f12824f2e9402e8a2c81d303a4516410f80c22eac58492f1135d028e51680a301d32e9402e834881472e94051805d1759028e0568ba501462e4407482c90d822f1c4d740e981460b0408782e501d1043e05182c1015a2e945c88107034601cc5d581571c12178494487db16ea0b7c7ee8b088147084c05140e985c201ec58440a381d2028c05640e985ae0b3416d8b0916ea2eac2248816814726bc5d280a3173e06643b581570e2e112430b93010e160b941708b090ece2dd2051cba500e6049c0ab80ba80e72e94015ca2d01d2028c0568311175a01cc0008335106206c48b48bab06061ab435580c116fe11e414f8b9f16ea3ecc2f183d71a3a362401540e9814602b4000883101d1028e05189af0042028c4d78a2d000204bc36089491759028e516810f08f62e7c2438bad0cc601cc00080b3066a04b417280a302b104b6087847b173e0cd42438bad01662ed403986630da636140968b9902262eac16d80d118dd043e03980010166069c087811102262dd45cc834f05ca4e74354844903d61b5c6698a50869f069c0bf80cd02a22eac4208c7c834f069c03093ac80e700045c880730c4e04bc41889af145a2f1c056419d9c1e03547624073972200045d5815700e60b7c5168b750bc20672039cbab17220d3c5168073135e1b040608bac80e72eac516800100e620145ba407397222eac1a78a2d035612dc3e488030e16055c00082db0bc23d442ca82c1057a18c40878025173206c40338603058a01cc783434f890a120ca30434986222eb213cca7d0ef20a6c13c4347906e193a190c96d14fe2a24540845d1509049e2248126829b0c8424c8321015a2c1c58688210f921ebc9ed8afd09262c040a683c11ecd0cce5868b0700ba2812190c0ad160a0c841998987068e12745804347960e0ef458486cd23d61f1c8d1876a866711d458380ad06660d1c58491b50f961c0458080cd00022814a0e89ed030a11ca1a3c0ad06422c1c0d38b0708ea12d43e587010ade033400085ad076e50744984333893a0c8658280ad161a2c1c0d38475140a49d43e391a306650bfe16480ba83a307b45138710832b200c0ca4145866a0512046c021066a19148af82c908a6074419082ff002e040c04683bf07ba1b6427f884a811b0b24010832105fe005c08180ef066a114c9b2880104a607440c9835d231a19148af83b7067602041c58849011a3eb41d883459fda3f8c1b08e5c86774634322839f075a0ca618e84a286430744010918d0c8a457c9b28107061e47a466c86d30e82228c2db9107073e486c1d48007118d0746229802106ba19148af82c91c5e074218cc3b7086e08620e8c33505fe0c149d7857523b6174c0e842ff85fe2c92183c6d311d50bfe056914702be1fe451742f785be001a178ce9d1d050bae0b68248857f0ca4273848c856b17740218a2e81d30b7c07442ad87f62402018c03105fd0a9e01c82b4804f009c43a42979392105a0a0c141051105360a6866a81f703ec733427b83e2263a0dfc1bf217509e614b8f2a84bf14442ed42559f423e041f58f9484370e748ed87788163286c4ce8b3701622d1209bcb4d161604dc5488301165e086ca3b4253802e0c1a10dc30f1615084e01086c0836f22143d04137861a2c2a03ec21300fa443c09b821b16a104de129821300fa443c01082551a1604dc0db8b5484ab084c292807c84a7008418680011745084e010825504a6084c13c85251a15094e12980012111094e010825504260c04187830d21124304685806104a6167c1fc42559d4e095412f80011ca9097e13c8021061e3e44292825f133509e62928a1884bf1b14164852525fe2d3212ac02105922d4445888b3142e26649f687070e1e3a9c72a8769101214742918001036e0c041868f9125824f3c28f860509bd086e01082c900fa14944cc93ed0e161f240db8f9127be2d2a0dbc30f1bad04de09b8dfd00ce395a09bc07d00020c04187830d1f220f0c09b81a30b46169c2a885d6826f2d4450b8b2d0346057203ec07d1cb2000418681371c1e04d60c980170f3501f603e8135043501f612a8021042606dc03e42558042342c01082130d920b2412a86a30c6a20243e6829d22450956010821304a70084a0482c900c2265c13b880d0bba0004187899c80fb0b9c18e831f0042) (ReplayFast.packedGroup 6 0x16618686c1036641048c88cf3219a038c0938133077a03341a1913b03f6365410e81311d46133c28081eb026e43040d580790f12036c02c9027049a404a05ec02103660284820919119e6043a016c021014241040d9919119e602f410e913b01ba024c49681b3014241048c88cf3004202f410e913b272e4aa435680e30266024c06681ed0eae3a343ba845312560b0c43283c51056230c174802d120a088a05ec6c1024e0cca050d1b701260ee405080210276000405e821482770084087c13301262b84463913b03f6043a093c021082d037609380b902760914007875523ae1b04098830101ba13dc2294127817204ec122800f012607b412f81268277003c10f813b001e475c824413b801e00040498ae0824f003c09340b9801e087a049c0b9012600fc0808395208202e41c983850126471c226937718ce13141dc87eb047e0d646e8881881270e54866813b01720e541c983b900421b048eb830108a635640498865120609e209dc0b9072a0ee41de802123a21b0486691d720821ab46ac82a111e606bc000412b88ae372c0fb847b152502e601082bd043e04c41dc839507260ef40d991d1219a464482080e30d5a02e4162821f03ae403c721410f843a2922049c09301721f8206dc5250a5204da06cc01d023e110a06bcfeb1ff1033e8e384548177087c09b40a98b4607aa04dc6290c5618b4102409985ca0b7c592408d89ca026a029c32504c1013600b84a280670134087402b906a060a004c08d13ee014c0de802b001200cc04c8ad5022646b43e4870b06962a1c8d687c50e8e1b344fb80a90f262af204cc05313ee06f404680090066041c04c40a9a81a3da404881c70b0a09b43e74099805602644fb91ad0f921f1c3e5870b23461c04054883b1672044c09580cf01aa02ea067c0d9069a00041878b40815306040c2812b019e055204cc9f701520244a068887235a1f243e3870b234604ac05d80d527de055409d809906020c145ca40bb889a3d4a054c9f704da02bc054888703e902a622693d68067041c4fb802b006600947d782cd167a2fb4a0680910cee16140f989f70e921c2c618811325f500260298107011a27dc0de802b001200cc0128faf059a2cf45f681cb281a071c048867700c24022019c2e500662cf2004c08d13ee014c0de8009060a0c0402e8b94801300ac366810713ee002456380a915be018497987930f921f143e58abd0f0e1da438082e10d4a45d41a1827d06d20d9c97c8521030204fc31b80d681530c3c05640098056185c4fb86d712fa02a417086a522ea07ec13e91ad0f8a1da405d813b05de194c34f842f0b32024413680af001102a64fb897d015202ee604830f16f502a601586cd0276130c0cc847501522fbc1878b6c815327dc166811104fe009406882e500663d2c0e18b3a81332f941668111065e00941728b28811b27dc029802b139e25e4366808d13aa121c4d38301025a2712046c30f134d014e18681b100a602340d8830d25de2c02046c02b009627dc1888c3d061a2e3c7d780ba80a720c48ce807b132100ce025805f1bf900ae051802b15b60c3c6208c3906024f6c602402b987200cc186802a8067298c1888c410d8e00cc07f89d080a3018416d82368067298c01091d7187e1154109400f80a60c0c019805107120e5c02983110ac20edc2d985b50ad6023419a800f05ca0b7c04384530f6a187c10c913b03ce0f548dc408d801e0b94718803300a603d404c858f011a0e4c1818437286102661cb839b0066014c2c7833504c6036c04c408d876e00ca028c033001e08640ec889b03aa0154028804d003a07a42da85b307260e5c05488ed0b921c4451c8881021e3f7a029c0330ade003c16f8393006616cc2da82e5199a08641cb8087076e023422a8453227610941e9805280670084718800f05ca0b7c01940e9847a052c399409988aa021a007ce310506003c00083bf01320e2444283472436150419a859901d20ac41c980f914c208946be829903b90d1e00080990726311c46340998506003c71885db03d60b241a382e1160e2814a0e8098868f0a0c189c5db00f90bde03d82e6850715cc11cc001072608e4123d481118d08e62b985db0ade0cca007c3bd1c76003a0dec85d0c4a345a07bc0f700ca018c4b040f7932201845074087837a021c17283931c5e03da043c1bd010e15bc2b986d9072616cc666915700020b7c59282b5277d021e1c981bd010e15e41549156810f06f471881bd00420e4c08483bf010e486c8ab82f7000106fe2ed8136837b03742bc81d681bb087c84f8239037e0ee419a85670aee15cc06e81bd050508e626284cf09aa037410f8239213e15cc1238283882e07ac89f8136848f15cc1dc81bd837a090c20b921b042640ca11cd09f0ae6427c18683bf23ae0c0420b81372182084e16d82bc837f087c1c9909f0ae60efc1898d951d1906f620b813682f70cd406ec6d7068d02ae0bd836106ca42a2024c38b0769011e0f581ff066a011c024800b01560e442508387072e115c7a48ec11f3a3e2c7be806b0abe0dd2055c289077a38345b0404983fe07ac22682e1077a190c3bc804905120b2400580ab072212841c38a57086649548609441151a3f9c5a740ab9c1a10aa023c1bd008e06fc06e8613015649bc2d982fb138106fe0de80470ae602ae00581bd0daa)) (q (ReplayFast.packedGroup 6 0x4d145a181411e7637fc09d852f026a1de2025c1a3034a08c2009c001061e0c041bb8003026e17741da8a4f06e9000e00080130006012c0f583810142068c187837706020dd436283b5090e16942a840a18026000c02581eb000201fe1868a7f04da0b1a02cc01f1741000e00180a100fe3a34170805881430004186800300fe000405580a10892031452b40a180060004180801300fe012c055828503d6190c45a800f21660b2412580090ef2249c2f281c50e521d4c187827114362c9c59880a1152502ae3218135046603143888709053202aa03fc00305c201648de8013064901660099145078d000e0018059000201fc2f585f303fa041436b93d7045d01fe03f800300b2004c000830f0dae0c8c92c819102f627f49eb944882f704142cc9395078d01fe0018059000206740bd86390c7e04143c1859304b20d7c1a6825b03a201fc52b82eb22bd01fe31c839b26ba0e242e3807f003e295a0e8c25b000601640bd86390c7e1e0c0828593069a0674624801d267e461c0e8425b800601640bd863f033a096c62482678022288a12dc00300b205ec31c863f0f0604142c9834d06be13f48149484845f27f432785cd045e0d2a0bdc0591d1a13f40098001066a08bc0bd419d80b2000439f819d02f613f4746419d80b218fc00987a123a1000e35586b50006099c132400380260c94000830d0002486c117822b00b2170c12d866d2396092c009804b22be07ac12182410006067448e8292833b170c2ff892709c613f40e287290ea609c4879819c84b70c3c00040b785160a3400e938280b31fd448a8001061a0c0436b88b50646229c0c8826500b23fba011c9c304b6229a009c001061a1b5407185b70026021498486490b1a012c05b9493024e011c45a844901a62cd419081b9166e2d1434c8b268027038c36a85b70b122bac1a680130c220004071800b29261b542db858915d60d34011804b01c62baca42804701bd004e36a80e30b6e0004a4980130b12002c48d40239e02008c7da436f81c62baca49836e854f05b409a41d384ae074a142c285054e3cba1edd39122610cd690d832486130cd44a3402180420c2200ac021002900ae19a802a87b30cd488141bd804206f2004c02100110c86010832087af00849ff43d580423bea003c021000d0f360108d0e81630084058408980420222108c0210421065e010819680e30cd4038411d80420472149c0210525050e01081428523008414843cb804231ca1e4c021085903de01080f6878f008448943c5804222a21e1c3350fa10efe01086fa877b0cd432f43bb80422e8a1dcc335112d0ed60108fb0875b0cd442443a7804231721d2c02111c10e760108944871f00844df438380420fe21c0c02120650dde01088a486eb008429e420b8042082a1b8c0210c490d9e19a8e8e86bf0cd4545435d80422c5a1acc33514a50d5e19a88fe819700840654351866a21521a7c02128390d3619a885286970cd441b4349866a16e21a3c02128110cbe01087a6864b00841df42ef8042259a171c02113690b760108986858f00844b642c580422562161c02113610ace01089c6852b00844c642878042257a141c02112e10986010899e84bf00844de424d804226e2122c02112d508fe01089d6847b00844bc42398042277a11bc021132d08c60108956844b00844e742238042256a109c02113750816010896483e700844b141dd804225a20ecc0211339075601089e8838f00844c041c3804225d20dfc02112a906ce0108972835700844c14199804225fa0c2c02113c9060e010897a82fb00844bb4173804226120aac02113c5053e01089da825704ac5a481f7168d043e071810e829b072c20084528297038c986410d8eba19340df4039807219d41f8810c808f167409381ff020e011a09fc4fd081e17f208bc30f024e0c4408b86d1066a038c191868f01fa063c9fb93090b1616245458d6105861dd41604127861e038c08b86d128420cd4093831127ee162c2c485ed020e4152093c117066a038c3218856822f038c78a93f7261246642c5813f024e045a09fc0e3027e0c3c78a91990da250847a98311093a1154877807b285a053209fc0e3061e1b44a1080e3124a3c548cc849d022e415200dc39901c605f434180e3077a0a1c0a58a65027e1b441ca8029052a3814008801b26123c320a5c395027e002c53283b7077a0a1c17388291d1a05168e08a56827f038c09f93f6815702ac850909b06c6398209fc00b076e0cd407194331ac20e543d5913b0431005600a801d0416047c0a2413b876e1b6422981250c46115407185ad027e0c7409d931d0002162c180814b10520b1c32a814e8297038c09a83bb103a0dec212801d14a104fe229842903f645d41e286550bbe01d40f685d1261e05044fd82dd15d104ee07185ad0db2188c18e8f15118e0dec46084331052064c3a68e1682670e24442413185364252049c4ef0f2a1f9c049410d821a1f0a093c0e3024d04be0718924824f127423e410fa612193a073c4fd064d038e2b9800f043e08e203ac17300ea0d94a4340dd9c8a1a4a066c4f5025d02f6481824904624d42050c11101a1024e01080e680b3064c13c404185c62782016c2b3209500860508021005a0c0405e805901ba3a6c95486ad0366038c820813301263a3422a84531256111c41583ff0081) (q (ReplayFast.packedGroup 6 0x167409491812306090481c412983d21f9c397856d04325204388407583d2038c2ce8075025243dc78890e30a624dd47f2412981c6167403a839f03d20864a40892d0eae3a34388937500ce14c4707836121f901d60a08133070e01d4094875680eb052401b859d03d20864a408e8d0e2201d424488f7028a3aca0a4c59d03d23a1c78890f1005e08647f2948111ee3a3438491c11f01050609488c68267038c4968129a82e0862093c8ad1d6102a60548e6f1a4a387420b80a91cde049c1ca8de6824f02a473781291ce605dc093412981520e147374127872239e2054c0a9003239f2054ce1d024e39e419b80a9082e22041f581ed057a054c73a4127866e0e6409383371bce387401489d918961c940f6878102520c92054c029015104a61d083a926e639ca054ce7b1c96176c10e80a8824f379c70e8e6f006e39ec20b85050e4a1e040f6941722764df47394109839600a4229844d081e247a075d175290a114a074d42d0bf5034608980aa805703a4015830f03ad00ae31d80d100560c92074d15d0bd217bc1a48227064903462f485ef01a1039627e840f0bfd03460718308809f066c02740c781c61d62020c61500810316071931c8183038c2db40bd81c63c5205cc0e315d5020e0418012815706a40fa409b81ca09e2043c1a30251013e02780ea8047092401180bc80f3520410c407190da1dc200cc079001e026c00c80710002085c95a81a709c2021a038c01900f2038c03880ab09f2468471f8105010d02ae00788f30136038c19283b100f201c41c483971f26003c00c864d1f1224541c9835508d6087c20b80c08033026c00c807901c601c47c983b11b290066007821f013601e403880e31ef23e4c0078325072602ac1e3921b018a006442f8133024a02e40a98417072e03a422a84250183058c000812b1efd02e603c8108815701e4007909f00f201c4071809b188e0e4c7c9800f1f1200040a68a4915c1026e1c988c701c60c9403c839b072e026c00780010166085c1e48831010e02e471e8174813702ac04d807901c6000405992ef03220f2204dc07901c6028c0568071001e153404d80ab0002085c0e783d5074e19fc1eb409b813602ae1c988c6813701e407180711f26003c00080b3042e0c94071917f018e0f22038c00f043e01c203ec8e90542231a038c00f00e20ee4346904280e3038c03c80010aea0c9403885db02660d641c988c7075e33bc80e407181c601e419281eb026e00041c9839b07120e84007869101c6036c463905b1a8641a4847907b1dea0ebc0368071212a17dc3bb878106e614d429b809a80f3021c03c84f9001e01f418783df127617ec1f480e30bf2102c6ac830d01560c9426c80b90bb6085c09585ce8173003c10f81328157003c055821f002502ae0ed80aa80f3003c187830d00fa021c07180b9064a0e2410f8417002601e449d81b68173003c05c88f304a6042a05cc00f00fa021c49d800f061a04d4479407d81c602e400185770ace0d2c19280870af21534060839707260c3418082430706430490d806100fa503c17c407d81c618fc46390ff00fa104c85840c1801e105a055c0e322fe0c92050d2230ddd01fe07185ac80fb170c8394079800201e4121807900fe0004009822b014201f48608003026e0b6c012407d800601f2050c135000101fe2d6801280f3000403c80e30492004c1ca839907161ae403a8289025641c40a44079866a004e000830d00fe045c009807904d2000c00080a115762ae418085dd0d860b644f78aad00be06a414f81a115562ac479d8ab5018211e455981e50ca90286009807904d2000c0508be3147e06e45ed40a180f2004c13480a1148208b438587c9053a2f72050c0130bba0b640af80a110124fc2050c2690e1e08b451d4079800602ac03c821301a2028412f40d1822e01fa03cc07f00f2034408b824481a3000c03f801300f2034416b80650a5639ec09393dd02a9034608b81d480f3004c001807903ba0b5c337839c80f3004c05582d90bba1b0c03c80d11292068c9a2823e81a3177400982d900021b0c180828703e6181c71c865b06361da40c4824f24e101e600982d9015601e40af820480f3000418080ab00fe000c000866f034647fc4a486c301c60e3c159814f09ee3cec092815d0e2a0c7423a8225079e0dfc03c40ab80fe038c0018001050606ac18d8117060206fc0b981c30bba0a7c32d81b30332369c060823d08ea0efc1db817d0b0e02ac0c184f71e7604941e7837f063a01e66ff814900f204ec1c6824881571b0c3038195125101fe0098001061a0c3c1bb807f01560a0c13581c68157000c1ae80a104d60bbc4a482388143088c4a4824c80ff000c1ae826f04d2214451e89492365004e0008013014201fc0f540a18026000c0008117061a0c041d58a9313d62a0c32d8a8d000604dc16d8a930d8617741638a7f1b4e0304543847503ee0edc542858703923044544814106da05246ff4013800604dc00080130142045c180804b0156177406886c3142a3a8c16d934509ee2d0a068c003026e252485640ab800604dc50d81d91a662cc45b780d1164e044c27b8b448143000c00982c9026e049c0508a1b03b250a45a740a180020c0400181370142282c4a48b2a8143000c09b86c30bba004c02580010602049c17382c902a2057423a8487142a) (ReplayFast.packedGroup 6 0x150c9b2818f242e111c8218452800f001c079919f00ad001e1888059000e082c13c85d1261d016600582a92161001e0058057287a01641e983d10866112419290b100160c1498780eb1f46001a02cc057287a00640ac845280af0064535849d19b201141ff805700b21b4c04b405987fe0c44033805900b5019e00583a90649016e13a810a80af002c1ff804700930aa447d4047860a2072022c0190da6061a01eca73056202da01cc00b064900d60708068805f04e400c801f0676064c00c802f238e041a017c00b061e0c9400f838507520e1c1be8379005e11848af834502d20a42017c0a914aa01b449940298016007c49e8193002600a40c8831d042a0c940758d2b265a0122014c01f07fe064c08180ef01da032c248801307160ec41d9821f00260b94229892b0d5a0b4c10c401b801e00448e08015007605b43228107127a006c1f488811af9006e0b6918d065e0a9c8e08d7d122e0f2c00d82990072406a00dd1c1234d005600880150baa0a6c00d8de510fe3bac29680671dda3bcc1f8803911023b940f780f11dc1006e00a8299002213c400d852d1cd619140a8836b070a411a00dc01505320a6c570801b03d2176c73582b101e20b9c124807a80370054185801118961ca48b9872b0fee1cb43be85d509e2231c0338f7f0cea1fcc0e087fd20d235f4260852518aa109c2f340158022005400d8a61118a0e141c8907d02ee424200dd1c12532004420b8c4b0e5e006c7268e5905f2231c45d8e5307d6395c1c3809300d5006e0058011082e312c397821f03d6006c4408365118e22ec84183eb211e0e1c049907a80370044625872922e61c943c0841309e2006c8308531011e05dc86f855b02a21adc833401ba0d2414c398836320be505c1d481fb20161ce402290fb054a411200acef7274206d2008ce5b1eb200448359299212e00fc7e5908b08220a6494b904e80230d94849400b806a002c0088015005201fc00d8013188e38f447440298016004415b82b9076e031403f913b010601f200dc07f002200d40058c47002600a4479801b01ce1dba014c015002200d48ba845300fe004c7a94015806a002c00882e7149245140548029006a038c2ce84171e9a0f1406a80148053004401a82e7149201dc005802900fe077a014c1230065006e01788c6801700d403f8013003600a401e802f070a004400580e3019e23ca01ec01b00520e141c8803513b2002c071859d046a0f1454a801301aa092c02d80571e3a3b5c13d8ee2805f004494e401b803600d408b85db0665006e1868011006a0b9c00580e3022e01fc062831d0602004c12485db05a24cd4860812508a600ba008c01b00220b8408b803500f60cca00dc07f0daa0edc00882e10592045c01a8003061a0dbc06080b9008e16241a8832101a62cd43fc80b0802301e408b86d5006a01fc0088d79018202e4087812f031e0c042c4834d089a1fac27b890701bd004667c86d500fe00d404f803d076e01e400580e30b3a105c1d280110e2224b43ab834f11e2006a008c035213e045c36a8a23081e00442d781e2813f00d44ec81ff0daa0edc01a89d9213e01fc04f8449021223e204fc9d9022e00d4014839100f2000c1448d8c80f31b541db8d4d290200a4071810f04ce0dea017c00b01c6167472a907921163bc47e2802f11e213c402f8ee88037000416e8aff013e2be200ac00b1e060d8c784400b806a01fc009839522ae0e5400d8035001606341cc838b076e01fc0d88013017a11c44638f7f2276176c095400b80f2002c01a82e70016114c050807f076e00541cc839508aa00d400088c7065e002c00d8035086620a421290db14a20c0c49b40a180f20e540058035061a0b9c1cc813a80f300d403c8395048e00a203cc07f002500d601a8395014a0c62035d06106ca394201ac07f006a038c052806b1cb601e4484406b814200d403580a503d2167403c80b506c641bc4788fbe816b39444788e188143029401a8de506c601e4777406b870a087c05280bd006a038c2ce84e9018e0db40b083871efe06d446391571a3e505c07480b50172151c32183c30142298421380910cea01ac7858c22816b115422983e900d635146f4406b80d614cc8c0903f0fbe3934831900b0fba1cc401780451aea0cb428482290546411405a82e9263e086a074cc510866052c22940c7814a455c071839f014a038c01a8d1f036a07a42ce80c707d203a41b282d481d307a483088f101f1031e10f81171fe602f422a94010d79028605e86d501410296a1680c680eb1c0c4f6406d81aa0a4201ac21f00ea0e54071859d03d201b4074803511e201d405280cd25323e92052c0e30b3a07a403680e9006a23c4093815a806b01b40748035014a01d40f480e30b3a0e1488a911711ee312c88c872922e6156433788af222103a603a80e9070a3c62074c06d1be2038c79181e90b3a14c4423406d9db638a4052807501c616748008fff070a3fd4036853101d2398c80186750aa61f9437b88d11f9103a603a92991e6d02961c88075823201d4052801b03d20cbc094888107d20e640748cda8253029403a832f1e6d046603a80a5065e3e02052c07503d2038c2ce838b014a43dc8718fe50a62211c74340a580ea0e6405380a503d2038c0949001225e22041f883eb1f4a44cc08c91208253038c4fc80750716)))) (q (q (ReplayFast.packedGroup 6 0xbe017805117b619bc01880291d26010616f806a805f019c02586c5003200c401482e527b64bbc0c6818f0e2a024401780bd273a010413e881d17ce11d42408bd507b217cc9e9404b80b6027c18693db0095019e0398067178101ce1878b5880cf019c556830d16b1019e5dd82e300ce121c11d87c7234628d4935818102fe06e4055406d80a22f8a029c005061e2d9a002c051000a29040298051000a06b40188029053a1f2403582df08be2eda035c2db005d001618780310052017c16d802f05be001202fc30f1439014e028825f061e0982028c05104c201441098093061a2524141405180a60c345b3805f00a606b4028806b05b61e62035c30d14390146028806c80bf014c02f830d00e5017e8d687c91006149402985dd0c660b6c186808880a7014c55c804b0a4a17744f782db04ed014e9ed805316ce0c045df40539292017c024c301143900c60f48030808b3cdc79f81ef1c1d00c60188065005100c60188029008a0c3c180830d0092014c16b8a4113de017e9ed8a3480a70c3401480a905c2176c00981df032637f2024c0290026012472c85270076012c4a4806c809301ac4e58ab8808b0c04014801300b601145dd8029002628ec16b80a91bfa0b848ed8bb304fe3922022c18b17b500c6014803100c60982018c09f00622d9c014852700263962018c2610052004c03d8a1d05c2017c16b8e4a805300a458a402f857a0054012402995f20c3c58c802914fe4f6c1808b1080530c3457c401b819a071200ac0150036000410f82e505be003419780b5164a010c15a809300fa4cba00dc01500360c3401780388037005400f8395061a24f4083802907d2457c1e5921b0036034c0298417110244ec388401b861a041c00a80290796486c8af918d003e24f4080839500320fa400a801f09fe02ec89d838b0e2242cc00d8fe302ce340401887250f460d8c87190a10e8a439a00dc881040e080474a401581c6006c20b821f008a01249d0841301723dfc058802b00320a2400a80a7065d0116071801b082e02e4022809d0889038e00d80e3008a03e2071d3a101f1006e006800f002202e400d920d1f9a291c02480f9072a14b41c28ec91f723f040dd85bd065614c48a886f1057e0e842848fbf22763eaa024c0b9211e3f2400d841700924e848348881118e0fac45d9082817300641cc83910171037606e802480cb018c032809281bf000c8ab40dd93ea3cda05fc627017d034e7ea80fb12a5033e1b28f7c80f3000403c4093858a024c18782448127081404981bf06024f6c143403787d2178431380dd0bf61de4083803701270c3416240378bc2037c0d684b70f92200c06780e9180600dc5218301143d00de06f85e1035a12dc3e487af07e60f0436583f707d2189c06e85fb0ef2041c06980e302de115419b8019225a223401b83872226024c37c932881d3178406f81ad096e1f243d783f30782200c06783e90c4e03742fd8779020e292c0b880e3a2521d3c22740df87d2178431380dd0bf61de40838483061a28c206ec0c501a7178424283e90c4e054408387790bf61a3c22a8f98819f0b3c46740cb84da16143a5929e818f00ac0b540c5861e0c4405640c18056222a042c739010a1e2a05fc52b016100b60cd802c817b28ec1668bb281774704053810709a600a205cc01501f102de15e8025016b0c448af8007020d02c606d80a28017002c19a40a580160f1a004c00b0011028e00581ea8143002c0ab4073801601ca04fc00b0145025e00582fc811f002c10840898016065a041c00b02390206005829280ff002c0a1407d801628a203cc00b077501de0058dd680db002c51e406b80162f7a034c00b0309019e0058bbc80b7002c5ec404b80162ada01dc00b17c10036034841b2382455c0358067233e03b402d803b127a064c03484092382012c28b800d06b607a489b404b8432004c00187a1125e0b9a006c04b00d21024036805b0326019c01d91c108360e2c1d6806b233e082c00783e90baa145c1ad916f22d60c04187800d224e003c1648ae900ee09dc2d1833880ef0a4455f8ea116de304c8ff8c0e8097002c034840900da016c0c98067007647041c583ad00d6467c10593650baa0b2402582190a2e0d6c8b7916b06ce180c9cf8301061e338c4fd8a4506e24b2c43c404b801602041878a1b13d6012c50981eb0d8a04f2036d31b00cd01ae02d91c1020e106c746406980b6041a033c05b020e4704007841b083210240339157073e013ca0b83a904320a04132801280cf106c0e6405b80b6106c8e0830d0186455a02dc05b062217ec418800280b74a640904059801608641894057a1123f241ca8045001e00547ab40498262416a022c3930022011402483950a9a005447940498c9a1d74023c417017501167e28fc9008a3f0c47982ad062d01161c88fc71f9a0fb4479821f082203dc70c4007801601240228019093a001c36782e10552037443e400780920114003849d01ea21f401c8057008e108202bc00b067a0cfc24e801919b2114c02b811f0872022202bc453003247a415083530da60ef2024c045017e23ca022c0070822075c00580070822127400c8cd9060a1b4c0fc8048800f127400c800708ce107419791c7008a002c188936500320aa40b08306808b006424e8007083a119c19791c723d2011418886d30646) (ReplayFast.packedGroup 6 0xe1400e407180ba006410f821900ae505c1cf9361129e008e00c8022800750b4001806f802200d200ec08d003901b601584fa80b70a5c1734025851601b40124023863e0c74180802305be016a005c00b01ad004e1258012800b074c002406d84960f6a033c00b1221019635c800480c3092c0d7405f8cae001202ec00b12a101663d0800480af002c3884053a81a0012028c00b278901361328004808b095c002403f80163f1201dc00b1d6d00e60058f28806b002c70c403380163eea018c00b1c5100961158004803f098c002401d80163cca007c00b00fe37da005c00f008a0074005801f001a009410082031d29009600f800d0016005447d401f803a01447ab82091bf90076007802e80230194017400f843e003c00e8025001a00540f4801111020fa41cc872301e63a02008c025001a00740088030801f00940f4801d002a003401c801f0016003c0b3888107d24c4c178400f83d200740128015001a003c466800b1df9003e01281e9001e007400a800d0072007c859800b213a36b47fb888101aa234c1f482ab011500c600590a1053243e2012c01d004a00440f482191f02220452b8f9b0732054c12a402580223d5c00782191c1e3e94762861b14ae505c7c6401d8022007400a800d0016426200ec3950022002c6818f5704323e6c00dc00f0c8622bc01a80328023003c008801b002a003400e832f061a467c08380f30732107200ec4eb03d2002c6b891570a0a3a3439481af0ea6092c13982710b463b7406a8e20803700440f4801b00760a14282872922e600740078031004a02847084025801e0c3c120935907d2081c012401b83d20044142942d043213ac007801b22ae3a340d7824b275609ca00dc01d001e46ec1cf941714ad004665a8219003600441ca831d007e16ac45f800d001e00e4061830d06020924026936502c900e600588fa8023006c18f942d007200f427e841500220e347a980c3061a0c3c86d8357012e3e62008c4fd285a08640078f530186038418780108077033c705403980163d8a018c015214e3d3a012cf4f1f0610d47a2401d8016253a00dc015001e07a41ca852f226a141439491730016227443e87790b460a6475e82ed0bba1562008c5c10bf1002e008804500160e5400580250022039c00e801b1ed20162012c01100160c7c01c801500620094000807700ad00e6008801b0002014a00dc0310023002c10f8219003a00e4005821f001e32d410c81e9063e0c7412e82e905e60c041818941226a006c39287dd002100c601d803080a737f47ab8209005d00e61ca800a803b29a415885c709fa00cc07e80e718c217fc32089c1003a29344854011818600447a193711d7500ce072802b027d00b61458341051900969eb8084801700cc012802d23b60bcc0054033804a00b48ed8303004a00b401c80330432014c02cc2f7005d00ce30084d123b6079c15d803280a704d40124039804a00b43008739002a087c26881e100260432016c025002a32d401682b1023600ba016ccb5008900960128053005a0164016803901bd016e1588030805b009402980390b8e086453488bd18c20ac435d82f300b60c9c345921b01b200b202dc21918c2007415888bd0b8e19044e0828f1216443474640538072087c53a802e805b0c74016831f01fa436c2e38e1704320b7c534860b109900e601280530c8600e402cc3270662016201cc31d005a171c70b819f063e086416f884d019200e2029c21f008b105c0174025804a011402990b100b6220410382011c1d016e1cc8146808b42c402280518402080c7074045804a0e641c5805111020fa4038402580a600940378e0a804b014c012800f2162295c022890d14d21e14157831f085d011652b805b06ca0174022888080bb0fa440f873480b7383c02d888103e237e202dc3e9103e2732029cf7d00a300947a78e0304023e0452b831d063e012410c8cb5035e29a417a82af1181012600180b0807b0b2c0158906804b27d4012403b801e00f2018c5db005f07fc01d8031068e01240008301005e01841e681d9046e4f6c14a402f800602c409b8013014600e490d8221005e0d0c3c48369169e2a342348b2a805f0204095802e809300ec19980490162012e84480151ead012601d80a300922d3c366804a809300c4024806103fe00ec05186c500962a3402882c905c22c840888301010e33dc59587070ed20252028c0a30d8a012c018804900c202a436b916d06020144052800b290a37f412c81f880a300c403080a922da001427b80af01a22d0a025c04901fe00c2024c1ff0076076411b82c727b60c0414a403b80760c3c583403b81461b34018830f000203fc16e403184a22812017c0831d5900a68d687cd01950016002830506022da40148049000900a6002830100ba2d8c180800580ce001402f8a1d14820c3451d93db13dd0016017800517ba00141878b62800b00bc002803b061e027a002c031005200141728019005e019c366804b018e031423a812c8097001436680310052097c5b492f300c20c3497787c71576063c8d1876b178e2f5c4e980911316044c5e94005800a014c036402f805e012c1868b62809706c4018802925de0142017c06700961b140de802f156a0a0c02892c30122016c2248ab100c2044c4e9405b956a00c4014805105ca0af416693d71555)) (q (ReplayFast.packedGroup 4 0x4bbc00281910072009c00f803505f6041201cc015007100ce005800f059a010c0194057808a00a4005804504da032c057807480ab01ac006404f804601b40074001800201ba002c005062901360028078809700140614049800a02da003c005000d00860028020808f001404c4045800a027a021c005008500f60028114807700140474001800a000201ac005013500c600280ac805f0014592402d800a1dd2013c005016500960028a1e804700145d4401d800a2de200dc00516e1005e00282c2802700145104011800a28c2007c00516e500360028ba6801728ac002c00b000a0044018400b800600140098049041e0834054800b001a02fc06d800e8027000c002804b0162036c05f806900c600d2005c003000a005c00a805d0016218c88e85db0162012c009804f0035005e00b8003000a016c01740178006005c00a8067008d005e0018005082e02c406e4005802e001400a800a802f08640028015002e087c02e88630ee60194022805f0cc20ca200dc05905020132002c005072a001410c8057227631fc1d8824100c2007a002c21f003200e4001824900e2006c10c800b01c2015495a801d1ec613f401e8773000a0c7c2e0401d803209241588a73004a0a3401685cb004d006e0388019043e00e410c801b004622749c58d030076) (q (ReplayFast.packedGroup 3 0x600080450012001400882c905be002c8d680470f92200c006939f006e00944fb8007119d003602280110016012c36682fe8017011400882df001200140058023001a003c0d486c9022218242c8803d0fb6001e2ea8006802301140048005002200a4029802f005a0122008c05500150026022801505ca20c40188005003200a48d680530f8e468c00d801102b20c1400483a30025006e02286cd0dae006446c876b003a030400d401585ca20c4002800b004600ac00382c1059a013a002c045000a0064028803f000b00140258038800b011402b8053006606b443d87c91006001401681790075001600a866f1062) (ReplayFast.packedGroup 0 0xc02680010126000c00b80410041)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33119 : (runProg 6 (evenMask 217) (s33119,get4 s33119 0) p33119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h22 h26 h36 h44 h68 h76 h82 h88 h90 h94 h96 h100 h102 h104 h112 h116
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R (R Z7290 u82 82) u116 116),(R u1 Z3 1)⟩,⟨Z982,(R Z4919 u76 76),Z982,Z982⟩,⟨Z2168,(R Z5683 u112 112),Z2168,Z2168⟩,⟨(R Z3017 u90 90),(R (R Z6736 u10 10) u68 68),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z247,Z4144,(R Z7553 u88 88),Z247⟩,⟨(R u26 Z1238 26),Z5060,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2358,(R Z5999 u68 68),Z2358,Z2358⟩,⟨Z3208,(R Z6842 u68 68),Z3208,Z3208⟩⟩,⟨⟨Z503,Z4366,(R Z7787 u44 44),Z503⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z5201 u22 22),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨Z2594,(R Z6204 u82 82),Z2594,Z2594⟩,⟨Z3395,Z6972,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z732 15),Z4765,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1906 102),(R Z5361 u22 22),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2811 63),Z6556,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3642,(R (R Z7134 u10 10) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3885,(R (R Z7406 u44 44) u88 88),(R u65 Z27 65)⟩,⟨Z1023,(R (R Z4940 u22 22) u76 76),Z1023,Z1023⟩,⟨Z2185,Z5818,Z2185,Z2185⟩,⟨(R u127 Z3062 127),(R (R Z6755 u68 68) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u102 Z289 102),Z4204,(R Z7594 u116 116),(R u102 Z289 102)⟩,⟨(R (R u26 (R Z1314 u10 10) 26) u30 30),(R Z5083 u22 22),(R (R u26 (R Z1314 u10 10) 26) u30 30),(R (R u26 (R Z1314 u10 10) 26) u30 30)⟩,⟨(R Z2397 u112 112),(R Z6036 u82 82),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3239 63),(R (R Z6871 u68 68) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4632,(R Z7840 u116 116),(R u79 Z555 79)⟩,⟨(R u96 (R u94 Z1648 94) 96),(R Z5243 u112 112),(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨(R u36 Z2659 36),(R Z6284 u116 116),(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3465,Z7033,Z3465,Z3465⟩⟩,⟨⟨Z758,(R Z4786 u22 22),Z758,Z758⟩,⟨Z1977,(R Z5410 u22 22),Z1977,Z1977⟩,⟨Z2866,Z6607,Z2866,Z2866⟩,⟨Z3688,(R (R Z7167 u10 10) u116 116),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4032,(R Z7486 u116 116),(R (R Z87 u68 68) u82 82)⟩,⟨(R u94 Z1110 94),(R Z4965 u76 76),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2237,Z5851,Z2237,Z2237⟩,⟨Z3110,(R Z6785 u68 68),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z340 79),(R Z4264 u22 22),(R Z7649 u116 116),(R u79 Z340 79)⟩,⟨(R Z1389 u95 95),Z5124,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u49 Z2518 49),(R Z6092 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,(R (R Z6896 u10 10) u44 44),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z634 15),Z4708,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1762 u100 100),Z5297,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2733 113),(R Z6387 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3521,(R Z7067 u10 10),Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4836,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2083,Z5453,Z2083,Z2083⟩,⟨(R u113 Z2940 113),(R Z6675 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3746,(R (R Z7207 u82 82) u88 88),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4100 u76 76),(R Z7523 u88 88),(R u36 Z159 36)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5038 u76 76) u112 112),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2318,(R Z5934 u44 44),Z2318,Z2318⟩,⟨(R u127 Z3152 127),(R Z6808 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4304 u22 22),(R Z7743 u44 44),(R u104 Z394 104)⟩,⟨(R u96 Z1427 96),(R Z5179 u112 112),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2540 113),(R Z6148 u10 10),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3321,(R Z6918 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z702,(R Z4744 u76 76),Z702,Z702⟩,⟨(R u36 Z1822 36),(R Z5322 u22 22),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u102 Z2782 102),Z6447,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3574,(R Z7098 u10 10),Z3574,Z3574⟩⟩,⟨⟨Z965,(R Z4899 u112 112),Z965,Z965⟩,⟨Z2131,Z5507,Z2131,Z2131⟩,⟨(R u26 Z2981 26),(R (R Z6714 u68 68) u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3813,(R (R Z7252 u44 44) u82 82),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3863,(R Z7308 u88 88),(R u1 Z8 1)⟩,⟨Z986,(R Z4924 u76 76),Z986,Z986⟩,⟨Z2172,Z5692,Z2172,Z2172⟩,⟨(R u63 Z3025 63),(R (R Z6742 u10 10) u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4173 u112 112),(R (R (R Z7558 u44 44) u88 88) u116 116),(R (R Z270 u22 22) u38 38)⟩,⟨Z1274,Z5067,Z1274,Z1274⟩,⟨Z2367,(R (R Z6012 u44 44) u68 68),Z2367,Z2367⟩,⟨(R u94 Z3216 94),(R Z6846 u68 68),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4448,(R Z7791 u116 116),(R (R Z509 u76 76) u90 90)⟩,⟨(R u94 Z1535 94),(R Z5205 u22 22),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u49 Z2598 49),(R Z6219 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3433,(R Z6979 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z739 15),Z4769,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5395 u22 22),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2834 127),Z6564,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3656,(R Z7144 u10 10),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3976 u76 76),Z7444,(R u65 Z32 65)⟩,⟨(R Z1048 u22 22),(R (R Z4947 u22 22) u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2189,(R Z5833 u112 112),Z2189,Z2189⟩,⟨Z3075,(R (R (R Z6761 u68 68) u82 82) u116 116),Z3075,Z3075⟩⟩,⟨⟨Z294,Z4232,(R Z7602 u116 116),Z294⟩,⟨Z1362,(R Z5087 u22 22),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6055,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z6876 u44 44) u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z586 u10 10),Z4648,(R Z7845 u44 44),(R Z586 u10 10)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5251,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2666 36),Z6335,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3491,(R (R (R Z7039 u10 10) u82 82) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z763 15),(R Z4793 u22 22),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2004 104),(R (R Z5414 u22 22) u112 112),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2880 u40 40),Z6615,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3704,(R Z7172 u10 10),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4052 u76 76),(R (R Z7496 u44 44) u88 88),(R u1 Z100 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4989 u76 76),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2271,(R Z5859 u112 112),Z2271,Z2271⟩,⟨(R Z3119 u116 116),(R (R Z6793 u68 68) u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4284 u22 22),(R Z7657 u116 116),(R u79 Z346 79)⟩,⟨Z1394,(R Z5134 u112 112),Z1394,Z1394⟩,⟨(R u113 Z2527 113),(R (R Z6103 u10 10) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),(R (R Z6903 u82 82) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4715 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1772 36),Z5306,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2744 113),(R Z6396 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3539,(R (R Z7077 u10 10) u44 44),Z3539,Z3539⟩⟩,⟨⟨Z922,Z4847,Z922,Z922⟩,⟨Z2104,Z5488,Z2104,Z2104⟩,⟨(R u113 Z2952 113),(R Z6683 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3760,(R (R (R Z7212 u82 82) u88 88) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z194,(R Z4116 u76 76),(R (R Z7528 u88 88) u116 116),Z194⟩,⟨Z1188,(R Z5044 u76 76),Z1188,Z1188⟩,⟨Z2341,(R (R Z5959 u10 10) u68 68),Z2341,Z2341⟩,⟨(R u127 Z3164 127),(R (R Z6815 u68 68) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4308 u22 22),(R Z7759 u44 44),(R u1 Z424 1)⟩,⟨Z1447,Z5185,Z1447,Z1447⟩,⟨(R u49 Z2544 49),(R (R Z6159 u10 10) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R Z6946 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u94 Z709 94),(R Z4749 u76 76),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z5326 u22 22),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨Z2790,Z6464,Z2790,Z2790⟩,⟨Z3589,(R Z7106 u10 10),Z3589,Z3589⟩⟩,⟨⟨Z970,Z4903,Z970,Z970⟩,⟨Z2136,(R Z5628 u112 112),Z2136,Z2136⟩,⟨Z2992,(R Z6721 u68 68),Z2992,Z2992⟩,⟨Z3823,(R Z7256 u82 82),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,Z7331,(R u65 Z19 65)⟩,⟨Z990,(R Z4931 u76 76),Z990,Z990⟩,⟨Z2177,Z5700,Z2177,Z2177⟩,⟨Z3042,(R (R Z6746 u10 10) u68 68),Z3042,Z3042⟩⟩,⟨⟨Z275,Z4182,(R Z7563 u88 88),Z275⟩,⟨(R Z1286 u90 90),Z5071,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2373 u38 38),(R (R Z6020 u68 68) u116 116),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u94 Z3223 94),(R (R Z6853 u68 68) u116 116),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z518 15),Z4468,(R (R Z7809 u44 44) u116 116),(R u15 Z518 15)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5210,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2633 113),(R Z6227 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3439,(R Z6998 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z744 79),Z4777,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5400 u22 22),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2846 127),Z6572,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3666,(R (R Z7158 u10 10) u44 44),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3986 u22 22),Z7453,(R u1 Z38 1)⟩,⟨Z1057,(R (R Z4951 u22 22) u76 76),Z1057,Z1057⟩,⟨(R Z2214 u44 44),(R Z5839 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3094 u44 44),(R Z6767 u68 68),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),Z4241,(R Z7623 u44 44),(R u15 Z309 15)⟩,⟨Z1369,Z5096,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6071,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),(R (R Z6881 u68 68) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4668,(R Z7850 u116 116),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5257,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),Z6343,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3498,(R (R Z7044 u10 10) u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4797 u22 22),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u104 Z2010 104),Z5436,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2885 u40 40),Z6624,(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3716,(R (R Z7185 u82 82) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4059 u22 22) u76 76),(R Z7500 u88 88),(R u65 Z128 65)⟩,⟨Z1142,(R Z4996 u76 76),Z1142,Z1142⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5865 u112 112),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R Z3123 u116 116),(R (R Z6798 u68 68) u88 88),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z356,(R Z4292 u22 22),(R Z7680 u44 44),Z356⟩,⟨Z1402,(R Z5168 u112 112),Z1402,Z1402⟩,⟨(R u113 Z2531 113),(R Z6119 u10 10),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),(R Z6908 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z671,Z4728,Z671,Z671⟩,⟨Z1791,Z5310,Z1791,Z1791⟩,⟨Z2764,Z6412,Z2764,Z2764⟩,⟨Z3546,(R (R Z7086 u10 10) u88 88),Z3546,Z3546⟩⟩,⟨⟨Z949,Z4886,Z949,Z949⟩,⟨Z2112,Z5493,Z2112,Z2112⟩,⟨(R u113 Z2958 113),(R Z6692 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3764,(R (R Z7222 u44 44) u82 82),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4122,(R (R Z7534 u44 44) u88 88),(R u1 Z213 1)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5051 u76 76) u112 112),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2345,(R Z5971 u68 68),Z2345,Z2345⟩,⟨Z3183,(R Z6820 u68 68),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z440 65),Z4320,(R Z7763 u116 116),(R u65 Z440 65)⟩,⟨(R Z1471 u30 30),(R Z5189 u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2548 49),(R Z6168 u10 10),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3352,(R (R Z6954 u44 44) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u94 Z716 94),Z4753,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1893 u38 38),(R Z5347 u22 22),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2794,Z6536,Z2794,Z2794⟩,⟨Z3596,(R Z7114 u10 10),Z3596,Z3596⟩⟩,⟨⟨Z974,(R Z4908 u76 76),Z974,Z974⟩,⟨Z2153,(R Z5639 u112 112),Z2153,Z2153⟩,⟨Z3003,(R (R Z6728 u68 68) u116 116),Z3003,Z3003⟩,⟨Z3830,(R Z7263 u82 82),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R (R Z7389 u44 44) u116 116),(R u65 Z23 65)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R Z4935 u76 76),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2181,(R Z5704 u112 112),Z2181,Z2181⟩,⟨(R u127 Z3051 127),(R (R (R Z6750 u68 68) u82 82) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z284,(R Z4190 u22 22),Z7568,Z284⟩,⟨(R u26 Z1297 26),(R Z5076 u22 22),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u102 Z2382 102),(R Z6028 u68 68),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3234 63),(R (R Z6860 u68 68) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4505,(R Z7816 u116 116),(R u15 Z529 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5221,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2645 u116 116),Z6255,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3456,(R Z7013 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z750 79),Z4781,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5405 u22 22),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2852 127),(R Z6591 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3682,(R (R Z7163 u10 10) u44 44),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4004,(R Z7465 u116 116),(R u1 Z45 1)⟩,⟨Z1071,(R Z4961 u76 76),Z1071,Z1071⟩,⟨Z2224,(R Z5847 u112 112),Z2224,Z2224⟩,⟨Z3100,(R Z6777 u68 68),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z328 79),Z4252,Z7632,(R u79 Z328 79)⟩,⟨Z1376,Z5100,Z1376,Z1376⟩,⟨(R Z2478 u40 40),(R Z6084 u44 44),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3257 127),(R Z6885 u10 10),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4694 u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u36 Z1726 36),Z5292,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u49 Z2719 49),(R Z6364 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3506,(R (R Z7051 u10 10) u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4809 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5447,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2912,Z6659,Z2912,Z2912⟩,⟨Z3724,(R (R Z7202 u82 82) u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4072 u76 76),(R Z7508 u88 88),(R u36 Z150 36)⟩,⟨Z1168,(R Z5000 u76 76),Z1168,Z1168⟩,⟨Z2300,(R Z5870 u112 112),Z2300,Z2300⟩,⟨(R u63 Z3127 63),(R (R (R Z6803 u68 68) u88 88) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4299 u22 22) u112 112),(R Z7736 u44 44),(R Z377 u40 40)⟩,⟨(R u26 Z1409 26),(R Z5174 u112 112),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2535 113),(R Z6132 u10 10),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z6913 u82 82),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R (R Z694 u10 10) u30 30),(R (R Z4735 u22 22) u76 76),(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R Z1814 u100 100),(R Z5315 u22 22),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6432 u44 44),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3564,(R (R Z7093 u10 10) u88 88),Z3564,Z3564⟩⟩,⟨⟨Z953,Z4893,Z953,Z953⟩,⟨Z2121,(R Z5503 u112 112),Z2121,Z2121⟩,⟨(R u26 Z2972 26),(R Z6707 u116 116),(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3773,(R Z7234 u82 82),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4127 u22 22),(R (R Z7541 u44 44) u88 88),(R u65 Z232 65)⟩,⟨(R Z1207 u32 32),(R Z5055 u76 76),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2351,(R Z5983 u68 68),Z2351,Z2351⟩,⟨(R Z3199 u30 30),(R Z6825 u68 68),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4354 u112 112),(R Z7767 u116 116),(R u65 Z449 65)⟩,⟨(R u94 Z1481 94),(R Z5193 u22 22),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2572 113),(R Z6184 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3380,Z6959,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z727 15),Z4761,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1899 102),(R Z5351 u22 22),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2799 102),Z6548,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3635,(R Z7128 u10 10),Z3635,Z3635⟩⟩,⟨⟨Z978,(R Z4915 u76 76),Z978,Z978⟩,⟨Z2163,(R Z5649 u112 112),Z2163,Z2163⟩,⟨(R Z3013 u90 90),(R (R Z6732 u10 10) u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3848,(R (R (R Z7284 u44 44) u82 82) u116 116),Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R (R Z7291 u82 82) u116 116),(R u1 Z4 1)⟩,⟨Z983,(R Z4920 u76 76),Z983,Z983⟩,⟨Z2169,Z5685,Z2169,Z2169⟩,⟨Z3018,(R (R Z6738 u10 10) u68 68),Z3018,Z3018⟩⟩,⟨⟨Z249,Z4160,(R (R Z7554 u88 88) u116 116),Z249⟩,⟨(R u26 Z1239 26),Z5061,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2360,(R Z6000 u68 68),Z2360,Z2360⟩,⟨(R u94 Z3210 94),(R (R Z6843 u44 44) u68 68),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4424,(R (R Z7788 u44 44) u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z5202 u22 22),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u49 Z2595 49),(R Z6212 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3397,Z6973,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z734 15),Z4766,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1923,(R Z5390 u22 22),Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R Z6559 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3649,(R Z7135 u10 10),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,Z7415,(R u65 Z28 65)⟩,⟨Z1037,(R (R Z4944 u22 22) u76 76),Z1037,Z1037⟩,⟨Z2186,Z5822,Z2186,Z2186⟩,⟨(R u127 Z3063 127),(R (R Z6756 u68 68) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4206,Z7596,(R u102 Z291 102)⟩,⟨Z1341,(R (R Z5084 u22 22) u112 112),Z1341,Z1341⟩,⟨Z2401,Z6040,Z2401,Z2401⟩,⟨(R u63 Z3241 63),(R Z6873 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4634 u112 112),(R Z7841 u116 116),(R u79 Z556 79)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z5244,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u36 Z2661 36),Z6311,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3467,(R Z7034 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z759 15),(R Z4787 u22 22),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1989,(R Z5411 u22 22),Z1989,Z1989⟩,⟨Z2872,Z6608,Z2872,Z2872⟩,⟨Z3697,(R Z7169 u10 10),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z88,(R Z4036 u112 112),(R Z7489 u88 88),Z88⟩,⟨(R u94 Z1111 94),(R Z4979 u76 76),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2238,Z5852,Z2238,Z2238⟩,⟨Z3113,(R (R Z6788 u44 44) u68 68),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z341 79),(R Z4266 u22 22),Z7650,(R u79 Z341 79)⟩,⟨(R Z1390 u95 95),Z5125,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u49 Z2524 49),Z6095,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),(R Z6897 u10 10),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4712 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1765,(R Z5299 u112 112),Z1765,Z1765⟩,⟨(R u113 Z2738 113),(R (R Z6389 u88 88) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3524,(R (R Z7068 u10 10) u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u26 Z878 26),Z4837,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z2084,Z5481,Z2084,Z2084⟩,⟨(R u113 Z2943 113),(R Z6676 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3756,(R (R Z7209 u82 82) u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4104 u76 76),(R Z7525 u88 88),(R u36 Z160 36)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5039 u76 76),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2319,(R Z5942 u116 116),Z2319,Z2319⟩,⟨(R u127 Z3153 127),(R Z6809 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4305 u22 22),(R Z7745 u116 116),(R (R Z400 u68 68) u88 88)⟩,⟨Z1429,Z5181,Z1429,Z1429⟩,⟨Z2541,(R (R Z6152 u10 10) u44 44),Z2541,Z2541⟩,⟨Z3322,(R Z6927 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u94 Z703 94),(R Z4745 u76 76),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u36 Z1828 36),(R (R Z5323 u22 22) u112 112),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2783,Z6455,Z2783,Z2783⟩,⟨Z3575,(R (R Z7102 u10 10) u44 44),Z3575,Z3575⟩⟩,⟨⟨Z966,(R Z4900 u112 112),Z966,Z966⟩,⟨Z2133,Z5508,Z2133,Z2133⟩,⟨(R u26 Z2983 26),(R Z6715 u68 68),(R u26 Z2983 26),(R u26 Z2983 26)⟩,⟨Z3814,(R Z7253 u82 82),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R Z7310 u88 88),(R u1 Z12 1)⟩,⟨Z987,(R Z4925 u76 76),Z987,Z987⟩,⟨Z2174,(R Z5694 u112 112),Z2174,Z2174⟩,⟨(R u63 Z3030 63),(R (R (R Z6743 u10 10) u44 44) u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4176 u112 112),(R (R Z7559 u44 44) u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1282 u90 90),Z5068,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2369 u38 38),(R Z6015 u68 68),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u94 Z3218 94),(R Z6847 u68 68),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R Z510 u90 90),Z4452,Z7793,(R Z510 u90 90)⟩,⟨(R u94 Z1536 94),(R Z5206 u22 22),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2609 49),(R Z6220 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3434,Z6981,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z741 15),Z4771,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5397 u22 22),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2837 127),Z6567,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3658,(R (R Z7147 u10 10) u44 44),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3980,Z7445,(R u65 Z34 65)⟩,⟨Z1051,(R (R (R Z4948 u22 22) u76 76) u112 112),Z1051,Z1051⟩,⟨Z2205,(R Z5834 u112 112),Z2205,Z2205⟩,⟨Z3084,(R (R Z6762 u68 68) u82 82),Z3084,Z3084⟩⟩,⟨⟨Z300,Z4236,Z7604,Z300⟩,⟨Z1363,Z5089,Z1363,Z1363⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6063,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z6877 u44 44) u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4653,(R (R Z7847 u44 44) u116 116),(R (R Z587 u10 10) u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5254 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2667 36),Z6336,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3493,(R (R Z7040 u10 10) u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z765 15),(R Z4794 u22 22),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2006 104),(R Z5415 u22 22),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2882 u40 40),(R Z6619 u116 116),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3706,(R (R Z7174 u82 82) u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4056 u76 76),(R Z7497 u88 88),(R u1 Z104 1)⟩,⟨Z1129,(R Z4990 u76 76),Z1129,Z1129⟩,⟨(R (R Z2289 u100 100) u112 112),Z5862,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3120,(R (R Z6794 u68 68) u88 88),Z3120,Z3120⟩⟩,⟨⟨Z349,(R Z4286 u22 22),(R Z7662 u44 44),Z349⟩,⟨(R u26 Z1396 26),Z5135,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2528 113),(R (R Z6104 u10 10) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),(R Z6904 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4716 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1773 36),(R Z5307 u112 112),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2745 113),(R Z6399 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3542,(R (R Z7082 u10 10) u88 88),Z3542,Z3542⟩⟩,⟨⟨Z940,Z4848,Z940,Z940⟩,⟨Z2108,(R Z5490 u112 112),Z2108,Z2108⟩,⟨(R u113 Z2953 113),(R Z6684 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3761,(R (R Z7213 u82 82) u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4117 u76 76),(R Z7529 u88 88),(R u1 Z200 1)⟩,⟨Z1189,(R Z5046 u76 76),Z1189,Z1189⟩,⟨Z2342,(R (R Z5960 u10 10) u68 68),Z2342,Z2342⟩,⟨(R u127 Z3166 127),(R Z6816 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4310 u22 22),(R (R Z7760 u44 44) u116 116),(R u1 Z426 1)⟩,⟨(R Z1468 u30 30),Z5186,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2545 49),(R (R Z6160 u10 10) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,(R Z6947 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u94 Z711 94),(R Z4750 u76 76),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z5340 u22 22),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u102 Z2791 102),(R Z6483 u116 116),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3591,(R Z7108 u10 10),Z3591,Z3591⟩⟩,⟨⟨Z971,(R Z4904 u76 76),Z971,Z971⟩,⟨Z2141,Z5632,Z2141,Z2141⟩,⟨Z2994,(R Z6722 u68 68),Z2994,Z2994⟩,⟨Z3826,(R (R Z7260 u44 44) u82 82),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R Z7340 u116 116),(R u65 Z20 65)⟩,⟨Z995,(R Z4932 u76 76),Z995,Z995⟩,⟨Z2178,Z5701,Z2178,Z2178⟩,⟨(R u127 Z3045 127),(R (R Z6747 u10 10) u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z276,Z4183,(R (R Z7564 u88 88) u116 116),Z276⟩,⟨Z1287,Z5072,Z1287,Z1287⟩,⟨(R u102 Z2379 102),(R Z6023 u68 68),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3224,(R Z6854 u68 68),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z519 15),Z4496,(R Z7811 u44 44),(R u15 Z519 15)⟩,⟨(R u94 Z1546 94),Z5215,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2634 113),(R Z6228 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3451,(R Z7004 u44 44),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z746 79),Z4778,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5401 u22 22),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2847 127),(R Z6583 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3668,(R Z7159 u10 10),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3987 u22 22),(R Z7458 u116 116),(R u1 Z39 1)⟩,⟨Z1059,(R Z4953 u76 76),Z1059,Z1059⟩,⟨Z2217,(R Z5843 u112 112),Z2217,Z2217⟩,⟨(R Z3095 u44 44),(R (R Z6774 u44 44) u68 68),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z315 15),Z4243,(R (R Z7624 u44 44) u116 116),(R u15 Z315 15)⟩,⟨Z1370,Z5097,Z1370,Z1370⟩,⟨(R (R Z2475 u40 40) u44 44),Z6079,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),(R (R Z6882 u68 68) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4672,(R Z7852 u116 116),(R (R Z591 u10 10) u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5285,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6352 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3500,(R (R Z7045 u10 10) u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4798 u22 22),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u104 Z2013 104),(R Z5439 u112 112),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 Z2888 104),Z6627,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3719,(R Z7192 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4060 u22 22) u76 76),(R Z7502 u88 88),(R u65 Z129 65)⟩,⟨Z1153,(R Z4997 u76 76),Z1153,Z1153⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z5867,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3124,(R (R Z6800 u68 68) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z359,(R Z4296 u22 22),(R Z7681 u44 44),Z359⟩,⟨Z1403,Z5170,Z1403,Z1403⟩,⟨(R u113 Z2532 113),(R Z6120 u10 10),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z6909 u82 82),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z680,Z4732,Z680,Z680⟩,⟨Z1808,Z5311,Z1808,Z1808⟩,⟨(R Z2774 u38 38),Z6419,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3547,(R (R (R Z7090 u10 10) u44 44) u88 88),Z3547,Z3547⟩⟩,⟨⟨Z950,Z4887,Z950,Z950⟩,⟨Z2113,Z5498,Z2113,Z2113⟩,⟨Z2961,Z6695,Z2961,Z2961⟩,⟨Z3765,(R Z7226 u82 82),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4124,(R Z7535 u88 88),(R u65 Z221 65)⟩,⟨(R (R Z1204 u22 22) u32 32),(R (R Z5052 u76 76) u112 112),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2347,(R Z5972 u68 68),Z2347,Z2347⟩,⟨Z3189,(R Z6821 u68 68),Z3189,Z3189⟩⟩,⟨⟨(R u65 Z441 65),Z4322,Z7764,(R u65 Z441 65)⟩,⟨(R u94 Z1478 94),Z5190,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2549 49),(R Z6176 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3372,(R Z6955 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u94 Z717 94),Z4755,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z1894 u38 38),(R (R Z5348 u22 22) u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2795 102),Z6539,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3613,(R (R Z7115 u10 10) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z975,(R Z4909 u76 76),Z975,Z975⟩,⟨(R (R Z2159 u10 10) u44 44),(R Z5643 u112 112),(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨Z3005,(R Z6729 u68 68),Z3005,Z3005⟩,⟨Z3831,(R (R Z7267 u44 44) u82 82),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R Z7398 u88 88),(R u65 Z24 65)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R Z4936 u76 76),(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨Z2182,Z5705,Z2182,Z2182⟩,⟨(R u127 Z3056 127),(R (R Z6751 u68 68) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4192 u22 22),Z7588,(R u102 Z286 102)⟩,⟨(R u26 Z1303 26),(R Z5080 u22 22),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u102 Z2383 102),(R Z6031 u10 10),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3235 63),(R Z6861 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4507,(R Z7833 u44 44),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5235,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u36 Z2653 36),Z6256,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3458,(R Z7022 u44 44),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z751 79),Z4782,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5406 u22 22),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2855,(R Z6592 u116 116),Z2855,Z2855⟩,⟨Z3683,(R (R (R Z7164 u10 10) u44 44) u116 116),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4020,Z7466,(R u65 Z66 65)⟩,⟨Z1072,(R (R Z4962 u76 76) u112 112),Z1072,Z1072⟩,⟨Z2229,(R Z5848 u112 112),Z2229,Z2229⟩,⟨Z3101,(R (R Z6779 u68 68) u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z331 79),(R Z4254 u22 22),Z7643,(R u79 Z331 79)⟩,⟨Z1381,Z5101,Z1381,Z1381⟩,⟨(R (R Z2479 u40 40) u44 44),Z6087,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3258 127),(R (R Z6887 u10 10) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4696 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1737 u38 38),Z5293,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2727 113),(R Z6368 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3510,(R (R Z7052 u10 10) u82 82),Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4811,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2066 104),(R Z5450 u112 112),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2920 49),(R Z6663 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3733,(R (R Z7203 u82 82) u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4076 u76 76),(R (R Z7509 u88 88) u116 116),(R u36 Z154 36)⟩,⟨Z1171,(R Z5001 u76 76),Z1171,Z1171⟩,⟨Z2303,(R Z5871 u112 112),Z2303,Z2303⟩,⟨(R u63 Z3128 63),(R (R Z6804 u68 68) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4300 u22 22) u112 112),Z7737,(R Z378 u40 40)⟩,⟨(R u26 Z1410 26),Z5175,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2537 113),(R Z6136 u10 10),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R (R Z6914 u82 82) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z695 u30 30),(R Z4736 u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1815 u100 100),(R Z5319 u22 22),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6435,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3566,(R (R Z7094 u10 10) u88 88),Z3566,Z3566⟩⟩,⟨⟨Z960,(R Z4894 u112 112),Z960,Z960⟩,⟨Z2122,(R Z5504 u112 112),Z2122,Z2122⟩,⟨Z2977,(R Z6708 u116 116),Z2977,Z2977⟩,⟨Z3774,(R (R Z7235 u82 82) u116 116),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4128 u22 22),(R (R Z7543 u88 88) u116 116),(R u65 Z237 65)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5056 u76 76),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2352,(R Z5991 u68 68),Z2352,Z2352⟩,⟨(R Z3200 u30 30),(R (R Z6826 u68 68) u116 116),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4356 u112 112),Z7768,(R u65 Z450 65)⟩,⟨(R u94 Z1482 94),(R Z5195 u22 22),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2573 113),(R Z6195 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3392,(R Z6966 u44 44),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z728 15),Z4762,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1900 102),(R Z5356 u22 22),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2801,(R Z6551 u44 44),Z2801,Z2801⟩,⟨Z3637,(R Z7131 u10 10),Z3637,Z3637⟩⟩,⟨⟨Z979,(R Z4916 u76 76),Z979,Z979⟩,⟨Z2164,Z5650,Z2164,Z2164⟩,⟨(R Z3014 u90 90),(R (R Z6733 u10 10) u68 68),(R Z3014 u90 90),(R Z3014 u90 90)⟩,⟨Z3854,(R (R Z7285 u44 44) u82 82),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R Z7292 u82 82),(R u1 Z5 1)⟩,⟨Z984,(R (R Z4921 u22 22) u76 76),Z984,Z984⟩,⟨Z2170,Z5690,Z2170,Z2170⟩,⟨(R u63 Z3019 63),(R (R Z6739 u10 10) u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z258,Z4168,(R Z7556 u88 88),Z258⟩,⟨(R u26 Z1241 26),Z5065,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2361,(R Z6008 u68 68),Z2361,Z2361⟩,⟨(R u94 Z3212 94),(R Z6844 u68 68),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z507 u76 76),Z4440,(R Z7789 u44 44),(R Z507 u76 76)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5203 u22 22),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u49 Z2596 49),(R (R Z6215 u44 44) u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3399,(R Z6977 u44 44),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z735 15),Z4767,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5393 u22 22) u112 112),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2815 63),(R Z6560 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3652,(R Z7136 u10 10),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3922,Z7426,(R u65 Z30 65)⟩,⟨Z1038,(R (R Z4945 u22 22) u76 76),Z1038,Z1038⟩,⟨Z2187,(R Z5824 u112 112),Z2187,Z2187⟩,⟨Z3068,(R (R (R Z6759 u44 44) u68 68) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u102 Z292 102),Z4224,(R Z7600 u44 44),(R u102 Z292 102)⟩,⟨Z1343,(R Z5085 u22 22),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6048 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3242 63),(R (R Z6874 u44 44) u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4636 u112 112),(R (R Z7843 u44 44) u116 116),(R u79 Z557 79)⟩,⟨Z1659,Z5245,Z1659,Z1659⟩,⟨(R u36 Z2664 36),Z6312,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3488,(R Z7035 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z760 15),(R Z4791 u22 22),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2001 u40 40),(R (R Z5412 u22 22) u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2874,(R Z6611 u44 44),Z2874,Z2874⟩,⟨Z3701,(R (R Z7170 u10 10) u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4044,(R Z7491 u88 88),(R u1 Z91 1)⟩,⟨Z1112,(R (R Z4987 u76 76) u112 112),Z1112,Z1112⟩,⟨Z2240,(R Z5853 u112 112),Z2240,Z2240⟩,⟨Z3116,(R (R Z6790 u68 68) u116 116),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z343 79),(R Z4268 u22 22),Z7651,(R u79 Z343 79)⟩,⟨(R Z1392 u95 95),Z5126,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2525 113),Z6099,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),(R (R Z6898 u10 10) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4713 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1770 36),Z5302,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2739 113),(R (R Z6392 u88 88) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3525,(R Z7072 u10 10),Z3525,Z3525⟩⟩,⟨⟨(R Z887 u22 22),Z4842,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2095,(R Z5484 u112 112),Z2095,Z2095⟩,⟨(R u113 Z2946 113),(R (R Z6679 u44 44) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3758,(R (R (R Z7210 u44 44) u82 82) u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4108 u76 76) u112 112),(R (R Z7526 u44 44) u88 88),(R u36 Z161 36)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5041 u76 76),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2331,(R Z5955 u68 68),Z2331,Z2331⟩,⟨(R u127 Z3154 127),(R (R Z6813 u44 44) u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z406,(R Z4306 u22 22),(R Z7754 u44 44),Z406⟩,⟨(R u96 Z1438 96),(R Z5183 u112 112),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u49 Z2542 49),(R Z6155 u10 10),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,(R Z6932 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4747 u76 76) u112 112),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u36 Z1834 36),(R Z5324 u22 22),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u102 Z2787 102),Z6459,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3578,(R (R Z7104 u10 10) u116 116),Z3578,Z3578⟩⟩,⟨⟨Z967,Z4901,Z967,Z967⟩,⟨Z2134,Z5591,Z2134,Z2134⟩,⟨(R u26 Z2984 26),(R (R Z6717 u68 68) u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3816,(R (R Z7254 u82 82) u116 116),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R (R Z7317 u88 88) u116 116),(R u1 Z15 1)⟩,⟨Z988,(R Z4929 u76 76),Z988,Z988⟩,⟨Z2175,Z5697,Z2175,Z2175⟩,⟨(R u63 Z3036 63),(R (R Z6744 u10 10) u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4180,(R (R Z7560 u44 44) u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1283 u90 90),(R Z5069 u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2370 u38 38),(R Z6016 u68 68),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u94 Z3221 94),(R (R Z6851 u44 44) u68 68),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4456 u112 112),(R Z7794 u116 116),(R (R Z511 u76 76) u90 90)⟩,⟨(R u96 (R u94 Z1540 94) 96),(R Z5207 u22 22),(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R u49 Z2610 49),(R (R Z6223 u82 82) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3436,Z6992,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z742 79),Z4772,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1957 102),(R Z5398 u22 22),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2840 127),Z6568,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3661,(R (R Z7149 u10 10) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,Z3984,(R Z7448 u44 44),Z35⟩,⟨Z1052,(R (R Z4949 u22 22) u76 76),Z1052,Z1052⟩,⟨Z2209,Z5837,Z2209,Z2209⟩,⟨Z3086,(R (R Z6763 u68 68) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z302 15),(R Z4238 u112 112),Z7608,(R u15 Z302 15)⟩,⟨Z1364,Z5090,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6064,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z6878 u68 68) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4656,(R Z7848 u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5255,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2669,(R Z6339 u116 116),Z2669,Z2669⟩,⟨Z3495,(R (R Z7041 u10 10) u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4795 u22 22) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2007 104),(R Z5416 u22 22),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2883 u40 40),(R Z6620 u116 116),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3708,(R Z7176 u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4057 u22 22) u76 76),(R (R Z7498 u88 88) u116 116),(R u65 Z126 65)⟩,⟨Z1130,(R Z4994 u76 76),Z1130,Z1130⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z5863 u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R Z3121 u116 116),(R (R Z6796 u68 68) u88 88),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z353,(R Z4288 u22 22),(R Z7678 u44 44),Z353⟩,⟨(R u26 Z1397 26),Z5136,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2529 113),(R Z6112 u10 10),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),(R Z6905 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4720 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1774 36),(R Z5308 u112 112),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2753,(R Z6400 u88 88),Z2753,Z2753⟩,⟨Z3543,(R (R Z7083 u10 10) u88 88),Z3543,Z3543⟩⟩,⟨⟨Z941,Z4882,Z941,Z941⟩,⟨Z2109,Z5491,Z2109,Z2109⟩,⟨(R u113 Z2955 113),(R Z6688 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3762,(R (R Z7214 u82 82) u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4119 u76 76),(R Z7530 u88 88),(R u1 Z201 1)⟩,⟨Z1192,(R (R Z5047 u76 76) u112 112),Z1192,Z1192⟩,⟨Z2343,(R (R Z5963 u68 68) u82 82),Z2343,Z2343⟩,⟨Z3175,(R Z6817 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z434 65),(R Z4312 u22 22),(R Z7761 u44 44),(R u65 Z434 65)⟩,⟨(R Z1469 u30 30),(R Z5187 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2546 49),(R Z6163 u10 10),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,(R Z6949 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u94 Z714 94),Z4751,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1871,(R Z5345 u22 22),Z1871,Z1871⟩,⟨Z2792,(R Z6484 u116 116),Z2792,Z2792⟩,⟨Z3593,(R Z7110 u10 10),Z3593,Z3593⟩⟩,⟨⟨Z972,(R (R Z4905 u22 22) u76 76),Z972,Z972⟩,⟨Z2142,(R Z5634 u112 112),Z2142,Z2142⟩,⟨Z2997,(R Z6723 u68 68),Z2997,Z2997⟩,⟨Z3828,(R Z7261 u82 82),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R Z7357 u44 44),(R u65 Z21 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R Z4933 u76 76) u112 112),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2179,(R Z5702 u112 112),Z2179,Z2179⟩,⟨(R u127 Z3049 127),(R (R Z6748 u68 68) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u102 Z277 102),Z4184,(R (R Z7565 u88 88) u116 116),(R u102 Z277 102)⟩,⟨(R u26 Z1290 26),(R Z5073 u22 22),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2380,(R Z6024 u68 68),Z2380,Z2380⟩,⟨(R u63 Z3232 63),(R Z6855 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4500 u112 112),(R Z7812 u116 116),(R u15 Z524 15)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z5218 u112 112),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u113 Z2635 113),(R Z6231 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3452,(R Z7006 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z747 79),Z4779,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5402 u22 22),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2849 127),(R Z6584 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3670,(R (R Z7160 u10 10) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3988 u22 22),Z7459,(R u1 Z41 1)⟩,⟨Z1063,(R Z4954 u76 76),Z1063,Z1063⟩,⟨Z2219,Z5845,Z2219,Z2219⟩,⟨(R Z3096 u44 44),(R Z6775 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z318 15),Z4244,(R Z7625 u44 44),(R u15 Z318 15)⟩,⟨Z1371,(R Z5098 u112 112),Z1371,Z1371⟩,⟨(R (R Z2476 u40 40) u44 44),Z6080,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),(R Z6883 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z618,Z4676,Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5288 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2712 49),(R Z6355 u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3501,(R (R (R Z7048 u10 10) u44 44) u82 82),Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4801,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2029,Z5441,Z2029,Z2029⟩,⟨(R u104 Z2899 104),Z6628,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3721,(R Z7193 u82 82),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4062 u76 76),(R Z7503 u88 88),(R u65 Z130 65)⟩,⟨Z1154,(R (R Z4998 u76 76) u112 112),Z1154,Z1154⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z5868,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3125 63),(R (R (R Z6801 u44 44) u68 68) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z365,(R (R Z4297 u22 22) u112 112),(R Z7685 u116 116),Z365⟩,⟨Z1404,Z5172,Z1404,Z1404⟩,⟨(R u113 Z2533 113),(R Z6124 u10 10),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3295 127),(R Z6911 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z692 u10 10) u30 30),(R Z4733 u76 76),(R (R Z692 u10 10) u30 30),(R (R Z692 u10 10) u30 30)⟩,⟨(R Z1812 u100 100),Z5312,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2775 u22 22),Z6420,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3551,(R (R Z7091 u10 10) u88 88),Z3551,Z3551⟩⟩,⟨⟨Z951,Z4888,Z951,Z951⟩,⟨Z2115,(R Z5499 u112 112),Z2115,Z2115⟩,⟨Z2965,(R Z6703 u116 116),Z2965,Z2965⟩,⟨Z3769,(R Z7228 u82 82),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4125 u22 22),(R (R Z7536 u88 88) u116 116),(R u65 Z225 65)⟩,⟨(R Z1205 u22 22),(R (R Z5053 u76 76) u112 112),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2348,(R Z5979 u68 68),Z2348,Z2348⟩,⟨Z3194,(R Z6823 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z446 65),Z4346,Z7765,(R u65 Z446 65)⟩,⟨(R u94 Z1479 94),Z5191,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2550 49),(R (R Z6179 u82 82) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3375,(R (R Z6956 u88 88) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z719,Z4756,Z719,Z719⟩,⟨(R Z1896 u38 38),(R Z5349 u22 22),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2796 102),Z6540,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3620,(R Z7116 u10 10),Z3620,Z3620⟩⟩,⟨⟨Z976,(R Z4913 u76 76),Z976,Z976⟩,⟨(R (R Z2160 u10 10) u44 44),(R Z5647 u112 112),(R (R Z2160 u10 10) u44 44),(R (R Z2160 u10 10) u44 44)⟩,⟨Z3008,(R Z6730 u68 68),Z3008,Z3008⟩,⟨Z3832,(R (R Z7269 u82 82) u116 116),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R Z7401 u88 88),(R u65 Z25 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R Z4937 u22 22) u76 76),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2183,Z5706,Z2183,Z2183⟩,⟨(R u127 Z3057 127),(R (R Z6752 u68 68) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z287,Z4194,(R Z7592 u44 44),Z287⟩,⟨(R (R u26 Z1310 26) u30 30),(R Z5081 u22 22),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨(R u102 Z2391 102),(R Z6032 u10 10),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3237 63),(R (R Z6869 u44 44) u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4508,(R Z7836 u44 44),(R u79 Z550 79)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5240,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u36 Z2655 36),Z6264,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3460,(R (R Z7028 u44 44) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z755 79),Z4783,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1969 102),(R (R Z5408 u22 22) u112 112),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2859,Z6595,Z2859,Z2859⟩,⟨Z3684,(R (R Z7165 u10 10) u44 44),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4024,Z7467,(R u65 Z68 65)⟩,⟨Z1074,(R Z4963 u76 76),Z1074,Z1074⟩,⟨Z2230,(R Z5849 u112 112),Z2230,Z2230⟩,⟨Z3107,(R Z6783 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z334 79),(R Z4256 u22 22),(R Z7647 u44 44),(R u79 Z334 79)⟩,⟨Z1382,Z5120,Z1382,Z1382⟩,⟨(R u49 Z2510 49),Z6088,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),(R Z6888 u10 10),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4701,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1755 102),(R Z5294 u112 112),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2731 113),(R Z6380 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3517,(R Z7055 u10 10),Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4812,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5451,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u49 Z2921 49),(R Z6664 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3742,(R (R Z7205 u82 82) u88 88),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4092 u76 76),(R Z7511 u88 88),(R u36 Z156 36)⟩,⟨Z1174,(R (R Z5032 u76 76) u112 112),Z1174,Z1174⟩,⟨Z2304,Z5872,Z2304,Z2304⟩,⟨(R u63 Z3140 63),(R (R Z6805 u68 68) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4302 u22 22),Z7739,(R Z379 u40 40)⟩,⟨Z1414,Z5176,Z1414,Z1414⟩,⟨(R u113 Z2538 113),(R Z6139 u10 10),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,(R Z6915 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R (R Z696 u10 10) u30 30),(R Z4738 u76 76),(R (R Z696 u10 10) u30 30),(R (R Z696 u10 10) u30 30)⟩,⟨Z1817,(R Z5320 u22 22),Z1817,Z1817⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6439 u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3569,(R Z7095 u10 10),Z3569,Z3569⟩⟩,⟨⟨Z961,Z4897,Z961,Z961⟩,⟨Z2125,(R Z5505 u112 112),Z2125,Z2125⟩,⟨(R u26 Z2978 26),Z6711,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3794,(R Z7236 u82 82),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4130,(R Z7545 u88 88),(R u65 Z239 65)⟩,⟨Z1235,(R Z5057 u22 22),Z1235,Z1235⟩,⟨Z2354,(R Z5992 u68 68),Z2354,Z2354⟩,⟨(R Z3201 u30 30),(R Z6827 u68 68),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z452 65),Z4362,(R Z7773 u116 116),(R u65 Z452 65)⟩,⟨(R u94 Z1483 94),(R Z5196 u22 22),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2575 113),(R Z6196 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3393,Z6969,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z730 15),Z4763,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1901 102),(R (R Z5359 u22 22) u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2806,(R Z6552 u44 44),Z2806,Z2806⟩,⟨Z3639,(R (R Z7132 u10 10) u44 44),Z3639,Z3639⟩⟩,⟨⟨Z980,(R (R Z4917 u76 76) u112 112),Z980,Z980⟩,⟨Z2165,Z5651,Z2165,Z2165⟩,⟨(R Z3015 u90 90),(R (R (R Z6734 u10 10) u68 68) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨Z3855,(R (R Z7286 u44 44) u82 82),Z3855,Z3855⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3862,Z7299,(R u1 Z7 1)⟩,⟨Z985,(R Z4922 u76 76),Z985,Z985⟩,⟨Z2171,Z5691,Z2171,Z2171⟩,⟨(R u63 Z3024 63),(R (R Z6740 u10 10) u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z269 u38 38),Z4172,(R (R Z7557 u44 44) u88 88),(R Z269 u38 38)⟩,⟨(R u26 Z1242 26),Z5066,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2364,(R (R Z6011 u44 44) u68 68),Z2364,Z2364⟩,⟨Z3214,(R (R Z6845 u68 68) u116 116),Z3214,Z3214⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4444,(R Z7790 u44 44),(R (R Z508 u76 76) u90 90)⟩,⟨(R u94 Z1534 94),(R (R Z5204 u22 22) u112 112),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u49 Z2597 49),(R (R Z6216 u44 44) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3432,Z6978,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z737 15),(R Z4768 u22 22),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5394 u22 22),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2826 63),Z6563,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3654,(R (R Z7142 u10 10) u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3958 u112 112),(R Z7431 u116 116),(R u65 Z31 65)⟩,⟨(R Z1046 u22 22),(R (R Z4946 u22 22) u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2188,(R Z5828 u112 112),Z2188,Z2188⟩,⟨Z3071,(R (R Z6760 u68 68) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u102 Z293 102),Z4228,Z7601,(R u102 Z293 102)⟩,⟨Z1355,(R Z5086 u22 22),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6051,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3244 63),(R (R (R Z6875 u44 44) u68 68) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4640,(R Z7844 u44 44),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5246,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2665,(R Z6332 u44 44),Z2665,Z2665⟩,⟨Z3489,Z7036,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z762 15),(R Z4792 u22 22),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2002 u40 40),(R (R Z5413 u22 22) u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2877,(R Z6612 u44 44),Z2877,Z2877⟩,⟨Z3703,(R (R Z7171 u10 10) u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4048,(R Z7493 u88 88),(R u1 Z92 1)⟩,⟨(R u94 Z1122 94),(R Z4988 u76 76),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2241,(R Z5858 u112 112),Z2241,Z2241⟩,⟨(R Z3118 u116 116),(R Z6791 u68 68),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4282 u22 22),Z7656,(R u79 Z344 79)⟩,⟨(R Z1393 u95 95),Z5131,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2526 113),Z6100,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),(R Z6900 u10 10),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4714 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u36 Z1771 36),(R Z5303 u112 112),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2743 113),(R Z6395 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3536,(R Z7074 u10 10),Z3536,Z3536⟩⟩,⟨⟨Z917,(R Z4845 u112 112),Z917,Z917⟩,⟨Z2096,Z5486,Z2096,Z2096⟩,⟨(R u113 Z2947 113),(R (R Z6680 u44 44) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3759,(R (R Z7211 u82 82) u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z162,(R Z4112 u76 76),(R Z7527 u88 88),Z162⟩,⟨(R Z1181 u95 95),(R (R Z5043 u76 76) u112 112),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2338,(R Z5956 u68 68),Z2338,Z2338⟩,⟨(R u127 Z3162 127),(R Z6814 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4307 u22 22),(R Z7756 u116 116),(R u1 Z421 1)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5184,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2543 49),(R Z6156 u10 10),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R Z6943 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z708,(R Z4748 u76 76),Z708,Z708⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),(R Z5325 u22 22),(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R u102 Z2789 102),Z6463,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3579,(R Z7105 u10 10),Z3579,Z3579⟩⟩,⟨⟨Z969,Z4902,Z969,Z969⟩,⟨Z2135,Z5596,Z2135,Z2135⟩,⟨Z2986,(R Z6719 u68 68),Z2986,Z2986⟩,⟨Z3817,(R Z7255 u82 82),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R Z7319 u88 88),(R u1 Z18 1)⟩,⟨Z989,(R Z4930 u76 76),Z989,Z989⟩,⟨Z2176,(R Z5698 u112 112),Z2176,Z2176⟩,⟨(R u63 Z3037 63),(R (R (R Z6745 u10 10) u68 68) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4181,(R (R Z7561 u88 88) u116 116),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1285 u90 90),Z5070,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2372 u38 38),(R (R Z6019 u68 68) u116 116),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u94 Z3222 94),(R Z6852 u68 68),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z512,Z4460,(R Z7795 u116 116),Z512⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5209,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u113 Z2632 113),(R (R Z6224 u82 82) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3437,(R Z6996 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z743 79),Z4776,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1960 102),(R (R Z5399 u22 22) u112 112),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2841 127),Z6571,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3665,(R Z7151 u10 10),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3985 u22 22),(R Z7450 u116 116),(R u1 Z36 1)⟩,⟨Z1053,(R (R Z4950 u22 22) u76 76),Z1053,Z1053⟩,⟨(R Z2212 u44 44),Z5838,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3092 u44 44),(R (R Z6765 u68 68) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4240 u112 112),Z7611,(R u15 Z308 15)⟩,⟨Z1366,Z5095,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6067,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6880 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4660 u112 112),(R Z7849 u116 116),(R (R Z589 u10 10) u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5256,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,(R Z6340 u116 116),Z2700,Z2700⟩,⟨Z3496,(R (R Z7043 u10 10) u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z786 79),(R Z4796 u22 22),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2009 104),(R Z5417 u22 22),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2884 u40 40),Z6623,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3710,(R (R Z7183 u44 44) u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4058 u22 22) u76 76),(R Z7499 u88 88),(R u65 Z127 65)⟩,⟨Z1133,(R Z4995 u76 76),Z1133,Z1133⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z5864 u112 112),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R Z3122 u116 116),(R (R Z6797 u68 68) u88 88),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z354,(R Z4290 u22 22),(R (R Z7679 u44 44) u116 116),Z354⟩,⟨(R u26 Z1398 26),Z5137,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2530 113),(R (R Z6116 u10 10) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),(R Z6907 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z669,Z4724,Z669,Z669⟩,⟨Z1783,(R Z5309 u112 112),Z1783,Z1783⟩,⟨Z2755,Z6411,Z2755,Z2755⟩,⟨Z3545,(R (R Z7085 u10 10) u88 88),Z3545,Z3545⟩⟩,⟨⟨Z948,(R Z4885 u112 112),Z948,Z948⟩,⟨Z2110,Z5492,Z2110,Z2110⟩,⟨(R u113 Z2956 113),(R Z6691 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3763,(R Z7217 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4120 u76 76),(R Z7531 u88 88),(R u1 Z212 1)⟩,⟨Z1201,(R Z5050 u76 76),Z1201,Z1201⟩,⟨Z2344,(R Z5968 u68 68),Z2344,Z2344⟩,⟨Z3177,(R Z6819 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z437 65),Z4318,(R Z7762 u44 44),(R u65 Z437 65)⟩,⟨(R Z1470 u30 30),(R Z5188 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2547 49),(R Z6164 u10 10),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,(R Z6950 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z715,(R Z4752 u22 22),Z715,Z715⟩,⟨(R Z1892 u38 38),(R Z5346 u22 22),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2793 102),Z6535,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3595,(R (R Z7113 u10 10) u44 44),Z3595,Z3595⟩⟩,⟨⟨Z973,(R Z4906 u76 76),Z973,Z973⟩,⟨Z2144,Z5637,Z2144,Z2144⟩,⟨Z3002,(R (R Z6726 u44 44) u68 68),Z3002,Z3002⟩,⟨Z3829,(R (R Z7262 u82 82) u116 116),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,Z7358,(R u65 Z22 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4934 u76 76),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2180,(R Z5703 u112 112),Z2180,Z2180⟩,⟨(R u127 Z3050 127),(R (R Z6749 u68 68) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u102 Z283 102),Z4188,(R Z7566 u88 88),(R u102 Z283 102)⟩,⟨(R u26 Z1292 26),(R Z5075 u22 22),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2381,(R Z6027 u68 68),Z2381,Z2381⟩,⟨(R u63 Z3233 63),(R (R Z6858 u44 44) u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4504,(R Z7815 u116 116),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5220,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6232 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3454,Z7007,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z748 79),(R Z4780 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5404 u22 22) u112 112),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z2850 127),Z6587,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3680,(R Z7162 u10 10),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4000,(R Z7463 u44 44),(R u1 Z42 1)⟩,⟨Z1070,(R Z4959 u76 76),Z1070,Z1070⟩,⟨Z2223,Z5846,Z2223,Z2223⟩,⟨(R Z3097 u44 44),(R (R Z6776 u68 68) u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z320 15),Z4250,(R Z7631 u116 116),(R u15 Z320 15)⟩,⟨Z1375,Z5099,Z1375,Z1375⟩,⟨(R Z2477 u44 44),(R Z6083 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3255 127),(R (R Z6884 u10 10) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4680 u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1712,Z5291,Z1712,Z1712⟩,⟨(R u49 Z2717 49),(R Z6363 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3505,(R (R (R Z7050 u10 10) u82 82) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4806,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5442,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6656 u44 44),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3722,(R Z7194 u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4064 u76 76),(R (R Z7507 u44 44) u88 88),(R u36 Z148 36)⟩,⟨Z1167,(R Z4999 u76 76),Z1167,Z1167⟩,⟨Z2295,(R Z5869 u112 112),Z2295,Z2295⟩,⟨(R u63 Z3126 63),(R (R Z6802 u68 68) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4298 u22 22) u112 112),Z7735,(R Z375 u40 40)⟩,⟨(R u26 Z1408 26),Z5173,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2534 113),(R Z6131 u10 10),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z6912 u44 44) u82 82),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R Z693 u10 10),(R Z4734 u76 76),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R Z1813 u100 100),(R Z5314 u22 22),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6428,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3563,(R (R (R Z7092 u10 10) u88 88) u116 116),Z3563,Z3563⟩⟩,⟨⟨Z952,(R Z4890 u112 112),Z952,Z952⟩,⟨Z2116,Z5502,Z2116,Z2116⟩,⟨(R u26 Z2969 26),(R Z6704 u116 116),(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3771,(R (R Z7233 u44 44) u82 82),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4126 u22 22),(R Z7537 u88 88),(R u65 Z226 65)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5054 u76 76),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2349,(R Z5980 u68 68),Z2349,Z2349⟩,⟨Z3198,(R (R Z6824 u44 44) u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z447 65),Z4348,(R Z7766 u116 116),(R u65 Z447 65)⟩,⟨(R u94 Z1480 94),Z5192,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2551 49),(R (R Z6180 u82 82) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3378,(R Z6958 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z726 15),Z4760,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1897,(R Z5350 u22 22),Z1897,Z1897⟩,⟨(R u102 Z2798 102),Z6547,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3632,(R Z7117 u10 10),Z3632,Z3632⟩⟩,⟨⟨Z977,(R Z4914 u76 76),Z977,Z977⟩,⟨(R (R Z2162 u10 10) u44 44),(R Z5648 u112 112),(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨Z3012,(R (R (R Z6731 u10 10) u68 68) u82 82),Z3012,Z3012⟩,⟨Z3847,(R (R Z7283 u44 44) u82 82),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R Z7403 u88 88),(R u65 Z26 65)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R Z4939 u22 22) u76 76),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2184,Z5707,Z2184,Z2184⟩,⟨(R u127 Z3061 127),(R (R Z6754 u68 68) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4196,Z7593,(R u102 Z288 102)⟩,⟨(R (R u26 (R Z1311 u10 10) 26) u30 30),(R Z5082 u22 22),(R (R u26 (R Z1311 u10 10) 26) u30 30),(R (R u26 (R Z1311 u10 10) 26) u30 30)⟩,⟨(R u102 Z2392 102),(R Z6035 u82 82),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3238 63),(R Z6870 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4512,(R Z7837 u116 116),(R u79 Z551 79)⟩,⟨(R u96 (R u94 Z1645 94) 96),Z5241,(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R u36 Z2657 36),(R Z6276 u44 44),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3463,(R Z7030 u44 44),Z3463,Z3463⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4784 u22 22),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u102 Z1975 102),(R Z5409 u22 22),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2863,Z6596,Z2863,Z2863⟩,⟨Z3686,(R (R Z7166 u10 10) u44 44),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4028,(R (R Z7480 u44 44) u116 116),(R u65 Z70 65)⟩,⟨Z1075,(R Z4964 u76 76),Z1075,Z1075⟩,⟨Z2236,Z5850,Z2236,Z2236⟩,⟨Z3109,(R Z6784 u68 68),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z335 79),(R Z4262 u22 22),Z7648,(R u79 Z335 79)⟩,⟨(R Z1388 u95 95),(R Z5123 u112 112),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u49 Z2514 49),(R Z6091 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z6889 u10 10),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4704,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u102 Z1756 102),Z5296,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2732 113),(R (R Z6384 u44 44) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3519,(R (R Z7065 u10 10) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4834 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z5452,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u49 Z2932 49),Z6667,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3745,(R (R Z7206 u82 82) u88 88),Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z158,(R Z4098 u76 76),(R Z7522 u88 88),Z158⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5035 u76 76),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2315,Z5902,Z2315,Z2315⟩,⟨(R u127 Z3151 127),(R Z6806 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4303 u22 22),Z7740,(R u104 Z383 104)⟩,⟨(R u96 Z1425 96),Z5177,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u113 Z2539 113),(R Z6140 u10 10),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3320,(R Z6916 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R (R Z697 u10 10) u30 30),(R Z4739 u76 76),(R (R Z697 u10 10) u30 30),(R (R Z697 u10 10) u30 30)⟩,⟨(R u36 Z1821 36),(R Z5321 u22 22),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2781,(R Z6440 u116 116),Z2781,Z2781⟩,⟨Z3572,(R Z7097 u10 10),Z3572,Z3572⟩⟩,⟨⟨Z964,(R Z4898 u112 112),Z964,Z964⟩,⟨Z2130,Z5506,Z2130,Z2130⟩,⟨(R u26 Z2980 26),(R (R Z6713 u10 10) u68 68),(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3810,(R Z7248 u82 82),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z244,Z4140,(R (R Z7552 u44 44) u88 88),Z244⟩,⟨(R u26 Z1236 26),Z5058,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2355,(R Z5996 u68 68),Z2355,Z2355⟩,⟨(R Z3203 u30 30),(R Z6828 u68 68),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z492,Z4364,Z7774,Z492⟩,⟨(R Z1499 u95 95),(R Z5200 u22 22),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6203 u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3394,Z6970,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z731 15),(R Z4764 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1905 102),(R Z5360 u22 22),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2808 63),Z6555,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3641,(R Z7133 u10 10),Z3641,Z3641⟩⟩,⟨⟨Z981,(R Z4918 u76 76),Z981,Z981⟩,⟨Z2166,Z5652,Z2166,Z2166⟩,⟨(R Z3016 u90 90),(R (R Z6735 u10 10) u68 68),(R Z3016 u90 90),(R Z3016 u90 90)⟩,⟨Z3858,(R (R Z7287 u82 82) u116 116),Z3858,Z3858⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33119 ok33119)
