import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s28501 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080971125435793466) (lf 90117) (lf 90117)) (node (lf 26941055131685) (lf 9298239972726016966702) (lf 26941055131685) (lf 26941055131685)) (node (lf 134704470204565) (lf 120952453365772) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926889558109) (lf 945853783786012720) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 24740957921293) (lf 9150539902853831098384) (lf 24740957921293) (lf 24740957921293)) (node (lf 3422855189) (lf 1004400583371014164) (lf 3422855189) (lf 3422855189)) (node (lf 1135028616763703452) (lf 1098959680723779604) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3285391) (lf 909824988512075826) (lf 3285391) (lf 3285391))) (node (node (lf 5838659603) (lf 8855211860285916020764) (lf 5838659603) (lf 5838659603)) (node (lf 8389107757) (lf 122610043404330) (lf 8389107757) (lf 8389107757)) (node (lf 8121098345) (lf 990910675210174484) (lf 8121098345) (lf 8121098345)) (node (lf 3162443) (lf 118759873151036) (lf 3162443) (lf 3162443))) (node (node (lf 1826967) (lf 9298239969427482083368) (lf 1826967) (lf 1826967)) (node (lf 1695823) (lf 1004423676336767044) (lf 1695823) (lf 1695823)) (node (lf 8389599349) (lf 118760409694244) (lf 8389599349) (lf 8389599349)) (lf 3383707))) (node (node (node (lf 1335431) (lf 136352529055840) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 963886874932985940) (lf 33538124849165) (lf 33538124849165)) (node (lf 9076798002144061571270) (lf 108856349163532) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513900345000124) (lf 103361072824368) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 13892706443) (lf 774711497837576216) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669491) (lf 1099000914557960212) (lf 135802102669491) (lf 135802102669491)) (node (lf 843811) (lf 81370840170516) (lf 843811) (lf 843811)) (node (lf 3375385) (lf 909830491170488380) (lf 3375385) (lf 3375385))) (node (node (lf 6107389979) (lf 8043708243428550230044) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 122609640030256) (lf 1564847) (lf 1564847)) (node (lf 68727060930605) (lf 91266444738596) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539287) (lf 118760409989188) (lf 3539287) (lf 3539287))) (node (node (lf 303139) (lf 8855256905078282829868) (lf 303139) (lf 303139)) (node (lf 50033618231379) (lf 122610043666506) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982748884) (lf 115455700910116) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 119859854393368))) (node (node (node (lf 1613957) (lf 8855139796094808195088) (lf 1613957) (lf 1613957)) (node (lf 131403384971431) (lf 9298239996915272777818) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439131) (lf 118759872757772) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056439) (lf 118761349333040) (lf 2056439) (lf 2056439))) (node (node (lf 5570256915) (lf 981880382318559256) (lf 5570256915) (lf 5570256915)) (node (lf 33539064487979) (lf 111063492804644) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990851) (lf 945857086750343188) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 1098987173078532166) (lf 3211559) (lf 3211559))) (node (node (lf 85835946946058649289785356) (lf 9150666010240467468316) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15369674949) (lf 1004410480989077554) (lf 15369674949) (lf 15369674949)) (node (lf 16040943791) (lf 120952453464100) (lf 16040943791) (lf 16040943791)) (node (lf 3228003) (lf 1098989367538286666) (lf 3228003) (lf 3228003))) (node (node (lf 127005875364007) (lf 8855401020266358947884) (lf 127005875364007) (lf 127005875364007)) (node (lf 8929206032956583854226) (lf 122610311299164) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2039929) (lf 1098969576328527910) (lf 2039929) (lf 2039929)) (lf 774711505823563816))) (node (node (node (lf 9664774276) (lf 6862972500923845558288) (lf 9664774276) (lf 9664774276)) (node (lf 3288670225) (lf 107764957872140) (lf 3288670225) (lf 3288670225)) (node (lf 53332555767837) (lf 120953259130892) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034801) (lf 909828291744579634) (lf 8658034801) (lf 8658034801))) (node (node (lf 1677893637) (lf 131948912312344) (lf 1677893637) (lf 1677893637)) (node (lf 9224227824150620029098) (lf 105015709843494) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892455) (lf 972885281584218132) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 120958627938396) (lf 3375425) (lf 3375425))) (node (node (lf 270351) (lf 783718700582027304) (lf 270351) (lf 270351)) (node (lf 22012559430) (lf 14967046328) (lf 22012559430) (lf 22012559430)) (node (lf 7852679251) (lf 108863999754276) (lf 7852679251) (lf 7852679251)) (node (lf 3482023) (lf 1098999263142936668) (lf 3482023) (lf 3482023))) (node (node (lf 90068884532266470469812234) (lf 9297996778346138517550) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 134704738771155) (lf 945837291111350284) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153058410180837560) (lf 882798990016774186) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 94568939520044)))) (node (node (node (node (lf 90119) (lf 116554675683363) (lf 90119) (lf 90119)) (node (lf 33538124898341) (lf 1080963973644025910) (lf 33538124898341) (lf 33538124898341)) (node (lf 9002984002601856041108) (lf 801731996492808204) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68726792364093) (lf 103366441533488) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 9887652997285959254020) (lf 8855419019271705673744) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7852236837) (lf 882810540257738772) (lf 7852236837) (lf 7852236837)) (node (lf 778327) (lf 747678908983590932) (lf 778327) (lf 778327)) (node (lf 3449251) (lf 990910677223440434) (lf 3449251) (lf 3449251))) (node (node (lf 12282159239) (lf 7822203199355556839452) (lf 12282159239) (lf 12282159239)) (node (lf 68723570745373) (lf 1099000916034355242) (lf 68723570745373) (lf 68723570745373)) (node (lf 108807751488355205487820840) (lf 990873288862040084) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3342667) (lf 103361341620284) (lf 3342667) (lf 3342667))) (node (node (lf 2214830105) (lf 7822203208151649861676) (lf 2214830105) (lf 2214830105)) (node (lf 16040714443) (lf 122608700719172) (lf 16040714443) (lf 16040714443)) (node (lf 139104933028083) (lf 1098986069003108388) (lf 139104933028083) (lf 139104933028083)) (lf 878296495001272336))) (node (node (node (lf 1597579) (lf 702640708586242064) (lf 1597579) (lf 1597579)) (node (lf 12617883818) (lf 8855419056655101018196) (lf 12617883818) (lf 12617883818)) (node (lf 9076798001593970114710) (lf 6979715084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056891) (lf 945863679390810160) (lf 1056891) (lf 1056891))) (node (node (lf 7600842263877932630150) (lf 783720896249823256) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135801968418983) (lf 12818186276) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892581) (lf 6936777493816350752788) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 1098981675520393276) (lf 3391773) (lf 3391773))) (node (node (lf 14698127515) (lf 954848889352650780) (lf 14698127515) (lf 14698127515)) (node (lf 1441222253529661472) (lf 122610311200816) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 13429788191944845590572) (lf 101166478606372) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3277149) (lf 9003002007648207601732) (lf 3277149) (lf 3277149))) (node (node (lf 1400995) (lf 8855274919476792344620) (lf 1400995) (lf 1400995)) (node (lf 102158438002440724053245970) (lf 111063493083210) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 14496366628) (lf 8121147479) (lf 8121147479)) (lf 138551552344088))) (node (node (node (lf 1171591) (lf 8855193839290336739344) (lf 1171591) (lf 1171591)) (node (lf 1071961176664260750) (lf 122605478772748) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8191345281055680184474) (lf 118760409694220) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023663) (lf 120960775323696) (lf 2023663) (lf 2023663))) (node (node (lf 12013707411) (lf 1135002771930857496) (lf 12013707411) (lf 12013707411)) (node (lf 11585104750433446281242) (lf 14967046180) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7315726437) (lf 101165002752020) (lf 7315726437) (lf 7315726437)) (node (lf 3195179) (lf 111063023288394) (lf 3195179) (lf 3195179))) (node (node (lf 121506572230805) (lf 6862963506918730334248) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 122610043469874) (lf 1630279) (lf 1630279)) (node (lf 8855513644349823500462) (lf 101167015542820) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178857) (lf 1098997070428012626) (lf 3178857) (lf 3178857))) (node (node (lf 8486322024707295297670) (lf 8855419034664868462636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327672045651) (lf 14966161512) (lf 64327672045651) (lf 64327672045651)) (node (lf 1693423836756607080) (lf 101166210678822) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 1134999476013858856))) (node (node (node (lf 11275468932) (lf 783705506442493968) (lf 11275468932) (lf 11275468932)) (node (lf 3959873587) (lf 14967046156) (lf 3959873587) (lf 3959873587)) (node (lf 12839492372788973043740) (lf 81367081975828) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056881) (lf 1098979476094484530) (lf 1056881) (lf 1056881))) (node (node (lf 117108525670547) (lf 1135039055815114776) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548349) (lf 1004413778718703654) (lf 1548349) (lf 1548349)) (node (lf 7047274535) (lf 9002893894868871446548) (lf 7047274535) (lf 7047274535)) (node (lf 3506497) (lf 134152767570024) (lf 3506497) (lf 3506497))) (node (node (lf 10551960966120767406094) (lf 8855256902879259574312) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 12175328513094792527882) (lf 882810542942093372) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846332147) (lf 120958627840036) (lf 16846332147) (lf 16846332147)) (lf 3252619)) (node (node (lf 102815948431499) (lf 8855392014166615818286) (lf 102815948431499) (lf 102815948431499)) (node (lf 134704470319301) (lf 81371108376588) (lf 134704470319301) (lf 134704470319301)) (node (lf 8255135803) (lf 6936777505910978658346) (lf 8255135803) (lf 8255135803)) (lf 1135001675037114412)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135023667417153620) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723179) (lf 8855392020763685584954) (lf 59927477723179) (lf 59927477723179)) (node (lf 12618104422856248672278) (lf 101166478606348) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105067245789) (lf 14497022000) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1140973575) (lf 9150666003643397701648) (lf 1140973575) (lf 1140973575)) (node (lf 1387172460931350548) (lf 1004418175557320724) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 1827023) (lf 101165002260500) (lf 1827023) (lf 1827023)) (node (lf 3260685) (lf 990889781536456754) (lf 3260685) (lf 3260685))) (node (node (lf 1261025489527685140) (lf 8855220867485170778140) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 139100905906333) (lf 103360468844592) (lf 139100905906333) (lf 139100905906333)) (node (lf 7181262891) (lf 1098959680724336660) (lf 7181262891) (lf 7181262891)) (node (lf 3490127) (lf 972888583340376132) (lf 3490127) (lf 3490127))) (node (node (lf 2214797329) (lf 8855220876281263800364) (lf 2214797329) (lf 2214797329)) (node (lf 131405532717255) (lf 1004418178912763974) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028053) (lf 108858899480612) (lf 139104933028053) (lf 139104933028053)) (lf 1080971122617221136))) (node (node (node (lf 1089541) (lf 79171279847440) (lf 1089541) (lf 1089541)) (node (lf 12617883818) (lf 1135023662652194900) (lf 12617883818) (lf 12617883818)) (node (lf 136354006221012) (lf 97863783038988) (lf 136354006221012) (lf 136354006221012)) (node (lf 1007727) (lf 107759387836464) (lf 1007727) (lf 1007727))) (node (node (lf 1225005488064806924) (lf 954857684640038936) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 9076653869361651826838) (lf 12819300388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876131) (lf 8117369114535909539860) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 118760410644548) (lf 3359007) (lf 3359007))) (node (node (lf 14698111115) (lf 8043744272225569259548) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 14966161456) (lf 614467) (lf 614467)) (node (lf 7584211023) (lf 97859890708516) (lf 7584211023) (lf 7584211023)) (node (lf 3375457) (lf 972888583474593862) (lf 3375457) (lf 3375457))) (node (node (lf 30239724216359) (lf 8855364991469339918380) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211795902611) (lf 1004423677276291154) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130791) (lf 120953527566372) (lf 16712130791) (lf 16712130791)) (lf 837759151358033948))) (node (node (node (lf 11208351879) (lf 7822194185559232315408) (lf 11208351879) (lf 11208351879)) (node (lf 3288719401) (lf 122606686879756) (lf 3288719401) (lf 3288719401)) (node (lf 1810525) (lf 118760543928332) (lf 1810525) (lf 1810525)) (node (lf 1958079) (lf 120953259130928) (lf 1958079) (lf 1958079))) (node (node (lf 12013756563) (lf 1080977167783411736) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393267) (lf 14966128676) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852630117) (lf 7453331363877431509012) (lf 7852630117) (lf 7852630117)) (node (lf 3424565) (lf 990907379091210322) (lf 3424565) (lf 3424565))) (node (node (lf 121508719730837) (lf 8043555127638289121320) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023109831) (lf 105015306715186) (lf 127008023109831) (lf 127008023109831)) (node (lf 70926084153393) (lf 909824986230177828) (lf 70926084153393) (lf 70926084153393)) (node (lf 3342697) (lf 1098993765584797778) (lf 3342697) (lf 3342697))) (node (node (lf 57727649128487) (lf 1135001672419639340) (lf 57727649128487) (lf 57727649128487)) (node (lf 64327135158293) (lf 81366276538380) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283609) (lf 972885282792177702) (lf 141303956283609) (lf 141303956283609)) (lf 878301994438541356))) (node (node (node (lf 5033517067) (lf 819734303461523472) (lf 5033517067) (lf 5033517067)) (node (lf 837769598262853778) (lf 14966161420) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733455517) (lf 882786895388770324) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249018097) (lf 9002857882564526833714) (lf 17249018097) (lf 17249018097))) (node (node (lf 116558702747794) (lf 8855193845887406506012) (lf 116558702747794) (lf 116558702747794)) (node (lf 8389107771) (lf 105014501408806) (lf 8389107771) (lf 8389107771)) (node (lf 16577781959) (lf 909808495569223700) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 882808888305942588) (lf 3195205) (lf 3195205))) (node (node (lf 1564833) (lf 954855486422417448) (lf 1564833) (lf 1564833)) (node (lf 13893197963) (lf 1098983325056270396) (lf 13893197963) (lf 13893197963)) (node (lf 16577880243) (lf 882808885621522468) (lf 16577880243) (lf 16577880243)) (lf 3506553)) (node (node (lf 129205167055019) (lf 9298122879135705120814) (lf 129205167055019) (lf 129205167055019)) (node (lf 134705007239381) (lf 3221520396) (lf 134705007239381) (lf 134705007239381)) (node (lf 16980598971) (lf 101166479114282) (lf 16980598971) (lf 16980598971)) (lf 107214061436974)))) (node (node (node (node (lf 1335429) (lf 1135024766928781398) (lf 1335429) (lf 1335429)) (node (lf 59926672416805) (lf 8855392031758801862734) (lf 59926672416805) (lf 59926672416805)) (node (lf 135804250415303) (lf 97859890708492) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224522429) (lf 134152767569968) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 9731956875) (lf 774704900767711256) (lf 9731956875) (lf 9731956875)) (node (lf 1396180759362289686) (lf 105013293416468) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1585337444088922144) (lf 909808493555744788) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3490065) (lf 1098976173398753330) (lf 3490065) (lf 3490065))) (node (node (lf 153933775577108) (lf 8855256896282189807644) (lf 153933775577108) (lf 153933775577108)) (node (lf 1135011022429847708) (lf 108864469516336) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16846250155) (lf 846767993437601828) (lf 16846250155) (lf 16846250155)) (node (lf 3424597) (lf 945863680867319876) (lf 3424597) (lf 3424597))) (node (node (lf 6509830161) (lf 7600878308063751618604) (lf 6509830161) (lf 6509830161)) (node (lf 16174932113) (lf 122608834936902) (lf 16174932113) (lf 16174932113)) (node (lf 1135043461982863588) (lf 111057922768932) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 95668450738200))) (node (node (node (lf 2483200005) (lf 6346382602065745772560) (lf 2483200005) (lf 2483200005)) (node (lf 25841409253391) (lf 1135024762163822678) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133398278219) (lf 14497021964) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105591) (lf 1098987168514752560) (lf 2105591) (lf 2105591))) (node (node (lf 1319057) (lf 1116987273641295896) (lf 1319057) (lf 1319057)) (node (lf 16644513974) (lf 107764957872164) (lf 16644513974) (lf 16644513974)) (node (lf 1892515) (lf 846777894948012052) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 1098986073566904388) (lf 3227941) (lf 3227941))) (node (node (lf 33537050976269) (lf 8855419025868775440412) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 122607895986226) (lf 1663171) (lf 1663171)) (node (lf 16175194343) (lf 108856349163556) (lf 16175194343) (lf 16175194343)) (node (lf 3490145) (lf 990910678834053194) (lf 3490145) (lf 3490145))) (node (node (lf 96218610196615) (lf 8855392013067104190508) (lf 96218610196615) (lf 96218610196615)) (node (lf 133605092909203) (lf 14497079404) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 134148204101668) (lf 16577880247) (lf 16577880247)) (lf 1080971123422527516))) (node (node (node (lf 13356032135) (lf 8855211853688846254096) (lf 13356032135) (lf 13356032135)) (node (lf 62125695688721) (lf 105015306240012) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725718605909) (lf 1098993765584617484) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067577) (lf 134148204068912) (lf 8658067577) (lf 8658067577))) (node (node (lf 1220629) (lf 1135023662652096536) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 134155384815652) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564517) (lf 846758100785922068) (lf 7852564517) (lf 7852564517)) (node (lf 3359035) (lf 120960776077404) (lf 3359035) (lf 3359035))) (node (node (lf 990895282853224602) (lf 9297933724652820332584) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1035945575395639430) (lf 122608701341764) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13577380161132323209264) (lf 97863783039012) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3309933) (lf 14496399464) (lf 3309933) (lf 3309933))) (node (node (lf 12349415590) (lf 8855256906177794457646) (lf 12349415590) (lf 12349415590)) (node (lf 64327135043605) (lf 101165002031116) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315284696) (lf 91266713714726) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 927848737165393964))) (node (node (node (lf 13624369291) (lf 9297996761853464100880) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 860278798225293332) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16980353237) (lf 118757188206612) (lf 16980353237) (lf 16980353237)) (node (lf 3219847) (lf 972886383109128242) (lf 3219847) (lf 3219847))) (node (node (lf 1237015) (lf 7822194192156302082076) (lf 1237015) (lf 1237015)) (node (lf 499757) (lf 105015709876266) (lf 499757) (lf 499757)) (node (lf 7584161895) (lf 8117513229723985657876) (lf 7584161895) (lf 7584161895)) (node (lf 3342661) (lf 909830485801779260) (lf 3342661) (lf 3342661))) (node (node (lf 1564827) (lf 8855401018067335692328) (lf 1564827) (lf 1564827)) (node (lf 1663173) (lf 1004413780731969604) (lf 1663173) (lf 1663173)) (node (lf 9224480056519836713138) (lf 103361072824356) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3391869)) (node (node (lf 8633859947400709554314) (lf 1080959575597514798) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134704738771093) (lf 107756703219724) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846119099) (lf 118758665191466) (lf 16846119099) (lf 16846119099)) (lf 107214598307894))))) (node (node (node (node (node (lf 155653) (lf 1135014320964337722) (lf 155653) (lf 155653)) (node (lf 33538393350187) (lf 9298276001523035996206) (lf 33538393350187) (lf 33538393350187)) (node (lf 9003002018649834406084) (lf 6979616780) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329366109) (lf 118759201587248) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9887580933094851559428) (lf 963849491537641488) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7852154917) (lf 105015709696020) (lf 7852154917) (lf 7852154917)) (node (lf 1826911) (lf 747678905225494548) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 9002920932959310135346) (lf 3293443) (lf 3293443))) (node (node (lf 5838921751) (lf 9150359765465805717532) (lf 5838921751) (lf 5838921751)) (node (lf 8389107741) (lf 1004423674591936554) (lf 8389107741) (lf 8389107741)) (node (lf 66528037642281) (lf 118757188763668) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244363) (lf 1098997068951617596) (lf 3244363) (lf 3244363))) (node (node (lf 1564815) (lf 6715398563727063498796) (lf 1564815) (lf 1564815)) (node (lf 12322920488879339945998) (lf 107764958167108) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121131093) (lf 990899676335603748) (lf 8121131093) (lf 8121131093)) (lf 3441023))) (node (node (node (lf 1597575) (lf 138551552344160) (lf 1597575) (lf 1597575)) (node (lf 59927477723173) (lf 8855401042256591503444) (lf 59927477723173) (lf 59927477723173)) (node (lf 8191327264458147414166) (lf 115454224236556) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153060609606779068) (lf 103361341259824) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 11745222791) (lf 783718697226534936) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 105014500835364) (lf 101717107859607) (lf 101717107859607)) (node (lf 942187) (lf 81371108605972) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 118759873773628) (lf 3424537) (lf 3424537))) (node (node (lf 10537361555) (lf 8855364982673246896156) (lf 10537361555) (lf 10537361555)) (node (lf 175925887369248) (lf 14497079344) (lf 175925887369248) (lf 175925887369248)) (node (lf 110016824881924623630630956) (lf 91266713174052) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3359067) (lf 118760410021956) (lf 3359067) (lf 3359067))) (node (node (lf 319523) (lf 9150404810258172526636) (lf 319523) (lf 319523)) (node (lf 63228026200147) (lf 990902981514461258) (lf 63228026200147) (lf 63228026200147)) (node (lf 2023543) (lf 115455969345572) (lf 2023543) (lf 2023543)) (lf 13087014936))) (node (node (node (lf 13221666949) (lf 9297861653864642740240) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971407) (lf 1117024657037197408) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003407855819) (lf 103361072824332) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056431) (lf 990907372917112880) (lf 2056431) (lf 2056431))) (node (node (lf 5570453523) (lf 95663954444312) (lf 5570453523) (lf 5570453523)) (node (lf 32439015923739) (lf 122609103093796) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990819) (lf 118759605043220) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 945866984770912330) (lf 3309863) (lf 3309863))) (node (node (lf 85837127663781805736280084) (lf 9298239962830412316700) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14295801989) (lf 891817741525762098) (lf 14295801989) (lf 14295801989)) (node (lf 16040911055) (lf 6979715108) (lf 16040911055) (lf 16040911055)) (node (lf 3260771) (lf 1098989367538319434) (lf 3260771) (lf 3260771))) (node (node (lf 6715398561535624495238) (lf 9150548925446248644652) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8929206034056095482002) (lf 120959097733212) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1693423836756623476) (lf 6936777503711955402790) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 878296496611885096))) (node (node (node (lf 92368641507460) (lf 7822203192758487072784) (lf 92368641507460) (lf 92368641507460)) (node (lf 7583703081) (lf 122608834625548) (lf 7583703081) (lf 7583703081)) (node (lf 68725987057693) (lf 7248609292) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034785) (lf 118759605289010) (lf 8658034785) (lf 8658034785))) (node (node (lf 5704458261) (lf 136347495694360) (lf 5704458261) (lf 5704458261)) (node (lf 9224227824150620029082) (lf 860290894061338662) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7449944167) (lf 8117450179329202356244) (lf 7449944167) (lf 7449944167)) (node (lf 3408193) (lf 120958627971164) (lf 3408193) (lf 3408193))) (node (node (lf 221207) (lf 8855220874082240544808) (lf 221207) (lf 221207)) (node (lf 22012559428) (lf 12819300456) (lf 22012559428) (lf 22012559428)) (node (lf 7852679219) (lf 111063023042596) (lf 7852679219) (lf 7852679219)) (node (lf 3506545) (lf 1098999263142969436) (lf 3506545) (lf 3506545))) (node (node (lf 102816082665643) (lf 927837187193028654) (lf 102816082665643) (lf 102816082665643)) (node (lf 119311307530389) (lf 118757188075532) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056315) (lf 118758664699946) (lf 2056315) (lf 2056315)) (lf 107213927219244)))) (node (node (node (node (lf 155655) (lf 116554675683395) (lf 155655) (lf 155655)) (node (lf 24741897609229) (lf 1116992771199860790) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002017000365523092) (lf 91266444738572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852675792889672658419772) (lf 107764488110128) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 9887652997286160605188) (lf 1080943082923098128) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7852236821) (lf 1004410478975811604) (lf 7852236821) (lf 7852236821)) (node (lf 778319) (lf 9002758786880050085908) (lf 778319) (lf 778319)) (node (lf 3383707) (lf 118759202029618) (lf 3383707) (lf 3383707))) (node (node (lf 14429642887) (lf 7895990175650529263644) (lf 14429642887) (lf 14429642887)) (node (lf 103916399599773) (lf 105015306240048) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925227) (lf 990873289130475540) (lf 1925227) (lf 1925227)) (node (lf 3359055) (lf 1098981670956892220) (lf 3359055) (lf 3359055))) (node (node (lf 2214830097) (lf 7895990184446622285868) (lf 2214830097) (lf 2214830097)) (node (lf 13893197967) (lf 1098986074036666436) (lf 13893197967) (lf 13893197967)) (node (lf 136905641320661) (lf 118760543928356) (lf 136905641320661) (lf 136905641320661)) (lf 878297594512916496))) (node (node (node (lf 1335443) (lf 774698303697911824) (lf 1335443) (lf 1335443)) (node (lf 12617883818) (lf 9298140914424935563348) (lf 12617883818) (lf 12617883818)) (node (lf 136903762043093) (lf 7248150540) (lf 136903762043093) (lf 136903762043093)) (node (lf 1056887) (lf 118760409694256) (lf 1056887) (lf 1056887))) (node (node (lf 1187857) (lf 819749693805658136) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 14965669924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925349) (lf 7231925398996240449556) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 891820490707484740) (lf 3473693) (lf 3473693))) (node (node (lf 12550627475) (lf 8855392004271011168284) (lf 12550627475) (lf 12550627475)) (node (lf 175930450772000) (lf 12818645040) (lf 175930450772000) (lf 175930450772000)) (node (lf 13429788193594314358828) (lf 846770192460890148) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3293533) (lf 107759388131396) (lf 3293533) (lf 3293533))) (node (node (lf 1466531) (lf 9150422824656682041388) (lf 1466531) (lf 1466531)) (node (lf 102158438020455122562727954) (lf 1098989372571549770) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 14496399396) (lf 8121147447) (lf 8121147447)) (lf 774708756574732316))) (node (node (node (lf 1237127) (lf 6420241635954756255760) (lf 1237127) (lf 1237127)) (node (lf 1071961176664227982) (lf 12818087948) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029675162) (lf 107759119400972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023647) (lf 14496366640) (lf 2023647) (lf 2023647))) (node (node (lf 14161191059) (lf 100062001020952) (lf 14161191059) (lf 14161191059)) (node (lf 11585104750433446215706) (lf 120959097602084) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 7852597349) (lf 1098979474081218580) (lf 7852597349) (lf 7852597349)) (node (lf 3309867) (lf 111063023321162) (lf 3309867) (lf 3309867))) (node (node (lf 121508719730843) (lf 7600833269868454576168) (lf 121508719730843) (lf 121508719730843)) (node (lf 5839118407) (lf 1004423675128807474) (lf 5839118407) (lf 5839118407)) (node (lf 1974385) (lf 846774590507466788) (lf 1974385) (lf 1974385)) (node (lf 3211625) (lf 990907373722501202) (lf 3211625) (lf 3211625))) (node (node (lf 1384489) (lf 9298140892434703007788) (lf 1384489) (lf 1384489)) (node (lf 51132995624981) (lf 134153237332072) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775554777) (lf 846767996390572070) (lf 136905775554777) (lf 136905775554777)) (lf 783720904101576748))) (node (node (node (lf 1138699) (lf 8855220860888101011472) (lf 1138699) (lf 1138699)) (node (lf 63225878470707) (lf 122610311200780) (lf 63225878470707) (lf 63225878470707)) (node (lf 12839492374438441811996) (lf 801722100888141844) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1056865) (lf 972880885550907442) (lf 1056865) (lf 1056865))) (node (node (lf 117108525670533) (lf 6346436651858344083484) (lf 117108525670533) (lf 117108525670533)) (node (lf 499771) (lf 122610043371558) (lf 499771) (lf 499771)) (node (lf 6912794663) (lf 972886381095862292) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 134152767570028) (lf 3522881) (lf 3522881))) (node (node (lf 1319067) (lf 7822257249148155150376) (lf 1319067) (lf 1319067)) (node (lf 12175328519691862294538) (lf 118760075132988) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662547) (lf 12348882980) (lf 16443662547) (lf 16443662547)) (lf 3375481)) (node (node (lf 129205167038635) (lf 9298113871936450363438) (lf 129205167038635) (lf 129205167038635)) (node (lf 117112149942421) (lf 1098959680723648524) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599027) (lf 882806693443436586) (lf 16980599027) (lf 16980599027)) (lf 1135014320024813612)))) (node (node (node (node (lf 1106053) (lf 117660831187030) (lf 1106053) (lf 1106053)) (node (lf 59926403964941) (lf 9298113878533520130106) (lf 59926403964941) (lf 59926403964941)) (node (lf 12618104422856248573974) (lf 846770192460890124) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139105067245757) (lf 120958627840048) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3154255887) (lf 9298239956233342550032) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 118760074805268) (lf 1499191) (lf 1499191)) (node (lf 1585337444088922204) (lf 846758097833033748) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3293453) (lf 990889781804892210) (lf 3293453) (lf 3293453))) (node (node (lf 1261025489527685140) (lf 9150368772665060474908) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 103916332482716) (lf 122608163455024) (lf 103916332482716) (lf 103916332482716)) (node (lf 16040943819) (lf 1098959680724369428) (lf 16040943819) (lf 16040943819)) (node (lf 3162451) (lf 909834883848290372) (lf 3162451) (lf 3162451))) (node (node (lf 270361) (lf 9150368781461153497132) (lf 270361) (lf 270361)) (node (lf 8781650092016033906830) (lf 122610043633734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641205973) (lf 1098987168514752548) (lf 136905641205973) (lf 136905641205973)) (lf 107212852920344))) (node (node (node (lf 1409392645) (lf 1080943082922508304) (lf 1409392645) (lf 1409392645)) (node (lf 1540269) (lf 9298239993616737894484) (lf 1540269) (lf 1540269)) (node (lf 16644776150) (lf 1098976173398310924) (lf 16644776150) (lf 16644776150)) (node (lf 974959) (lf 1098986069003108400) (lf 974959) (lf 974959))) (node (node (lf 1225005489071464462) (lf 963864884028997656) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 9076653868811560468630) (lf 14966784036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 801722104512135188) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 990899682509815876) (lf 3490079) (lf 3490079))) (node (node (lf 14698373275) (lf 963856088607408156) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 134153237332016) (lf 680003) (lf 680003)) (node (lf 7584210991) (lf 12348424228) (lf 7584210991) (lf 7584210991)) (node (lf 3408225) (lf 990910678565617734) (lf 3408225) (lf 3408225))) (node (node (lf 88859811084653856798556166) (lf 9298086849239174463532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 133605361361107) (lf 122609640210514) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130775) (lf 1098999263142838308) (lf 16712130775) (lf 16712130775)) (lf 878304192388087836))) (node (node (node (lf 13355835527) (lf 7895981161854204739600) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688745) (lf 105014769303564) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332555817045) (lf 108858899480588) (lf 53332555817045) (lf 53332555817045)) (node (lf 1827007) (lf 120953527566384) (lf 1827007) (lf 1827007))) (node (node (lf 14161240211) (lf 981901273039798296) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 12818677796) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315693637) (lf 7748479269057321205780) (lf 7315693637) (lf 7315693637)) (node (lf 3359031) (lf 115461069799506) (lf 3359031) (lf 3359031))) (node (node (lf 846764701413228692) (lf 774711501327269928) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1035945575865442498) (lf 1099000916571226162) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13577380161132323242088) (lf 118759201587236) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3178861) (lf 1098993765584830546) (lf 3178861) (lf 3178861))) (node (node (lf 57727649128485) (lf 9150666019036560490540) (lf 57727649128485) (lf 57727649128485)) (node (lf 64327672045637) (lf 747678904554258444) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956283577) (lf 882796793409601574) (lf 141303956283577) (lf 141303956283577)) (lf 837764099630121004))) (node (node (node (lf 11476787339) (lf 8855256889685120040976) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376620322978) (lf 134155384815628) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16980353243) (lf 891794094777729044) (lf 16980353243) (lf 16980353243)) (node (lf 141304157634800) (lf 972885283597484082) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 116558232961156) (lf 6420241642551826022428) (lf 116558232961156) (lf 116558232961156)) (node (lf 4094124061) (lf 1098983323579875366) (lf 4094124061) (lf 4094124061)) (node (lf 16577781927) (lf 909808495837659156) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 972886383780216892) (lf 3227973) (lf 3227973))) (node (node (lf 1826977) (lf 8855392010868080934952) (lf 1826977) (lf 1826977)) (node (lf 14698504331) (lf 1099000917242314812) (lf 14698504331) (lf 14698504331)) (node (lf 16846315731) (lf 891816085010481188) (lf 16846315731) (lf 16846315731)) (lf 3539321)) (node (node (lf 129204361715851) (lf 981880382721572910) (lf 129204361715851) (lf 129204361715851)) (node (lf 121510599237781) (lf 97859890610188) (lf 121510599237781) (lf 121510599237781)) (node (lf 16846315739) (lf 972880885014036522) (lf 16846315739) (lf 16846315739)) (lf 1080959579020197934)))) (node (node (node (node (lf 1597573) (lf 1117012562409111587) (lf 1597573) (lf 1597573)) (node (lf 33538393350157) (lf 1080977167783559246) (lf 33538393350157) (lf 33538393350157)) (node (lf 119311441649815) (lf 12348424204) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664395965) (lf 882808885621522480) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 9731956871) (lf 783712100156669976) (lf 9731956871) (lf 9731956871)) (node (lf 1396180759362191382) (lf 122605479460884) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 843877) (lf 945837291111579668) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 1098976173398786098) (lf 3277077) (lf 3277077))) (node (node (lf 3959660571) (lf 7822257242551085383708) (lf 3959660571) (lf 3959660571)) (node (lf 138551150084252) (lf 122608834625584) (lf 138551150084252) (lf 138551150084252)) (node (lf 15772246187) (lf 882796790993436708) (lf 15772246187) (lf 15772246187)) (node (lf 3359063) (lf 945863681135755332) (lf 3359063) (lf 3359063))) (node (node (lf 794657) (lf 7822239236948668891180) (lf 794657) (lf 794657)) (node (lf 1974417) (lf 1099000917913403462) (lf 1974417) (lf 1974417)) (node (lf 1135043461982863572) (lf 1098989367538040868) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 107214597963800))) (node (node (node (lf 4630683653) (lf 6420169578360718196752) (lf 4630683653) (lf 4630683653)) (node (lf 61026049810471) (lf 9298239994716249522262) (lf 61026049810471) (lf 61026049810471)) (node (lf 50033349713947) (lf 12348882956) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105583) (lf 118760812396592) (lf 2105583) (lf 2105583))) (node (node (lf 1204243) (lf 1135001672419213336) (lf 1204243) (lf 1204243)) (node (lf 136351858475176) (lf 122608700391460) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990891) (lf 882806691967041556) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 118760544862278) (lf 3309861) (lf 3309861))) (node (node (lf 51129237020685) (lf 9298140883638609985564) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 860290894866645042) (lf 1728707) (lf 1728707)) (node (lf 16175194319) (lf 111055640854564) (lf 16175194319) (lf 16175194319)) (node (lf 3514795) (lf 118760812642378) (lf 3514795) (lf 3514795))) (node (node (lf 127005338443943) (lf 9150539918246993887276) (lf 127005338443943) (lf 127005338443943)) (node (lf 8929206034056162730178) (lf 14967046252) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577781975) (lf 101166210220070) (lf 16577781975) (lf 16577781975)) (lf 1116999920441557020))) (node (node (node (lf 11342585991) (lf 9150359758868735950864) (lf 11342585991) (lf 11342585991)) (node (lf 3288703017) (lf 12819300364) (lf 3288703017) (lf 3288703017)) (node (lf 51133398294557) (lf 120960775323660) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067569) (lf 134148204101680) (lf 8658067569) (lf 8658067569))) (node (node (lf 1677893651) (lf 117654187327512) (lf 1677893651) (lf 1677893651)) (node (lf 138001260109979) (lf 860280998456541222) (lf 138001260109979) (lf 138001260109979)) (node (lf 6778560549) (lf 846758101054357524) (lf 6778560549) (lf 6778560549)) (node (lf 3391803) (lf 14497022056) (lf 3391803) (lf 3391803))) (node (node (lf 990895282651873428) (lf 6715398561528040243240) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8486466157489704943750) (lf 108864470450246) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577380161132188991536) (lf 1098976173398310948) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3342701) (lf 134154915053672) (lf 3342701) (lf 3342701))) (node (node (lf 1400875) (lf 837765194645454894) (lf 1400875) (lf 1400875)) (node (lf 12544308438262509879316) (lf 846758097832804364) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153058410315284664) (lf 1098969576328986662) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 963864889196724268))) (node (node (node (lf 13624500363) (lf 927820694518611984) (lf 13624500363) (lf 13624500363)) (node (lf 4094058533) (lf 1004396185324437524) (lf 4094058533) (lf 4094058533)) (node (lf 14832803997) (lf 990873288056274964) (lf 14832803997) (lf 14832803997)) (node (lf 3227907) (lf 9002902918560800620594) (lf 3227907) (lf 3227907))) (node (node (lf 1677910023) (lf 7895981168451274506268) (lf 1677910023) (lf 1677910023)) (node (lf 499741) (lf 882810541734133802) (lf 499741) (lf 499741)) (node (lf 8121032807) (lf 945837292588253204) (lf 8121032807) (lf 8121032807)) (node (lf 3162439) (lf 945859282820808764) (lf 3162439) (lf 3162439))) (node (node (lf 1826971) (lf 1080956277062631464) (lf 1826971) (lf 1826971)) (node (lf 1810635) (lf 945863686705791044) (lf 1810635) (lf 1810635)) (node (lf 2007157) (lf 103361341259812) (lf 2007157) (lf 2007157)) (lf 3416479)) (node (node (lf 8633913990596238000266) (lf 1116988373153349678) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134705007206597) (lf 108856349065228) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298289549712696230074) (lf 101167015542832) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1135007172595253302))))) (node (node (node (node (node (lf 286725) (lf 113262784675918) (lf 286725) (lf 286725)) (node (lf 26941055131661) (lf 954863183003811894) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117540287063797563540) (lf 7248052236) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329366077) (lf 97863783039024) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 9887652990688889487364) (lf 8855401004873196158992) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7852154901) (lf 122607895740436) (lf 7852154901) (lf 7852154901)) (node (lf 794719) (lf 828753600833699860) (lf 794719) (lf 794719)) (node (lf 3318163) (lf 945853785262669874) (lf 3318163) (lf 3318163))) (node (node (lf 12282159251) (lf 9297933718055750565916) (lf 12282159251) (lf 12282159251)) (node (lf 8389107757) (lf 122606955855914) (lf 8389107757) (lf 8389107757)) (node (lf 7584161833) (lf 118757188796436) (lf 7584161833) (lf 7584161833)) (node (lf 3260747) (lf 990895279094595644) (lf 3260747) (lf 3260747))) (node (node (lf 1826959) (lf 6862972516317008347180) (lf 1826959) (lf 1826959)) (node (lf 12322920488879339913230) (lf 122608700686404) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8389566549) (lf 107759119400996) (lf 8389566549) (lf 8389566549)) (lf 3506559))) (node (node (node (lf 1204363) (lf 1135039060579942512) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 9298122900026426048596) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798002144061571222) (lf 14495907852) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1139548161054572732) (lf 1098981670956531760) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 13892706439) (lf 92365419511832) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669463) (lf 105014769303588) (lf 135802102669463) (lf 135802102669463)) (node (lf 942115) (lf 1098959680723877908) (lf 942115) (lf 942115)) (node (lf 3490073) (lf 103366441893948) (lf 3490073) (lf 3490073))) (node (node (lf 10537361547) (lf 7896161312436369653788) (lf 10537361547) (lf 10537361547)) (node (lf 175930450870320) (lf 14967046192) (lf 175930450870320) (lf 175930450870320)) (node (lf 13429734148749317144620) (lf 1098969576328445988) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3178845) (lf 1098997069488488516) (lf 3178845) (lf 3178845))) (node (node (lf 352291) (lf 9297978762848117375020) (lf 352291) (lf 352291)) (node (lf 63228026216531) (lf 1004423676739420234) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147507) (lf 1098993765584617508) (lf 8121147507) (lf 8121147507)) (lf 131954482479128))) (node (node (node (lf 1105927) (lf 6346436645261274316816) (lf 1105927) (lf 1105927)) (node (lf 855780147877691534) (lf 1135039055815114848) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410684874907) (lf 103361341259788) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056415) (lf 115455969345584) (lf 2056415) (lf 2056415))) (node (node (lf 10134659219) (lf 1080959575597105176) (lf 10134659219) (lf 10134659219)) (node (lf 67623924949035) (lf 122609640030244) (lf 67623924949035) (lf 67623924949035)) (node (lf 8929278100447367282850) (lf 990893083024130068) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424553) (lf 118760813297738) (lf 3424553) (lf 3424553))) (node (node (lf 85837127663781805736280076) (lf 6420241649148895789096) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15369543813) (lf 909832140035276850) (lf 15369543813) (lf 15369543813)) (node (lf 16040911023) (lf 7248150564) (lf 16040911023) (lf 16040911023)) (node (lf 3309923) (lf 990910679370924114) (lf 3309923) (lf 3309923))) (node (node (lf 8486285992611741450374) (lf 9298122878036193493036) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1744981) (lf 122610311331932) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583272) (lf 9002812839971183280166) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 783718705078321192))) (node (node (node (lf 11275387012) (lf 7895990169053459496976) (lf 11275387012) (lf 11275387012)) (node (lf 7583703057) (lf 122609640030220) (lf 7583703057) (lf 7583703057)) (node (lf 68725718556701) (lf 134148204101644) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056889) (lf 101167015985202) (lf 1056889) (lf 1056889))) (node (node (lf 5704491029) (lf 138546787385368) (lf 5704491029) (lf 5704491029)) (node (lf 9224227824150619963546) (lf 1004410480183771174) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7986815079) (lf 882786897804951572) (lf 7986815079) (lf 7986815079)) (node (lf 3440961) (lf 1098999267706437724) (lf 3440961) (lf 3440961))) (node (node (lf 221199) (lf 7896026211044618059816) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 134153237889140) (lf 1663051) (lf 1663051)) (node (lf 7718199347) (lf 115461069619236) (lf 7718199347) (lf 7718199347)) (node (lf 3539313) (lf 134148204101736) (lf 3539313) (lf 3539313))) (node (node (lf 96218878664843) (lf 9298086850338686091310) (lf 96218878664843) (lf 96218878664843)) (node (lf 134705007206611) (lf 990873288056143884) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389615707) (lf 93465468076074) (lf 8389615707) (lf 8389615707)) (lf 1080958479508570156)))) (node (node (node (node (lf 155659) (lf 116561319559252) (lf 155659) (lf 155659)) (node (lf 59926403964965) (lf 1135007169977778230) (lf 59926403964965) (lf 59926403964965)) (node (lf 9003002018649834291348) (lf 91266713174028) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 114852675792889672658288700) (lf 108863999754288) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1171471) (lf 1116971880478933008) (lf 1171471) (lf 1171471)) (node (lf 7852040213) (lf 1004411578487455764) (lf 7852040213) (lf 7852040213)) (node (lf 1827035) (lf 6936741465019331723284) (lf 1827035) (lf 1827035)) (node (lf 3178765) (lf 118759202062386) (lf 3178765) (lf 3178765))) (node (node (lf 14429905047) (lf 8043564128240474112028) (lf 14429905047) (lf 14429905047)) (node (lf 139100906021037) (lf 122607492284464) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315742795) (lf 9003001981259928535060) (lf 7315742795) (lf 7315742795)) (node (lf 3440975) (lf 1098981670956924988) (lf 3440975) (lf 3440975))) (node (node (lf 270365) (lf 8043564137036567134252) (lf 270365) (lf 270365)) (node (lf 16040714439) (lf 1099000917779185732) (lf 16040714439) (lf 16040714439)) (node (lf 139104664576213) (lf 990900775847247908) (lf 139104664576213) (lf 139104664576213)) (lf 837759150552727568))) (node (node (node (lf 1597587) (lf 783705503086870544) (lf 1597587) (lf 1597587)) (node (lf 1417386) (lf 1080980466318442580) (lf 1417386) (lf 1417386)) (node (lf 14564376788) (lf 134148203610124) (lf 14564376788) (lf 14564376788)) (node (lf 1056879) (lf 990899676335603760) (lf 1056879) (lf 1056879))) (node (node (lf 10035244966473436872716) (lf 837764092583575576) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 9076653869361651925158) (lf 105015306240036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990885) (lf 7305712375291212873748) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 909834889216999492) (lf 3490077) (lf 3490077))) (node (node (lf 14698111123) (lf 9150539909450900865052) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 14966128688) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 118758664650788) (lf 1957999) (lf 1957999)) (node (lf 3342685) (lf 1098986069003403332) (lf 3342685) (lf 3342685))) (node (node (lf 88255274378863047984037892) (lf 9297996777246626889772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410953392339) (lf 1099000918181838922) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986667575) (lf 134154915053604) (lf 7986667575) (lf 7986667575)) (lf 878296495806578716))) (node (node (node (lf 1368199) (lf 6715389541134645952528) (lf 1368199) (lf 1368199)) (node (lf 8781505959233624260750) (lf 14965571596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029609626) (lf 107759387836428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023615) (lf 14496399408) (lf 2023615) (lf 2023615))) (node (node (lf 12013723795) (lf 102261024309272) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648939) (lf 122610311200804) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047258181) (lf 7231970434992514236436) (lf 7047258181) (lf 7047258181)) (node (lf 3326251) (lf 1098989372101787722) (lf 3326251) (lf 3326251))) (node (node (lf 103914654638229) (lf 7822194198753371848744) (lf 103914654638229) (lf 103914654638229)) (node (lf 6912860231) (lf 105015306682418) (lf 6912860231) (lf 6912860231)) (node (lf 62129722695729) (lf 882803388063301668) (lf 62129722695729) (lf 62129722695729)) (node (lf 3228009) (lf 9003002015344788996178) (lf 3228009) (lf 3228009))) (node (node (lf 26940786663461) (lf 1080958476085887020) (lf 26940786663461) (lf 26940786663461)) (node (lf 64327135158341) (lf 134155384815720) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554745) (lf 846767996659007526) (lf 136905775554745) (lf 136905775554745)) (lf 878297596391964716))) (node (node (node (lf 2885787659) (lf 9150368766067990708240) (lf 2885787659) (lf 2885787659)) (node (lf 102816619585683) (lf 14966128652) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832853205) (lf 101165002162196) (lf 14832853205) (lf 14832853205)) (node (lf 17249050873) (lf 8117414167024857743410) (lf 17249050873) (lf 17249050873))) (node (node (lf 85771907383428) (lf 6420223628153316507676) (lf 85771907383428) (lf 85771907383428)) (node (lf 4094124077) (lf 1004423674323501094) (lf 4094124077) (lf 4094124077)) (node (lf 16040911047) (lf 9002902902068126203924) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 972885284268572732) (lf 3547567) (lf 3547567))) (node (node (lf 1319063) (lf 837761896110571560) (lf 1319063) (lf 1319063)) (node (lf 14698537163) (lf 122610043551804) (lf 14698537163) (lf 14698537163)) (node (lf 16443662515) (lf 12348915748) (lf 16443662515) (lf 16443662515)) (lf 3424633)) (node (node (lf 129204227498123) (lf 963865984212058158) (lf 129204227498123) (lf 129204227498123)) (node (lf 134704470319253) (lf 91262015537164) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980599019) (lf 909828291207708714) (lf 16980599019) (lf 16980599019)) (lf 95668451147822)))) (node (node (node (node (lf 1138821) (lf 1080981565829988387) (lf 1138821) (lf 1138821)) (node (lf 33538393350181) (lf 1080966172667281466) (lf 33538393350181) (lf 33538393350181)) (node (lf 119311441748167) (lf 118758664650764) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067049149) (lf 12348882992) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5301739535) (lf 9298275985030361579536) (lf 5301739535) (lf 5301739535)) (node (lf 30239992635415) (lf 122610043224084) (lf 30239992635415) (lf 30239992635415)) (node (lf 12987084341976450695200) (lf 882786895388868628) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326221) (lf 9003001997752602951730) (lf 3326221) (lf 3326221))) (node (node (lf 153933305790484) (lf 9297942725255005323292) (lf 153933305790484) (lf 153933305790484)) (node (lf 138551150198956) (lf 107764957872176) (lf 138551150198956) (lf 138551150198956)) (node (lf 16040943787) (lf 91262686642212) (lf 16040943787) (lf 16040943787)) (node (lf 3227987) (lf 972892981386952772) (lf 3227987) (lf 3227987))) (node (node (lf 6509830169) (lf 9297942734051098345516) (lf 6509830169) (lf 6509830169)) (node (lf 1974479) (lf 1004423676470984774) (lf 1974479) (lf 1974479)) (node (lf 139104664461525) (lf 118760812396580) (lf 139104664461525) (lf 139104664461525)) (lf 94568939094040))) (node (node (node (lf 2483134469) (lf 1116971880478343184) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 981902372954128470) (lf 1433647) (lf 1433647)) (node (lf 16644776148) (lf 107764488110092) (lf 16644776148) (lf 16644776148)) (node (lf 14093889000144529899614) (lf 118760543928368) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1225005489071464460) (lf 94564442800152) (lf 1225005489071464460) (lf 1225005489071464460)) (node (lf 136901614297257) (lf 105015977410596) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990887) (lf 801722104780570644) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 107764488405060) (lf 3178789) (lf 3178789))) (node (node (lf 8043618171440365453450) (lf 8855401011470265925660) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1614019) (lf 134155384815664) (lf 1614019) (lf 1614019)) (node (lf 7449731119) (lf 103358119936036) (lf 7449731119) (lf 7449731119)) (node (lf 3440993) (lf 118760544239686) (lf 3440993) (lf 3440993))) (node (node (lf 88859811120682653817520134) (lf 7896161321232462676012) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133604958691475) (lf 122610312216668) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712130743) (lf 7248609316) (lf 16712130743) (lf 16712130743)) (lf 954870333855924252))) (node (node (node (lf 11208417415) (lf 8043555114444149587984) (lf 11208417415) (lf 11208417415)) (node (lf 3288719377) (lf 12818186252) (lf 3288719377) (lf 3288719377)) (node (lf 68725987057755) (lf 111057654333452) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445859000902036996286) (lf 1098999263142838320) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161436819) (lf 116554675683352) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393259) (lf 14966161444) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315693605) (lf 972880883537641492) (lf 7315693605) (lf 7315693605)) (node (lf 3424567) (lf 115461069832274) (lf 3424567) (lf 3424567))) (node (node (lf 990879889489084564) (lf 8855211866882985787432) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 963883583311200390) (lf 122608164470844) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13577312605488510992432) (lf 990889780730806308) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3244397) (lf 120960775422044) (lf 3244397) (lf 3244397))) (node (node (lf 1333091880732508196) (lf 9298239971626505338924) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 51132995510293) (lf 81367081844748) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641107641) (lf 909818391173873702) (lf 136905641107641) (lf 136905641107641)) (lf 878304193461829676))) (node (node (node (lf 13624270987) (lf 837748701971038224) (lf 13624270987) (lf 13624270987)) (node (lf 1089971177395601554) (lf 105013292859412) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14832853149) (lf 909808493555646484) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 882803390479368242) (lf 3187075) (lf 3187075))) (node (node (lf 954848892909928580) (lf 6715389547731715719196) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8389107771) (lf 1099000915765919782) (lf 8389107771) (lf 8389107771)) (node (lf 15503777959) (lf 9002920916466635718676) (lf 15503777959) (lf 15503777959)) (node (lf 3260741) (lf 891816087560699964) (lf 3260741) (lf 3260741))) (node (node (lf 1269911) (lf 9298113868637915480104) (lf 1269911) (lf 1269911)) (node (lf 15772246155) (lf 1004411581708681284) (lf 15772246155) (lf 15772246155)) (node (lf 16846315699) (lf 118759872757796) (lf 16846315699) (lf 16846315699)) (lf 3187075)) (node (node (lf 6862972516324592599178) (lf 8855419035764380090414) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 134704738771141) (lf 12348325900) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315707) (lf 846770195682263082) (lf 16846315707) (lf 16846315707)) (lf 1080971124630487086)))) (node (node (node (node (lf 1138823) (lf 1117012567442522202) (lf 1138823) (lf 1138823)) (node (lf 59927477755949) (lf 9298239990318203011150) (lf 59927477755949) (lf 59927477755949)) (node (lf 118211661586583) (lf 103358119936012) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606975708) (lf 118759872757808) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 11745239183) (lf 85768349646872) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957927) (lf 105013293449236) (lf 101717107957927) (lf 101717107957927)) (node (lf 876645) (lf 118757188304916) (lf 876645) (lf 876645)) (node (lf 3293461) (lf 882808893406216252) (lf 3293461) (lf 3293461))) (node (node (lf 6107144219) (lf 8855274910680699322396) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 111063492804656) (lf 1564859) (lf 1564859)) (node (lf 1126030764498567338) (lf 909818389160312868) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3424599) (lf 9002956971651933814852) (lf 3424599) (lf 3424599))) (node (node (lf 10805813393) (lf 7896026213243641315372) (lf 10805813393) (lf 10805813393)) (node (lf 16107815056) (lf 1004418179181199434) (lf 16107815056) (lf 16107815056)) (node (lf 1117027414004498644) (lf 118761349333028) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 117658683621400))) (node (node (node (lf 4630814725) (lf 7822122127965194256400) (lf 4630814725) (lf 4630814725)) (node (lf 11142328842320922066958) (lf 1080983764853325914) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 104576584825608357357961242) (lf 12348915724) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105567) (lf 111057654333488) (lf 2105567) (lf 2105567))) (node (node (lf 3422724115) (lf 927837185984806936) (lf 3422724115) (lf 3422724115)) (node (lf 16644513960) (lf 108864469516324) (lf 16644513960) (lf 16644513960)) (node (lf 1925315) (lf 891813891221798932) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 990900782021443654) (lf 3326245) (lf 3326245))) (node (node (lf 51131384569877) (lf 1080949679992864796) (lf 51131384569877) (lf 51131384569877)) (node (lf 1613893) (lf 1004406082942500914) (lf 1613893) (lf 1613893)) (node (lf 16175194287) (lf 115454224236580) (lf 16175194287) (lf 16175194287)) (node (lf 3539297) (lf 990902975675990090) (lf 3539297) (lf 3539297))) (node (node (lf 100616656707719) (lf 9298113870836938735660) (lf 100616656707719) (lf 100616656707719)) (node (lf 8043744303020015894674) (lf 134154915668084) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781943) (lf 846767993437683750) (lf 16577781943) (lf 16577781943)) (lf 1134996726765027356))) (node (node (node (lf 11342585989) (lf 9297933711458680799248) (lf 11342585989) (lf 11342585989)) (node (lf 3288702993) (lf 14966784012) (lf 3288702993) (lf 3288702993)) (node (lf 68725718605853) (lf 14496366604) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067553) (lf 846777896961278002) (lf 8658067553) (lf 8658067553))) (node (node (lf 1946361877) (lf 1080981565829988376) (lf 1946361877) (lf 1946361877)) (node (lf 138001260044443) (lf 122606686961702) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443547845) (lf 9002857866071852417044) (lf 16443547845) (lf 16443547845)) (node (lf 3440955) (lf 14497022060) (lf 3440955) (lf 3440955))) (node (node (lf 990895282853224596) (lf 7822203205952626606120) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 7047012421) (lf 122608835559494) (lf 7047012421) (lf 7047012421)) (node (lf 17181843694) (lf 103366441533476) (lf 17181843694) (lf 17181843694)) (node (lf 3285391) (lf 134154915053676) (lf 3285391) (lf 3285391))) (node (node (lf 32438747504683) (lf 8855274920576303972398) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510599237843) (lf 882786895388639244) (lf 121510599237843) (lf 121510599237843)) (node (lf 1121531563521802424) (lf 101166478655530) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 963877534184423468))) (node (node (node (lf 909820593553129611) (lf 954842292282884112) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 4094058517) (lf 105013292957716) (lf 4094058517) (lf 4094058517)) (node (lf 139103053717661) (lf 81370840072212) (lf 139103053717661) (lf 139103053717661)) (node (lf 3252619) (lf 972888582132416562) (lf 3252619) (lf 3252619))) (node (node (lf 3691192343) (lf 8043555121041219354652) (lf 3691192343) (lf 3691192343)) (node (lf 1024061) (lf 1004410480452206634) (lf 1024061) (lf 1024061)) (node (lf 7047274537) (lf 945837292856688660) (lf 7047274537) (lf 7047274537)) (node (lf 3424585) (lf 990910677894529084) (lf 3424585) (lf 3424585))) (node (node (lf 1237135) (lf 1116985074618466344) (lf 1237135) (lf 1237135)) (node (lf 1810629) (lf 1004418178778546244) (lf 1810629) (lf 1810629)) (node (lf 8389566579) (lf 1098981670956531748) (lf 8389566579) (lf 8389566579)) (lf 3539325)) (node (node (lf 8633913991695749628042) (lf 1135002771931267118) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330671253) (lf 115454224138252) (lf 121510330671253) (lf 121510330671253)) (node (lf 2072701) (lf 846774590507466800) (lf 2072701) (lf 2072701)) (lf 1135014320695902262))))) (node (node (node (node (node (lf 548869) (lf 981901280086278228) (lf 548869) (lf 548869)) (node (lf 59926672416811) (lf 963870382258569270) (lf 59926672416811) (lf 59926672416811)) (node (lf 9003002018649834406036) (lf 134148203511820) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329235005) (lf 1098976173398310960) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 9887652997286160605194) (lf 981863890047156240) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 4093943829) (lf 1004406080929234964) (lf 4093943829) (lf 4093943829)) (node (lf 778331) (lf 6936723450620822208532) (lf 778331) (lf 778331)) (node (lf 3326211) (lf 945853785531105330) (lf 3326211) (lf 3326211))) (node (node (lf 14429642899) (lf 7600842270470639566876) (lf 14429642899) (lf 14429642899)) (node (lf 8389107741) (lf 105014769844266) (lf 8389107741) (lf 8389107741)) (node (lf 8121032745) (lf 1098997066267262996) (lf 8121032745) (lf 8121032745)) (node (lf 3293515) (lf 9003002003250161090620) (lf 3293515) (lf 3293515))) (node (node (lf 8191210140627507527822) (lf 7600842279266732589100) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893198023) (lf 107764958199876) (lf 13893198023) (lf 13893198023)) (node (lf 112434676557187077582389332) (lf 107759387836452) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 774708755769425936))) (node (node (node (lf 1335435) (lf 1135043458626453624) (lf 1335435) (lf 1335435)) (node (lf 59927477723149) (lf 981901273442500692) (lf 59927477723149) (lf 59927477723149)) (node (lf 9076798002144061472918) (lf 120952453464076) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060609204125884) (lf 909834881834975280) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 13892968591) (lf 1080956277062172696) (lf 13892968591) (lf 13892968591)) (node (lf 100617327796375) (lf 122606955348004) (lf 100617327796375) (lf 100617327796375)) (node (lf 106994141370981130044981282) (lf 828760197903564820) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522841) (lf 103366441926716) (lf 3522841) (lf 3522841))) (node (node (lf 12550643867) (lf 8043735265026314502172) (lf 12550643867) (lf 12550643867)) (node (lf 175930450870304) (lf 120959097602096) (lf 175930450870304) (lf 175930450870304)) (node (lf 13429788193594314407980) (lf 93461709930532) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3244381) (lf 990899677141106756) (lf 3244381) (lf 3244381))) (node (node (lf 1368227) (lf 7822257251347178405932) (lf 1368227) (lf 1368227)) (node (lf 102158438020456222141603906) (lf 122609103339594) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147495) (lf 120960775323684) (lf 8121147495) (lf 8121147495)) (lf 136352529055768))) (node (node (node (lf 4765048839) (lf 6420223621556246741008) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260774) (lf 9298276037806919712880) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029675210) (lf 945863679390810124) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056383) (lf 1098993765584617520) (lf 2056383) (lf 2056383))) (node (node (lf 10403094675) (lf 1116988373152940056) (lf 10403094675) (lf 10403094675)) (node (lf 11585104750433446281258) (lf 14497079332) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1876069) (lf 101165002719252) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 990902981044699210) (lf 3162411) (lf 3162411))) (node (node (lf 103914386186389) (lf 6715389554328785485864) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026937276495052932) (lf 118760075051058) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040714415) (lf 134148203610148) (lf 16040714415) (lf 16040714415)) (node (lf 3342691) (lf 118761349546066) (lf 3342691) (lf 3342691))) (node (node (lf 8486322021408760414342) (lf 981879283209945132) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132995625029) (lf 1099000919389798492) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693423836756623464) (lf 118759605190694) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 1080956280485314600))) (node (node (node (lf 11275468934) (lf 8043564121643404345360) (lf 11275468934) (lf 11275468934)) (node (lf 1466419) (lf 14497079308) (lf 1466419) (lf 1466419)) (node (lf 12839366271999406669852) (lf 747678904554389524) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8657969249) (lf 101167016017970) (lf 8657969249) (lf 8657969249))) (node (node (lf 83418980732527781374738436) (lf 1117024657037197336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227823600260169882) (lf 909832139229970470) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 882786898073387028) (lf 7047274567) (lf 7047274567)) (node (lf 3473729) (lf 12348915816) (lf 3473729) (lf 3473729))) (node (node (lf 188431) (lf 819747497601056808) (lf 188431) (lf 188431)) (node (lf 12175256455500754599946) (lf 134155385372788) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577896691) (lf 14497021988) (lf 16577896691) (lf 16577896691)) (lf 3277173)) (node (node (lf 129204361732267) (lf 954858784957300782) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510330785941) (lf 81370839941132) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615675) (lf 93465736511530) (lf 8389615675) (lf 8389615675)) (lf 1080971124496269356)))) (node (node (node (node (lf 286739) (lf 1080980466318344227) (lf 286739) (lf 286739)) (node (lf 33538124898317) (lf 954865382027067450) (lf 33538124898317) (lf 33538124898317)) (node (lf 1761367) (lf 93461709930508) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672121417788) (lf 115461069619248) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1140973579) (lf 1134986279256850448) (lf 1140973579) (lf 1140973579)) (node (lf 1387172460931465236) (lf 1004413777510744084) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 1827031) (lf 801722100888240148) (lf 1827031) (lf 1827031)) (node (lf 3244301) (lf 1098997068280528946) (lf 3244301) (lf 3244301))) (node (node (lf 963870385950048390) (lf 783712103512260636) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 139100906021021) (lf 14966784048) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315742763) (lf 81371109064724) (lf 7315742763) (lf 7315742763)) (node (lf 3457359) (lf 972886384317087812) (lf 3457359) (lf 3457359))) (node (node (lf 6509830173) (lf 783720899605282860) (lf 6509830173) (lf 6509830173)) (node (lf 13893165199) (lf 1004413780866187334) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028069) (lf 108858631045156) (lf 139104933028069) (lf 139104933028069)) (lf 107212048171024))) (node (node (node (lf 7158066364012550996100) (lf 954842291477086224) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12617883818) (lf 1117009263874277460) (lf 12617883818) (lf 12617883818)) (node (lf 136354006221012) (lf 97863514603532) (lf 136354006221012) (lf 136354006221012)) (node (lf 1007735) (lf 107759119401008) (lf 1007735) (lf 1007735))) (node (node (lf 1224996691971784716) (lf 927836086473162776) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653869361651925142) (lf 122607492284452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876163) (lf 972875385979420692) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 945863686236028996) (lf 3522845) (lf 3522845))) (node (node (lf 12550627467) (lf 9298113862040845713436) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 12818677808) (lf 581699) (lf 581699)) (node (lf 7584211051) (lf 93465736462372) (lf 7584211051) (lf 7584211051)) (node (lf 3318163) (lf 1098986069003436100) (lf 3318163) (lf 3318163))) (node (node (lf 1368103) (lf 927836087681400876) (lf 1368103) (lf 1368103)) (node (lf 133605092925651) (lf 122610043732050) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130803) (lf 120953259130916) (lf 16712130803) (lf 16712130803)) (lf 878297595318222876))) (node (node (node (lf 1630343) (lf 6862963493724590800912) (lf 1630343) (lf 1630343)) (node (lf 3288719405) (lf 105014500835340) (lf 3288719405) (lf 3288719405)) (node (lf 9224371956382669815962) (lf 1098986069003108364) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958111) (lf 134154915053616) (lf 1958111) (lf 1958111))) (node (node (lf 14161207443) (lf 1135009369000722456) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648923) (lf 12818645028) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047258149) (lf 7305757411287486660628) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 118761350168658) (lf 3359023) (lf 3359023))) (node (node (lf 121508719763613) (lf 7895981175048344272936) (lf 121508719763613) (lf 121508719763613)) (node (lf 98531217821735768159698950) (lf 122607492726834) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 70926084186161) (lf 891810587452260388) (lf 70926084186161) (lf 70926084186161)) (node (lf 3260777) (lf 115455969525842) (lf 3260777) (lf 3260777))) (node (node (lf 57727112241189) (lf 1116987273641721900) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734814781461) (lf 134153237332076) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775325369) (lf 9002857875967457067046) (lf 136905775325369) (lf 136905775325369)) (lf 819749701120606252))) (node (node (node (lf 5033271307) (lf 9297942718657935556624) (lf 5033271307) (lf 5033271307)) (node (lf 133603213631667) (lf 12818677772) (lf 133603213631667) (lf 133603213631667)) (node (lf 139103053766869) (lf 846758097832935444) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050865) (lf 846774593728774194) (lf 17249050865) (lf 17249050865))) (node (node (lf 954848892909928580) (lf 756690505747988508) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094124061) (lf 105014501376038) (lf 4094124061) (lf 4094124061)) (node (lf 16040911015) (lf 972888580119150612) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 882808888037507132) (lf 3178821) (lf 3178821))) (node (node (lf 1319055) (lf 927833888658145320) (lf 1319055) (lf 1319055)) (node (lf 15772278987) (lf 122608163815484) (lf 15772278987) (lf 15772278987)) (node (lf 16577880275) (lf 134152767569956) (lf 16577880275) (lf 16577880275)) (lf 3449251)) (node (node (lf 102816082649227) (lf 8855401021365870575662) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510599237829) (lf 93461307228172) (lf 121510599237829) (lf 121510599237829)) (node (lf 16980599003) (lf 118759605223466) (lf 16980599003) (lf 16980599003)) (lf 95663954616366)))) (node (node (node (node (lf 1204357) (lf 1080981571400237142) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 954876377143345230) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441748119) (lf 93465736462348) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224719037) (lf 12348915760) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5301985295) (lf 756690501989793816) (lf 5301985295) (lf 5301985295)) (node (lf 65424633258023) (lf 1004423673115541524) (lf 65424633258023) (lf 65424633258023)) (node (lf 12987084341976450695200) (lf 891794094777827348) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3457297) (lf 97863783481394) (lf 3457297) (lf 3457297))) (node (node (lf 153933775577110) (lf 819740900531290140) (lf 153933775577110) (lf 153933775577110)) (node (lf 138551150198940) (lf 122608700391472) (lf 138551150198940) (lf 138551150198940)) (node (lf 16846250187) (lf 101166210138148) (lf 16846250187) (lf 16846250187)) (node (lf 3277139) (lf 8117513256112264724548) (lf 3277139) (lf 3277139))) (node (node (lf 270353) (lf 6863008545114027376684) (lf 270353) (lf 270353)) (node (lf 1695889) (lf 122608834904134) (lf 1695889) (lf 1695889)) (node (lf 9298276040563618513108) (lf 111057654333476) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 107213926793240))) (node (node (node (lf 4630618117) (lf 1134986279256260624) (lf 4630618117) (lf 4630618117)) (node (lf 26941189349415) (lf 1080981565830070358) (lf 26941189349415) (lf 26941189349415)) (node (lf 1794139) (lf 115461069619212) (lf 1794139) (lf 1794139)) (node (lf 2105595) (lf 108858899480624) (lf 2105595) (lf 2105595))) (node (node (lf 1187983) (lf 1080958476085461016) (lf 1187983) (lf 1187983)) (node (lf 12416630952) (lf 122608163455012) (lf 12416630952) (lf 12416630952)) (node (lf 1892547) (lf 9002812830075578630164) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 107764488437828) (lf 3195173) (lf 3195173))) (node (node (lf 1286173) (lf 981870487116922908) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 105015709941810) (lf 1630403) (lf 1630403)) (node (lf 16175194347) (lf 107756703318052) (lf 16175194347) (lf 16175194347)) (node (lf 3473761) (lf 1098987168515063878) (lf 3473761) (lf 3473761))) (node (node (lf 100617059377319) (lf 954857685445673004) (lf 100617059377319) (lf 100617059377319)) (node (lf 133605361377491) (lf 14967046248) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 134148204068900) (lf 16577880279) (lf 16577880279)) (lf 107212853477404))) (node (node (node (lf 13355901063) (lf 774698307187736592) (lf 13355901063) (lf 13355901063)) (node (lf 7583703087) (lf 14965669900) (lf 7583703087) (lf 7583703087)) (node (lf 53332555816989) (lf 118761349333004) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105473) (lf 7248609328) (lf 2105473) (lf 2105473))) (node (node (lf 7748434236364146507923) (lf 1080980466318344216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 134153237332004) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 8117414150532183326740) (lf 7852564549) (lf 7852564549)) (node (lf 3506487) (lf 1098993770148298834) (lf 3506487) (lf 3506487))) (node (node (lf 8117414157133615939732) (lf 9150359772062875484200) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1035941177349128326) (lf 107764958822468) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13577380161132323242032) (lf 97863514603556) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3260781) (lf 1098999269853921372) (lf 3260781) (lf 3260781))) (node (node (lf 12416524455) (lf 9298276000423524368428) (lf 12416524455) (lf 12416524455)) (node (lf 64327672045589) (lf 801722100888010764) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956054201) (lf 118758396723238) (lf 141303956054201) (lf 141303956054201)) (lf 927836092177694764))) (node (node (node (lf 11476885643) (lf 8855274904083629555728) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376418857106) (lf 122605478903828) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 139103053766813) (lf 945837291111481364) (lf 139103053766813) (lf 139103053766813)) (node (lf 3195139) (lf 9002893911361545863218) (lf 3195139) (lf 3195139))) (node (node (lf 116558702747780) (lf 6862963500321660567580) (lf 116558702747780) (lf 116558702747780)) (node (lf 68723570860061) (lf 105014769352746) (lf 68723570860061) (lf 68723570860061)) (node (lf 1108016365720617126) (lf 972892978165727252) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293509) (lf 972888582803505212) (lf 3293509) (lf 3293509))) (node (node (lf 1269903) (lf 963862685677174824) (lf 1269903) (lf 1269903)) (node (lf 8634058124478159274122) (lf 909834889686761540) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 990895278289027108) (lf 16309182643) (lf 16309182643)) (lf 3219847)) (node (node (lf 8633913991695816810658) (lf 9298140893534214635566) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 119311307415701) (lf 103358119837708) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846250203) (lf 9002857878166480322602) (lf 16846250203) (lf 16846250203)) (lf 1135014320159031342)))) (node (node (node (node (lf 1204359) (lf 131954482479200) (lf 1204359) (lf 1204359)) (node (lf 59926672416781) (lf 8043744303011894837332) (lf 59926672416781) (lf 59926672416781)) (node (lf 135804116066455) (lf 107756703318028) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609606975676) (lf 990895278289027120) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 11745222795) (lf 1080949679992307736) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 122605479493652) (lf 101717107957911) (lf 101717107957911)) (node (lf 876647) (lf 990873288056373268) (lf 876647) (lf 876647)) (node (lf 3326229) (lf 891816092660973628) (lf 3326229) (lf 3326229))) (node (node (lf 3959644171) (lf 9297996768450533867548) (lf 3959644171) (lf 3959644171)) (node (lf 1564855) (lf 122609103093808) (lf 1564855) (lf 1564855)) (node (lf 68727060930667) (lf 118758396182564) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473751) (lf 990910678431400004) (lf 3473751) (lf 3473751))) (node (node (lf 10805805200) (lf 819749696624312364) (lf 10805805200) (lf 10805805200)) (node (lf 1728595) (lf 118760813355082) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980628) (lf 990907372917112868) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 117660831105048))) (node (node (node (lf 1220741) (lf 702640713149677584) (lf 1220741) (lf 1220741)) (node (lf 96218744414351) (lf 1135026961187078234) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003542139091) (lf 134152767569932) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105535) (lf 1098989367538040880) (lf 2105535) (lf 2105535))) (node (node (lf 5570207763) (lf 954858784151683096) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 122608834625572) (lf 1531963) (lf 1531963)) (node (lf 1925283) (lf 909828289731313684) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 108864000065606) (lf 3162407) (lf 3162407))) (node (node (lf 51131384569869) (lf 1134992876326617116) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940565910645915652) (lf 882810542271004722) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943823) (lf 14495907876) (lf 16040943823) (lf 16040943823)) (node (lf 3162467) (lf 111057923014730) (lf 3162467) (lf 3162467))) (node (node (lf 127005875314855) (lf 963864884700430380) (lf 127005875314855) (lf 127005875314855)) (node (lf 8929188018558074372242) (lf 134155385634932) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577650871) (lf 118758396264486) (lf 16577650871) (lf 16577650871)) (lf 1135014318951071772))) (node (node (node (lf 92368641507460) (lf 6715398548333900709904) (lf 92368641507460) (lf 92368641507460)) (node (lf 7583703085) (lf 122608163454988) (lf 7583703085) (lf 7583703085)) (node (lf 68725987057749) (lf 14496399372) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056893) (lf 882806693980307506) (lf 1056893) (lf 1056893))) (node (node (lf 46731190542357) (lf 119853210615832) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010609527555859234970) (lf 860285396503117862) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16376438980) (lf 7748515297854340235284) (lf 16376438980) (lf 16376438980)) (node (lf 3350935) (lf 134154915610740) (lf 3350935) (lf 3350935))) (node (node (lf 270359) (lf 7895990182247599030312) (lf 270359) (lf 270359)) (node (lf 22012280900) (lf 14497079480) (lf 22012280900) (lf 22012280900)) (node (lf 1990771) (lf 107764488110116) (lf 1990771) (lf 1990771)) (node (lf 3457393) (lf 120953527664732) (lf 3457393) (lf 3457393))) (node (node (lf 90068884478223274941366282) (lf 9150422825756193669166) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307530437) (lf 909808493555515404) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153058410315055288) (lf 846770192460939306) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 981879287706239020))) (node (node (node (lf 24740152582149) (lf 8855391997673941401616) (lf 24740152582149) (lf 24740152582149)) (node (lf 7852236851) (lf 122605479002132) (lf 7852236851) (lf 7852236851)) (node (lf 16980353181) (lf 81371108507668) (lf 16980353181) (lf 16980353181)) (node (lf 3260675) (lf 909824988243640370) (lf 3260675) (lf 3260675))) (node (node (lf 5838675991) (lf 774704904257503260) (lf 5838675991) (lf 5838675991)) (node (lf 4094009373) (lf 118760074985514) (lf 4094009373) (lf 4094009373)) (node (lf 7584161893) (lf 9002956945263654748180) (lf 7584161893) (lf 7584161893)) (node (lf 3539273) (lf 118759873118268) (lf 3539273) (lf 3539273))) (node (node (lf 1564823) (lf 1134999473396383784) (lf 1564823) (lf 1564823)) (node (lf 14765605060) (lf 122610043617348) (lf 14765605060) (lf 14765605060)) (node (lf 68727597867093) (lf 945863679390810148) (lf 68727597867093) (lf 68727597867093)) (lf 3359103)) (node (node (lf 1417261) (lf 9150666020136072118318) (lf 1417261) (lf 1417261)) (node (lf 134705007206549) (lf 14495809548) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727732084829) (lf 882803388063301680) (lf 68727732084829) (lf 68727732084829)) (lf 107214866743354))))))
set_option maxRecDepth 524288 in
private def p28501 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14dc262501d8e6a1db63b7876c9e9b12140c7846109293ca66868f29079e3d3280dc6390c8218721dfc577077d4066337861e9c8f38cc65283cf1c8d0efe06a83bea02f19bc7e184f309894056242866b092a3f2419450138672146c26242e3863a0b8a808c50f00da129c0ef87470d9b1b7c366500f89e64022806cd9d078e3602805c48f085d402602681c6a00f123424783ba89e713cc2778654a00b08741138bf0a00717c41714fc38cde3f0a800c33b077d3ffe01f80649ffb0ac408480649ff70674187847f1fed0b9618e82e49ff30c742f882e49fef049c0ac4ff58a3601ec0fd4c178cb21604306424b8642092a108c211181e304c1038c44981f3da41018c168423303c60e821118553fce1238ff18a8a150426241e1834a01b40f0470184261c027f7c38906ed3fb632086370bbd3fae01b8fe69fd3069403881e09fcf134c19f470189a6143c19681a500da00dc0f08701067d1bde39786f68d3b1cbc34e4fe58c360fc42cd469f8dbe1a7a7f1c4b3096a17ea7f0c0e502853f7e0cc80930d2f1cdc3b0869701653f7618083289fb7197c1934497890a199c24b471789a21c5a7eccfcf0cda19527ebc4d909aa3cba345cd8709a23622344c4850e361c7434586890e621c3424b816107093f5606a83c29fa7123c7c4802f0246061a367c7810d9d3f4639986a98ef61aa27e7c5ed0bd613127e6c5130a9107160d381c49f9717bc23b862284a714cc1298558876717cc1d9844a9f931ba439cc73b0e713f1e0cd832a9f8b17a409082c89f8714dc32a4fc1891a0c742fc86549f731644310415d8aee035413a415b82b605ac0ae4faf80ee12e425b84b303fa04ac01741ad835a3b6a2f0c5f10ca917762f086390bb93b3e337861c9bdf3a8c35c47778bde18723aac71b0f021a82363c6030a5119f633e87550a4906b60d68edc8d0b074c1008790835b06b46b34675895e12a41ab41ad835a1a1426f87770d0a137c7678edf187200d46f786c70cea1ad47dc82831cc537be0d68ec500f637bc287868509be3b3c0d0806b03c20afc7d74fbf8a9a14927dec50d0a4906b66b386851dbe06b401f828d198506b66b381ad0d0a3b7c25884af005e0a341418cc30192398a35fc50f042614920d6c1ad1ace00d461c41ad809a371c35f81ac9f770d747584fb585a6061a7d8c6f31d471da43aa41ad83461a1476f84c7096212ac6b38edd039e06b40ff820d04460a0c7518dee8d7f359c76e804f1d76139c0268dc70d6a19d435f80450346073c0da82930e7e0cbc34284c709be3ec4253850d06f23b127d8c01f1dbe12c4256856304ea398a380cfb10d8d1a167da8d6709ba3ac401e832d03423b7426384b1095e12ac254835d1f763aec661804f06ae0e041c38ec50a1a1a143808def1f7a06b40ff822305023a8e0fd8ea3059a398a380c50d00e208341b487910e02141433a87530a493ed626e8fb51d613ef60e98e108d0b1a146618fbb89ba3ac476d84b1095e12a45af8b6106ba3aec0278357007e0e3c01780c701720182342c6bb0d0a1bdc35a86750e021374758832d1db612bc2548fbb1d8a0d7475d804f06ae0e041b4806f18713eee26e8eb11f760f541bd8ed89f77359c26e8eb1007a0cb4263833e9f733b6c26384b1095e12b42548b5f16c20a343c88cc30396073c14480430192371c13b82751d46013415381c5059e00bc04f8187029a03b27dbc5bf021a0aba7dacfb71f6a3b127dbcfb7007a359a7dbc32d098e12a40358029003a3b7476d8d670a1a0d747678ebb06ae0e041b487010cea1ad43a987910a0a14927dacfb51d760d7476d4fb5895200a400e838706ad3ece3808fb18eea1bba7d7c4ad004e009426e8edf1ace0a0c13b8e629d9f089461c47779dba14341988d6709ba3b7c26384ad00d600a40128faf198630e4112877706fa3b643018f990ea619d4380836b086e10e41e08ece8eef3b74286833109ba3b7c26383fd07d63b64767860308723e643bb836a9f5f13741468ede9f5b007400a80609f571c043ba86b49f5316fc08684249f4f063c0b484950d621e04398469b8eba1a6a7d2c13b01153e8e07f85a91f43045c2e38f9f8d4a1cec3b84f9d87f201a2295c53d049503de07e85ab0536171c36987810ed503c62f7844a80d303dc00b80f080cf01a400980668a4f14ac24e85269f37031c0764f998a1a14a2063c0c7018a061a7cbc32104913e5645788a90c4f12442a383928c4b189431b86269eeb06ac7ba4f938eea1c0237dc6750df51d2e3ba86c68e2f181429446818d021c5a33cc6790e951dde38087750ea51b063bb86c0848b0c8412247078d0a1c1a364c6c10eee1b227c8c7750d7d3e3e19a83469f1b1cdc7c5c7610d2d3e26083810b005d3e1e0848105005d3e162f7812908953e0e04982550165168602d805d005d166e2d084ad0b353e067bf8c0f044a379a7bfc219042e080460b4f7d97e235141098d269ef736ac69f821f17fd3de66dc8d47043e301a7bbc225043230b27bac0c90ada09d27b9c16d02ea05627b8c16f02ee05623c8c1a10359015602a87f504aa1e42734cd35050637f23c5c78b1cd209fc1448d489cd335bc13d8e689edf095c13288609edb34cc1448e188f17357472e82831d51015612b82650f1501460288055030d3dae12b826510d93da6108821d0446349a7b3c19b064d) (ReplayFast.packedGroup 6 0x435e23f8622a16f0c441195003824e400a7f0c11d08b63f823bed0b702661df4172504d8332413285fc547217d435628c81faa1a703740c48142a1a300fc03042ab820a0aaa867c70f0e6d3fde1858ff68247048c0748154a19b09a47e250cb84d20b227dcc45f032a3ee2864c0c904e1431e08684269f7341247dc860ca18b0f0c205508d8b32102a38dc70b0e3642341c250c3a06a092a860c33b0672112285fc0a7049542f608b90bb82ce02ca85cc5ad053142de1b98131089942d601f806120d7007c076470da0d61c32355c0b30d56050a859c6390c7642b2858c46d0c5942be0f28f96a15706dc12382450c9242aa856c1b7049642ae0be82b0a15313d402c8358a14f078c7e1c0a71f85429634a86f8a147151c1ce46778e0619da850c07b03f1427e01f8c0f005d427635186e50655421e27883589e9b063c06f90871e99426e2008f8ea13303240795097895612ec2ce477d83f207d428d877ca12b1c7439a50938e361cc424c5091824604942d042f782360bda838c123024a00ba17bc2f720e1423e07e8116a11b18cc209508b824e3fe2844c499210f410408c50858c72190431150838a52420634a875aa0ff07746ef507d8b6e195283dc535070515c62b88654a0f319e435b5053824e414a83bc04f00c141d632e90489fbf09647ef505383c6414c839c64305c941c62f382caa0df13747c7460f8cbe0ca4307906d8e8e1b8a3a1c74320d71c7420950698bde41160949044a0cf0664832c4992082045a831c0eb02a94186122824b0a8207ea82fd05b200941761938fef022d416e37487390931416604b8384a0af0d2c2d68103082540561329014a0ab0274829c1e31f2d1df6099844c8d5f1abc3be4c15982a08946fc505183fa08b2827c04d038941360598f8b0e6e1262825c129089941161b6844ca05737bc294437186e201f2316c36d0ab704cc2fc844c8aab156c3168554a02f19a419450118d321ba2807c09d1f2d401633583289fa3165430e41459fa205127f3c09d1fcd3ff6298834b07091d9637587649fe71d8c24c4fef8d4a1ba21b0c34b06c11d8e39c87629fcf14f47cb4fc38a8e3e5a355cf8b0d553ee63a387329f4f1a5c8224fa58d9a1ac27c1c3f300d1303e024804b030d18d60b486348f0b0f3464a47838a7a091a3c0c0d50aee09da3bfc1a7202d06960d290108ef70ce47f74779890a3e9a124c1a704911dd618f8ffc8edf0c847f94769834e403a3b3c21b181d125633184948ec300cc7d246c789a21b1a3afc48d20551cee2f68fc28e5f088c8024711865a3f9a376c66d1f711a16267868483bf06940ef448b832e3e0a0dac1a3036906ce0d181b286d30cc41b4433f865a0cfa1d4c33307510d3e197834e874f0ccc1d3438389160e0a375c6ed0dd51a9e37686a682d31cec0b446ad8e761ab236fc73b0e211a6639d86988d4b1cec35240118dbe004235ec6df0d791a5636f86948cff1cbc33f472b8e5e1caa349c72f0d251d763b0875e8e1f1d8438747198ede1c62368c76f0da11c763b7871c8dfb1dbc37e47478ef61de236dc77b0db51d063c087408d071e0434147238f021c8a38dc7810e351c2e3c0870a8db31e0436c46d38f021b4a3a2c75d0ecd1ca63ae87288e4f1da439347038ed21c0a347c7690d1d1ace3ba86b28e271dd438946358f0a18d23a1c7830c691d063bf8634894f1d0c253473f8e82129a359c73f094d1ac63a384a68d0f1d1425341698d6605a2341c6b102d1004634380108cff1a0c008467b8cfe004233bc67b0021122633b8010890f0e1c1bb443d890e10f2208c4890821104e2448412870b122c1c2436786620d9a1b5c33106d50eae19983aaa093121424a4493890a124a823c19b2065408e18e9022868f0cd41a340f1891a03c2804c1a72011404e0d49012a0070c7480150458332125a7e3c66b1f8d3fa62888fe89fab15dc7ea4675809e19d21d9c48d076514ae190852a9f0b11dc7c242478642091a126c32104990e4e248839283eb06a40fa41f9835207e20fbc1a903ed111e246844686ef0ce41bb42ad863e0ab2158c31f05610ace18f82b287770cec1dd42e7863a0b9a170c31d05c10b7e18e82de838f069c0e341c9834e07220fdc1a903f509c60d5827084eb06ac13a43c386760f0a1dec33b0779070e0d381c286b30cdc1ac4429891e10a2213c48f084d1096247842485570c7c15542af863e0aba13cc1ab04f109ce0d5827284ef06ac13b41fd835207f21adc33706b50d5e19b835686a70cdc1a94355866e0d521e0c33b0781108624784208847123c211444f891a113a225c48d089511262468448889b12342265037866e40da803c33b200d3fd60d48ff49f53123c7d4415d835605727dbc31f1f6d410e08990418e6a1a8e3b786a28493070c0e384ef049140fe1be8dae80bf0914051809d00bd40f625a85988d8b1dbc36246d58ede1b5281dc53d0ab940e60938152a06f016427a835aa06b028c04f802ea067121433584949c3f327c70f8139184d40be335846101be3d347e8902ea06340c41e883cd19c140c667b83d91e290efe19d83bea05f0634177811b02853c5e1e88f16a05b0f641e88f18a05704c4814c099030d409e2308f4d031e1cf40a186af8dda1aba812c19b2029408e2f882e08933121424c434780820d1a810cf211a060f547aa501f8a72)) (q (ReplayFast.packedGroup 6 0xea407380ff09a20f442b080bf0276180c073846b21ce161a8b8c5ef088d41e683c8790a2df01bc0425167886a45843388654a2c310d42d9842ca2bf0b3413b436980de14341b4515d8a1e084c0f046c1853a071a244c6c1091145662df90f4a29f0c7c0e582b6a29b07343c851398cca0c9c872cb450b852f0e2ea8fe49747030c5d14bab8c360c5a5d1c56507552d96287852896a319942e1832b168b1bac3b94b438e8a1d5a593c43907552c667c881b295ef0cfc578cfb10a492b5e1e6833e94b329643c84acb863a0c7c5704abd804a09c2556c31d063e432253ac3cf067d296657886ba94a708943c84a4f8a1e1b1a2cbca4f22ba165a33ec06f08720daa2cbc597155a293c8a78b430cfa0d7459f467d94b2165c5858a5314ea2ab42678abd06f21e445a88b450d721534286867c94b3165c53a803514b12a0e6f785248b2f165c529cb19149d165e5568ad7157a2a0c53a84cf0f221ad435d86b91f261a4c7518af7159615348a2850d0a4e17042fe8a53149e0c7c190837906fa2e7c5d1804d0c0607245d584a9096a0fd42cb4af795ae2af45298a8314ea2ab42678a5506f20df458e8af7164d2d5e044845d1f312bde7cc850d21c92b5e5378a4f157a294c5418a75155a133c59781d30f221aec349837906fa2ea45e1806f010a0224055813b22ee2a7255ecaf715ad294e53a8a4f157a07fc8a68af714a6080452a4af7949e07fc8a68a75042e082c57b4abd950629d455684cf149e2af43c88b198396449255ecaad149e453c55e835d22c22d6a55ec6b91d462af458a4b0786ba2c6256bca4f03fe453453a8a53041a2c1a541ca75007a0a0c53a8a4f0c7e0c7c3268321009a45840e48b5715062d9425484b5227210042ef859c957b29d455684cf170e3efc287850d22dd2ab6527916116c5077612781dc94eb2b3c5698a750a1e14348b84a75949e0c7c190804d039212d455e8a4b006629d48b38aad006e2ae42548ad3155245642648007000a2b2c3a986b30ac60d1c2008ad695971324527854d0a4a07fc103821f229a294a55ec6510c7e0c845678a4b15a6132455e8aa50a1e084c116855d155215344c8852504aa45d43ac4abd959e457c55e8ab9159e293c8a681ff22aa2b04286837d159601bc26485250eb21a4c0428089015604ec53a9177809a43428bac69322b52cde365869315b52af6527914f15792c1e5978a4f03fe45341008b06950745745418281166d45ce2b59000a2e32a948aa8ac0a2df2bec8aa8b769f4b14447d28fe8a2db2f3c1e98bc2a29b0c7418f832103ee45340fa516b84aa25128b4c6790a11459e18e831f019209e28b2cf9f0225458e25d8598957b2b3c1ae8abca2c3075c892515f8a9a2aa28aec31d063e0c841398271096a007c0e4515b80da02128acc31f0642138402681c8a2af12cc0e45155863a0c848a9c51b00f607f28a8c64702f20f7c1f7844aa29f0c7c19084f500b207228a6c4b3003a0722872c06f21ca02228a4c5c108692bbe0378aeea26b1054894c04f06b1449e037808895e710542164af18dee0cfa36bc6d70d4a044a577c6bb0d260222573c0d50aee09e2291cea30a452a8e3478084949f293c5514ae389923efa570c56d04e52b7e840808895b701b40444a79804a03ca527d127039644d456f828104f60a0c53c8ae315e62bc45708aef099e2b9c52780350f222b6c347c68f0d712b9e18e912900d12b6e18e8321026e293c044806b00da01bc56d8ae70a3607f2570d14915c144de0219136a297175415c5149863e0ae2135c26b0d65451635b86790d723a8c26782190a9a45128a3c5c105714516292849f0a11450e2b280c30751450601f913f87da44f606580f2a27713741fa8346a27300fc1fc906ea26f137484d5135863a0c7c13990c90ada29e41468af295e32bc41128a4ea26717f409b8316a263010c7c7512f89ba0d1a896c31f056d44ae31f831f0c9a0adc2ed5127863e449a894c591062d449e15b8ae0a24b0c7c1909123809a070a890c5e70e81447e17881030b5a09a414c8fdb223b1b4c37043b9896a0d5c1dc511b8352069c12343b9877210a288cc6710ab915c62ba8570a15f00bc81a90aea22f16342ca8ff0a22b3e5c12581e70376131283dc09720f5444e34084a6a22318e4324855ca21f06740ac5089826617e4225409b832a422204cc099013600ba886d0110655442e2f382c8a21319ac883c1990931441607f85a90821440e36a86dca2030f842144f9588ba116c5184145831e047422b814520911a267ca88b3113222ac45b88bb0a620d2c82b84630d110a6e07e85ab053543fe87f8225043e350a87fcc290432300a87ed0fd183608645fa50fd844a087c69950fb987a085c6b650f99b6a395c10b8c62a1ef1cd424c49cb827a04fc5f148fd91fa272c22b890491fb115423188fc9ef73dec87b82250432309287bce4d042e317a87ac10d085143ce2d485c2a1e303f487340cf81a6033c0c350ef80820192876c21f1b6143ae1d68420a1d3005400e8064a1cf198c832c19520c9439622e836aa1c7064c870c2fd1fb5437e18e8127030d437609382e4824711ec8318123005d0dc609280a106e1436e69a8c1d0416377a85cc103217140160a680c68db743243c541dd83ba0bb42f48121200a0b2c36d86e2a1170c3c84550d983364012834c47320d1) (ReplayFast.packedGroup 6 0x406005829306fa2a2c1ae83a88183152c1ce400b875207840058a97151e03040808293a3862a32080c35d1515030655083a9152a132c0608a910ac20f241498a8d09ce0402149c48f09220d4c2708101801e143454f40c1891e12341ef83bc80170784342800b0182040405d91bf075218f432585d9090612345df8baf0872206c1b384e282031a140f0800b018246fc1d4810105262efc2658baf0ac20f141d484fb001e0d9e2868bba85272efc322863d091a2ebc1e484390c3a401c5dd41018b820fdc80540c1974202ee1fb91b080171a140f083a91536473c2ff832d099a00dc00580bb173a2eb41e38561067e1bbc06086b303422b0a060c48f092213a42738ae9206e2e3a05dc3a9099a02ec01b83c70cfa3ecc19f40bb8752473c05d400b8d0a078454d85ff0752473c00580bba3860d745c8400b83c2002c3428a9b0bfe0ea48e1835d171d002e34281e1153617fc01b83a9099a0f1c19f86ef0e263e44251849f0c7a123c0b9817b0c96144421c86cd0756002c05d80c116122d4c56c803f0866176c53f80ed15ea05640e781b5059a0a4c13840c1894607843428a9b0bfe0f1c01b83a9099a0cfc377871308720eac06083a7020202ec7c9806f06ce1bd439487450df21a54241803f230a161c30080ed026e020c23380950332126434187308bff19ec5bc400f88720cc433e87050e0e1a04343800f07551396247849109d2139c572903716e9138e1e484390ac2132c198867d0e0a1c1c3a286810d0e161c1d383ab09c6139427385ff0c0204043a1467b971a473c5be83c90ac20ea4265806f0c7a192c58085db23862dd42738a7f15ca068c0238aed16822d3c33d4aed94fe2b940d1803f00de05cc0bd80c901da04dc0ac8aed04e22cb45a7c03515752bb61988aec965b0a4c15a806701562aec04181cf0d1a3e440da4aed857e0b3457e8abb04163e9233dc3310d9a030c33d4a9b83c22efc01f8ac905062d248d080c9080603ca53fc03f0de3075c8c746858d0a2ec48e78bb48d0b078453f83a9178e2bb454d8b8109960f1419f86f10cf21be434a8b2d0b822e945c0806f09221a142a5839d01560214594821715991a16342850906ba072c5ca804f1ffd2cb60f08a7f15360e7c2018b01891e10ca576c03717022a6e1fb8bb48d0b123c24884e909ce2bb481b8b9483c307843428a6d06fd29fe8d88bb494db13748984685a3622a520f0c1e1152e2a3c3428a9e8d9b10e45d1468580de0f141d484c90a1a1a1454883e9151600dc19f86ef0df21bcc7c986951d460dac3668a9a8d0b14341d4867d1f261d4c34286cd844a29da342c50d09923efc53f41e187f22ed41d483c508020fb41fc8a6d16022e84288868516fa10e433e87090e0a1b343408ba316822c1415f81e104162aea342c511099a00dc19f86ef0df23e4c35e867d158a1a145904b058ada2b460648276953701bc5ab4a6d87da10041e283a914da2aec5668ac51586133401b833f087201bc37786f90dea1c4c34a872917462abc2b680c904ee0b3455b813f01120c142344a6d87f210041e283a9099e00d44988b7f067e1be435e879103a62c92498c21716490ea65368b2d232a0ea45e48bb7169e2e1456884db14da00dc8ca83c5234a0cfc5e68bc115362d3c5c28a6d006e1be434a8ba701122c140378930979b46548cd83a89793466c54d4bb794da46541d4813b17820fc45db4bb38ada457a5d3ca6d169e2e1401b813b23662b6a5cbc21315b642943884b4fa32a0ea41fa8bb6926346ec5d343a9969e2e145e68bb723862e5c536848f02e605ec2468491085a0fbc1ef83f717822ecc54d815502760ea45d38921887224841a589308753123c21683f715360f7c5d983ef178200cc8dd8b051792084c28783a88cf71a0433d4b4f979a2d3c1e291ae969f2d3c01e8ad0969f2f348d18b4e96df40742e34b4fa3322a6c5e68b4f0ac2135c19f86f50e8a161c8d38bc1179218145b781511f062eda5a7cbcd091e12345d9833b1faa2d3c5db91ad239f0f8c8c451cda08641228e5c1952393044c35190f6a35f0f641e691af1535401e3018a2a877b0ef48038017095a3e3a8e3c3e9231547162ea900aa387123c2489182a38305cc0bd848d01b204ec0aa84390796249a8dfc3eb23112cb65968ad0a37b0f7c1a34a4f8426293a497c48d125e28ac22b8a30a377123424891b980f6146c1bb51b78c3612028dac56d04ed46ce1058ad0a34b2edc8ca83f315360fc48d251b1891e10b28d7d189176546b61428a9aa35705cc0bd8154a3530b3418a51a78c062f228d2cbcd23470a345685199891e17048cc51a1891e12348c3519f891e1234248835306aa12cc00e837694b300f452c519d80860fdc0794b2d842e2cb28cdc3f9176d46662198bb6a32f176c2195195891e10b45db47638ec615628c9c19b0cd6179422a82fd21c24646836860ca31f0134032474f8e8a1d3a8c6c29d056d4626247848d2311462e2b59006a313032c1de518786763f528c2c48f0b8210ca528ca63206e29428c1c04f06a94606497917f88aa249a8bec50d15ef134c57b517b85d60a147e25179834e076224ac48508be15fc24a9175a03a170a3abc3e9068d1cae33885de8bc319bc2f046c781720e7234ec047036511ae25183aa87530f442b080bf02761b1c3a987590eae1c4c34e872b0e8a))) (q (q (ReplayFast.packedGroup 6 0x12a45db4bc99372274c48089cd0cc62f225e6c959060623aa5e4cf4d116d2f0617e89d4976f09040e2801d03f12eb632182e105c609045d3c07703f12e7612081f69733446c8574b919fe244520d2c21303491dee289877a877b13441de4a75807629d25c7c4512381125632c84949713074c8a24b85a1fe43e25bec65d1f712de60c8908e8efb17e43be4769a24a1da2548c0d11521294e01a8a52902b0f2c40a45e1863a17825bac037067d2d5e2698f98969f115c7ca4b418616414a598c47b20c52cb623c8fd09627066480a41bd84262c4a084c10903791e762df879c8eaf13743ab4b2788ea4112196c32d1fd52c963358f66964312347c24b1f849e09443e04b1b862a2c5e18d812705cd2c4e036850f03bd2c3e83081f4961b031c07a4b09807e03ca581c5bf218d2bf62388afc960316ac14c4afd875a2bd6094844a95e301040304aed8c92190c2bc901e95d7015c1aa4ae982ea05b40aa43b9803e041c1dc4ae58a260dda56ec47b08ea0f0256bc4ed06ad2b160298186837b06f41584ac3958632bc13d8c7895870a1c13e8d52955f0f4c1ec8d08954f13a40d94a9f953e0a0c1408cec953f32b41468e7a95372a6c74c828d19652a6e14182811a212a460bd8179151f15c413b479f8326044a3ced0f5021a0f8421347278f3a1e7c2624715831a065c0c9882888d311a4393871494f711846804a5184d20a3a524c0950dd21a640594a418a7e1312292c5210cb6155a060c3690a1a0e040608524944718ec321861c925b19b42ec492184be099442b48818cc643ca40dc47d02a9203e3318195212644122ffc28d050a2aba0e1c5ff02e605ec0e1880f238e29a45d7800701b20df40aa8007176a04ec247848d09220de44908ba0902b02fc593480f83860e942ff474f8ad60f0a38bc04d00c11bce17481528ca715b42cc41c38de61c5c55d81c30ca51d0e8c089288e2f0fd48d846538ca61392382c2cd055d1a1e3438aaf050e2cf2343c28104fa2ada329c3f9236111ae21c846b0cf9070e3298185051a0a1c14081c315ea2dcc5b38b53009a075c14e86c1096a1a1a0e1c281038644ec5728b591682075c14e85d50575070e14082870c9e06145b08aeb16da2d240eb804d0ada0a740e18273059a3e5a379c35d0bfd1bc62ea8b008bff470c55f86f1015617fc58d821706ce1aec349800700661d848b78b9506f62e3a378c491073a1ace327863d0ab91aae14384e48d0f09cc16682488d0b001c2ff467b80821bc2300c591063517fe247849114a114460eb900889f717541fc900a89cb001c52444838e9e14221d2c35d16fd07860a880688203044c05dcfef064d002e0808942800f001c0058a76800f0784005800715920ea48dd8aa709062b341d280bb15750e96287821300da13241968037074a2b6456491cf158a0f1c7f587010dde1be437982bf0e261a547518b05011214a4557845d1745120e2418ac8877b180c2c343a5865a0f4c5278fb11fd507861d48007153e467c5cc835d177602ec5c4400b800e002c1d481e1233e2c6a0f0c37906ba2c5a0c5c6f90d2a456a080ca4108ae2912005c3a906ce1ae47518217099e001c8dd810114f6002c54f4101a37608b4327863d0aba0ea41b386b91d46085c267837b0202062c1de4101a37608b41b386b91d461aec37b8217006a133c1e291bb067e04041fb8bbb031712342a68fbf0a4e27344e4850f08aa2c0a080cb8915fa002e2878fbe800f0ea40058101000e133c01a818b06ce07841d283bda3622eea1d2c3a90342133c01a821706ce078427284fa83c31aec37b83bd07fa0ffc1f981e08317002c0808007006a0ea426781a1163e2cc4286822509ca0e94589815109462cd40c5806889cb143403783bd0bfe0f141fe83ff0c010e9601a84cf14a6072c0e7827b161e2b748c68b0c874703240764367806a133c10b81d30f21001e005810106ce0ea4327863d0aba00dc1de8ad5000e0df45be400786fa132401b8007000200142478b79162e1394286854d043e3efc3a98f930d660dac2b083a507462e341ff8a2289070fcc8d843a7867e4294044436795aa040400583a90c9e18f42ae8367074e0f141fe83ff175a2cd45c6854d043e45f21d3c3bd1586120c1d3854d23622c92241c50d09921244590821f1f7e1d64349916f087702ac1ce43a7891e12345558ad9043e128c11989b913820e844e44367801604041b3843b15860ea426483bd09060df4286806f066215ec327863d0aba0ea4264848f074e2df42728b170ac215347df87531f261acc1b5880f07422052241c50d00de123437c86f30d2a144221dc3670202002c10f8227162605442414367801604041f983670316087c59243678a1a2e820c5c00b02020ff41e283a909920ef40c58b9d163e2de4199854d15e23faa0c5c64b0af618f4005810107e617641fe83c507520ef42288b7f00de15ec264836722fa1bbc37c86f30a9a3e4c34a8ea316420da41b5916f01121c5c21d809503161aaa300c3310d6a1aec37b833f16fa2e3427285610d6517fe24686bb0d721a4c288cea3011214a409b85fd090113ee8d88ba089c7133c3c844a382a212341ff91b6890701a408043e7925a020444043bd87ce46221d3c63d091e192c1b3842d0bb10d9e19f83c520160782149c19b0cd60cac7e4904683c32dfc5df8ad7175d) (ReplayFast.packedGroup 6 0xd43c886b51f220bec5db815f1e11076e4aa80ab098e04dc8f98c4505fa0bac8298ffb1291051682280ab00be131c321864f0c76076c100900b12aa1da402691f711d61a3c8ad82e9009a190c31d864f0ed219a42a3809d095219445e48c53234a02e48ac810d12a6061c0a28951088211148fa515b91d60bec622468f806a1a3c8ad51f7813a151c05584ad098e19443278137033a32b48f98c53234a456408680cf030e2b74092812915ca47d6877837ea3e700d4000868f8d1e1e426e6c2e921252ede6fa8bb71b9930367d5836a954f00e43c8415f8a9a2a9a08cc2191efe085c5db8c0c822b04640af8114a3e30d7462951e382c6050a8efc2831861475e596894ca3ab085410c8217188941168ea904512aa098442c4bc9a3d201645e44705895612a4324804d04822e7438281c89b1f10d421983dd0851021e09585a080bf021c6c7805e9a9335241428c6c9b27199482e4d8fa1fa35b2697c25f23ad2fbe5f78d2e810f017c04391e323be12ac2548cad1b1e3dec7b388dd816e02e402e81d70ca2193c8d6900b1b26061a468c8dd0696234282ec19320b9364e26e84af06fa0d04511842d1f1207bc18a4d4f9b2631cc1428d4ea3bf478c043805f195a075c2558d8f00823eb403091f103f2477c8eb51f18ca2193c2a391ad0d8e303a8f7c7810565364602584289b1f36445c2835d1b1e087c5fc4d9197f6087c6c851d584be47528f6c4730c3947ae12f91eaa3cf04cc17351e3a3c6017c8f38086a3d7096c1278962a3d301640e251e784b60ba48f2d0c712f5478e12f805ea3c336a42a68daaa3bf2e142a68d2f9a5e08146024bef843e081c5f7511d8cca064c88e51dda18e28b28bac58122ea12628d6c177235a09128edc2cf04ed476612789f8a3af0974127886aa3ab097412d8848a3a71a8c36a876d1602044c14285c2a37733945578d10a36719642c085c2a35f064c08b86a30dca2c944e64d1f9b52074468f519f8baa137a8c6c04d00960aca8c0c66322bf065424c405f80be021c7e8c2e91f63467c45b405f80be46ca6c7cdb51fa236423b0c0fd20c91b267d887108d871b240d9405f810e470405582e9095612a402f81cb03ae457c6da8d210a9e32b46c78c03008e13ac3b0833d06c63d9c11a81b30d861a4c37f86eb064e063400047619b6a32b46c784eb008e470460180ab09be36148dd8da9046a17547f281b31b5e1b0c34986f700021d84196813718fa0f14034515f810e470402f84ab095215342a885011ece32b46c8835d1b0e13746dc81d7017202dc174900b22be22e40c991aea2bf36ac17484af095a194432782b522be46344558d5904d20a144568c7f03de0b4c063909e80bf25142a3805f0a9a32b405c8d8f234a474c33d900b0cf619443278649056e43bc0869159181e0acc169878080bf12ac328864f1b6a32b405c8d9106ba361c020867b00bd457e0c9832721261b948c086a30daa044c14280e322bd474e26f8da923a3175415e51c1a14635ca8dfc257115146ee25584a90a920e5c6b9511d8536447419351b784ae264a8d9cd6d0a9a35aa8d2c263129746944a551afa126273a8d6c2d300ee418202fc06500be007460791a785a607ea8d2c34b129d468e3318b6ea33f27348cdc1932125466613188a0a32b098c4a3518d8ca2193c13a8273059e03340c3518583362dba8c0c0fd133d457e4cf89b7217210ac4df5145833a23fa898c0dd23914456132882aa20b038c08950f98932038c821494584ae098c4a250f58a0e2552863c19b212542be8238fc91649424e335905b1649418e132885aa07f26f42c089ba9fd7095c28089929ae7095c132884a868b099442e4087868a021c7f54b6f96de126210ec1b70561021e0438d6a81eb11fc07a40879af208740438d790c8618ec17e89d51ae6188a4d9c0e311f1021e043903f1af208744d98c031af2190c327863b0c4636bc09f8265120a21740ce8f711ee6437c4d6503f9af218246d789b39b52175433ac3f108690d362ea8434810f190c31d861f1af20874043906313a9021e321863b0c3e35e48498db70c0a021a045c5ab0b8d021e10e86430c76187c12b89950a8e26cc13281cb09be075c33a8d211806363c023834d03661b0c349903f027e00060458001010d424e10e8bc1043a414c831c6051b6d414e1318958a08b09941318844a06f01ac042501585c603342d0500b813a0912803c2fd13293fae1a28db48aa71cdc3ae85529fab163c5e04fd186ba361a7dfc2410a9126b617e82eb13593ee617589a89f67095c4794fa58b0a160c4eb4f95819a09d27c2c19d02a5368e07f90649b1b25641788949024e2f326c1c04f06ad35c62c7861e868b086c1a24bc98a8e2b5a1a2c6430c7635c41a2854d195a360c1be84df17822cb42c7847f1791360e321863b0c46275430286091b66363426e835d1b0535ce23f82fb12010d161a2837d1ae50d166b88c050c8618ec3118db1027e3e1426e8345068236e43038905137a056c1e4913d1b453e166c3837f071219d41ae8d909ecf0e5c2a4438d871a2b5a6b9cd8706ba32b46c84d718c8618ec6bd854d1ae635c426e837d0c3e35f46bb8ef58c0627526b9cef5071a35ca77ac6751ae70d746b94cb3872e08d42a4421b9966087410d8c0499672fdc10f8d7a954f2a9c0238ef5195b0e3433a4bb78956)) (q (ReplayFast.packedGroup 6 0x1f0c4a489570242162c8cd82e905f60bf4475871f12b1048629e919912a6064c6b987310e4619a402f87c3208a25341db91950242253c07f90f88243150408689511b9a04824a8c5410a8a151c3248bc906ae402c159801d04de07ea4a4c1931ae61cd43b686430c7614b487a8ebf233617143028948882316b408186430c921c7436a841092930ba42bd861f12b117a61428d52887b3b6c0e98d66876f14f44aa86690ec10486324810d22b20e7c2bb83b7056625445d68453129217a4090843ca46f0ebc21a50f58a0243d291ac5770811347e0d481a7201517262e48d1ea46726cc45880e51131375e7c484268b93074c2e44411882242e41cf82670af117260e68dd68b8b172431585c4a463186c2cd47898f121e1c26247c38f821f0c7f8522f88f2288a916c85b04aa264a905d20b10ad48ae39a87330eda1d1c2e192298c5e305a913c30f0c3d489603981f8a447037448190f111e9113e22781750851488604b870d82061c3290fc301218d4876127825b12c10b1e2f382c696df16045b7470d869616b4386521b8daa0a6290cc2fd215d485e128898e9eff03f47bf500781fe3dfe32e906497df0bf48634b2d87be10a202fcb2d0736017a5becf7f17dd15fe17486e5064d12560ca84950afe18bc5be4b2d965a017c803853d242a481c9095215849e21a2909c24f1059401e41588570c8618ec8cd82e905fa0bec42e90d710712cb612e805f0a7a482c02f853d241a190c31d900724222cb412a89890cd6038c04d500780be14f42fe8255200e466a908c2551329483e17e919aa41b0954454520b84aa263a8b2d1650b85482616681f6a2d7198c24c50438e6a1c641ed4d8d804a007c0544d57a08640ca422cd57108a096c128884a908b355c422824f108d355e130825d22d5353e08682b29a530374071892a936703744d94c1181ba026a4b2c0ff12c92a6e0db81d88c0f2a6c6a786071b6d270e4e789c30cce368a5b7c60b0c5e170a102c20517ea08046084205842e08146944607850a0a346ab450783262734335919b1d92026c07c816301fa03fc4d089c122b22c0c283842b1b19141e1cf89cd09321cc439187350eda0ba4321863b0c92274c21a8d8f0a0e17241d6862116de27244ea862f0c0e10f2386c70d07091d5650d8755146d481e17c919aa40b0d74688475581fe3d9c3aa81168e43118c18190ae8e3f11f43104553832a154a387c0fd069616b4209871f0e421c3c3538ffd02c2045a675cce119d60d7468152038dd643827b3c0ff1ecd46be0ba82b2a34b14040cd8552a0a70be48634f67869616a42094d738cce12626a7ca9b18f92a7e54f8d4e932f0bac4cb4d2f85f623d2656c2fb218d2516863899e81ef140407b48dd9a5e35cc382d1f710b1057e0af91eb128a09444c841db9152095c45b4119a35a061a02fc4a91ece151c258805f0232414c0ed82150432085c3828d83188a469446e8c5e8e0b12c402f81db02321c1465681d88e0b18ec258905300be076c10b8219042a0464254864900b607640e48c451efe317c382810d086610b42c985daa143031c0874fd585ae061a75fc5010aa532b61208f7e8aa7199c2a9849883b712c408c86430c7632b445b8ebf0326076c15a89a101fa3f5408b86a30dca43844ea861f05d246ba7eac58f1faa27547d0c65f20b93b2633590648177064c06e82fb017604520edccad03b53afe6568ebf03b7076c4e94ebf995a18ec45b86490bb6164c2c789b913aa038c8718fef0229076e65684b1116e017c0ed89cc9ae303440c341db8cca076a656c4b1023232b4829805f1d7e0ad476488b5218e190c31d82e905fa35c445d4ec98cd23b244cf80fd20ba190c31d82e905fa35c44e84ebf8952192475f85471b06075c75f900b0cd23e8445c88b50a02066c5b785ab0b5222ac85088b29f4319a40c98ec9139e14047d189bf2142267c2d580fd1f413e7e7cf8116a143075c25884af22b2043415980d50f0207bc2d04ec98cd2076a75fc66904ae46fc0ed898e9967199c8324cad8962046485086490c76176c26e805f03b2414c05581cb095612a46568ebf19663b2275fc54d1d7e0d7475b50a18962046402f9053015607640e582570cd23b2428089931172273c0db906501fa268a764c4ab098e3b9c61d8a53006a1ad435d874b0d2606f48b78df11d9209048505201886a0eb42194f67895612a47b39052a3ff095c4c751fd881e10ca8fdc13302560f028fcc1171f3e170a829c39d0a8e34bc82988590a8e47de12a8990a3eb043415851f189ce14228f2c3f303c103de33080f6a0a7414c8e0471780821c5a58ccb190d69476e58491d7803e018279acf2306ba3cd28d2cc6323e231328adc6430c76428e18786228a47148c35c5053a14634ba34ec4eb0d39363607189b8979b06dc15c4bb79a060a04745414581a2476a08cc05f028a073408c805f028a098c4e688b70cd6076e8cd82870135051602f815f028a08645db904502be027402f8145043225544a9866703b62f346c682fb11d536364a98667233219443279065013603e406c818702b611fc6c64bcd8c8618ec0ce88a111d62f347a691d683b7057c02f81450432076a629c2fb064d057e8f5894512a9051602f8145042a097c8f24145828a411402f815f176f0ba40edc8a12336254a0afc955046a131c0ed88eb22b6) (ReplayFast.packedGroup 6 0x288a089c663032a4394376805f0c8618ec3bf89c3136643741748d2f01fa30442c6862108a2412439a86a30daa044c13e8b0098231eb460850dd8cc6017c59286e50eda48bc2bd858d0b8616ac3e84c118fa2407c07e86a50f5526ce33181950c8618ec4d9919b05d234bc07e85ab02264594351857b0e6a18842289048938724048cc89a08eff198c87286ed0116017c4e1919b11ee0ba429b864321ba1dfc3d6c2fb0f591dfe32886430c9e192480f877f035206ac60848f785f60bac47b49c392020bec35290af01fe114422b8461138227244e189b8a1cb00a437690e505ef0e6c4e641418606179c08d82f70c16050426a868ea33303f435250e58dda00a41cd920f13a943761378ba785c22e9c1714dcd8cba46923e8c7d10f9e407a608d1990565270e32183ad22b2111c276836d1f9923ce3f487eb0989216691b842680531bb4045805f241648b441588f310b200a4878884c932f438c2c090e491e7022c916882b241623cc12a899691e7022c479882ba41a20aa014c84f107200a48cd484f85f6466a014c2e905d600a44274997832a45ac39a86a316f2260a479c08b24162544479808b0dda47dc02f919b132e0ba401449978116466c12a82eb130900a629b8643024e437417181a903f209bc01449518cc63042479c25511e500a6014901e928b19644a246ed81161bb48df4945831e368a376c08b23fe25440ca89970c8625144e1847d1b9a1bb28f1c49923831cf4898c6eb21c5435e25e85489317190c31d90d6928b270c045894901c647fc0ca854b02be254433384990e6a1a8c4cb89450ca2190c327863b0c92044c07c80fd01fe44c44c582b502120abc15884f31ff60e5c3c08ec186ae45624e1c08b23fe065433384990e7a1bac87189c292a3022c8ff91c101163ecc333854b02be265c31d86491d8216444a89131239b0ad42ed4ec181163ecc06e86671386118c1838ec0a383022c7d991ff238225228e4c54d19b147063338f4ca34b0654071845f239941068209048a33305d417351958b1a1872898c2571305048607e8120930f095c4c349978116265c8ff49a388f6056a4cbc195011646dc89889a3132e11f40ca91951445265e04591b7138616044cb5131811646dc4d191ff01163ecc0c49131232b15ec4cbc661132d407680e85c4a263022c3308fb30312368c4e180dd228a0ba489851458c8618ec23c86209b470c1c6d151319d823e8e2288a229d83062482487350e661a8c3548ebfa3c6044a6d1c4630b02290691590489317095c4c549c384ae26524d1c08b23fe022c8db8949032a199c24c87350eda160c4aa499789321cd43b689558a0217124a4c257131125162a591c08fc7150c5204361886a3ea2090c5ab06c1022e02f85470a8a14f4090808b0fca1f9c7f887e3129224844e088b7139a14f40c98547136219ac24c87350e3a251482b89a0929314f44e6853d116e14f44e98949138222060ca8880929314f44e985470a82151432489488fc7048404587e30a7a22dc29e89cd0cd625546d189c092ab14f432489ab116e268407e88b7129f3b244e647e38a7a022c4a788b70a7a274c4dc89c1139a03fc2d481950fc5253e29e808b116e14f4045812100be15042a285470c9227344e98949975a43c44d049218c922522440c0ff22d61cd43b686a32336044c14588808fc719941b042ad821a0ab48ac479792921f64262470f9a0a153468146a5832625521b0c0e30b064592156c5770565022e090805f06c2248445a808b0cd215142a085070a8e26bc32486a5137e0d4c07f834b055a1c3c4cf42ad836e0ad4156856d1ac241741448ec08d4b19a43f187e10a8a151c32489ab12920ee44cf80fd00ba168482e82e901e602ec47f91451385022e45a89cf0a02151433485470a8219240c9808b175a3e8c4df408b832619a44cf80fd01161dc43b587730d4a1b4c375879f160209f41934361932e347c09085410a8a151c02f864906c2253c0cd8d730e6a1c744d1805d0f2e22bc3919057116625241dc85a101e632b4863889905d206744e1c12502a5268e2a085450c76192439188ab036e0ad41db82ac929f0d844cb866702421d844a74949885625224a8c0fd032a44c24a7c1951ae61cf43758667128a431c4a7809a928b19240db82b505621f5e07c906486c3199c09085410a8a151c02f8649033635cc39a86fd0eda1f5c1b0808b11710d864558bad115e22e4459850106c11f5e0cd8d730e6a1db44cb866712a2251486380fd23921f5c045c5010115254602f85470a8a15040908649175a270c0cd8d730e6a1db433386430c7614b428091a523363e8c2e282e90af6181430f89c4928b066c6b987350eda190c31d852d1346251428091a505d217142bd860512a12eb60db810d1b060acc3e19158935706dc15a91f4932f151c29e839c92ab037417d810092a3187c4d2494f85d20364697899701c6438c0ce812702ae266c23e89a492930ebc085c4250842042c1ab47d986760cdc21047d781b20ba417e82eb2446038c4eb89ab033a049c0ab847d13751f0e0d5833b0aee1312391c7950f2e131238fc7d70fb21312283c7e10fc613121dbc56d0bb5048629e805f208a347c09087e7116e3fc429e89550c922734335906501f203f407f89a113822544214856b0a0d048613191990a7a017c321863b12a6)))) (q (q (q (ReplayFast.packedGroup 6 0x19948c2484385fa0bec42149d984aa276242fc25710bd224e4378257112522164d98865910a2192445c9ef111526ce12a89b293df099452049b384ca27ba445c9b31115221612b8884975b09544614ac384aa27ea520c25513f120ce4198f6b04aa27fa419cf6b112120b6419826504ae20b2419c83304aa231250dc46d078610224e2c9c504aa1c7a4e2c2fb107d26ce12b88689283190c31d9194923f05641f98152889f190c324844e922731e401a8be291d33aec7dd8eda8e1b0e6c386475f86ba32ea3aac6510c9e03346b847239a1236bc1408e908e1b042c3aa87230e1a23841cb89c30ebe244c86382fd11d11c360858755033a1c341cb89409227190c31d83110c46187c23e859c8e1b1c8c08587890c8603e40ba817d0e1a439c40f891f05d20bac117891314291c36764870c8e471d5439187d1138a286a391c39702161d540ce89410e4603e44d94723872e042c3aa819d00ba1c34333906501f21c8a50dc257218e0bf446449c582160c443ec49b39366364a4a0c05d0e4708b41198723128127060f4807c9283194432787dd133240a2043c12f010d244e0f490148e471c8c3c48649045a14540f482cd1226075c15c8f8705651de633483268eab1de44d989410cca466c3aa49b3821626c617482328eab02ec3aa499d855e075c159499980ee1f723ecc23302151de638687d9109e1de24c8c4350359247e48f8941a18e1f4248fc6510c9e02e40c380f91b25244e2a484ef03b123ce332832691cf095c4f3485998fe0a146ac48518ada09d2422c28319691f9e76e854d1db51c3e8f0870f05021f9a3fac3b108491fce5db8da88fcf3a2c2a68e8c8fbb14540fe47db89da0d4a3ecc7d911cd1d7e254875e8fb3095c46347d191c2095c46147cd8fb2375a3e1c2eb05f60bf448f4797845a08cc18581fc8aff03fc352423d8ada08f21dbc435086619241db857f08520f7c26f901e8f1306a411647799226095c4a047558eaa24f23afc4ab0a911d5612b890e8e63165451143b58c8619242608579076a00ba391c4b721ad1c7e17d82fd12291c36521825713f5090e3bd837e82331944327824104860462385c6510c9e04849128fb48e0f034416782708e0b14540fc46af80ee061a1f6c10307d91796072889c821700a4127810a8aff4404219423d8f861022085c57f0bca042c11e86af12221fd43f9802913f2057c90f8a0113661b2e17490c68d5f179411e810b005227e417f90c68bcb0e6c2bfc10b005215fc12e92128aff00a412e80290216481c90a411d81f20aca089c5e508ba047408945078b02198c52043b382660eca1f6c457023a1de212dc46d2111048628a81f6821714f41f6810b047a2382085c6cb1a3e1abc11e83ed0a7a15142a3802900be1924521881f1fe2096c0c9866512f61c140858121228a141c2bf470583261d52090c53d148628b433281930a8215142a38649175a048450446cb847a0fb429e86cb00511bb600e80a320c11b2e12e888a8d5f08f41f6853d0052017c5218a450cb20c0412d819312f60c9c37285078e3a14f42a38a1b148615042a286491ece28dc5d6808b14111046025810e876711b41d943eda0a600a21dbc859085108f612f8028821715ac2c684350215042687e90fa811703f42d591d280e311442054029805201c411e85390a7614dc045805f0c7614b432486af021226bc4c78507012e162c49085db137e0ad4386899e8213017c01480710d5e14e429d8537011618ec296864907da177c2ed842b0b16164436587230e3e0edc47981950cba04221f6c52d011601c429c853b047a00a4357805f056a0fb4490858b0cd6066c376922f0cd6066c2088bef13891bb64cc8983021226721f6c5390a7614dc31d852d0c921c7c1db87d124421b2c2158797021617640d583ed1586431a208c41121ed1abe038839b0d5d1b3e17d8fe08d5f1abc045920a8d5f01c41cd808b005218ec324882b10a2065436786ed0bb61624357865d08be470482446ed847a00a404582b50dda03f460b46ed811600a407186cf032a373435785891f46355a367c78900e108f611e839b00e11b2e3ee87db203d0ede3e687cb203d08f6045884480e3022c3768991005222dc0388705072e27344d881930a5a1924335810909322704398842b0e1641641a4842701f23b22038c6ed116e01c44e689a101fa26e40c9866b21f101c637687050116057c014805f139a0ad445b863b0c9201c421685de82130d2c697849880e30ad43f387e50ca2190c327863b0c9247d47db84f300e214fc1db84c480e318ec328864f0c86192415a91f509e606bc7db810d0cd604244dc81930fce1f944c8852d13622b5c2a4809722b2142c25d849901aa1cc41e086cf0e1608f483d80710ebe1682038c071086e0674480902f1fd21b2c383836a8e0b1bb404587049a5f433c82c4c53831a314a60bc98304aa2132608c45f2431270e25a84bb0a91050e06e82fb0312050c19347898a7214dc045805f0f12270c12a87ca938714e429b808b00be1e2480f82550f9921464c4825510a11abe908885c85ef037c0c9830308ca3f6c0a1c6e50dd21a8c3568ebe8227050c3578c1680531bb40148113073622da089c0290dda044c1cd89d2822700a4376811305ed26ce23f9091221d044e01490e502260e6c3768ffb13520bac8cd477f88fe) (ReplayFast.packedGroup 6 0x37d688680b29bcf099435642539fe6094a6ebc191022d37367f786ac9b93199c8834dbb8cda18722acc6330ab12fce5e8828517e5258e2939081000121262c4892c884f16cc2134847908e258c12a88489aaf375c6ab4da386a61f6c6cfc4f10ca9211e1328257108d364e854824b0a8e1f6a6c8d11b005e40d4026824a9aff07346e44d59834e0932697c339066a0dfa3a7c40d0e9e1012194c197065129260cb866914920ca2696cf411ec210e47a84cf99e4e0f2c78c4ce3896a1672448c89104ba274a4d3c2f905d6269a4f1c9e31e59221e4438e2a96570f5471449999c2a26646994b07962a2c1c5954c479c5a390c1e78c9e988b0c4431241a58dca1b8436a86d9034a0a6260bc4790c491d8e3308762982b04345818fa916de47ba609c6430c6e1572327c19b0c9d2fde0e183a891e3143410c8ae291db23b412b88f0979304ec09f8c92947b09044474969947a291422e893c90f325a443c41dd833607724a3cb7d128d26ce28a89b29193136c46449ab8b6a26aa156c5bf05592e7628a8b9c877316dc1dc4a5389aa294a5d6c5bf23e92dbe27a91e8968b0c3c8014b2d9c2a382c1ae8e0c9603013c6c84afd89de2f224ccc1cf1b751f6600b801f00c9083610687d8928f3df44a38f81041630aa106cf6913322fdc1068c12933308944cc4af580ee0b5c068813495870064010806494f7013c56b4a079a7e392c0e78dbe9407045c4facfef06450e4627683911b05223e026888e93e7190c324842902ea112a4f6c079088a04d24f4c3d1188d278e7a883cf1a2122264f188891901278e1e683d918ed2216334905c8d1f22143478e4690e321c471049d984a2098c4f448719a6a073c6de476590e21d924e2c0fd01fe281a4b4c25104c627e2451c8a704ae228a4adc95b04ae25a24d9c4ef1f7d251e7be820d1f0122864a38953114243c44ab49998426089c695487190e234b41098bfe8ecb37e462f820b1b55155e80b87650aad262e5f88c69027635024b9cd9f18f60f446d9495d92ba095c4b9496189ae36da4a8ccbb19960f34660491d899e3d92464c4d3099a36d244ac4cf09aa136c795488f89de0712446c88d07b20f3c76b488d9d720f447574889879e3692443ce4f07b23272442ce4707a20f64714487b9afe31c41e88d8890f325ec12b896090eb45642194873a04a254a438c20d18291d560d5875490cb089481548638aee21ca24ac4db0929210e287821300da420c04242098412436a41acb7d005108267b48de704123512107c20f1ed2379a407c435165a10ca3f7cc43044a35e23eccc451bea082c6bd452d8a5a2404176891c8ec735cc28087628f1f33e41e68ce28f0b38d4725835d1c551c366128e4b1a7e378c26784948d5b19a419545578cd2155a347c7851935193e82d8fc68b4f037c53d45a5833619ac82f452d85fe0bbc4d4449584161a3a237c1e504590ede0cd8193031a22721c2c66322e90b2e328864f0a2a07f44cc8073030d0a4658081a582c60b22089c2651b9902be237861c812f042c0898863012e02bc46482fd0d5902be14880970322125429d82550cca0e1475f880f0fde43842c082fd0dca1ba437086e31b26265c3ec876d0d321b643a381630c5e16942d389db0b8a02bc5b782cb099206921c2c291012e1f644214291812e06443868e91052219748f140978e1a025c41b8bef1061025e38684950a76042c43287890a5a064c3328835111e1e3c434887b21c6025c37286e9132e022c36f85a910e2220c086838506920eda1c1c5810706438a41ac70d0fb220d2432ce91241e0a42421c19122d61cf43758c16906b199443c47d98226042c18587d88d5b095486388c28227044c35643b7876e2c0a356c70d021608b47d687dc8227042c089830d0fb10e0e5a285c485ef06a41144291940622520a0c78122b1044e386810b02820a445d6870d092a14ec085814105222b0c40781911d7e09544e289ed21c6243c4f186e905ee037436f89e7022627cc1d6852d070a0e0c1a48365089d0a46386810b1a5e05060ff81cb106a22344188665111e20fc38a884311e616042bf80dd05ee1b9437486e10dc6220c089887d0da21ab436c8747110e0a441d6814104b621d241ac19b10ca20a441a88370cd6368a432c8432335203e12a89fc892b042c4a888630929141e07f8f9f21e512563868951105a203c0c88833111609946e682fd092a141c22a8d591b9a190c12a8e8b13ea2bf44d9480f8216254440788638622262a407c70d02162544419888b112620b4321819510ca08cc17484950a0e218c228845513b22bf457a8885073e203a432c5810cca265c8c98c110b52222443f8afd10c9276612b886692a33dac386882d1066276412a891112a2222a7b5c26513b31c3441688330cca276405d884093b31c344ec882d2336222a4ecc2fb1481217e4ec885e919309544644f67975a20c24f6c25513fa3a2c4f6478f8f1e09543f84ebf812a024c4f14e9195862232745c5810cb2065c8708b4521e5397691491b29baf09946ac4dcd84aa28026acc25513d1355e43f886384ae218a697c19904aa1c7c8494c178332095484990e105d627825f1ccb91cba0a046ae4bb78336126243cc19b20b6066c84990e105d621e24ecc26513b11d563aa802e940709545014a4184ae20ea439c0d50781217e42f887293df)) (q (ReplayFast.packedGroup 6 0xe6c5b7839723062eb4451895b01fa3b2443c4c678cda176c2ef8591085930ae1cb8d82957313c42d9912892c3146416a81fc843f2dbc0278bed043e2f1c6158961157232a210fc21f1a452ae61cd80b70172013c8e1838723060d5c259806521d20ddc1bd815f046608b4294915505a62ae48444c2b806201924b0cb6f1816258465b4c0b809e43ba4b0cbed00de02dc05c804f0156470c04286950df2302c4b081cd09b6165c19f83c518ce376c1ec8a97191125860278bed181630ac5ba896118cf17542e44c2b8b923ffc2ea8c7d07b236da605c1d103a6133419f85c91ffe175463383d91a492fb65f681cd18552fb660581d317d932ae18b878a973f228c0af8ec901fa256c74582b7177209dc16c82d104511f1e6558b9e8f8b1f1c12b87c49fb73f6c0af4fe1a43a254a7edd04502161cba7eac56b0b3d32be6838c79050632ba7e4c2a71fa93d1e69480e5113d39c631b85789bb319b42ef4dd58956458a420c84104aa24426c4c47301e135fe6c08d9d079e31e26b8c66d0b3d1fd62d987f49193192431d85de912b22544648d87099236126acc5890b1e1312448c89104be418a4afc97904ae257a6a7c1070849348e6a781d103a6348a6a7cdb5039a376268ecea30a4d346e23c840c9a2f16cc2124cdd87fe078265bccb71a3607446c24cb783a607346e94ca99952074c0e68dd49953365c0e88d1c8edf12ec3b74c2b83a2300a5e4c26304a209844354bc7978e345c0e88d6a9437286c2064bc783a635fa5e2c53d012d1d9e601813b18f91cbe04e824a84a702547fe90cf1b9108867d18e0c842314143338252841f0ba41088767041d08561748221042a086a110c72f1a8a08846154bbd805215725dcc5bf1a9d2ed6703828119492e7e58c8d88966f2cdc8ae476f83ce1dba5b5c2f504d2433488190b8968f0e1c5754b23870e016257fc28305120a346544ac7958e0a041438e70958f337413d8cb6952706dc12540b1a02202c20a0c1411f6d299e25584bb0b3d14a600a905082e3299c5918bb9158e089401a81710b2e0c7419081cd14a61ad435d874b0d2606f457f9153224e2e7a0b8cbb914ce2b1c26a831d15262dac09b8317168e0c4c0ff85fd02fe060c0b881790a521d6c35e8a53229e2d7a0dec23703792d1e18e83210a1e143457f9153173d2a4e5de8bb5152609f45658b46977b2ed4549828b17792ed6563831d063e432413d8b4697630f4c5ba4ba5863a0c5a5cacbf70ad12e2e247907c84b70eb412d4b878a7a171e337855c82c304342df8fb7056606dc15e40b5818e03ca058c0b102c202d22acc6610dca1b9c3b6875d0ab2171a5c1c2bd05612e0631782c887db198c1f64b7b80b22c0a5bbc2851a8d254625484b50b3d0a4617a82908d5f07d403986ae911b22344a84b6990c645625a5c1150326427259fd0a1030d2ca68528082963332ac73b828119d12c56852800095f7136c2678eb4959b134c26684d71ec925862668960957310740c34a8983523562541cb0316de2eb2147c2fd0b020a3a530c31f020a35c44c2c5b5055d122683881528583407c2ae41b3891206ca103c2c1045a081a160cab9162a29841608321063a454c5bb8b870a1a081c0ff826b0a9a2e0a160cb150b2e073455c426b89aa2a0c529420785822c5412b831d0642081c0fb84bb063e07d40128279167e2e1c530821f1fea2ddc198850b0b2e068c328863f170615742748ae3099226844d4826b0ea50b061908b15170e081c530821f063e260c18e81f7097607d40128279167e09a44c24207970e2c5418e831f06422bec5668207130a260c16090c916510b061608b69063e0c844c1831d130a2a2458c8b2984d22cfa58cc647063a18fc18f832115ce2b2c5bd8b8b062a0c4c1e8861d08fa2622160c321063a2614323863f05d20bc41608995167e2b2c30f4acd8b2e08dc57d4a97818e2c22548cd051e460f3c7a34a6b8326065c41842db85b62a4229ac53524411dae5e48bd5027a307233fcacd16322a5c5c0867f06f22e9233fca97170219fc26c8bc722762ed233fca6b00de00d459481a10f22001c33f828d178d19fe35d91c3172a0cbc003876b0cfe011c5fb4a9794d600d459484db0f221aec37b833f078a2a5c5e3918b17620f3c0034a9787b20f345da8a97239e2ec2594cbc504322ca23b5c0bf017a1daa58cc3a903a62ca23b5cb4b23422ec2361c5911259126e2b083aa80db01b43b5849d09361b0c0ef476b8f221b4c35a849f0e96077a369cb190f210a4613485ab0bce0a443b591b285231b4c36c82909f7f2dbc05380589f7737247e48de69f6b16cc2104fa38b26162c2624f9f8642151432a412d826204b27c0c60d20da23ca593c5f9164d04b6096802e9efb010483b4c4588fe31127b5c50d06d53da626d914c882735cc84a84129ea3118c1818b129e3316242c787e29d170c7c2da8654940f0974745405980b2281a6a6c5b30bb5014602881c8995735341468283195531466248c5106ba3172503c4f506ad17262e48a069daf0b5486a4d4d98e20a146a64ebf9d7e091a2b9c57104e515be2b9856f0ca93afe04f81fa8ad315a42b386549d2317c41734e8b832e3f725b0c0e901d640d25afcb6116be061a725c6690c9d391e2d885af0989390e19581670dca1a8c6eb4df5832e37d2706c5b3085617626fcc19704c2) (ReplayFast.packedGroup 6 0x2b6a038c297064a01c40d882f70f810c960d48635045e1f3a038c1a71a3206ac6e181a905be049c17085e300e20bdc14b8b1f0fbe1eac22e8283064918d60d581a703520b8416f8641235d0a5e3cc81a70352402c3cc87a90f720e7214ac2c5052a0a5c31a47b9834e06a43c147b79d220c4a3d9c5a305651ec632f8a068f5f02546fa47ad85e21f4a177c7ad0f560bbc3e947ad85da0bfc3d8432985e20ca23d4c0a70a8e2a223ccc7990fda466c3c482f90f951e9e35486e306451e967838d77050639b23d1c65b0a42182a3d0c19102210a665c0829880e304cc03847938622056a38dc34b0e35122e24591088de710ac21346a58b96174432a44c187aa0f3c768445b8c9218ec2ec433b8b6213da19cc16f02ee0552031c04100c50c9632f919106490cde7348e24866b116c2328461147d03be3b58e1e80e306ac0d485f905cd01565e48846805b04342df8d8f1605008e00d858b0b262e4200dc01b0046006c19c8071066a0cec334825f20a60be40c987f11fde04042ab86a501b2038c290880d1046201c2c8840a8047414c3d1401b81de0154016880d0f463fbc19c80230036018405c86690d4a41743db82e905d6247c09387fe805b0f14038802d00360cdc19d84c1102645642d987f90f4603cc21480fd02ea05b43d183390cd202ec82e86f30f6d13061e2840f0859015619c854b09820e747df805489830ce432790c704ae0ba417e82fb05d613043c987f70f7e200c04e8b408f2734bc23f822f0f5e078c3d944c18f5a1fac7fd87d486730ce43c984c1005a09d440f90c7195a0bf417587b9104a2d14400479f833a247a02ac0550c9d1e6e38988148c9f19ac3274793866e0cec8ac83390f4a205c07f8ec9103d0ce6011801b06711dc61ae8e7889173e34245475f8b6a0ac2038c071086a3dec07747278b56170a19cc39b00c101c60388335067218be23c837e896f11f420544af86ba3252038c071104e12bc07787a908660cdc19d91590ffa43c441144af80e2209c3d48811098212bc2cc8335067619940c982f9064e040437480d90e72102c2289047104508161028c4889271d7c65e407180e21e9c3d184b723661dc439c8659128a1e4c40c87a108aa124a038c07105fa18bc39387ba80e3130425785990cbe01c2393c819103a208422a90ae8c5f0bf42c08659066a0ce44cb81930c5e3e04228837e80e300b419a801b067604dc0a180ed00e112f607f879e896f130425784bd096e0cdc19d85a90b561c9c8ac879a98933774699820b1835296604e8a92903311c47694811866e0cec07f80fd10311b7690d86dc900b197c6fa47f18a6214cc4028fbf0fe1201e23d84790f7d03d607a8d8089b73bcc1ae8efe81df006c01180650396018405580ef066a0cdc19c80f509b600f43c886bb0d2620441ae88071e752046077833701ea00f4055833506723cc4403d16f18a103d66c5835d1b5103be19a8d8101de03d44038f2504f60a047768cdd19c1201e19a80f50506360207ac3351b0203bc73980f51e4a0a3467082891dda054481540f5866a03bc07a8ce1098200b401184af003609d440386531d620ad40324807866a3604077861b050e3bb207ac4c1005a12bc00d83ff01ea167a077c023003603bc03047b589b62962077cf0d066a0ce419d80ab01de36046ca900d17fe00dc03780850d2a1be48148b7481df02ac786802d00460cd400d8339067601940e580ef1e223c5421c8c570f6a10140768137189247cc000849d0d1a3e4c33e47b5900e3fa476987b51021315e19d83351e2a00b400d83c5079603cc67040ef8036008c03281cb015600b419d84db007a1e4435d86f7067e0f141e383d519ee03bc09b91f318ad3c36016833500360ce46d38f1f1e72136c01e8f550156316c03780850d2a1be419f83c501e63c32817c289050e341a815c335003639cc1d18ce0a053134c6d5406d806a01b280ac4090c361012808c3ff06fd400e26d87909fff40c47928d07079e3d227fec5db1fe7190430f48198ffa456440c4999978e266257fc7c7153e0d743034ac795fe2b1a7f7c337067603f407f87f922b2204a7f4c339067645c23dac7b508ca118c40647b58f6a117c3db4fe18ce240ea77dcefb1e0a0f1c7774fbf8a8e0cdc19c80a707253d56011801b00c13d2e7a583cf1a113cce7998f1f06ba3d52786c33506763d1478f83cf1a013b4e09490c08c4f029c3134ddb895212d41604d7b9f7e3e5a692c1d31da532de1ca8058991317bc36183c098d7336c6bd828d1e19305660a8289158d305660a8c8104fe31aa60ac27d0516356a56bc4790815270685f8ad70495087e10f8067072e016210fc21f009e42fc56b824b013a019a4afc3170465087e10f806687330c2c81c421f9382087c60a895f04660ba464483992336228a644c04f00ca08b4874823312c2470c1ab8ad7096613c4294831d061a19541cd8672982b2dbc10f839b1fb52e7e27885bf225127064e08b9f243a485a5cfcfe11383087c5b7895f1382460c15e8bad12fa22944b3866501fa26c482e49c1873221e24afc21f16de0af45e3495b825e270210fcc89043e1f644ad839b009e0e345b791c3072e21e48c18357096a2e7a4adc39b157202dc05c8b6f2386228c43c85d70c7e195c0af906501f203fc07e818712be256c60a8bb905ae0b3c1144c89843e))) (q (q (ReplayFast.packedGroup 6 0x126e7b5800d093510ee21d8645155612f452b46458d660ea4228817302f61a14003813b01b2055425e84510c8a18f430e8ad50a9a180c4a1468588a2191431e848f09221874538854d0c06470c51d8a1d0696298a25ec28d000d10ee1d4881f09222cd456c81d30d6629cc003813b042e10ec8f9448d899a00ec19f43a1a3620ea41d083a5874a470c5c943a1a362123427283790742462c5d78ba1171e29a2246ca6d074318f432284510c3a0e8424684bd125d123624683350d0a114c22c893e8d0b123419a893b08be24da25ec3a1091a12f48bf8928897b1234231845d144d0e861d091b114d224c456443a1874211448d543a18d0a209c06c9189097a0c441d08834897b462406c84bd101a11643428825106b001c532480d8d0a209c174845102e605ec24689c7062205542468a3f0cbe0364246848f146a237c0c9880c8d0b1b2c41344bd904e0ba4228817302f612f40aa80d9091a289c335819b091e287c40688d2897b209c174845102e605ec3428835108a05542478a2501b22c9437286a3097a2362422c45102e605ec0aa882706220ba4342883501b2123c4da8b250dca1a8c25e88b0906b26dc1888a308d0b209c1748451091e05cc0bd8455136e28847fb8155141e2dac5028835035e0364342848f144212441a58a16906b060432582b304ce3f1436c86e121c62352413c45102e605ec0ac43a1891e12344df89c7074226da412c48f091a28e451f83a1146106962d68269034a0c9a411c0ff239520865a48281159117fe2ff8aa114ee0a0c54045ff8bfe2d4c1408ad8903f132c2678ad8903b11e42c8901a90331974833481790b20a34422481583b2019a2dbc5b7020e108a409c28d194d20462f791ec901b03fc080480797720ae2401cbf118320a0c6164801994a323c1418c688fff0ba42d247fd88ea04a43f647fb80ae2b123fcc79902a91fde0ce847b0feb1f140aa47f180f6146c0fc47ed833a05523f5cd7d050a352a052c0a5005d1fa60cc8fa68b6f108458185b704e91f8e324863b0bb51f7e02180cb07d603ca276c4ed1b3d006e00d8d588fab006c6ed47d38036430a3b7c01b0edd088600d82208f9f006c7d142c180360b02096c01b0259122600d84888f97006c6c847c980362d823e2c01b20e11f0600d8e468f7f006c78c475580361d52043c01b010d1ef600d90908f77006c3f147b980362bb23d9c01b222d1eb600d8b988133006c04c47ab80362e42091c01b02451ea600d8ff08f33006c84f47958036407a3c6c01b1fb11e1e00d8fd28e83006c7e7470b80363e1a367c01b1f11168600d85a0805f006c01744c58036131214cc6e50dc21b5436c8298843308647bc468397e6301a31ac6030a4d1886120822d1069086610b821918c916be5bb8d308aff15845278b430779154e66381cf18d914ce0c98a028a6310ac087422b895a08aa26bc26514910ca632f832882d305a43e2449585d23052242c597172908460ca8210815f17bc05743b583363eea181c03d1ed10826332857e8233046410441b1875e06c217bc03d20050bbe21587f485bf19ac5db42c58a7a2a4a161c4d717610a560cd8a6a849f065c6f3423d8b5e212211dc01b046a0a5c81a423989860ed2115c4b50479082628a870a840712d449041b1896a3b020c7c5310aa504760c686ce80e301c408e818f0cde3f2c01384bf04060e541bb418f8472063c08e81b105ee08ac11d824f0fca1f3c10487e121b21b8436c910f025243343ef423b823a11fc038422b845606ac0d381cb036202ac0c7811d00e200ac0d4801908fe3dcc0ad82b30c72190431080f308020fe46f98c411dda12546ba422b85ee08ac0c78297034e2c7c43887c0845708e40c78297046a06a48f5907e836306a4115818f0362093c11c82970356069c0d487870fca024c2998259032e19a480b8ddf1b7a2c4437082c3058a1a0c14a874101f21ecc3e74239835606a40389023049e08bc3e9418f80e204740c7847f221e04a401384bf072e0ddc101420984ae0a5a101c11d00e211fc0ad84b10032189484d837e840311dc887418f85d606ac0d4807120461e3414b825505ee08243e9402180420064030416984a20a5a08ec2f7060606ac0d4807120460a5c0d3820104061f4c3d587e10236063c0b481b11b7a0b1411d823904d204743e74169835606a4038902305dd047624281ab034e19ac86c86e90dc205a408e874084070b7c100c3030c6a080c10087a88c6b06ac0d4807120461f84177919b0f290c0e17b81ab035201c481182ef1bd234ac0158019050203b43cc407180e2093e14b824f05bf06a41044071835606a417b87e900e21eb418182df024e1eaa038c07105ee1fa43dd87bd098612c42cc87b90c691ef615a87cf0f2a03f417e90e3032606c43d486e505021a8c08847bba2f201c23d4c297034e06a43d48d348c6b0a5c0d381a90c691ee60d882970356069c0d48e6905061ea669582371a311e6614b81a70352324c6468237190d18d67128dcf046e37da0d8c2970356069c0d48de91bfa08dc6e1407180e20a5c17b8b1f0fd21f043e987e10cbe0bc4242819b21b21ba437082970356069c0d48dbd1bbe37f40d8823b04720b0c3e7912102d204762d1811c80e301c43e486350ff606ac0d482df024e1ef414b81b104a2069c17d8dbc80e30bf40384325806e) (ReplayFast.packedGroup 6 0x1fda3aac21b03fe2b2456c8755157e07bc03d837f08fe0c5255fc755033a08d414b87bd00b6017404e83210f0e3dec091842c8eab2b2456c875503b209040dd821b03fe3dec55f8aed83de0c4a55fc235052e0c8476b86a509be0c6c55f83128eab2b2456c805b013a08d414b8321043607fc0eb82b5235a1cbc324864300be15142a087a9047206740c38755004a07bc087831504e2006c49684170af11d5611a829703fe075c397805f0f52190c324809d00b6017419085a10eaa033c2bc85d51ef508e611a829703fe075c397805f0f5215042a28649217e2b6410d831b0626006c11c892c95b308d414b821b03fe402c80781bb036e1444321805f0f521f8c2b6858916352b561408e66959307fc085872f158f06ec0db8511021110c61e28430958b17342e9835a957f07c45364abb9abe35ac1ae8d60842f314410b80f48473016c02e8235052e07bc16685a104720ee42164ab7804a043a559c2d3030d2aae2e785d706b5041602b810495472eb42194aa186aa360c20d8faf030d02662d0809900f92a5e31f86510ab92a5677e83d519a90b96038808705c91d0627b8740951f1f8c88c4a8d87a63c2a028c1af0b2e061c3858050951719b430f4a89803e1f2a543c42b2151055e0bb816f02ad2a1632086370bb52a060278059138129de0e5806694e7043c0c34a719d520a3465c4a6d8f820ea2535d0bf0739086e8ea821a94d3106c1aa4a3587f2166a2d7ca350b5d299626e83e91fa9298e53180e301ca20a2531c82f01ba20f2530ca61180a13246014a61899e13546314a5f833a049c0aa4a5d897609ca52bc8ab115222bc29a88b2949f351c7bb8e5a949b30048768d4094931b3c2144a3f80f2061a225c12d089528ee7278d3f0506380a51cc22d05a608ca51ac28d176928760848a1c944b3b4409d8c36943f0a346b14a1da1fa385a4a2c1ff128e25147fa4a0794a618d66f78634940700d48b749b5844a143413547038a1a3032275ce351b7e13ac38149979c22359c0e68dc6928b42248dc4943a05e234c1678cd5051a3c0a2b8c57104e924c628b8376925f182429349219a7e32741408e028e0739347208e3b1b7e39243818e4e8e7f351c69d8d451a2a350469e87038346126a340c233045a0c5c16a88d8894f1e042ad91868937134428683310872158439f84a70e061a0424d43c3813200bc1e18373825a0dcc03e491f850e0a2465248d986b618745d248d3995e0a341408e8e90e32fd46b4813b18d921661b9844890930a04731441f825e04ac0174105883e421a06bc10501ad0b8658b82e0908f067431e47eb958e1fac637484583de04bc8398f96906b0b343c0482785ae061a412cafd1af62dba410c425020e03ca40fcb7105062cea1d0c03f07411e3e3c7881f19fe0f4c66f481f878e0f24674478f8f1e3432406c077030d1fee12087dc8ff3061c3e283a08f4f395c718835d14f638da3cccc29183e0d7453d8c20800f001c3fd44ed800e13b23c6c0070ff11a9600386a48ae7001c2b94769800e3f2239dc007167d02d600380b48d5f001c35746f1800e3e7a359c007152d1aae0038a608d0f001c547456f800e15ba2b4c0070ad11a160038da280a3001c028467f800e3a2a32ac0071619178600385e08c97001c8b34571800e15c2322c007200918f600390de819f001c06744fb800e1e62279c007181d1396003873a8923001c279448f800e1da21d4c0070f190e860038f9a818f001c063435b800e19520c3c007030d04760c682fb0f4e04720c0cdef1f7905ce01a8aa2800f0d6c0b9867f000e47940b9867f03020e841d4835d06fa2aea1d0c00702e619fc24783a108770fbc21643a187420ea41ae81818876470c0c0443ba3862afa0c0c181151a0a345cd43a183022e341468a8a800f0e840038a68874306045df828d159106061ad818102e619fc5e183a102e619fc5bf83a587f644ba1d0c3a906b606040b9867f17860cf41d2435b86b605cc33f83a107e20ffc5b686ab15910e861ad8181074210ec00384e509f629a221dc35b03020a1c8e28b6c87430d6c0c091c515910d6e1ad8ad916e60a1c0038a7286b70d6c55b828d000e297a1adc289051610ea0c0cab303022d9c14686b2830b07ec25d827683030e8459c81730cfe0604247864b092215b41d48bf7035e0ac47ba8275003e061430d863d095213741ad8b5906ba2d7231ec56d02e619fc31e864b0ca6167c1f885de87430e8413e827b0877001c52643a184ce0e8434383a105022acc21d83a08bff20b40718d568877036413381730cfe17fc5e188208743099c0b9867f074210ec54285ff17862a52251c01320d510ee0b9867f02a2128c21d82831f062efa21dc1730cfe05440b9867f1f062b221d0c3a108762ada1d0ca8716aa13ec5b641c387e62c220b9c1c302e62d641d4835d0c8905ce0e183a10c7a123c325868502e51ace0038a5c8d0b0fd48cb4645a3862d72235cf930e2611aa0c2cab3150a0a1c5aa417b846608b40f5831682e7070c0bd8185030205cc5af44bd807e03b221dc4bd16e609ec5a941c383861a1456441c3875210ec1d081c3039e19141fa91c7175e0de45dd8a69174214345298fab0cf91a16378843a8c8b191421d848f0d0a1754219468581b20e84228840523422082322c43b074213941fc8401074912f614182891679)) (q (ReplayFast.packedGroup 6 0x25ac863897092eb067427d496b92d60bc44ba49799c1632441e78e0e82d312440b44965a0ca1d844b248a792f226044bd9007114d337e3d4824a99bb307c0198c94997300dc5f84caf9d3e3a941ae8e9c84a323b41288910994f3cb41eb8f268a07056c07789011206140c475418b806e062a124d125009a448c04e82488eeb463c3ba4c8d9c9e380c1428c9c99130e6c0334b61878a2d825dec91300662ffa527c5c91299086610c8a4e804712440114b97832a4412105c5eb191101b6105806c891301c424448f785f223da5cac2f916f91c9e33287268fa7446c3e94ae380be2ef23b7c4ab0edd216601b8b96845712ec115452580be1492422c05f15c51eae24887aa860715d45ca41318262216204fc09f10890bbe02f8302820f041c17744919a3e00820d9c1af0921068e0d181b2991319046444101832604023b4c31f0ed12cde1098b3684d70894135402980be00a2130c2610c9d2e4e1468b931941316614382891995315e69b8e31044a307a624c05f18d2328c1128bd4986f325469b82811bfd30867198d37051a3252380ce4d1c56378c3808c24983b46345394c158236434a607c28904fe3552606c23314720c5a603c22d180207f2563c3cb158e3c72600c22d059a08ca16cc7d904520b643434bf78aee47ec3c041b1886606c421a4bf3861a1e0480a495992b23af25e4c1e905cd2efe18681fc92fb03440c3496da2de42047de4291a18e259c4bf897d052225b25ddc271077209ca5d7c087175d2ede51882f1141d2ed63678424976301742d086cf019e10a23eac66f0faa157429b801b08b52ebe03b81fc95133ca45448f170f1d0b2e165822c974b19bc311867520312e868bc866f152e44443ea8a8f09ca006a4acc35d1dc1254e05c80b7030d25364ac894d1822254a469c8d306b52e6e33887d48b5f03642d74b99916a22ec3908898972b0b441394b93839e320a5c8c2d10d0d2e3e7b68e08908f0c6c4238314971b0a346484b8b863638225c0c0fd1f412dfe32789ce8e37193c38d48ad91760bc4456471b85fa2742350c0ff022e1c6c3504b7d85fa0bec48247b78f6e0c6a5bdc37509892dde21985bf101d12462cb849096e7297c18a460b8cbe182c83690e296e301c40ac815b007e1f12224c12d08912dbe66a8e6b050235d25b6c17500fa1c2a5b3c02500f20c625b0c3bf1ffd29ce18f870b005e061c06882b2863313cc539410b82160c625afc03b17a116ee2dd84f6954701f43e2812f063124ee18e818688a7114c49d4a69818e033c20445df8bb644ec2ef48ef805a10ca44bc3f50b35209e03c812d06ed001e0038a69030d1abe02f8a55165e08945544541857a2a8a170c897233623ba0fbc1f7063e0b841698540854b2dec5dc41f7863e07dc35785190549083e18f810d104e3eda106c20f04192d766148c1f16b30d746104b559a8634e41ae8d3696a734d4712828d1925085602f82151a6a30741128e22895f32842578c968daf201c219429b81fa1b5c14d4b4380ee469a592c07b06fd2c262df82b895bb049c18a4ab781c6039444d49398ad215bc204400b8016118c22a89389567288c1d445b98c8216e212fcab30d5d086e3e085d880bf017c12f821a8ff73eb438245f99e6a3d6212fc39b00be097c82991d885c3146417045b98a3a16e212ec5f923cd04ae0958187019a0b9a10dc25d0d96086a360c01d156d185620c84328a83061c152c2a506b50b8616a81f684bb097490a42039a523d1c46b410b8ffa17ea084c6151611017e101810900be3f9c033405f8406087c0848235052e086c0ff9045201e402c31d864300be042c2a28541009a123c3d482e10ff6006c53f86c10cf62bfa56ac5b906b50b8618a826f05c11d5625990088027007400946ed903a1b0a11ecd491add0426101810900cd085e1698ff50632052c1bf4109873604220f8cd6d15aa3322084c21703fe080c10d8109061e11fc7fa837f21de0134376410983fe086c18981ff0406411410b8235052e086c16681f105aa04241cb8add0c92017c08582410a8a1ea41598bb9003608f457587550af12b7656e816116712b76336867e8213080c15b81088ff71514592421783fe080c822809d04362d0c7fa8319043e43a43ec81fb161e1fec3e584b309760104804821706fe11ec56e8b49a2b210b25a1c21b05a60b340ff8203208a0c845a1819d09e6087c03290ef007e085c57f91d114392d0e10d81ff06352cfe11f82b2838f12440e34b3b967e2fe22dbc15d0b6d2b1e1ea878e95131e3c1ec8f2884072df41018b87158d004e0098a8891a72e2c2dd84c48bd332bc46985e91b592b1e10d81ff062a0b341018ac70a5607640be8b3b20752d0625d81fa967f2fec1ae8c02967b10d46a6842c967718e4338899d05712ce62198f7a966b15e406783af021d2c9611a82970216150458fc01b0fc52c6e216866d1a992c5e1e783d918b12c460679000961b2f745f583cd17c12c2630c835a829f053c0cf4afd95fa0f541eb8eb895fb3acc1ec8ee495b30f4c6624ac989da0d5a2dcc5bd0b72131255fc12d0899080e10181088eab0c6c5118f8307ba0d1c57f4517846a0a5c2a285410f9e116a11cc51706b5080e10181d714d5080e3aa810900b6017404e8235052e0c8410d81ff03ae42fc8d6872f00be042c3d48f8f056a08e4101819d0e76) (ReplayFast.packedGroup 6 0x11c623887ec89fb13ac21987d9057a322403380b9016e084410f805f0052057c7ed900f1576083c80488a1096a074c13a844e841f083c0a044eb84220af4253c21f11d104ce14f8781230e04cc4a9444f998e35ac1408e64884f070419d42e1845a352c11942bb98ea366c1428d50842f15347914211a1d2084401f8065009e1f6410b82bb233a2cb216dc1470db50aee7088217842200fc3ec8217233a070c25e8067016e02e4032804b0c7a2b0c15e82b70b6a46344ba8ad1025212ec1cb837706fd085e10887d9097a019c05b80b9007e0194025863d01e60f14027918f15860af415b85b5231a25d458287810292100c1bc84ea8423085c15d821122762e32108c2170082463c877804b04220aec3af87d9089e177215dc2b704220aec2eb85cf00ce0e5c10b90ef01720c7c8c684f305c20b6c21642e180ce02e410b90ef063e13cc10882bb0b9e46342eb913b06f20df402587d9158601048c78c0b016e02ac64483c50de60f7c17081ff046608b42228a391a06250418b8137084e229c62d84ff09f21cfc8f98bd5051a30b2213cc5b09fa2e4c39f42e1884e129c0ad8b8101de18943b58b7d0a0a0b82253c2cf028a211c4a08686884f251c10a81191a050aee15b821718160844877804b084e0de41be80670fb202e418f85b5231a13cc25382bb09ba46d468f83471b820b3c361871a857743bc2da918d0fb201048c7845b080e24b43e58347095612b460382771b82293a10bc0670fb217d410b82bb042217542168825089f21446cf42bb80ce0e5c2fa80b70576113a498c6110bde24c41bf42bb80ce0e5c10b82ba90e7184c2cf4843992a0f1c64d4825863e04345d68fb712a646d45fb82d7104a45622facb8d042e019c1088397056e0c7c4a1842d021a254c2fa8bad1f6e01645fb91588beb0c7c4a1842d021a254c2da85d710020b6e18f8bf7160245641c682db1591121e7158c9d07aa3922124c24920150aee15b82bb063e04347d482a504572fdc4a942178422019c0558c89078a08ac215821707e20f842c885d10b96255c1cb837f23062514243877b12622c1c1ad44878ffa422418b823301de240428288ea888b02e405b831f0b6a30742438952842f019c1cb822b0fb2084421580b9016e3224400821704ea09c425a85f5063a402418c82d72016270c5558b8c842f084462d8067045632245c6831f10020e5c2eb829f12a6085c1bd84451b15085e1bf862f08a211ec606821713022df42828872890f051413b82d7045d0eb664b8d7b1c7108ae03383970576019c1cb822b016e0eb4227c7850fb2113a1d6c2110b66019c1cb822b225a174c6e18d830966210c202837f075a121a421c3e51f520ada115c2110bba44b43ec83c500ce02e405b8801045609dc13a829f057e061c16b8700889f113c4b142bba3061e12108c21105760d1c26e843512850aee108843519ba084403380ab0fb2250c2cd85fd112a309464e8d3f1c9a24841438843236a38741668de28423019c10887d90576302c02090ef07d244ec8c7804b08460e5c59c8e351242172468f894a85771f64108893b10a20aec6cf496390a224824abc89519ba38bc6148b851942394458a833e9277084449d8067072e10cc3ce80590a8124ee03383970f0a019c05b82bd089d0ebe428856d01a30344066893b04e508461d782111586302c4b18943993a393c281c28d1a7d084610883af85762e32108c9430fb20c7c6448067017202dc62d8397086604340c388010422102c1d787811a5e05146e08502842310cc2df87d919120f7423d846d11de01645808135138230046e090f51172264c4ab89d30422273a4a1c067017202dc18f8409019e32343c0822b143604340c389431a7d370e7da90eb07ca0dfc11c83769b7f0a1c6df485990b237726e0c947059a08526dfc2811bf936f61288879109f213c45148a5a18e22926d4c66d0bb5329e1168233061a454a557d1bb155e329a58ac13b1629368e3e7801b0901367e6998c91050237ea289c9c30ad108e6289823892ff07fc4bf4d918be2167a6c5c93115ca19fa6bec0dd022925d618f897499bb337401d803717a935ee1468d389aef34ec1468c989ac30a2c6a34d598052004c0af4d55a012092424781e31fc5353608a819520812e366998b8d1c31316e62d8d4292eb29fc4ba82b2838f19b464481690052057c009900f0e5e071c7f6851919fe0adc0e0801a947b013451e81c78cfe071a6a5c1e3062d25d601f89750745032e06584bc9a93163c1d44d2f980209da5c9c1cf17263702695c6a30f4134a628c85151589347e60091b498b732841468e58900316bc4004bdd807a2f72557d1bb155e0f547b0460f8c62183a56ac31f15a923b662d81391a010946128826311d91116222840a8eab02dc05c895304be2d0c3aa91ac842f251c10b821499733f0c7fa862692f700f465c496380821c2c5bb46098156017c76d8c391dba15341be8ed912f6431c304813f12c52a0e91a8a1a889f013c5408a8306a9083603d820c888319441bd84810882113a681c35b0e5e25824eccf211a060f647ad495d93b225725afc03716bd2f7601a803917b91dae4c0876b12011c6e38d8e1c8883105c22089529a33013c1c64cff8c8218dc2ec4b819cb232841458e2093030a4c4e6497f8fe2251a4b3d0c712ce25fc5c088a492d7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8a618f81330555084632485b8838f12a481e418584ee270c3434169992638941428dfc829735846344133819a25f2032c133042232240b4806521de019c87487d90946356405c919d0466051c0b884fa80cb04cc01f81c7030a019c05c80b7026600fc3ec918f00ca12f4025863d04521d7c0a583f922560b6c4a9414b826600fc8c7806500961d7c108821f029508a61088133007e019402580670fb212f46448d59056e0c7c4a981470465083e28b872e830b04cc01f8185038f1f64079418582661f6425e8067016e02e401f8065009618f48c782bd0422129c1fc83e30866150458090c90c9a1e2c0a389528267322409990ef042235643ec8067030a44ec0e38347085a458421a837d06f212b4580820f07822cf454287fd089a19b460641c78266061489d8067191243bc1088d5904660ba40258041231e087c1f781c7133208a4215875f0fc61cbc43c88a30cd62592114c80f16ee406c4b341c7826606141f783df078a44ec0338c8921de08446ac823305d202e4055804921d22b0c020918f057a0adc2eb85cf041e1704215831f183a157c25d857504de0d6c6038dbb062e151c1bc8137038e229c4528669218e064c82e897712de059c35041c780be32a46918bed00de1434000868d0d221a547c987450eb60dac4228d2d077a36bc1468d08830b04cc020918f042232240c28347095a071c107cc8921de08446ac804b0fb243a456180670082463c15e8445056d06160998c89042201048c78185038f26643048066830b04cc0338c8921de08446ac82330172012402587d921d22b0c020918f057a44b415b84f30b6a11143618c1d0b1615dc167840682bf2a243c783d7158d04ce099815f086a1f6421680670422087c64481c70baa20940c2895d2246266445180e304510616099815f086a019c0e385d5085a1f6441285d121d22b0c108821f0492083c0f181e7030a26643978545163e08a455d896b01c60a1c4524185830a08ca107c2490642174401485690e5e1a948048519095236440fd41c78266057c21681c719120844099895d00ce087c57f820f056e0574446420f863e04341159158838f04cc0af84350fb2019c108821f038e0adc3f1872f201212d414841c7864204cc0af842d00ce084410f810d22b2254c5fb8afe830b06bc80484ef090a402424784a910e5057e0c2815f09d604cc0338211043e322415b8fed119233ac21e81c70e5e257407188a2838f402424784a9096a35c20c2c067026613ac0af8211043e2c0c675831f017202dc0c280e3038e1f6414e856d0ad6083c6bf429d962235fc68f820f85020a720e3c211063e017c64481c7129a098c45b418580ce04cc275815f0422087c6448ceb030a1f6407a8287041e477214ec7f30ee239ca107cd1f0e1d0616108831f00be32240e3894d04c626e20afc15f09d60adc2ee415f99120844033813309d6087c58185dd08b617a414e8b610e5e25720a5c2b711d104ce10781850266084410f8c890296448c43c8bc70cd623a4451842b12c9052e0a581850fb2214410785910b16164c644821100ce04cc0b480b9016e0c841248cdf0f524024259815f08561a9418c82dd0bf60a8c18b82af8f862f8a0afc2110266129a0a5c7d9030a3224108821f0296057c128caff03833004138414b830a083c09987d90bba10ac20887e3150a019c05c80b7064209243978319147a402433684b504ea070482a878b062e052c09490c483831d543c54185841e06140338c89042204cc2da80b7043e070443c866b11d20fc41578bc70562228c07c8ae92396037412842af9912084410f806711d217440af85b5017202dc355831f111e1a9415791b505a20b62157c2af15d209444278abb03a6113a0e0c2110b16164c18f8c8902d2337c3d481c11f2e1f3c28c86a5094d0616644821100ce083c09985b50bb61f8c32b8185178e0ac439788a301f2419443c418580ce3224108831f043e06140af904f15fe12d41538953028a08ca0c2c133041e1f8c2da8067016e02e435590e90bba10ac6338775063e3e5c0c2905507320a9c3c0895309fe102a1ccc77501720abc0ba8b31195506161cc876903090e66157817516620c6c3c542a3825211c2099c2a3041e10ac2ea80670422087c64482b7063e0e640af8aff053e04cc4a9840b046611e4167439987320844033820f054617542eb82b720161cbc01481e3245e0e5c8748233062e1ff423d8d8b06fd0e66108820f05460adc14e85d5043e2bfa167c2cf02960c5a151cc89041e0adc2da831f0422087c58187d900ce05a424982a310f243a405c840d0ba608b469484fd03fa0e64213874f1f8213bc2e48dbc884f114411982e9215d10365418afe854716d418f86c30a2e403c213872f09fa0a8c206895309ff11ec606449384220adc18f8c8902d2083c033802902be403c397829d038213f4249840c89fb34a43e7449388f611b42f48d291b450a4613a8afe841f13ac21982bd00ce084410f84fd041e0e5c1488479046608b43178ca7237248044f985ef08161cbc30b848e8523084410f82bd19120a4443c8abb04520a1c8634291991219cc108821f00ce0af4275843309fa083c12481e309262f1c14882e913461f0a249d0091aaa12a425a920108da4232114c493198d083e05c80b7063e3edc0869159041e15dc4a981450451) (ReplayFast.packedGroup 6 0x23e433685911c1a23ec13e88f50b6a473213ec8ff0cd60b7c86388230e6a1b5413e90b891f323e442788ff05be1cf43758fc70cde2b8a47cc8f911fe0e6c480866722be1cf437587350d46065419588eb1c9623fc1cd8aeb12de1cbc0db88f501fa2e5a195c26306552c0607f8dd68b53064c2d48b5095fb06443328e431be92bde0348c9c95d723fc014864e95cf198c32e89d68117022c47a4ad983ae00a4397805f07362e64348866b13963532568c30b20a100ae1f1913c8033006401580f2959b28f47d844bf84e209cc0128b4086ef12fc0138376958f2f745af4ac3842a370418a4a498b66292255ac22d046607a418b4aa386362e3a550c96b03b6037c4b74a959c161ed46994a939ad21ed475945c99a7e38ac01e8171007e29fc03285c905ee1aec3c28693009e018405580b9016e1c340638c25035240dc2d04a8d86b60a842b9441b806a1e4202bc41b00ad2a2623f815a95070f143da40a9809202a22ddc4150b7529e623f862490f70e6c4178a3d10f529c631c8e708fcb198c3f2418b83160cb2536c3f307ee0dfa52ec87b0a022dfa527c51903f1272e1cd896f01ba076a476ca4f139623b2527ccd5188204ec77e47e58cce274a348c05f23fe2732319c2570fc9187e31991a2821f19b430f86911515015e02b810e947b19a4080494b853e252c0c34a1b89ce126a509c5b3125927ce4ca825713a9271e4e3845d13a127b6203837d081125be02f896e92930e6c4a449e9882e2c4230acaab0c29076e02f839b03b50aae30e901b0555239e4738a2c92d7017c4b5494980be00a44dc872f1291278e23f81588c3f18ec321861e935b0b34406486589aa219452949998c3625da2cfc5dd1bb2167a4c7c4ed06b1260626a894092fb18643394977994e0dfa4bacb691f6d25be7d9890092cb2594230845f120925ae4a489b892cf205c74d8db90502344a4b2c9d108ca23fa4b1ceb309823312275c61d09d618924aec4a919c5255e2d289b6929b273428089ce929701dc16b8b4108991f6e31a8428860304cc1804217842e3c82249c591182d034e069840a8603124c4e18570849b42a412683010fb525064a08db509a236da4a0c4cf099613246dc45f79e8636641418e8083f742247fa81fb0bee111a49fcc0114ba301a2acc5010ab124ee1138c0292730c6c18984790be236ea49bcdb11a160a04749470f8e1e248249ac293133d0fb61f68838876300941d88bb48b6f2c0c2db492384f6323a42ac02915262372429c1b7217d213601488dd06420d6a3c5cbd5185a0a1460c46f1992636fc69a45718f1615c21f6c84d10aa215c42983ed10b516f62de86f09233431c4db48cf87963aba453c01b0f821bc2452c1b303910316079913d0189228e02f8c56840304a410046378922337a305c6370c15228617c89ac891f197c247489389722e6a3b7c4910edd1f96010839b0fc9223e0be8b34911300745514743809e2a8204cc05d013101460d3805089370f2424d41a585d60692305c6431721116617e860a884f1d0c2138458868b0d144ea46f382ea05f4379487b8c9e273243cc64f131d1f163e2815890e703ac074802e818b0314214484f91fe24041da8838905f193c45a48258052091c46e481f90ae09944e6427f84fe34c2229c45318b235bc1458c6c8c6b18e431a480d826609c2403c669065637e437281671a550496092807c80c7013403147eb993a393c1eb8e488fb334047ab83d11e891eb60dc87ac8f971eb40e444db89b63bb23d2ce3906ba39623d1c14d028e13ca364c01723ad1a2e3648acd0d1514d64888919126a14d449141a380de068a34ecf0f0d3a37423c7c5ab01fa47e23c5c31d04e108ee0f2823a8eeb0a0473a45038a0632723b8c6b302a51dae0b889388227044c44940a39b26028c053835482c3058415c423b847609122e1c6630b851da646b8265105d1d7e62383cb165509060d481bb048229b23aac27d1b7e34c23a7c807085d1d060d7859681931c6c079870b01920aca052cf7502ba1012050c0a101491cfe40f8ab48e37005453c46f380fa1b3a36dc70b056504e609c8c608d932b347eb46c3951a3bba350c2fd05d6284a22cc93f08b224da348c5f10ae518f631e87a481a7034c4f6463d981e36cc13d8e948c6b1904324864d11a5034606882748c6328c45028a21141e2dac513460993c640b467d83cd19c90206494808110f917ee58685f5962e27a462745b98d92149a2bac0731019155630986a486a30d4421645418c9e2742291cafd19762b6466545178c9e215a27fc03715ed13ee0be8b6c89df0a346b444eb8be20c4a262c2811cbd129e2c68595098909e613c8ae71a9d0eee2b783ba83d707ac26244a389aa18d43c844958a461e42158c0590561124e099827486a7100480842b1975a0d4c57584f105610c062a380a704990bb618082ed119d123e02f8fdc890b1b9c3ae848488e3017c17c9024860b0c142388524890b017c290855488e318c43d1445394e23572226c13304ed1116356832b0cca290a213c33508be114a208c11d11bd10366708d81050239ca1ccce891a020a046d342498ba615a412442dd99c233dc1e38d0085b72a5477642d99b5634141408e8c859f222443d42b79b760aae5118740854731948ef8c04853b256c01742919b3a15946a942498bf62b12115c4950fd5)) (q (ReplayFast.packedGroup 6 0x1bdc15c81710baa2ccc1618935105e0a3414480fd159903ee0238597153213a410384cd063e2aa40e782f70d6e19e48a3850880db011c597820714aa07fc54c84cd0b2e0c741908aa9045a08cc0e782f722a61ae458e8ea3159d011e3a08321063a011c8a98a990b2e074402f8207099a0c7c15c85c102e217540368a6f15a62ea444c87b5153a04dc7c1916c80db2a642cb81d100be13a410384cd0a9a14243a8874d0d7a3a8c1778ac0808f165c0368a4b154a011c3a4874b037a2b4a023c59700da2a9411b80471532074402f84e9040e133418f832105721704284854b0aa208b445489830ec21a42036c047063e0ae42cb8a9909d2081c17786b70cf21ad47c881d1099a191c31f864d06421704284854b0aa208b442681db0d2232cc3b080fa808f2a642cb81d1035e076457c8a5b1562087c11b806d008e2d6a565c1af11e92b067de8ac094fb29f45a68acb16660a345544b4d96160a045544acf913244cc5ab4a9995322b3c0b8896916c52b3e5678bcb15322ab41418b4c95332b3c54c8baf17962b2c1408b4c975f2b3c1468a9897370f543da4a9d979e0a3454e4b99882a45ca2a9c553190912f625e871b02a2100a5cbccd719a60f1c3da48978f7a1fb209ec5d5112d04e609c813d0276310a09cc1391e092db61bf839523712c1e3ec83d707963d22550c39b15410c0e15a83031555126e1e28af30d1d11f6634834707de327c8de8c9b22760da45c6867b1942320c2748ca30342126c1bc8c9888ef46f42549134804f11f423b8862803b009c00e441f80e2107a22ec4d508b92b1e0d48b06849b134c7de40a7814e0932095c31d0255223e22f8b6c8ae319242b84889856a0192403c33d158d04be0978bc884030c44100460b8c8e182a220cd19088111160bf888e86e70054444426384c6201a120cfc708890326190824080330064064401d803a0dca3e2c0710f892e4e0d48bae8eab0ba43aa4b91803636ea5c0c5911b75278e0ce87bd0622278a5bec45102b52db60ca907496d701c45944b6984662e525afcc1307360084337861d0b1a0b024b9c97316be32041e58da496bf0f241eb8c7695b300a43c248ad80be022c4568ad88c6b18d43e0843296a706a4844915308911f0e3e184da96a3027431b4a7780b223d24b6c09d0f55108e212842309e20d5a381c233177e08b21b4c3691a0d141611287b486d32fac640836b19d2344c26983691a1a141453b845d19ea0da46898c81044a34441b58ce90f6a0d740af8ced082a0e1c8c145059a263204112836b19d200f468884d3015601940e58ca50f221ed48f9854d16bd0da65b48d13190208941b58ce9007a34442698b510a0a0da41c0839d01561c0c4b64865870e360a1b5cbeb06d62d4a381c54d19490dae6408d131102294c35a8f93044a3444267836a88bb01bc52987030a1a089444c845d10c9141626787091f261af43a984e30a0a3ef25b4c37b19e92d7e35c84651a392d465a88ced16be344c03281cb1902152c5b4826b17d52da6689850d16a70de467a4b5196a6344464084cf194a017c5b48beb19d20d9c35a8f9316a2344a5b4cbeb1a0e2d4c6408d11194a017c1b387b50d6e19e465b83c516a6344464084cf0a96322c27491490a112d4e6888b5319012d7e9028ce896a7074c6524b5186f233d41b5c50d00de2264432836b06fa11746864b41932a122c42e47678ece36ba0e1c6c90385271e0ad808a92d30fe41a648fd8ad627a23edc6cf0fb5002e0058968915b23f44e342ed85da22b21d8c3b10c82192428e8634914338ac1e38e408e7f0c74450873e966b455c0fe4b318e82254a526c05f149a309c1128e528e831d0447a4b2b87ee01a2594c37d1046443a062cb2907ee0d1c2549161085a00fc61580c496531b248ce43a7806e0e9a58fc3dd08692b7e7de806f15bd0f4678d8f2f07a2339a1e1c0cf078528fe09683c0853b069c0998a3f053a113251fc1a702660a9c51f802e883f107c7fc46c18d8215d22b8c639054215c207dc0fb03692c5e02183f7213107360e68e068303135402f818105dd073674c8b171b8a356c0e68b1f1cee0de474d8c331d0615344da4b1f962e37146ad81cd00be0bbc3da83c51d1e3a6c8a48b88962f381c74c8b170a9a3a6a58bce9b1c0e2c5c1bc8e830a1a356c74c81d304d630ca58bcd5b1c0e3a640e984cf00be39dc17b86b91d463ef41ae8e83164639ea58ac1d700c92c4609d8898961b294c13586b7093e45a248fc8d3131d093e3c091591775052e5a9891f029502c613280b1049d2bbe6368d5f079e3592481caef12052c1e3d487dc95df44dc622442f857a10ba575d01d2301241631c8ff292070c44544442f885e06b2480c5890581125626a849491ff17c485148fb91ba2002126c24d0c4d23e6563833e90b3385c60d88591c1523d60ec806491db2ca45ba48eb950a187244cc03515de106a440c1cb00c9213e56d908116c920e6068880090471ef40324819807e476a36ac15b11da022a32ec26515f91786014911911b90cae0d78597034e352213ec2650ab2093a045c89911fe022c907890484c3197440c81672099022e47f808b11d609f41cd8261107109f604588eb11fe065448086671ae61cf4375832a811709f448188ff0cd6065416f864f218e1cd444088fb01162bac2df88f70bc2213c52c896e84fb) (ReplayFast.packedGroup 6 0x74c3da432b83961172103c20700be26243a989e7216e32b4484431f890a1ec2114c1910e6a1cdc3518f8b2179081e32789e681ef235406e8928813f01941cd88bf040e027c1b9805f129226e40dd81b7133608a40d7805f116200a407b89bb0656172c2e687e684530dcc18f822886e70dcc04e8b1500b62704897834d0f090dce897809d165a0e5c540409f840e22fc14b809e8453017c48c409f813e08a404e837300ba2c5405c89490caa255c10a83a386263704400437387362464863805f125223545168e110cd210d421689ab23322812114c22906e60e8c397877f06290e8e04f8b150f7a067404e8187033a02743598ae908a2287485789b686e7027411dc19d0f7a1dc2114c19d013a049c11486b31f0908a60ce809d0d660c3c11481ef14be0dec1b94229833a0274359823b045201740dc85a10e7e04cc0518afe84770df452f4229833a0274122894904520b3435988008453027412281ef0e5e190c093819d04520b8a04fc9a704120ba404f823b063f0be417e89bc8477067404e8b45045304cc2d0420985f60be40454207936222fc04e82970412081c0dc8229033a1ef402e8b15030e08ec2ee87e3085a0c7439f423b962a44bc23786cf014610b44744229917e081c1048b1505c20c7c6d491610bb9081e10488bf052e08a404e824503c61cbc2a286430ede081c5c8895e840f0274122872f040e42fc11d872f0a8a360c04e8649085a02e43fd420788b6081c1194229917e027412281e30e5e192411d8297033a1ef4359818700ba28ac3f686cf13c6114485787fd0c61082645f809d052e08240ce84cd0f7a1acc11487ed08a242bc1d181af1091082645f87cd041121264f588d48f9b06dc15c8991036e0ae4034809d0f5610d46618d6710920a342b68ede84130a5c45f872f0c9208ec2a290bf086a01746c187cd218e23544948a2f041228821d1c09d0e5e0e8c1224a2b80b6017453949eb940a447451749e98dd21ce416f48bf87361d4c4f3864f195a25ac85b89088f3710d47084753917e27ac87186e90e720b7c4f346d585e6305224ac2150da90a4616c8527092a1d4c63c8d950522369c3cd8d9c938734fc7268c251c92117471d49ad80523e5c46e4637837618da155c0211efa0aaa38bc71703b1204e21c8bde847b08f44098369131f0a040e648138506204a4c1c4d509a235ba3eccb070fb20da41e48cf68607117463641cf97a62f440e78be6808f011c18148fd808e23f2360c0470d810f0e02383c292eb011c5b3429d808e0a723d1c0470f4515d60238574923f011c48f410f808e043a4a9c0471519252e023898e926b011c4a54301808e0c0246cc0471359234e02389e88c2b011c30a48a9808e2aca27ec04709f92036023880c8ee3011c3b84555808e15521ddc047077509260238248889b011c2264897808e29a2099c047026521360238d28830b011c0c24239808e08e2289c0470a25211e0238d028ff7011c5d847f9808e254a3d6c04711a50c660238318800f011c0034109808e04223c6c04715911e1e0238ac48ec7011c5554743808e1d0a3a8c0470ff10e8602383a089db011c2764741808e1e32352c0470d4915ce02385728e77011c39d40b5808e02d2359c0470d651a1e02386868ad3011c2b44685808e1a1232ac0470ca9192e023864a8c8b011c32240cf808e033a279c04709e5139602384e48753011c1d4473f808e1e1a063c047018d0d6e023835a830f011c0c3442784ca169219ac427169e0cd45158463144d08de1ea82368adf011c4e1856e8b07160c1b446b79172140445b46af87ea41ba33cc2f303011946023857503f919360c880b28c6f3afc31b464786da189a31fc193211d187e3d4900e8b2f41e428445518ec6140430f431d802a009418e423b802a08ea266c047092201743de82b912a611bc38543a38736151c190c9b303b10c7e2c7858912d908a604e8491215606dc11481e50b4108ee012823a863b1eb43e942c3885625d212fc50115d503be10a80ef138d046602381190496097a103c61b0636078c5d541d18f2a44620c0ccd918de0604666820719b60de41be8bdb19a2335c22e81cb039e018c643418198de324c66c818119b6017c2a681d306ba0bdc66786b909ea2194751824d19a106066438cdb1926017c66c81d10a9a0d746678c6f030233441c88cd5070e21941bd91830b762e5a11bc3d306d1081e1198cd918de324c02f8207199a336c0e987b505ee0f145c4914919a9081e1cd8c9300be08dc1be89cd19ae056c103808b19aa11841fa89b8846f324c8e48cda840f0da466d8cd70c4a3bd20dec0430745060e0c88dcd1bad05fe63f8c690a9a31f20bcc4d5099e395a0b8c1ff00db1fec4a340478b2e06bc03281d900da011c3288183063e0ae488c8f7d073a03ee1bc839280db05e402380fb02e20fbc1fb87ed07ea18fc323861d22a205fc598806500da19443268681115903ee03281bd008e0d1c256912f02fe191c18e81830c7e0c7c10380fb0c3a09cc423873e840f06f40238347096212ac8978647063a194431f864d064208cc116837d03fa236438d8896837b011c1a384ab064201b454b831d11ba3eb482840fb86fa011a036ca7d15522ab45858047226e0a0c59940478b2e2b2c03680470b2e2a64103831f155200f40e78a550d5e138c07d86bb0a96))) (q (q (ReplayFast.packedGroup 6 0x7c4a58f8f0eca02969198cea811b029c2b680d5011a167415c81ac811b15b406a8275003e2b8416680a70c36185c30981ab0b2a029404682b911ea187c45240d581aa048415482a111e9035606a80a70c2e184c2b681ab036602340a2859d0f7607143428ad8828b0234053856d028a186c2ca83bf01e209042b68277004a090a120c30d059a00a415f83bf1c92228438041c5814e0c345828bf28367035405386170ada184c0d98241038a0c3415e80291c2107163248277003e03340e28b82848315b40d581270f6610ba0d9c56d028a06cc14f87f88367029c54d80971c2103562df8121014e2c0c7d487810c3615b406a81b307820e442ad41b3814e15b430b8613160613b42df8121035616543dd8d82828310cc5c0842c814f184c30b82730482185c30d80a7073609cc309856d035609b43dd87a904fa2e042ea842d056205045d682c303663f342ad427d886610d43ce84ed1b05090633f824084e715b40a280a71f2a1fe2053c0a704db16542c78434814f023430d837f0c2e184c2b681ab014e0a8c13682730cfd09b60d5856d0c26185c30d808d06fe029c151826d04e71e541ce426d8482029e2b686c904e902362b6808d04e6029c09082a90c2e184c4a988f4814f029c1b842119ace3b6476e8c3908ba3b12053c56d09ba185c0d582c0811b02342b684dd03561e542e3408d8422005c26e8f8f06e215b40a2861b04220354078826d061a0b3426e86170c260ba401381ab0b220fd400f801706f20e7428e83b1123e029c1c988dd128e02341f68b7f04fa3ec21b8c56d09ba06ac23f421186e215b426e81ab042211fe3dd839c842315b413a82cd09ba06ac10843718ada09d416684dd03561e54108c12106f208420e2c1b303890a8e3dd836f15a90a5e1cd80210f29049e11a82970f51009e013806481e7076402688a480b338146a282811945009e02c80f3004e0a8c2c88126848310cc2df8120824f3dec10a8a1d08662c24090c6170c260d6a02cc12702420a8c079859100b20a5485b82410dd21ce416f8b7f0ab22732093d0b70242016402f82a301e61644448866511ba11fc013857b061e431c16f82e905d61cd4842876d12aa1c9c4d488b71342026c09390ad01b218dc0aa430f80be207a090c0270b8d03ce01385c708fe009c85b82a30af60164079812106e2129c174830f0c2e0d6c2d184b70f36254c0eb874f124112de14a91391121129e0798a8886e30dc4151412181e611fc151812106e3184c0ad412188fe19b447f82a3004e0d6c3c3867f0b6216cc0ec804d039242dc02c9129096d03ce02c8818804f0a8c02c802101e6150c29f84a7004e1c6c23f8121164244dc1214027854603cc85b80290bee009c090861b055504861518059004215ac3dd8547216e009c5a2812109ba0dc48348242804f009c8ad87808bef03cc2fb853f0a8e42dc3aa920915111d56151856d00b2422c36482768bef0a8c02c802101e6150c29f84a70a8e42dc09b8b4502421d7c01485f70ea91d7e38b85f7805217da079c0f3216e00a402c85fd026e0764026847f22b62e745788895128e382c70b8ddd183625ec427475592f22162079c47f05460164079859516be0e72079c0590d920a8c23f90b70eaa456c014864901e646d4574875f1a32267415c85d50f091d7e83782a28eab11fc8ad90b700520a8c00b91b5007e17de1a6892085571bc43aa892318d10a8e622847f055617dc15180591446171c46e8b8c85570aac312814d028e0164010875f0d921d023afc3710ebe15d2155c05905560e722fbc47f0bee1dbe6098ece8bef42dc23f805914f20c3c1ce8fc319723fd47be837e896f32e41ce43118cda23aa151c4b714f20c44151876f00ca11fc51185f70c6f05bc5e6824a8bef05545e691ac896f29e415182b900b20aac18888dd061e0ba43b788010f020a8414f84b708fe1fac2038f7b12ad12de151876f00b210d425b85eb9efa203a155c77f0b8d0a8e03280590f26173c2f58637054611fc33680210fda0aaa151c77f00ca0ad433687b1095a09cc53c82e9098e18dc5c385eb12061e4c2e7876f039601640848801026e181c3e98ff500be3ec42a682a3102e17dc44c8db88fa70ce44d646378efe01642f5890300ca19b43d882b50ede44642b988fa8bd731143c985cf0cda1ec403280590042467c3e985e100521d8c1d485eb0bda18da3f6c1bb11511f4e33687b100ca0ad402c87d30d9209c23e9c76f10011ec62f892268f2724b423f901a8edf29e402c87a321a11d7e02590d088431d7c4218c4680b311fc3c989030f6202dc032805b00ba1e4c48187fd05d2067441187f50ea21dbc06c87df0c8a03e480d8a23233a0e5c02c81d70fa61fb202cc0f901b2019402d88f500b2108439d8a9b054e1f3451d47ed9ef61f343f647fd833a01c423f87fc8f2711fc0ce879300e21ff641181588f9b017c1cd8acd03b51e4e3c9831100520c3c174839b06fe3fd480790c70d211e4e3c9819d00ca016c5b88147016e0c440c380f90f9a1fb617480d910f51f8640e85911b511f36032805b033a2dc4187831106fe3fd44a3479388fe1fb43c988230f6306a43b8c9470c6718cc32787e08c670a5c02f86328edf44dc40d912e8847108c1aa47538ce2163c1cd8021120118c61f08b988a8b220452944858736027c11a88e686e7) (ReplayFast.packedGroup 6 0x37e1cd805f01be03f408b80dd0d460a6c39a82df139d0276014872f162a0274081851d0262017c1cd894d0fca1d82098c05f02623b9a081c09d0a3a0e6c06fc05f117216ac35b89ef1169027603280290e5e06ec807809d14b20e6c248823500be037c45d88b70cb622d416b810303e601ec3e78b150bba0934215819d22521a22081c51d01be017c16b82ed116616b408188b503360e6c45b841306960e5c45742ed80ca124408385a085af017c06f88b5117608d404f845f00ca1474014900f013a1cbc2488b15208e1cd438e80b9072e0dc44579057116616cc3fd81ef05da42ba06fc0290e5e2c5403280df0a3a06ec807809d14b2124405c824d0b760b5c10f424d8d8207cc215824c85af017c06c81c505ae10ac2fbc37111d10b5e07e82d722522aec143888485af0e6c4a740df813a0b5c06f45bb818e168206fc235013e147407e806500521cbc0dc839b00be017458a80df0116067424482e9110a3ec206fc0df043d1476014806514b21cbc58a805f115614744cf434588f60d1a17ac05f06890b262f3826905ea0b222cbc11b219515167d2903e87fb375440043fb81b2114409d89c680e31514038838987f6100489d824080e301c42a283fd07ee01940e582151aea3bfc7808f031c3a310477e854d140d0cae88c839c81d70df42c1407180e20df4120407187120cac2a283ef00e22bc47be804b073a304c888880f01de1d8a038c54507de0e24032805b01d618941ef804100e20de411984490b2d16c638b80668713151410883f703890cae195804106f20e5c07d806086570e241be83970b6215141fb8efd00ce3c046208ef7065635d22d8c37d01df08cc01480ee8b2f22b40774583846603ba2a9c4d516190cee464833a8a8f085491945458a8a06041be815b042a08cc919454580d201c4594804123b50a8e03887bd221d088e111893a81f7013c15140a1814203ea01ec03d0e21150e9198069043d14b65ca8b8a826304c41f1c435042104c6032917900b601741cd82110a5a06741cb87f708f61ef411d887301b20fdc1f180b70ff20ba45368131000e03e48dc8b2d0f9a00a47cb452d81162e5418d8e091d4a15344e6872113a9147603291790cd602ec832808b01f21ef43fc443d87361a440ed866b22be1d8439e9131134908ee3de80b70f3e08ea126c7cf0bb90846126806503960842126c8f51ace3ac476d8edd1c22017c21e87e706ba0bdc75d86b916463a8c1268ec480c73844031843d06e214b2031cd6700c63ac476e8e1103fe10f417b86b91d4623d476d852d11e21472031c2110396018c4cb452d842223a228ecb231d8913be277825711ad13be04f87688983258c26088ce89c7191c1ce44d18a9a361a25bcb7302b5129e332865f148d1256612913b185a200c5f88b17051a2f52211c6bd154d05ce0b98a52871f0e3c211447f9aae20cc2ff858287af175c33942d186b60b4434341b383663d4c1eb8cfc86ab33241aa8eea88cb0a1c1448368885f06743fa421186fa0de410843c983a6133c2cb43bf80be20aa181c4d5044a22620e2c21f085e0c0c1be8757225e0f141bc8a1d077e00e40e28c3d1d963b5477180bf07910716217830300821abc61c842f06060df43ab912f078a0de41df84d5143a087c0e28e0f144a3b0c6928898838b10bc181837d0eae44bc1e28379077e087c50e8287050200cc26a80410d5e02fc232847f038a3984750849500022b6c0558ded0d922eca24ac6930d76151223fce131d8e22640e98ee088cb087c09d8ed8877f0efc6b2442f8af628741bc8303043e0d541be8303043e13bc50f860309a23e643ac8693051a2fd409d8033224d0fb601983c9827607121dfc21f017e28746b48bf510e2358c01981c486ab0a346b643039dd6087c1be8ee5130635bc70c830303a63ba2181c3791d9a30fc588805f1c31087e1aa821f06fa32ea10fcbd906063244663821f06ba32f21aacc9100be331c1df8cbb06ba330c65e835506fd0efe6368c91198e074c5ec8cc5199211741bc8cbe86ab31b41aa8b230aa61ed21aacb2306a90c0e0e58303197600dc6648cc718da0894271835d0d7232f475181d9164632444788cbe86ab3464027837b070e219466283550b760f1c660430399920de41be8cbf198a01940e58302824304840e3422b84563e0c31e43b18a5a431a10dc7cf043509fe144827e872745dc0ec439182a217ea075c19d02b603ac3e2438b8b8e1cc45af4325806e134c35d86b90d261bdc75183250e2211945b24371872e29da19ac621012d0b5e034819d0d650b0620b842c857b065c89c42a9866a3cca151c04907250a861cd881484fb36ac3da8f2284f331e41ec8dac84e70c5c600831a84db005c32942439f5209e2120c233092908de11b87b4838b11ac346912683670f241e5836881db00fc86887a301d906b61c580a88357287454a416b84ca29020a2c1ab0ff202dc05c80870899035606e82fb0301029e053816b02da1fe2053c56d002e029c1d7844d053e17c40c382d705ca0192053c17d02ee1fe2046c935075d005e046858f0c2e184c00b867f028a029c3b280a70c3602342c786170c26005c33f8145004e2e0406a41458ada0b345d98025158d0356116802924662bda00bc08d0b1e009c30d86131702029c2b686171eea3e54570827502ba345c18682cd002e)) (q (ReplayFast.packedGroup 6 0x396c10c83670d761a4c1bc91271e8512a61be8f62894f013c79b849186ba3d92241c2190f69007e7ae804f1e6e007c7b2835d233a3cba23bca031e85111e26a891c888b0ad4219443b8866084208bc117116d0ec685d90e6822f045c4e6920f08890d860b386968413218c1b04117939a08248cd40a3939a10ec22389b9022e022c22b89c908ee037c051825b076111de21d81170116115c4e4845111ba076c8cd82e90efa3ee208bc451004e275422a89c90252045c46e8fd1221d028e05184e2888f118422f8445011510ee857843b1781111601389d4887742bc013820888272adc10343ef85821fe21e3cbd5185a0f6460f43bf870e0dfa1d9cbb92295088e11187ee84ff09fc734410383b6040a179c2f30b2d0c960ed83be8427084c19241ad816e06b200ec4910c3d005600a801c848f201c12343ab8cd2129a1c2c19311e50bb61f082ec83b7037c0ed421d873608721b8c8ad00c90a7614e80d0856f406c15b416d82da11121b5c60112710d2e19e88f88657192430a42638326098a18ec07512e90c4e06f89ca861f017c90542ed82fa23f216fc1a909f90b5e16b8d0919ca0f1c67d42d799f20f547a542c58c1e155a0c1c80502ce060a048c0911be90b0e18a802706250af610f82871d4d0a6e2728702851f05f459f424d9a5e12ec603417f84ca28b20b8c265146d04d64b0823281f719b4309858f114d03be02f89f281d7045c46e40a185d22da204ec069033a02d2001c807048e0df40188807048e000c00280a10b620de41a384b122762a1425584a917221f8c47a8397017202dc032805b06ae1fd48b0842d157e0b0c3fd81c9063a027418d80ea8143201c12380052276000c018842b07be2a140a080a1088e0194077839b11ea02e402d81a70fea073c116834b016e02e447a813315ea2cc4153831881df44ec3f1832b072e03ec57840a1900e0de41234003800600161268bbc800703bc0188807048e00147d680211efa292421d8807048e00147d6803100c21b242eb85d505ae000c16f80a109e628e409a8777062d0286002819f0007201c12385d5000a0b5c07780311efa018444088890b8205fc403824701de00c40028fad00423df4524842d0cf6000c36380a1217e14fc1a08ad102e2178423e80e1105d05fe403824705ae13cc38382ed06d60c3c01a817f05360af414782c512e631ec4a0856109ce120c1de4005900e091c018806500b60df405c8005004e1fd43c484b6800b201c12385d506fa0b5c05b80b90bae03bc001888905be08b446c8005062e42241a5c2ed100e091c1b5834b006a0c3a1a5c17f001631ea002c0b9016e201c12385d506fa0b5c44485d705be08b446c85cf0cf603bc002861d14460c3428c872f108e454c328802500ae0bb41b5830f006a0a6c15e828f058a31ec50d8c74861f2f441418bd685db00e4019868285bf13ac18d42d78c4a056c0aec233039d03be032815d100e091c1ef91bd095a11dc001803105ae1b241e085d50bae20441be80a106f20e74316864301dd0b5e403824702ba46f425884ad07be00c402d80b9016e086e06788d3147e061a0aec88902ba201c12387570bd1073e5ca831b00e10286364801b804202841ce4003900e091c1cd80211126446429b8003039e116c00d8a64839f190c338839b0baa46f41ef86c9095a0f041be881106f2156c077c0ef20960c5a001d1190a7a0e6c444821b00060b5c7d68033039e2fc216bc53d073631a47d681cf927e00a2001c21b100e091c88c853b0c92222444985110ce20e6c2a580030b8200e401a8bd3039e2f845f384e9099e14243a487130d9209d413888510abe12b42ec8347078a0fbc1d98fad07562f9457288128437201c12391190a6e224c1cd80210ce200c416b8039006a2f5c16f845b09ba086a16fc5d505060daa16bc807048e446416b85370a7a0e6c3388c6915e23eb4571870304661e5c0cf8317147213ca16bc03317fe175434142c5980a00cc63f42bd98ee00cc5fe429b98fa00cc601428f97f600cc639424d8072244a10dc21b1f1d091e5ee8bf9006631c2031c43300c508a62b783c0843b14f429d8d8c836f08a48834191a41e091c0a985810cb206dc02f885703221e3c283899f137e16fc086920b00ca006410e42478736017c123920f1399091e0a985010705054e0db85fd02a607ce02f89d3112202748db41b7a41e17f4032805f21c61b94351815710ae482c5808b79137e26ac4cf415787360274348415380be0e6c42d85fd139e2b9c098d1c1220d006600c805f139e431c09882fd13ad006608b80df00ca00a402f82b9036e0b14123817d026200644e88857116a160417e90e30dca1b440ab826723520a3c0a980dd0115055e15985a30579054e02f8019116a019415c813113a2438c37187470dca1db417e8117058a3dc42288e5c8033037c14a81530032480c3b9401980be054c390808b0052019415c81b7048e04c406f8295022e0b140be81f3235200640ab8451243107ce15985a30709006603282c5036e124402f87c90a8a170c2d1803f0031054e3318065057204c408b82c500be22ec8cd82e9172a017c45d816f02ee054c06c809a82632e1c08bc0df00be045c17d82fd0116009c17a411781be431c187410380be445445b40df813a009c014872f162a0edc02f808b0a3a06bc06f87e10a85) (ReplayFast.packedGroup 6 0xe5c336839b0f1a029c30d82152466060447b8ceb083e1a941a68320814f0e5c032805d000a1644837866d004e0dfc31180170586029c0d487f10a3603ea053c7b704ba0ddc04340a58f5626641194005814a044458a8065014e0ae45dc81570c2e184c0ae87890c3608b42c6859516a20c348a981ff016e02e401383a10bfa25dc2198757000a072c490870f012e0a442858ad482bb2ee40ab82e9016e02e401383a1073610cc7bd870f1f61055e05b80b9004e0e8423c84330481044605285950b1a02dc05c80270742019423c81110f5607144bb41399836384c09d8858822302941e28065016e02e401383a10396071410f83130355029601380a504660e5c01380a50f12425c032805d20de016c05b80b90c360dfc4138977045a11bc8dc802f019e3622052c95d00ca017483780b701720e8402d8397086a0d5c7bd84350149036e1cd87d0800f0e5c032805b016e02e41ab80db000d03861cd805f01be028c4b781f301de055c231850102723422066c11100ca017426e8f8f06fa44dc06680e105be08b425b81ce81c3019402e84dd072e3e3c0668389162a0de41be913700b602e41cd86530b320ae433984c30ace1b6c4ce84fb0a261fd40f28aec819b03341be806500ba016c8bc80e0819b019402e805b06fa02e489b91790fea05743ab8379089244ec066411180ca01743ab837906fa44ec89b805b097211240888233019b019402e805b01721fd41bc80b707360c5c043895b0ff200bc066811f8e1e002c1cc411186fa019402e805b0972038605c91370fea073a06dc397230613c40ba80db22761d5c21240db89e20e5c8c18175097201943de804f00ba04b406d84b3104e0dfa06dc48107ca0fc4212405581c2044c013816b00aa20cc44586651e9901561e2811f01b6044402a815e823f0384089802702d6169c445411181c6175410f405581c2044c013816b01c6015444584610b4e31ec89d836914460c443128283008e32c2070cc111115036e445839f0bfe355c41680e10226009c38a816b1aae11848198d57004e05ac23088dd01b60e7c2ff882d0e6a1ccc38c86a907b61b542bd849108fe03f62f8830d1515038622f85852086223a06dc03f227902ce19881a28163038c2f240ad8b12049c1d4409598d21ed464a40918982087a047cb532371020605f83ec80ff3ffc04f40118022009c03f401191aa02040088a31141e21f40bf815901b20ca437086d904c625c40478165012602541648207142e214c502408f86521ba434c81970165020643e817f0022283c51883290dc21b643748699176e01fc0cb8159011e0c540ff808101220a1488581650165024604080e106521b8c3a386e10db21ba434c86e50d8a179c09b8669032e1164306851f08a22ba4048910b058e3f1408f84670e4a1cb43a5869503be0224056409184ce09a41408a050b6a02444c2408186521b8436c86e50da21b143518197043e02c45288081140902c610f80db016203e43d040dba216058c08840b184ce09a41418a050b6a024615a82b312e206bc0ea408f86521b8c3a386e10db2179c0c0808f22f6289c23a815a811f19a45be860c80ff056443e8011141e24a403f8a0511aa01a406e821f01030ad4131897080ff03f446a401182b221f40bf8011040e024c3348df48023056443e817f033a26dc46a887d032e0be480b86e70eba1b8c3a386e90d321b9435186691012202c32680910162059c047808100fe044401380db14620044182831f0a4a132c2be84f90a5e1ac20ced0a7073905660ac818d91ae04a443f80271466197c87186e90e72441c51641438332457c1b091ca8253235c0948a29031a28cc516866b004e24ac22b8142831b235c17e919b145904a60948159925632b4516412982b204a423a8201221e0c2c35091dc82b3077401381dd033a0634094847502b2045c46b81931466123c18a86e90dbe11d404f862d0ab628641b2907a83bb045c49582ff013e08d44b585a51459063604f823512d6045c514818d12560bfc5168457204906365148117031a28447fd8a33145a1154238418d813e077451640ad812602b207ec11b031a0bec07e826905320c9c314862b0dba0bca25dc30f064b017c192920f16810a8e02d805d104602dc151842f0c8a0262137c69103b6199c1374387870e076a258c04f129512ae47b85f1172912a63368ffc82ab11ec0aa8add1345129e1168824843b08742b9416b82d62102248cf6f13ba095443b4387832203ba137c31301350876138821d101907f625d826f03f903b636480ec843715340d9c05f0145007e6dc8447070e0de41c38f5d06fa3d8c632801f00ca3d0c10d90d107ee02dc0d9421b8396129a0d9cf43070e01041be8f6304363d4c21c8c65003e12ac03281cb068e12c422481b3026e12420d9c65506d206cc09d892684373d7400f8387095601048de83df095a12c4254821a895702e457844a998ca0e1c1be8f63003e01940e580b721a2129e1b4813b0923086444c4477830e033c51f438791023cbc00f838721a20da4632868b04320bdc35d86f708ee3cdc2488f2e88ef3d745ba8a75078a2bcc7a9438798ca3cbc00f8f5d01563d9403280b70172017472d821906ce1aec349835d1e6e11dc4328387096612e4413800688ef11dc632401f803e0da463284a71e5e12a409d80391eca)))) (q (q (q (ReplayFast.packedGroup 6 0x6a4002806500b601740e580b701720e6c00e806b005e16ec0998025022e02843da80a6804b017c3c5401d802a02e405b806500ba0e5c0e5801d004a2a043a18f7a804b0e6c0558079022d007603281cb003a017c5ae401d873602ac59d87b5025e312c10d8c4c802b02e405b806500ba016c0028007002a0074035807700a208cc01281ff000a1a2c03281cb073602ac09b847b02a2023c8f980cd031a0e9c09784d11b09033600282cf07de03d2047c00500ca072c047839107de3142047c39b0156063403cc0a10f6a01e4097402586f602dc4ad802500d607fc002868b072e01940e580b9073602ac1d08247156a11e423986190452061404780850bf604a405087b5163102866018c050a9a2fc2047c2470d2a1a4c37c86bb0f220b3c1a587c680a308cc0d4801d03da3464032800509be0e5c8c180b9016e017402d8007004a0dec4ad80150e8615d420e80510f5a0d5c25a8105048603e41cd8619062e12f423d8fff1002056403fc4ef19661212028c39723063ea40028cff0572084200ec015026a02e405b81a900ca017402d802f019e00541cb801d0c7201443a18bb52305014605c80b70352019402e805b005e04cc2dd800515fd007605c80b700ca017402d8005035200bc09985bb072e1e3457f401580ca001426f83970352016c02e80b7017208d40f381e512da00bc2dd8133019e0ee453880150af2192431a876b00fd005600280b70c82190c1258b150bb6018a003c39703520dfc050807b237217cc22181fb16a6137c4b6400580ca016c02e80b70172001406680070b36071c6ea8015003a069c047839706fe028403d91b9104e110c091805105c207ea050c39706fe01ec8dc802f019e112a047c005019a007458a80070b360f1403281cb045a0e6c0d5808d81be0e1a00ec015000a001c2cd83c51baa071c066806500b601740e580b701720e6c05588f5057200741168947048a045c1cb837f0ce618cc6c188270a261e743fc83c3086603e4202827d0e1a03642a781db23961a4200ec007002a00142cd80cd00ca016c02e80b9035200743fa8b2510e5007647a8015000e001405b80b90742028400e831b011a0384378401d816e02e41d081a911ea001c15c80051baa019402d805d04662ad41708273005e2e4c06780d6802b023c00280070b3611ec00a806500ba23d415c831b062e2ad43c4801c811f0014003859b08f600540e3806500ba02dc05c81a706360c5c55a82e1010e014200ec0870e161fe200ac06500ba0014003859b07fe02e402d848907e202840028007038e0e5c6c180cd09b5001e002806500ba02dc05c80150ba2172c2ea9179003a254405a8a67011e10b4003823b1b4611047e08569089a0aba003c015011e0074216800514ce019402e80b7017202d44a885d522f2172c2e8805b07360e5c00387fb004a04445d98fb703b226cc0e486a50ad21f2c0f7810a811f0014066837f011e019402e80b70172007405a80150baa45e402d842f000a25442e5886501de0c5c04387f905da42241cb91b9045903be03280b7017208bc03d87fb0859023e032805d016e02e400e80b5002a17548bc805b085e172c00280cd06362e54003837f030210b4919820d0ff5007603280150baa45e42e585d10b820014066805b00ba0e6c21583f107c20fe4217839706fe08e43e7801d06d607644a28583037606fc52b815301dd007600280cd002a0fc41bf839707c2019402d805d016e008c047822c802b019402e80b70172007405a800512a200540d480cd00b6072c0558139056a1aac2d0806b0aea04348b9835918a21e1402f8107152205cc07a4139800a00745338951002a0194066805b03960e6c05583971b0631443c2805f112a03d48f981370272028426d831b05aa0b840e485490f0e23d209cc3170f85007600e8005019a17da00ec0150352019402d805d162a0ad4107801d046604e4185915306a61fda09cc005019a019400a8b15056a083c00e823303fe0b7c44a85d3078a17040e580b701720e8418b800305aa13b413e878501ea1e443da8b891e41007605b80b9075e00143f8835302aa0dac10a843d0555005600a87890ee100560328005019a02dc00e8951072e360c3c2805f002a2c5415a822d048a10f200ac005003a25441cb8d8314ce019402e80b7017202d4066805b11923e5c09c86ab0b42044400a842f055104e6002806512a2016c0e488f482230dec00a81251b45041e04f839b02b200144a880cd072e360c12b8784803b08b400e40a7983e01e6625854d1899007603280a7020e16842d9811100f21fe408685930b16007400281cb0156251c21e870c825f38c469b8173183d04460328005019a0174379842507ca0dfa053c06500b602dc05c80a70f7a044403e8122822301943de87f900b6017405b80b9168e04443e7812f0e761fda097c2b5037e0cea088c37500ca1ef402d80b90245029e2c5859300ca001402d805d016e02e405382b50d5616d44648fed0b42044418b8601010e04bc4ad87f9053a2d1c27b8b7a822302dc05c83a1000a019411782e5172a11345f140a7816e02e41d08005075e08b4050831b16dd02962108139095d0016032805d000a164483785890b1e02dc05c80270742029405384ab0c26151c0c040a7817202dc032805d00b6009c1d080050b22163c2c4906f014a) (ReplayFast.packedGroup 6 0x17405b80b9167a19b4017805109020dec005812d02660262028c42d0002019402d805d016e02e43de873f06f601f2017c007000a177459e866d085a01948bc805b00ba02dc05c87f50016015c0af8051005d015e20b857708ed00be0178aa280a308cc1cd806500ba016c8bc80b90fea04a400380050bba2cf43368001016e2a1418b8087025600943fc805701f201fc052402580ca45e40028a850002021c17387f9054e23d2005c0050479001e03b800b000e0004002839b11c2238c28082111dd2385421a858101b62394917900e8017002c00383970736064c031802500ee01e431f86a30dca01443bc838514850146000805080f3282450586690176140448b8383004e283203bc00b0002431c028c2e9045d0096158806500b62c0c7db810d03620512005c39b0016017c05180df072e01447f5802480a3017c4c340258736002c06f869100be028c33381db032a126439a86fd06c6001c00080ab031e095c4c9809b04be30ec6f883d9031500760008065016e02e4043812b0131002e1cd8001000e081452e8e14800f0004002806503960e6c055822d128e045c005868b002a20bc5bf80070a02062461491f31a8500560008065000a08b44a386330736045c05b8b15048a016c02e81db0d22199c659809b01f203643fc87bd010e04b455083710c5e11e4069400b8002019411689470c660e6c08b80b7162a09141be837905460edc13780078d5a15645bf40018352019405b80b90736001c02f800b019e16842ba80f90002037c05186911966076a000c1a90002002c00e8065017202dc06785a106f2256c2ba801501961e0400285e8803b0df4032805b00ba02e43ef87f48017002c10880b70172019402e805b035200041be801d0fea1ef435980d916d60ba458a800b000e0cf403b8025041e0d241af86ff0d4e0454028407780ca06a400e87bd0ff203e402e805b017200041be87f501b22dac1748027000e02dc1cd8673057201dc01480df03ed01de01380650736133486383ab0202036a028d0c701b5007658a8065000a002c000837d00ba06a402d8007016e02e41cd801d203624b41d082b90fb227b4539815909de12142ba86670fad0076032800b00020df41bc805d0352016c22480b701720e6c03b8233074209cc08f400b80020df41bc806500ba06a402d8449000e017c1cb8005016e02e41cd8079003a0d04536842f00a22c5403b8233010a0f5c04185c10856173c00182b502f60b8446c86810a9213844b38a9f0c0e15341e4800b0a6a234406e8c7a810702e405b806500ba0e5c03c808300a1021615b808390ea0ae203bcb15000e017c000837d000a02dc05c839b01be028c34881db06e2199c832862501f20462028c00106f2007453681c4803b02e405b806500ba0e5c03c800700020df47c784ad085a456403284350b82017c002805d016e02e41cd80b501a2000c4b38a9f0c0e139c2a68129079225ca003c001072e0014032805d016e02e400e800700f201447c784ad169202d441c4051800202e405b806500ba0e5c0038079000a0de41be81a900b60d04536842f08fa160c2d781330c1609cc166824f028100967da82b50e750076032800106f20df40d481cb016e02e406785a10aea270c00ac3df0581001e000837906fa01940e589c280030014032805b00ba072c05b80b90156001c1bd801d00020054713806f114604ba00ac001002a0e6c02f80a3042e00541cd805f0146037c00080b9016e019402e8005072e01e401283c5085a458402884290d22076c07c866723960364304821b07a1009600a8025005f037c1cd896a804b02e405b806500ba016c002800706f60054317839b0119000600e8015017202dc032805d00b6001434581a9015600dc012805f01be01dc041833f0df21a54042800100d604dc01781f5149e04cc04382e30ff21b3c216836b0865020e05c80b700ca01741cb807700f200541cd802500be028c06f8005078a10b48b0805108521a440ed80f90cce472c06c83d90c12086c00f4077802a0e6c012805f0146007401b80b9016e019402e805b000a1a2c0e580ab00ee020c03580850d261aec17b91e0810706a401785bb019e3ffa03bc0df00be00dc0d4839b01560cfc37c8695010a01ac017889712d5009600e802500ee01940e58e4d0a0a34fa03bc0b9016e019402e839700ee01e6540874280ef02e405b806500ba016c002800700ee0f7423d801500f223bc8ac844506d62e3a03cc0b9016e019402e805b000a001c03b83f308f60dec317801500f20ae42964079835210ac360802f02662e541b5816880ef007401b80050d16009419f86f50e8a1be434a80b9016e019402e805b000e11441cb81a9073602ac04f8159086a10b48b08051046a17043a187fb22b201ac0428083026e0edc3d280770a420c2416240778b0e157c2b0856301a23802012c0b700ca017400283c5004a014404e868e80a306a403280b70172033c1f780770b4100961e280b700ca0174002809d110d007605c80b700ca017402d8005000e00740288025183d014600a839b00a2317c10d8c5c80a300541cd805f0146037c00e83c5017202dc032805d000a0e5c0d4842d22c21d0c3fd869103b601dc2ba866707de03e42fa91ca804b0f14002806500ba02dc05c83c7185a19540a483cd184a0fbc611401d802a)) (q (ReplayFast.packedGroup 6 0x9c03480550056121a02ac58f0b220d1a015c05501bd00862c78591068e00843c385ef0c26009c2c88069000a004416d84ab00562db4118402b804e16440108069002200143c3812304160b7416b8a910406153424340218ea6163c2c485910b3e03e400280cb06de0572002c5890b1e008400286110c3619b41be80cb01ee0d6c35285b302e500160028027002216242c7802b052e049c22882fb01c604bc06a893d0cd22d2a06ac12f05250016013800505f6026a002c5890b1e00ac14b812708a2009c17d889d113e001444d40a18cce050a015c6110055004606a801100571e1c01540118b1e162406a866d014211443118591024e0a5c07087ff002102862c885890b1e049c14b80e10142409400840a18b2216242c7829702b2049c103802705f602840cb866912523f7c82440d58c26164401380d5004e16442f88171218d0356494806901aa23520b8c2eb05f6246a029c17d00a501d603a81ac812f025c03240a382e2028a029c053071d05d6320832a824b049403241738962136a0b6c1130b02036a028c0511d6905ae063818682d3100c0de840682cf2c6c21a40ad8b1202b409384f703760192085c10b004a122c209416586f2189c0654163824621420afc26501390576897837e82af181c10d8966810f05e4553402180420742000c001010d01be000806e82ab00042d840ad804202b2003c021000d054e000849080ab000402a41518002070a008c001002103ae00080ea829f000425340ed800203b20a4c0010bd5006e000801a828b000417a414180020f9a09cc001103104d60008a6a826700047b3412f800205aa096c00115e104ae01087da8253008436d40a9800202a2092c00110a9048e00086c882270004089411f8002145a08cc0210fa90446000814e821b000485a410b8002298a083c0210e81041600088dc8203008411040fb80020a5207cc0210f8103de01087be81df000442f40e18002355a06fc00110590376000888a81b7000441940d780421eea069c0011f59034601087b8819f008409140cd80420ea2065c0010739031e000819e8183000443040618002018205dc00110b902e60008866816f000441d40b18002212a055c00110dd029e0008868814b000441b40a38002220a050c0011079027e000886c813b0004418409b800220a204cc001107d0256000886a80430004010408f9ca238bc6a18e571bca30a410982f6811b010401f81cb000200842108583012a48cc29480fb05c1021e0b58d570922039433c403b8076039c34d86f5091a1c4472b4085a1520762041c0011ef901fe027807d8002434203bc479071501b61cd802900320c3c2e3832480d70ad459c806b021a16fc4ce406b80d60e6c29e806c80d70ad41cd80270aba195c561806b003212ea035c29516fe145c417806b00f901be5bf851715fa20ba035d1810e6e3e2c1d84067857200b202bcd1b082a2b5a028c7b51ad500c66218f09044635e40188f0500e23bbc032837b03963be452986bd00a100c66bc8057030211440388eef18863a947848881006214148a08efa80af3c24621822304660fea028c4d30e121d6c028404d80de02fc33b867c807b0194000839280630cf43618a7f1e1235e46e5803d0df21af41778e20805b0e6c0339111005a1cac0108a8f1126446429b87cf085a0e547f08d8300ee19c460986c9010e1784596402d8736019c0ec8cb7073616c4018806b005a23a2018c39b00ce072c2d881d9009a018401890d10d92152c44a821f11d22aec50e84350f220f1435c8a930f6a3a8c75b8c35125e1afc1468caf1bd63ae45d984c4805b020c1cd8067086616c403f802d00ae19bc042831b195d01ae1cd80672222304c364806b0ce21cac7f08a8f07e210b4043c0f31a3e3eda035c06b010732dc150406b8736019c88886c903b216c40268087010601ac8888c1311d208b40ec823f03c610d433a84df0f5609c40b640878736019c88881d9009a4344119822d1f5a0a6c21d802d166a072416681c70479020e6c7821080ff0ba4119839b2222020c7f091190bc201dc03f40838106021623d83e2810710ec5ca82e92222304c5d280270b8e2e1c2728d190b6e2e9c47b407f9a322cb202bd03b00ad01f642b87af135d01e626e826c80ef19c42ef406ba16640ea031c35b083212c202ec4d9088d016e49f822d03d22af202bcc1301e5014600080c0805f09e46c0402b8d4a0842012c0b101ed00761b58492802b1d141de400b88d22e8a003c1fd03d609da002c09304b21fa2000c065000e0004002805b00ba072c05b80b9073602ac0058b15056a08b44a38245072e18cc00a870d0bae0c0440080c70d6614c43a8401580ca001c0058001000a251c58a822d016e091415a8015087a0df4013866d09d5002e00380050bba019402e80b70172002c05a842b00b645e43a883a1000221cc0928b4700d6009c09b83c500560fcc063919d0fc63e5c2e080ab0d160074012802f1c5a38c47198de1183e15fc714402f96ba00dc476402587360e1a00ec0010459002e003800500ca45e402d805d0172002c1be87f506220de400e400b80ca45e402d805d005e1fdc003802f0fc200142ee842b00ca45e405b80b9001604cc2d0801d063a0dec20580250f0100760328005150a45e400e831708a500be00380050bba01948bc800100b6) (ReplayFast.packedGroup 6 0x1fc71b80c506ba38c200cc0c308d61ad2009ce4d00ca072c6518d4500261be435e8087051a01640148e5a8027004c6a28ca322760062014c56d0246370413b4019851a396a009c0091c62328c72b848d078a0f3c1ae8e451c6e44d41a880ca80130024032400d9a8a34d43028d46801300a40048fe10a7a4444009800d005a075c3c1852b217e05dc0b78073019e01f421a806706720a3c1bd84750412016a006c0091fc22e1c0168037003201bc0068214806f00245c382e08053002429e80130259002601b802d00520134096804b01a600dc8888c13092a002489d837d029236ec88c8705128e047c2a0887901262012004c0090396152c7bd8e4d1a7e132420d86b91d463ef41bc8e3a809b00dc016802901a6013401b911100aa171c0378215128e03b40fc807707f901561ca80d3009a00dc0e5854b0a7234643d387050f3201545aa826b086a143c1e285051bc1013601b80090396152c2e0867122322b8c29d8d190f4e1e642a98b54806f00dc88c9111005a075c0698123049a013402081290571013601b804d018e00b4091823301a6093407681d7045a44640e5806b22a601d416982b9030e2ee45a3843318a203d467585f902160f14282840c80d700dc016812301a609340eb91190dae0e5401b802d0246034c126911900b60a9415c405b8012072c2a591830bf2314407a89b51e620d74788404d805a00dc09180d3049a075c88c91110396152c3cb82b90a1612cc0948bb9231a0104219835918a203d413585f8806f00dc68c9111005a2c540698123056a09345e28bb9231a10cc0968784806f08b41198537006e034c09687dd0f2e0b4c06384f2806f18ec60980f31a3214ec00481cb0a9600dc3d3879916aa451c2a94037846618ec60980f301da14e41168d190a6e14ec5e2812300b6034c05487dd0f2e0b4c0638319030e040401b85d5233e105c0684037821633aa01acc0905022f4a007c04d07961284252800e801300b45c280370a96072c035806d011226d47af80350012023424e805d226e343c09d91270d1a0a041438f931d2e00c433e801714ca3d3a046c0370a96072c035806d011226d47af8899027e04ec01880ed1a1d0226035806d006a00dc00481cb0a962e141bc8f3d1e7e128c5298f410d723a8c29385fd027a3cea036c06b14c2318c00481cb0a962e146148379005231541198fbd01da1d6c2118be680d7300c6da803700d600242a5850d1b5e2e146a18029046603b43b38c7d0066449c56f868d098e26047c9834707d219f46d0406b80120de46cb403786fa0022006cfe1072a0c6c03580668013072c2a58009001a3cac6258f130a1a09ac6c2400d801a07fc004837f072a08cc0768037078a01b44ec861b2462299c4a88fe11b06034c6758797021500de0e587b5006e300a036c0d304662f0c076822d18260f14304864b085a14f43ee8417015228e40888186806f072c2a580370f6a36d201bc0370a0a45f46cb400d801200a4006854b0396395c71e850d04d6350a006c029185100261ca81cb0a960dec036808d03fe023c8dc851b00f610dc0eb8895046603b4123800d18963c9c6c28dd319ca294c135813b0d76127c349808900121b4c11a8c070ee900360e58091001a36bc04c8504801b072c048824703ae026428285b909fe0cb4690876718fa127c37786f90dea0e9c7c8869f0e52002400681b508ce3dfc0734099878a40841a68aae812331846018b9b17cd023e116808d970a01b41bd81cb0a9600a46148e2f1ca200dc0eb808f1a8646e403d87f10a0a128c0fd8b870a5639648a0833912c901b672b808d005300a488c806c811b395c02f837b1ebe3cac0e582331b6a03b43da83d51a1d01de90484e5235101566c187848073017c1b94025843e0cf4108852301220f543188958804305547058eb51d6e357c0e9805f15f600f410f8039154e1ad435d86b90df61a4c751884511e22e2424f8ead0b820dec61a8eb302760224004802d00ca07645918eab01960e041a7840f08750046013805500d2008400880010cda204403b80010cda24b4509845b20360eec2288fff11aa0094149407780020084496837d2035015601086ec804b04642774021804e0edc0088025000a0ba402a90c711c209943348021000219b440888df023a23542158479003a236c30e830d0bc623340d288891195015601285cf0022001417480010cda008402a8451021242bc29e813308f2204420888d480ab00043b740258fc200940008166804b00042ee401180ee004402a80270dda009457b40778022064c00282e9004227d46be40118cda019403b811900222b8a03bc07704ca06ca03bc05501ba032c0328001217e3f0c0dc81e7019204b426f4055800a0ba48cd402180421b2c0024021804e0edc00282e9013200841328255127a3f844874021913a14cc19180ff12661b9421586a3004a0452008c005061a009c000866d0b8e2e847f08a23056a01dc1be80c7085a137c10e80d1082e0b2a002c065000a00043128905125a009c22882b5021e08aa002c4a90003004489d80210d4a00041ca80d3126100060658011004e043401086a50bda17bc2f8858f0b9603342aa85d5000a16242c880650246034c1a88c67078202b4095821500020232010c5890b1e035c14b80ca8023001401085890b1e0a5c09380110b22))) (q (q (ReplayFast.packedGroup 6 0x744288bb3236a0afc00b80ed048e347c03290ab0636028c02c81371bba2cdc60d401d910203b400e800b048e013435a8f91007a048c2b88b1501a60ae4012829f059a20d413b84b503fa42fc11a8d83085210cc5b087b50d3900f6076801d162a048c013c88904e20b34012c0c9008d0076440800b043e008414682371dca08443da801d111a170458f401d8d16002c440821f154e0a341aa8b8d17123ba2008c02111023f9401287b4801f3464119822d12c2018a002c005002200f4007801d0cba029a008c0050021007600789fa8023230c007c07700bd001601e807d0336003c00284970e7a1bac17e90e316260072002c00f00fa002c002802700d21154008898d164e0152008c07d001e117c103845508a2001401380690616004402b80b88023003c17e807d08aa00140138069007a19a409884d711822c9c45e400f800a01f401380a90c9d001603e80050022003c03d807308aa115c48a407380fa0014008800f00f6021c01e8089122a243422f82072162096c03982531215022603e80050022003c03d8087007a3d4423089f7040e42c412d807304a627c2043c0ab08c602da03dc07d000a0044007803d0336125c39e86eb00f602ac871801c80f7004403e803d000a003c38f8b12802301f401e800b0162022c0088f511329003e00080fc800b00f403e866900f601a4002866d0002004417480b70236003c10380af0172115c8574057a112056c1f5805680fb00f4053807d118609940c1407d93fa00440534073807a241c7a889e4807b022401e8073002200f4039807700f900f601e807c80d301ec175806901521692034c0690cd6021c098808e810f01ec178842680f7021c03d89df0182276c0cc80cd0aa101ee046807b13c1023600880c080f7021c06089db05fa109a03bc0770122231c33581b700f501de013807b00ee32b444d40778cd646041da873d004e1bac629807680bf01ec02f83b500e501ee04f80890cc201ec05b89e918a501ee02f80270155017e02f8069a41e007202fc05f076a023202fc05f00d20984047406980be06642a8405f80be00f62fe803d218d017e6e487350eda14042fe80d10b89013602e8790807b0bf40394037807a00dc034804c807b03b41194037807a00dc03f80c516a90166051801280af11b402b403b8c0e2cac0a683f7008602d2015c3bf00a9007604e801d195a026a00ec09d004e2fbc052401580560262007c0e5204d002e02f800b00760164400400b9ef608540058015146a312402f800f114625ec009803b0b3600741e283e10e221bbc38982811a7a47f48a1405981da085201dc947042a002c0ff91a8802b00547bd85d5143900560058f7b0432251c10a85c100be004c0ff91a9003a003c01d85631146200440191e5065a293400a86f4803b017c00e403b914600ec10c83c507a629340a8805f184a089c0f08e1c8077086462483d91145007669882251831003e04181ff143a017c58a894700261254076812d01a608946248045009234e4587832f1b8234c41bc8d3b001e0df4526400f8066017c0098225170a1324286800f050a34f43ab82188017007406c805f0016016c145802703fe00ec1d180708077002c00e805f01b2011a005c21500be007406c801700b2002c11282811831002e00e801700be34c405e861b1a8203646cf80010af6009c0ff894717e2262c06a90971686002c2ce84dd11460dfc1ea803b12fe05040b085a91249002e30d80d91316350400b8d310c2e17f42b4856b1a7a03c41e5800b087234ec03d877a81ab184c30b861b000216542c680d506fe0fd47bd40d5928e25fc80985bd05710076013810d043e07fc624802700da0072034c0271f3a007600e806880af015c1bf40098012055a015c00900550346004816c819f00240b240cd8012054a065c00902b10326004814e818f002410d401b8012006a061c009026902ee004897c815b002409240a98012044a051c0090209028600480ee8133002407040958012037a049c00901b9024600480da811f0024462408d801227fa044c0090129021e00489dc80fb00244fc407780122442039c009140101b6086806d00e610044b4807700ce172203bc233029a051c116807301d20ffc200837f00f6041a039c0730012009c2cd85cd12d2036401f913f104201d417480eb061603ec2cd8065056a01dc86380090146291450a911f141101de863815f138a28f203ac23300cd01ce89b89690b9201b64b48f7a80d70a3402d400d842a08cc00680670296002406c808b060e045c034801d017622ec05089d0801b08cc0358067001901ae0048027046605140138233042a1502006c14b171e004c0068605006e393a00ec027003a01b4035834308f2406c033805b00c2020c281804b101d01b6004806b07ee0fac23c802701d605a451d406b80d60024075804680d703b460b4067801203aa02bc36d00a9011e02d88010296308462d8b8d06ba0eb428180091a32019402381230ae20b44339843300ae10d202dc0651a8e396402d8e3303960d7472783ad0936120a02dc369185a0df472a813b0026351c440830306f238fa02ac0090195013600481450322040a01bc0c500fe004c01b822511462d6487f403792d22204062802d1c660a240768e1a805b1ed41e28138805309fc19b827b0399004e72b80131c9a) (ReplayFast.packedGroup 5 0x3a014c029004223d4018823302aa1534076821100c642a420a8a8700ea032a002c2e1000900be0678004801300240174007846a001a03ec00916a901ee11a824c80f300244c54077846a1e5a03ac00915dd01ce004894080e308d4054406b80120aea034c00901e9018e0048aba8047008c002405f846a258202ec9c10009016685f800480af08d40504051846a025a026c2350131010e11a8094807f08d4049403d846a1f7201cd0b3000900d60048d42806300246b5402d801234fa014c0091ad900960048c6880430024699401f8012349a00ec00917e100660048d14802f078c0024015801234f2008c2cd097d0036021801a80130024006806d001622040168020801300440048075055500360088009005208cc0068031018e007c1418e6e8023004400a806d007e426420083c5001622040288015006e0024119801122823dd47d4803f21321004036801700ca031c04285f8802f004400a803f213210041e2806d110206aa00ac011001208cc00a801700ce002470e82871939005e11985d50cea019c2c14015801208cc10f82bd050e005470440118012004400680708023004401f9099078a00240058881046600343da8ef11c3600560638030802300242328c6b029600c411980c6801303b40048011002a005c89d8041110241bc3ab83a5078a0074012837900322f9c687872308ba33c200cc8810032153403281d7006a26d46774035899e06845eb803517c22f945ef84e906661594366850d222500665f48cb5126e33cc67e801906cd009600480150022005c00e804120de0f141d287572276002c440828106f2009426a8aa7007230bc7428723010239fa01cc6b91d4623c473e402598623a1c49b80811d01007689d8920802f01e44448162802b017400a86071002259c2a6801706d20a0c5eb800b1102106c2a986b90b02347200bc28d131d005600480151286048c0968049003a12b42bb8347080e0d1423c8272802b00240088123025a00540258571162a005c0a4401d84ea34bc0564017911209c416680c8802b0044004812d0096020c091806500d611f42568275056a2dda008c155001300740088b15002e0ae45dc800901da2204005802508661034541923101860052012c00b110230dc49084310f6900760088009002e03b444a85d50016220412387911242170416c8b890fe5004607680170012048c005801d0022084200ec5c1001607c426a8881048e1e446cf8b89089d002600b80ed01a6200411e87c70bd22bfc3038009001e2c543a783c50071003e58a85d70186003a00bc12300ca00744288017162a0ad45d9800b1a3e032403740178246)) (q (ReplayFast.packedGroup 4 0x20c00d8051005d001e003800d00d2346400481d7046600040918d1f05722ee45cf812122510026002800d00d2013c00381d7045a08cc00485e9106a1024029804d00b90036003800103ae048c00684331a3e0eca006c0070246075c000800d15fe30046978271055a10ca006c22d046600ac02780d3000201540ba80bb00620162003c155042208cc0ec8001000e3f941bf8b2300c5001e0ec800500020cd411684df047a300403180d309ea048c3438271000e00e2002c005001a44ec016400d8042001403e802d069a0fc401540058042072c0eb8035003213a40238041004a052c400822d106a005405f801d0066016c069812300c201ec02280b306f235da000c06500520004036800f08b6001403481230019001603f8001800a003c01482b5024601040968049002e00048378023005a010c02b80711efe00fa00bc1c10bd100160078069001e00a40eb812301a6013c55c8233045a009c2e9884d000200c402c8017000a017453d878d0672014c21f82488063017c1c6835a804f009c2f4400f801e00a401b82b52296072c2e081ff0246034c041812d00e608cc1168049009600c400b82710076200454f89670a9a47c43a683791d463ef40354031845a08cc02f87630a2a00f403b8a3902d5003e01b8029056a452c091825101a6) (q (ReplayFast.packedGroup 1 0x19c0168001001601bc0008021006e004c15a85d5029620041618011057e007c023837d003a000c03c8b368003019411980ed000e001402080010246) (ReplayFast.packedGroup 0 0x650002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28501 : (runProg 6 (evenMask 217) (s28501,get4 s28501 0) p28501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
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
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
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
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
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
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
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
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h32 h36 h44 h68 h70 h76 h82 h88 h90 h96 h100 h102 h104 h112 h116 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s28501 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4504,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1077,Z5507,Z1077,Z1077⟩,⟨Z2182,(R (R Z6913 u70 70) u82 82),Z2182,Z2182⟩,⟨Z3189,(R Z7495 u88 88),Z3189,Z3189⟩⟩,⟨⟨Z261,Z4887,Z261,Z261⟩,⟨(R u26 Z1296 26),Z6120,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2397 u112 112),(R Z7052 u82 82),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3324,(R Z7610 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z525 15),Z5085,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u32 Z1515 32),(R Z6332 u44 44),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u36 Z2664 36),(R Z7163 u44 44),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3661,(R (R Z7725 u44 44) u118 118),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z753 79),Z5311,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1977,Z6556,Z1977,Z1977⟩,⟨(R u26 Z2978 26),(R (R Z7252 u44 44) u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4716 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1093,(R Z5839 u112 112),Z1093,Z1093⟩,⟨Z2236,(R (R Z6950 u70 70) u88 88),Z2236,Z2236⟩,⟨Z3226,(R (R Z7519 u88 88) u116 116),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z341 79),(R Z4921 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1371,Z6168,Z1371,Z1371⟩,⟨(R u49 Z2517 49),(R (R Z7092 u88 88) u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3432,(R Z7635 u28 28),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z634 15),Z5167,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6380 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2768,(R (R Z7185 u82 82) u116 116),Z2768,Z2768⟩,⟨Z3724,(R (R Z7760 u44 44) u116 116),Z3724,Z3724⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5349,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2084,(R Z6612 u44 44),Z2084,Z2084⟩,⟨(R Z3017 u90 90),(R (R Z7280 u82 82) u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4765,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1168,Z5867,Z1168,Z1168⟩,⟨Z2328,(R (R Z6987 u44 44) u70 70),Z2328,Z2328⟩,⟨(R u127 Z3253 127),(R (R Z7552 u44 44) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4961 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1452,(R Z6202 u82 82),Z1452,Z1452⟩,⟨(R u113 Z2537 113),(R Z7112 u28 28),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,(R Z7659 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z692,Z5190,Z692,Z692⟩,⟨(R u102 Z1755 102),Z6412,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u127 Z2847 127),(R (R Z7211 u82 82) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3769,(R Z7816 u116 116),Z3769,Z3769⟩⟩,⟨⟨Z961,Z5405,Z961,Z961⟩,⟨Z2134,(R Z6692 u116 116),Z2134,Z2134⟩,⟨Z3071,(R Z7319 u88 88),Z3071,Z3071⟩,Z4190⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),Z4801,(R (R (R u68 Z189 68) u76 76) u100 100),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨(R u32 Z1199 32),(R Z6062 u70 70),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2361,(R (R Z7031 u70 70) u116 116),Z2361,Z2361⟩,⟨(R u63 Z3269 63),(R Z7570 u28 28),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z5051 u76 76) u112 112),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1495,(R Z6246 u28 28),Z1495,Z1495⟩,⟨Z2594,(R Z7132 u44 44),Z2594,Z2594⟩,⟨Z3614,(R (R Z7682 u28 28) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z728 15),(R Z5218 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R u36 (R Z1843 u4 4) 36) u40 40) u44 44),(R (R Z6476 u28 28) u44 44),(R (R (R u36 (R Z1843 u4 4) 36) u40 40) u44 44),(R (R (R u36 (R Z1843 u4 4) 36) u40 40) u44 44)⟩,⟨(R u49 Z2920 49),(R (R Z7229 u28 28) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3830,(R Z7850 u116 116),Z3830,Z3830⟩⟩,⟨⟨Z1048,Z5453,Z1048,Z1048⟩,⟨Z2165,(R Z6895 u70 70),Z2165,Z2165⟩,⟨(R Z3123 u116 116),(R Z7401 u88 88),(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R Z4298 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4657 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1081,(R Z5647 u112 112),Z1081,Z1081⟩,⟨Z2186,(R Z6919 u70 70),Z2186,Z2186⟩,⟨Z3197,(R (R Z7501 u28 28) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R Z272 u38 38),Z4895,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u26 Z1306 26),Z6130,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7065 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3333,(R Z7623 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R u79 Z555 79),Z5095,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1520,Z6348,Z1520,Z1520⟩,⟨Z2669,(R Z7167 u116 116),Z2669,Z2669⟩,⟨Z3670,(R (R Z7730 u116 116) u118 118),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z759 15),Z5320,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2006 104),(R Z6564 u118 118),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2992,(R Z7256 u82 82),Z2992,Z2992⟩,Z3988⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4733 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z5844,(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2241,(R (R (R Z6956 u70 70) u88 88) u116 116),Z2241,Z2241⟩,⟨(R u63 Z3232 63),(R Z7525 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z349,(R Z4937 u76 76),Z349,Z349⟩,⟨Z1382,(R (R Z6178 u82 82) u88 88),Z1382,Z1382⟩,⟨(R u113 Z2525 113),Z7096,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,(R Z7642 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z648 79),(R Z5174 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z6388 u88 88),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R Z2778 u38 38),(R (R Z7190 u28 28) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3746,Z7765,Z3746,Z3746⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5360,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2107,(R Z6622 u118 118),Z2107,Z2107⟩,⟨(R u63 Z3024 63),(R (R (R Z7284 u44 44) u82 82) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4781,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1179 u88 88),(R Z6032 u70 70),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2343,(R (R Z6996 u44 44) u70 70),Z2343,Z2343⟩,⟨(R u127 Z3257 127),(R (R Z7557 u44 44) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4965 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1470 u31 31),(R (R Z6216 u44 44) u82 82),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2542 49),(R (R Z7116 u28 28) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3519,(R (R Z7664 u28 28) u116 116),Z3519,Z3519⟩⟩,⟨⟨Z704,Z5196,Z704,Z704⟩,⟨Z1765,(R Z6432 u44 44),Z1765,Z1765⟩,⟨Z2855,(R (R Z7215 u28 28) u82 82),Z2855,Z2855⟩,⟨Z3793,(R Z7836 u44 44),Z3793,Z3793⟩⟩,⟨⟨Z969,Z5409,Z969,Z969⟩,⟨Z2142,(R (R Z6704 u116 116) u118 118),Z2142,Z2142⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R Z7340 u28 28) u116 116),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,Z4250⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),(R Z4809 u112 112),(R (R (R u68 Z193 68) u76 76) u100 100),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨(R u26 Z1236 26),(R (R Z6084 u44 44) u70 70),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2373 u38 38),(R (R Z7039 u82 82) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7577 u28 28),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z492,(R Z5055 u76 76),Z492,Z492⟩,⟨Z1500,Z6264,Z1500,Z1500⟩,⟨(R u49 Z2598 49),Z7136,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3618,(R (R Z7686 u28 28) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5244,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1894 u38 38),Z6494,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2943 113),(R (R Z7234 u28 28) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3854⟩,⟨⟨Z1057,Z5491,Z1057,Z1057⟩,⟨Z2170,(R (R Z6899 u70 70) u118 118),Z2170,Z2170⟩,⟨(R u63 Z3140 63),Z7412,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4672,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1085,Z5690,Z1085,Z1085⟩,⟨(R Z2212 u44 44),(R (R Z6934 u28 28) u70 70),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3209,(R (R (R Z7507 u28 28) u44 44) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z305 15),Z4901,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R u26 Z1314 26) u28 28),Z6148,(R (R u26 Z1314 26) u28 28),(R (R u26 Z1314 26) u28 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7083 u28 28) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3376,(R Z7627 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R (R Z586 u4 4) u28 28),Z5099,(R (R Z586 u4 4) u28 28),(R (R Z586 u4 4) u28 28)⟩,⟨Z1546,(R Z6359 u88 88),Z1546,Z1546⟩,⟨(R u49 Z2719 49),(R Z7171 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3686,(R Z7743 u44 44),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z763 15),Z5324,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2015,Z6580,Z2015,Z2015⟩,⟨Z3003,(R (R Z7263 u82 82) u118 118),Z3003,Z3003⟩,Z4040⟩⟩,⟨⟨⟨Z35,(R (R Z4747 u76 76) u112 112),Z35,Z35⟩,⟨(R (R (R Z1127 u70 70) u82 82) u118 118),(R Z5849 u112 112),(R (R (R Z1127 u70 70) u82 82) u118 118),(R (R (R Z1127 u70 70) u82 82) u118 118)⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z6969 u70 70) u118 118),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u63 Z3238 63),(R (R Z7529 u88 88) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z376 u4 4) u40 40),(R Z4945 u76 76),(R (R Z376 u4 4) u40 40),(R (R Z376 u4 4) u40 40)⟩,⟨Z1392,(R (R Z6186 u28 28) u82 82),Z1392,Z1392⟩,⟨(R u113 Z2529 113),Z7103,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3460,(R (R Z7647 u28 28) u44 44),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z659 79),Z5178,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6396 u88 88) u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2814 63),(R (R Z7202 u82 82) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3758,(R Z7771 u44 44),Z3758,Z3758⟩⟩,⟨⟨Z922,Z5394,Z922,Z922⟩,⟨Z2113,Z6660,Z2113,Z2113⟩,⟨(R u127 Z3049 127),(R (R Z7288 u82 82) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4792,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1187 32),(R Z6040 u70 70),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2348,(R (R Z7004 u44 44) u70 70),Z2348,Z2348⟩,⟨(R u127 Z3261 127),(R (R Z7561 u88 88) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z5033 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1480,(R (R Z6224 u82 82) u116 116),Z1480,Z1480⟩,⟨(R u49 Z2546 49),Z7120,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3566,(R Z7674 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z716,Z5203,Z716,Z716⟩,⟨Z1808,(R Z6442 u118 118),Z1808,Z1808⟩,⟨Z2877,(R Z7219 u82 82),Z2877,Z2877⟩,⟨Z3800,(R Z7841 u116 116),Z3800,Z3800⟩⟩,⟨⟨Z977,(R Z5414 u112 112),Z977,Z977⟩,⟨Z2146,(R (R Z6884 u70 70) u82 82),Z2146,Z2146⟩,⟨Z3109,(R Z7357 u44 44),Z3109,Z3109⟩,Z4264⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4834 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1282 u90 90),(R (R Z6096 u70 70) u118 118),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2381,(R Z7043 u82 82),Z2381,Z2381⟩,⟨(R u127 Z3295 127),Z7587,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5070,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u32 Z1504 32),(R Z6286 u118 118),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2634 113),(R Z7149 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3633,(R Z7695 u118 118),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z745 79),(R Z5294 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1901 102),Z6530,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2953 113),(R Z7238 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3863⟩,⟨⟨Z1064,Z5498,Z1064,Z1064⟩,⟨Z2174,(R (R (R Z6903 u70 70) u82 82) u88 88),Z2174,Z2174⟩,⟨(R u127 Z3154 127),(R (R Z7431 u28 28) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4356 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4692,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1089,Z5820,Z1089,Z1089⟩,⟨Z2223,(R (R Z6946 u70 70) u88 88),Z2223,Z2223⟩,⟨Z3219,(R (R Z7511 u28 28) u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z328 79),(R Z4905 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z6158 u116 116),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7087 u88 88),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3397,(R Z7631 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z591 u4 4) u28 28) u44 44),Z5124,(R (R (R Z591 u4 4) u28 28) u44 44),(R (R (R Z591 u4 4) u28 28) u44 44)⟩,⟨(R Z1550 u96 96),(R Z6366 u88 88),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2744 113),(R Z7177 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3710,(R Z7756 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u15 Z767 15),Z5344,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2066 104),(R Z6596 u118 118),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z3013 u90 90),(R (R Z7270 u82 82) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4752,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1141,(R Z5859 u112 112),Z1141,Z1141⟩,⟨Z2300,(R (R (R Z6977 u28 28) u44 44) u70 70),Z2300,Z2300⟩,⟨(R u127 Z3249 127),(R Z7538 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u104 (R u68 Z397 68) 104),(R Z4950 u76 76),(R u104 (R u68 Z397 68) 104),(R u104 (R u68 Z397 68) 104)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z6194 u82 82),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2533 113),(R Z7107 u28 28),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3491,(R Z7651 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z688,Z5184,Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6404 u28 28),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2837 127),(R (R Z7206 u82 82) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3762,(R Z7808 u44 44),Z3762,Z3762⟩⟩,⟨⟨Z949,Z5400,Z949,Z949⟩,⟨Z2125,(R (R Z6682 u44 44) u118 118),Z2125,Z2125⟩,⟨(R u127 Z3057 127),(R (R Z7292 u82 82) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4180⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4796,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1192,(R Z6050 u70 70),Z1192,Z1192⟩,⟨Z2354,(R Z7026 u70 70),Z2354,Z2354⟩,⟨(R u63 Z3265 63),(R (R Z7565 u88 88) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z459,(R Z5041 u76 76),Z459,Z459⟩,⟨Z1491,(R Z6232 u82 82),Z1491,Z1491⟩,⟨(R u49 Z2550 49),(R Z7125 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3589,(R (R Z7678 u28 28) u44 44),Z3589,Z3589⟩⟩,⟨⟨(R Z721 u70 70),Z5207,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R Z1815 u100 100),(R Z6456 u28 28),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2884 u40 40),(R (R Z7225 u82 82) u118 118),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3816,(R (R (R Z7846 u44 44) u116 116) u118 118),Z3816,Z3816⟩⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5440,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2156,(R (R Z6889 u28 28) u70 70),Z2156,Z2156⟩,⟨(R Z3118 u116 116),(R (R Z7395 u116 116) u118 118),(R Z3118 u116 116),(R Z3118 u116 116)⟩,Z4284⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4848,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,Z6106,Z1287,Z1287⟩,⟨(R u102 Z2391 102),(R (R Z7048 u44 44) u82 82),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3320,(R Z7600 u44 44),Z3320,Z3320⟩⟩,⟨⟨Z512,Z5081,Z512,Z512⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z6302 u28 28),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u36 Z2653 36),Z7159,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3641,(R Z7709 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z749 79),Z5300,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6540,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2961,(R (R Z7245 u82 82) u116 116),Z2961,Z2961⟩,Z3874⟩,⟨⟨Z1072,(R Z5503 u112 112),Z1072,Z1072⟩,⟨Z2178,(R (R Z6907 u70 70) u82 82),Z2178,Z2178⟩,⟨(R u127 Z3166 127),(R (R Z7481 u44 44) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4456 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4512,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1078,Z5508,Z1078,Z1078⟩,⟨Z2183,(R (R (R Z6914 u70 70) u82 82) u116 116),Z2183,Z2183⟩,⟨Z3194,(R (R Z7496 u44 44) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R Z269 u38 38),(R Z4890 u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1297 26),(R Z6122 u28 28),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2401,(R Z7054 u88 88),Z2401,Z2401⟩,⟨Z3325,Z7611,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z531 15),Z5086,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1516 32),Z6336,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2665,(R (R Z7164 u44 44) u116 116),Z2665,Z2665⟩,⟨Z3665,(R Z7726 u44 44),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z754 79),Z5314,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2001 u40 40),(R Z6558 u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u26 Z2981 26),(R Z7253 u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4720 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1094,Z5840,Z1094,Z1094⟩,⟨Z2237,(R (R Z6953 u70 70) u88 88),Z2237,Z2237⟩,⟨(R Z3227 u118 118),(R (R Z7520 u88 88) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4922 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1375,(R Z6170 u82 82),Z1375,Z1375⟩,⟨(R u49 Z2518 49),(R (R Z7093 u88 88) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3434,(R (R Z7638 u28 28) u44 44),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z645 79),Z5169,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 (R (R Z1627 u28 28) u31 31) 32),(R (R Z6382 u44 44) u88 88),(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u32 (R (R Z1627 u28 28) u31 31) 32)⟩,⟨Z2775,(R (R Z7186 u82 82) u118 118),Z2775,Z2775⟩,⟨Z3733,(R (R Z7761 u44 44) u118 118),Z3733,Z3733⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5350,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2089,Z6614,Z2089,Z2089⟩,⟨Z3018,(R (R Z7281 u82 82) u118 118),Z3018,Z3018⟩,(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4767,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1171,(R Z5869 u112 112),Z1171,Z1171⟩,⟨Z2338,(R (R Z6989 u70 70) u116 116),Z2338,Z2338⟩,⟨(R u127 Z3254 127),(R Z7553 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4962 u76 76) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1464,(R Z6204 u82 82),Z1464,Z1464⟩,⟨(R u113 Z2538 113),(R (R Z7113 u28 28) u44 44),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3505,(R Z7661 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z694,Z5191,Z694,Z694⟩,⟨(R u102 Z1756 102),Z6414,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u127 Z2849 127),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3771,(R Z7817 u118 118),Z3771,Z3771⟩⟩,⟨⟨Z964,Z5406,Z964,Z964⟩,⟨Z2135,(R Z6694 u118 118),Z2135,Z2135⟩,⟨(R (R Z3094 u28 28) u44 44),Z7321,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,Z4192⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z4806,(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨(R u32 Z1200 32),(R Z6068 u70 70),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2364,(R (R (R Z7034 u70 70) u116 116) u118 118),Z2364,Z2364⟩,⟨(R u63 Z3270 63),(R (R Z7573 u28 28) u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z5052 u76 76) u112 112),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1496,Z6250,Z1496,Z1496⟩,⟨(R u49 Z2595 49),Z7133,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3615,(R (R Z7683 u28 28) u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z731 15),Z5219,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R u36 (R Z1844 u4 4) 36) u40 40) u44 44),(R (R Z6482 u28 28) u116 116),(R (R (R u36 (R Z1844 u4 4) 36) u40 40) u44 44),(R (R (R u36 (R Z1844 u4 4) 36) u40 40) u44 44)⟩,⟨(R u49 Z2921 49),(R (R Z7230 u28 28) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3831,(R Z7851 u118 118),Z3831,Z3831⟩⟩,⟨⟨Z1051,(R Z5484 u112 112),Z1051,Z1051⟩,⟨Z2166,(R (R Z6896 u44 44) u70 70),Z2166,Z2166⟩,⟨Z3124,(R (R Z7406 u44 44) u88 88),Z3124,Z3124⟩,(R Z4300 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4659 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1082,(R Z5648 u112 112),Z1082,Z1082⟩,⟨Z2187,(R (R Z6929 u70 70) u116 116),Z2187,Z2187⟩,⟨Z3199,(R (R Z7502 u28 28) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R Z273 u38 38),(R Z4898 u112 112),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u26 Z1307 26),Z6132,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7067,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3341,(R (R Z7624 u44 44) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z556 79),Z5096,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1534,(R Z6350 u88 88),Z1534,Z1534⟩,⟨Z2700,(R Z7168 u118 118),Z2700,Z2700⟩,⟨Z3680,(R Z7731 u116 116),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z760 15),Z5321,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2007 104),Z6566,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2994,(R (R Z7260 u44 44) u82 82),Z2994,Z2994⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4735 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z5846,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2271,(R (R (R Z6957 u70 70) u88 88) u118 118),Z2271,Z2271⟩,⟨(R u63 Z3233 63),(R (R Z7526 u44 44) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z353,(R Z4939 u76 76),Z353,Z353⟩,⟨Z1388,(R (R Z6180 u82 82) u88 88),Z1388,Z1388⟩,⟨(R u113 Z2526 113),Z7097,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3455,(R Z7643 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z656 79),Z5175,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 (R (R Z1631 u28 28) u31 31) 32),(R (R Z6390 u88 88) u116 116),(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u32 (R (R Z1631 u28 28) u31 31) 32)⟩,⟨(R Z2779 u38 38),(R Z7191 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3747,(R (R Z7766 u116 116) u118 118),Z3747,Z3747⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5361,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2108,Z6626,Z2108,Z2108⟩,⟨(R u63 Z3025 63),(R (R (R Z7285 u44 44) u82 82) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4126⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4784,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1180 u88 88),(R (R Z6034 u70 70) u82 82),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2344,(R (R Z6998 u70 70) u116 116),Z2344,Z2344⟩,⟨(R u127 Z3258 127),(R (R (R Z7558 u44 44) u88 88) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4987 u76 76) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1471 u31 31),(R Z6218 u82 82),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2543 49),(R Z7117 u28 28),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3524,(R (R Z7665 u28 28) u118 118),Z3524,Z3524⟩⟩,⟨⟨Z707,Z5200,Z707,Z707⟩,⟨(R u36 Z1770 36),Z6436,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2859,(R Z7216 u82 82),Z2859,Z2859⟩,⟨Z3794,(R Z7837 u116 116),Z3794,Z3794⟩⟩,⟨⟨Z970,Z5411,Z970,Z970⟩,⟨Z2143,(R Z6706 u116 116),Z2143,Z2143⟩,⟨Z3100,(R Z7350 u116 116),Z3100,Z3100⟩,Z4254⟩⟩,⟨⟨⟨Z194,Z4810,Z194,Z194⟩,⟨Z1248,(R Z6088 u70 70),Z1248,Z1248⟩,⟨(R Z2374 u38 38),(R Z7040 u82 82),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7583 u44 44),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z503,Z5057,Z503,Z503⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z6276 u44 44),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u49 Z2610 49),(R Z7140 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3619,(R (R Z7687 u28 28) u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z742 79),Z5251,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1896 u38 38),(R Z6514 u44 44),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2946 113),(R (R (R Z7235 u28 28) u82 82) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3858⟩,⟨⟨Z1058,Z5493,Z1058,Z1058⟩,⟨Z2171,(R Z6900 u70 70),Z2171,Z2171⟩,⟨(R u127 Z3151 127),(R Z7424 u28 28),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4680 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1086,Z5692,Z1086,Z1086⟩,⟨(R Z2214 u44 44),(R Z6935 u70 70),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3210,(R (R Z7508 u28 28) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z308 15),Z4902,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,(R Z6150 u44 44),Z1341,Z1341⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7084 u88 88),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3378,(R Z7628 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z5100,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6360 u88 88),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2738 113),(R Z7172 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3697,(R Z7745 u116 116),Z3697,Z3697⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5325,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2029,(R Z6584 u44 44),Z2029,Z2029⟩,⟨Z3005,(R Z7264 u82 82),Z3005,Z3005⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4748 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),Z5851,(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6970 u70 70),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3241 63),(R Z7530 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z378 u4 4) u40 40),(R Z4946 u76 76),(R (R Z378 u4 4) u40 40),(R (R Z378 u4 4) u40 40)⟩,⟨Z1393,(R (R Z6188 u28 28) u82 82),Z1393,Z1393⟩,⟨(R u113 Z2530 113),(R Z7104 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,(R Z7648 u28 28),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z660 79),(R Z5179 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6398 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2815 63),(R (R (R Z7203 u28 28) u82 82) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3759,(R Z7787 u44 44),Z3759,Z3759⟩⟩,⟨⟨Z940,Z5396,Z940,Z940⟩,⟨Z2115,(R Z6664 u116 116),Z2115,Z2115⟩,⟨(R u127 Z3050 127),(R Z7289 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4793,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1189,(R Z6042 u70 70),Z1189,Z1189⟩,⟨Z2349,(R (R Z7007 u70 70) u118 118),Z2349,Z2349⟩,⟨(R u127 Z3262 127),(R (R Z7562 u88 88) u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5037 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1481,(R (R Z6226 u82 82) u118 118),Z1481,Z1481⟩,⟨(R u49 Z2547 49),Z7122,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3572,(R (R Z7675 u28 28) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R Z718 u70 70),(R Z5204 u112 112),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R Z1812 u100 100),Z6448,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2880 u40 40),(R (R Z7222 u44 44) u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3810,(R Z7842 u118 118),Z3810,Z3810⟩⟩,⟨⟨Z983,Z5415,Z983,Z983⟩,⟨Z2153,(R Z6885 u70 70),Z2153,Z2153⟩,⟨Z3110,(R Z7359 u116 116),Z3110,Z3110⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4835,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1283 u90 90),(R Z6100 u70 70),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u102 Z2382 102),(R Z7044 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7592 u44 44),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5073,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1506 26),Z6290,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2635 113),(R Z7150 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3635,(R Z7700 u44 44),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z746 79),Z5295,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1906 102),Z6532,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2955 113),(R Z7239 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3864⟩,⟨⟨Z1065,(R Z5499 u112 112),Z1065,Z1065⟩,⟨Z2175,(R (R Z6904 u70 70) u82 82),Z2175,Z2175⟩,⟨(R u127 Z3162 127),(R Z7439 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4701,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1090,(R Z5832 u112 112),Z1090,Z1090⟩,⟨Z2224,(R (R (R Z6947 u28 28) u70 70) u88 88),Z2224,Z2224⟩,⟨Z3222,(R Z7512 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z331 79),(R Z4906 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z6160 u116 116),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u49 Z2509 49),(R Z7089 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3417,(R Z7632 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z621 15),Z5131,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6368 u88 88),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2745 113),(R Z7178 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3716,(R Z7757 u118 118),Z3716,Z3716⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5345,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6600,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z3014 u90 90),(R Z7271 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4753,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1142,Z5861,Z1142,Z1142⟩,⟨Z2313,(R (R (R Z6979 u28 28) u70 70) u116 116),Z2313,Z2313⟩,⟨(R u127 Z3250 127),(R (R Z7541 u44 44) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z406,(R Z4951 u76 76),Z406,Z406⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6196 u82 82),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2534 113),(R Z7108 u28 28),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3495,(R (R Z7655 u28 28) u44 44),Z3495,Z3495⟩⟩,⟨⟨Z689,Z5186,Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6406,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2840 127),(R (R Z7207 u82 82) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3763,(R (R Z7809 u44 44) u116 116),Z3763,Z3763⟩⟩,⟨⟨Z950,Z5401,Z950,Z950⟩,⟨Z2130,(R (R Z6684 u44 44) u118 118),Z2130,Z2130⟩,⟨(R u127 Z3061 127),(R (R Z7308 u28 28) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4184⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4797,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1193 32),(R (R Z6054 u28 28) u70 70),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2355,(R (R Z7027 u44 44) u70 70),Z2355,Z2355⟩,⟨(R u63 Z3266 63),(R (R Z7566 u88 88) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z5043 u76 76) u112 112),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1492,Z6234,Z1492,Z1492⟩,⟨(R u49 Z2551 49),(R Z7126 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3591,(R (R (R Z7679 u28 28) u44 44) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R Z722 u70 70),Z5209,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1817,(R Z6458 u28 28),Z1817,Z1817⟩,⟨(R Z2885 u40 40),(R Z7226 u82 82),(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3817,(R (R Z7847 u44 44) u116 116),Z3817,Z3817⟩⟩,⟨⟨Z1023,(R Z5450 u112 112),Z1023,Z1023⟩,⟨(R Z2159 u44 44),(R Z6890 u70 70),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3119 u116 116),(R Z7396 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4290⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4879 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1293 26),Z6112,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u102 Z2392 102),(R Z7049 u82 82),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3321,Z7604,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z517 15),Z5082,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u32 (R u26 Z1512 26) 32),Z6310,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u36 Z2655 36),(R Z7160 u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3642,(R Z7720 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z750 79),(R Z5307 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6546,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2965,(R (R Z7246 u82 82) u118 118),Z2965,Z2965⟩,Z3875⟩,⟨⟨Z1074,(R Z5504 u112 112),Z1074,Z1074⟩,⟨Z2179,(R (R Z6908 u70 70) u82 82),Z2179,Z2179⟩,⟨Z3175,(R (R Z7489 u28 28) u88 88),Z3175,Z3175⟩,Z4466⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4636 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1079,(R Z5634 u112 112),Z1079,Z1079⟩,⟨Z2184,(R (R (R Z6915 u70 70) u82 82) u118 118),Z2184,Z2184⟩,⟨Z3195,(R (R Z7499 u88 88) u118 118),Z3195,Z3195⟩⟩,⟨⟨(R Z270 u38 38),Z4891,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u26 Z1298 26),(R Z6124 u28 28),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7056 u28 28),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3326,(R Z7620 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z550 79),Z5087,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1518 26),(R Z6340 u116 116),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u36 Z2666 36),(R (R Z7165 u44 44) u118 118),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3666,(R Z7727 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u79 Z755 79),Z5315,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2002 u40 40),(R Z6560 u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u26 Z2984 26),(R (R Z7254 u82 82) u116 116),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4728,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z5842,Z1095,Z1095⟩,⟨Z2238,(R (R (R Z6954 u44 44) u70 70) u88 88),Z2238,Z2238⟩,⟨(R Z3228 u118 118),(R Z7521 u88 88),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4933 u76 76) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1377,(R Z6174 u82 82),Z1377,Z1377⟩,⟨(R u49 Z2522 49),(R Z7094 u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3437,(R (R Z7640 u28 28) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z646 79),Z5172,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 (R (R Z1628 u28 28) u31 31) 32),(R (R Z6384 u44 44) u88 88),(R u32 (R (R Z1628 u28 28) u31 31) 32),(R u32 (R (R Z1628 u28 28) u31 31) 32)⟩,⟨(R Z2776 u38 38),(R Z7187 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3742,(R Z7762 u44 44),Z3742,Z3742⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5351,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2095,Z6616,Z2095,Z2095⟩,⟨(R u63 Z3019 63),(R Z7282 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨Z88,Z4768,Z88,Z88⟩,⟨(R Z1176 u88 88),(R Z5870 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2339,(R (R Z6990 u70 70) u118 118),Z2339,Z2339⟩,⟨(R u127 Z3255 127),(R (R Z7555 u88 88) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4963 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1465,(R Z6212 u82 82),Z1465,Z1465⟩,⟨(R u113 Z2540 113),(R Z7114 u28 28),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3510,(R (R Z7662 u28 28) u44 44),Z3510,Z3510⟩⟩,⟨⟨Z695,Z5193,Z695,Z695⟩,⟨(R u102 Z1757 102),Z6418,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u127 Z2850 127),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3773,(R Z7833 u44 44),Z3773,Z3773⟩⟩,⟨⟨Z966,Z5407,Z966,Z966⟩,⟨Z2136,(R Z6696 u118 118),Z2136,Z2136⟩,⟨(R (R Z3095 u28 28) u44 44),Z7331,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,Z4194⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z4807,(R (R (R u68 Z191 68) u76 76) u100 100),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨(R u32 Z1202 32),(R Z6080 u70 70),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2367,(R (R Z7036 u70 70) u118 118),Z2367,Z2367⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7575 u28 28) u116 116),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z5053 u76 76) u112 112),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1497,Z6256,Z1497,Z1497⟩,⟨(R u49 Z2596 49),(R Z7134 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3616,(R Z7684 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z732 15),Z5241,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,(R Z6490 u28 28),Z1871,Z1871⟩,⟨(R u49 Z2932 49),(R (R Z7232 u28 28) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3832,(R (R Z7852 u116 116) u118 118),Z3832,Z3832⟩⟩,⟨⟨Z1052,Z5487,Z1052,Z1052⟩,⟨Z2168,(R Z6897 u70 70),Z2168,Z2168⟩,⟨(R u63 Z3127 63),(R (R Z7408 u88 88) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4660 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1083,(R Z5649 u112 112),Z1083,Z1083⟩,⟨Z2188,(R (R Z6930 u70 70) u118 118),Z2188,Z2188⟩,⟨Z3200,(R (R Z7503 u28 28) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z300,(R Z4899 u112 112),Z300,Z300⟩,⟨(R u26 Z1308 26),Z6136,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7071,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3372,(R (R Z7625 u44 44) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z557 79),Z5097,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1535,(R Z6352 u88 88),Z1535,Z1535⟩,⟨(R u49 Z2706 49),Z7169,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3683,(R Z7732 u118 118),Z3683,Z3683⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5322,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u104 Z2009 104),Z6568,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2997,(R Z7261 u82 82),Z2997,Z2997⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4736 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R Z5847 u112 112),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z6958 u70 70) u88 88),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3234 63),(R Z7527 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z374 u4 4),(R Z4940 u76 76),(R Z374 u4 4),(R Z374 u4 4)⟩,⟨Z1389,(R Z6182 u82 82),Z1389,Z1389⟩,⟨(R u113 Z2527 113),Z7098,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,(R Z7644 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z657 79),Z5176,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6392 u88 88) u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2806,(R (R Z7197 u44 44) u82 82),Z2806,Z2806⟩,⟨Z3749,(R Z7767 u116 116),Z3749,Z3749⟩⟩,⟨⟨Z887,Z5362,Z887,Z887⟩,⟨Z2110,Z6628,Z2110,Z2110⟩,⟨(R u63 Z3037 63),(R (R Z7286 u44 44) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4128⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4786,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1181,(R (R Z6036 u70 70) u82 82),Z1181,Z1181⟩,⟨Z2345,(R (R Z6999 u70 70) u118 118),Z2345,Z2345⟩,⟨(R u127 Z3259 127),(R (R (R Z7559 u44 44) u88 88) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4998 u76 76) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1478,(R Z6220 u82 82),Z1478,Z1478⟩,⟨(R u49 Z2544 49),Z7118,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3525,(R Z7666 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z709,Z5201,Z709,Z709⟩,⟨(R u36 Z1771 36),(R Z6438 u116 116),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2872,(R Z7217 u82 82),Z2872,Z2872⟩,⟨Z3795,Z7839,Z3795,Z3795⟩⟩,⟨⟨Z971,(R Z5412 u112 112),Z971,Z971⟩,⟨Z2144,(R Z6708 u116 116),Z2144,Z2144⟩,⟨Z3101,(R Z7351 u118 118),Z3101,Z3101⟩,Z4256⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4811,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1273,(R (R Z6092 u70 70) u116 116),Z1273,Z1273⟩,⟨(R u102 Z2379 102),(R (R Z7041 u28 28) u82 82),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3291 127),Z7584,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5058,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u32 Z1502 32),Z6280,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2632 113),Z7144,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3620,(R Z7692 u44 44),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z743 79),(R Z5254 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1899 102),(R Z6516 u44 44),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2947 113),(R (R (R Z7236 u28 28) u82 82) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3860⟩,⟨⟨Z1059,(R Z5495 u112 112),Z1059,Z1059⟩,⟨Z2172,(R (R Z6901 u70 70) u82 82),Z2172,Z2172⟩,⟨(R u127 Z3152 127),(R Z7426 u28 28),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4354 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4681,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1087,(R Z5702 u112 112),Z1087,Z1087⟩,⟨Z2217,(R (R Z6941 u44 44) u70 70),Z2217,Z2217⟩,⟨Z3213,(R (R (R Z7509 u28 28) u88 88) u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z309 15),Z4903,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1355,(R Z6152 u44 44),Z1355,Z1355⟩,⟨(R Z2477 u44 44),(R Z7085 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3380,Z7629,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z589 u4 4) u28 28) u44 44),Z5101,(R (R (R Z589 u4 4) u28 28) u44 44),(R (R (R Z589 u4 4) u28 28) u44 44)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6362 u88 88),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2739 113),(R (R Z7174 u82 82) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3701,(R Z7754 u44 44),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z765 15),Z5326,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6588,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z3008,(R (R Z7267 u44 44) u82 82),Z3008,Z3008⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4749 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,(R Z5853 u112 112),Z1129,Z1129⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R Z6972 u28 28) u70 70),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7534 u44 44) u88 88),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R (R Z379 u4 4) u40 40),(R (R Z4948 u76 76) u112 112),(R (R Z379 u4 4) u40 40),(R (R Z379 u4 4) u40 40)⟩,⟨Z1429,(R Z6190 u82 82),Z1429,Z1429⟩,⟨(R u113 Z2531 113),(R Z7105 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3488,(R (R Z7649 u28 28) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z669,Z5180,Z669,Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6400 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2826 63),(R (R Z7204 u82 82) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3760,(R (R Z7789 u44 44) u118 118),Z3760,Z3760⟩⟩,⟨⟨Z941,Z5397,Z941,Z941⟩,⟨Z2119,(R Z6676 u44 44),Z2119,Z2119⟩,⟨(R u127 Z3051 127),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4164⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4794,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1190 32),(R (R Z6046 u70 70) u88 88),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2351,(R (R Z7013 u70 70) u116 116),Z2351,Z2351⟩,⟨(R u127 Z3263 127),(R Z7563 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5038 u76 76) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1482,(R (R Z6228 u82 82) u118 118),Z1482,Z1482⟩,⟨(R u49 Z2548 49),(R Z7123 u44 44),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3575,(R (R Z7676 u28 28) u118 118),Z3575,Z3575⟩⟩,⟨⟨(R Z719 u70 70),Z5205,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1813 u100 100),(R Z6452 u28 28),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2882 u40 40),(R Z7223 u82 82),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3813,(R (R Z7843 u44 44) u116 116),Z3813,Z3813⟩⟩,⟨⟨(R (R Z991 u4 4) u28 28),Z5416,(R (R Z991 u4 4) u28 28),(R (R Z991 u4 4) u28 28)⟩,⟨Z2154,(R (R Z6887 u70 70) u88 88),Z2154,Z2154⟩,⟨Z3113,(R Z7374 u116 116),Z3113,Z3113⟩,Z4268⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4845 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1285 u90 90),(R Z6102 u82 82),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u102 Z2383 102),(R Z7045 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3318,(R Z7594 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z510 u90 90),Z5075,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1507 26),Z6292,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2636 113),Z7151,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3637,(R Z7703 u118 118),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z747 79),Z5297,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1907 102),Z6536,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2956 113),(R (R Z7243 u44 44) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3866⟩,⟨⟨Z1070,Z5500,Z1070,Z1070⟩,⟨Z2176,(R (R (R Z6905 u28 28) u70 70) u82 82),Z2176,Z2176⟩,⟨(R u127 Z3163 127),(R Z7442 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4704,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1091,Z5836,Z1091,Z1091⟩,⟨Z2230,(R (R Z6948 u70 70) u88 88),Z2230,Z2230⟩,⟨(R Z3224 u118 118),(R (R Z7517 u44 44) u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4917 u76 76) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1369,(R Z6162 u118 118),Z1369,Z1369⟩,⟨(R u49 Z2510 49),(R (R Z7090 u44 44) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3418,(R Z7633 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z622 15),Z5135,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6370 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2750 u118 118),(R Z7180 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3719,Z7758,Z3719,Z3719⟩⟩,⟨⟨(R u79 Z786 79),Z5346,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z6608,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R Z3015 u90 90),(R (R Z7278 u44 44) u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4761,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1155 u31 31),(R Z5863 u112 112),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2318,(R (R (R Z6980 u28 28) u70 70) u118 118),Z2318,Z2318⟩,⟨(R u127 Z3251 127),(R (R Z7543 u88 88) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4958 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6198 u82 82),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2535 113),(R Z7109 u28 28),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3496,(R Z7656 u28 28),Z3496,Z3496⟩⟩,⟨⟨Z690,(R Z5187 u112 112),Z690,Z690⟩,⟨Z1712,Z6408,Z1712,Z1712⟩,⟨(R u127 Z2841 127),(R (R Z7209 u82 82) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3764,(R Z7812 u116 116),Z3764,Z3764⟩⟩,⟨⟨Z951,Z5402,Z951,Z951⟩,⟨Z2131,(R Z6686 u44 44),Z2131,Z2131⟩,⟨(R u127 Z3062 127),(R Z7309 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4186⟩⟩,⟨⟨⟨(R u68 Z179 68),Z4798,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u32 Z1196 32),(R (R Z6056 u28 28) u70 70),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2358,(R (R (R Z7028 u44 44) u70 70) u116 116),Z2358,Z2358⟩,⟨(R u63 Z3267 63),(R Z7567 u28 28),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u26 Z471 26),(R Z5044 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1493,(R Z6240 u88 88),Z1493,Z1493⟩,⟨(R u113 Z2575 113),Z7127,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3593,(R (R (R Z7680 u28 28) u44 44) u118 118),Z3593,Z3593⟩⟩,⟨⟨(R Z723 u70 70),Z5215,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u36 Z1821 36),(R Z6460 u28 28),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z7227 u28 28) u82 82),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,⟨Z3823,(R (R Z7848 u44 44) u118 118),Z3823,Z3823⟩⟩,⟨⟨Z1025,Z5451,Z1025,Z1025⟩,⟨Z2163,(R Z6891 u70 70),Z2163,Z2163⟩,⟨(R Z3121 u116 116),(R (R Z7399 u28 28) u88 88),(R Z3121 u116 116),(R Z3121 u116 116)⟩,Z4292⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z4885 u112 112),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u26 Z1294 26),(R Z6114 u88 88),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2393,(R (R Z7050 u82 82) u116 116),Z2393,Z2393⟩,⟨Z3322,(R Z7607 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z518 15),Z5083,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z6312,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u36 Z2657 36),(R Z7161 u118 118),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3654,(R Z7723 u44 44),Z3654,Z3654⟩⟩,⟨⟨(R u79 Z751 79),(R Z5308 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6548,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u26 Z2972 26),(R Z7247 u82 82),(R u26 Z2972 26),(R u26 Z2972 26)⟩,Z3879⟩,⟨⟨Z1075,(R Z5505 u112 112),Z1075,Z1075⟩,⟨Z2180,(R (R Z6911 u70 70) u82 82),Z2180,Z2180⟩,⟨Z3177,(R Z7490 u88 88),Z3177,Z3177⟩,Z4468⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4656,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1080,(R Z5639 u112 112),Z1080,Z1080⟩,⟨Z2185,(R (R Z6916 u70 70) u82 82),Z2185,Z2185⟩,⟨Z3196,(R Z7500 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R Z271 u38 38),(R Z4894 u112 112),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u26 Z1305 26),Z6128,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7057,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3327,(R Z7621 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z551 79),Z5094,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1519 26),(R Z6342 u118 118),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u36 Z2667 36),(R Z7166 u44 44),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3668,Z7729,Z3668,Z3668⟩⟩,⟨⟨(R u79 Z757 79),Z5319,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2004 104),(R Z6562 u118 118),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2986,(R (R Z7255 u82 82) u118 118),Z2986,Z2986⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4732,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1096,(R Z5843 u112 112),Z1096,Z1096⟩,⟨Z2240,(R (R Z6955 u70 70) u88 88),Z2240,Z2240⟩,⟨(R Z3229 u118 118),(R Z7523 u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4934 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1381,(R Z6176 u82 82),Z1381,Z1381⟩,⟨(R u49 Z2524 49),(R Z7095 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3439,(R (R Z7641 u28 28) u118 118),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z647 79),Z5173,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),(R Z6386 u88 88),(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨(R Z2777 u38 38),(R (R Z7188 u82 82) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3745,(R Z7763 u116 116),Z3745,Z3745⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5356,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2104,(R Z6620 u116 116),Z2104,Z2104⟩,⟨(R u63 Z3023 63),(R (R Z7283 u44 44) u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4769,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1177 u88 88),Z5872,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2342,(R Z6995 u70 70),Z2342,Z2342⟩,⟨(R u127 Z3256 127),(R Z7556 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4964 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1469 u31 31),(R (R Z6214 u44 44) u82 82),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2541,(R (R Z7115 u28 28) u116 116),Z2541,Z2541⟩,⟨Z3517,(R Z7663 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z703,Z5195,Z703,Z703⟩,⟨(R Z1762 u100 100),(R Z6430 u44 44),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 Z2852 127),(R (R Z7214 u82 82) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3774,(R (R Z7835 u44 44) u118 118),Z3774,Z3774⟩⟩,⟨⟨Z967,(R Z5408 u112 112),Z967,Z967⟩,⟨Z2141,Z6700,Z2141,Z2141⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z7338 u28 28) u44 44),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,Z4242⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z4808,(R (R (R u68 Z192 68) u76 76) u100 100),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨Z1235,(R (R Z6082 u44 44) u70 70),Z1235,Z1235⟩,⟨(R Z2370 u38 38),(R Z7037 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3272 63),(R (R Z7576 u28 28) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z481,(R Z5054 u76 76),Z481,Z481⟩,⟨Z1499,Z6262,Z1499,Z1499⟩,⟨(R u49 Z2597 49),(R Z7135 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3617,(R (R (R Z7685 u28 28) u116 116) u118 118),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z735 15),(R Z5243 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1893 u38 38),(R Z6492 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2940 113),(R (R (R Z7233 u28 28) u44 44) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3847⟩,⟨⟨Z1053,(R Z5490 u112 112),Z1053,Z1053⟩,⟨Z2169,(R (R Z6898 u70 70) u116 116),Z2169,Z2169⟩,⟨(R u63 Z3128 63),(R (R Z7409 u88 88) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4661,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1084,(R Z5689 u112 112),Z1084,Z1084⟩,⟨Z2189,(R (R Z6932 u70 70) u88 88),Z2189,Z2189⟩,⟨Z3201,(R (R Z7506 u28 28) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z302 15),(R Z4900 u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R u26 Z1311 26) u28 28),Z6140,(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7082 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3375,(R Z7626 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R Z562 u76 76),(R Z5098 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1536,(R (R Z6356 u28 28) u88 88),Z1536,Z1536⟩,⟨(R u49 Z2707 49),(R (R Z7170 u116 116) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3684,(R Z7736 u44 44),Z3684,Z3684⟩⟩,⟨⟨(R u15 Z762 15),(R Z5323 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2010 104),Z6572,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3002,(R (R Z7262 u82 82) u116 116),Z3002,Z3002⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4744 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R Z5848 u112 112),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z6968 u70 70) u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u63 Z3237 63),(R (R Z7528 u88 88) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),(R Z4944 u76 76),(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨Z1390,(R Z6184 u82 82),Z1390,Z1390⟩,⟨(R u113 Z2528 113),(R Z7102 u44 44),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3458,(R Z7646 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z658 79),Z5177,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6394 u88 88) u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2808 63),(R (R Z7200 u82 82) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3756,(R Z7768 u118 118),Z3756,Z3756⟩⟩,⟨⟨Z917,(R Z5393 u112 112),Z917,Z917⟩,⟨Z2112,(R Z6656 u44 44),Z2112,Z2112⟩,⟨(R u127 Z3045 127),(R (R Z7287 u82 82) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4132⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4787,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1184 32),(R Z6038 u70 70),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2347,(R Z7000 u70 70),Z2347,Z2347⟩,⟨(R u127 Z3260 127),(R (R Z7560 u44 44) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5001 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1479,(R (R Z6222 u82 82) u116 116),Z1479,Z1479⟩,⟨(R u49 Z2545 49),Z7119,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3536,(R (R Z7673 u28 28) u44 44),Z3536,Z3536⟩⟩,⟨⟨Z713,Z5202,Z713,Z713⟩,⟨Z1791,(R Z6440 u116 116),Z1791,Z1791⟩,⟨Z2874,(R Z7218 u82 82),Z2874,Z2874⟩,⟨Z3797,(R (R Z7840 u116 116) u118 118),Z3797,Z3797⟩⟩,⟨⟨Z974,(R Z5413 u112 112),Z974,Z974⟩,⟨Z2145,(R Z6710 u118 118),Z2145,Z2145⟩,⟨Z3107,Z7352,Z3107,Z3107⟩,Z4262⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4812,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1274,(R (R Z6094 u70 70) u118 118),Z1274,Z1274⟩,⟨Z2380,(R Z7042 u82 82),Z2380,Z2380⟩,⟨(R u127 Z3292 127),(R Z7586 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z5069 u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u32 Z1503 32),(R Z6282 u116 116),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2633 113),(R Z7147 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3632,(R Z7694 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z744 79),(R Z5288 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1900 102),(R Z6524 u116 116),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2952 113),(R (R Z7237 u28 28) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3861⟩,⟨⟨Z1063,Z5496,Z1063,Z1063⟩,⟨Z2173,(R (R Z6902 u70 70) u82 82),Z2173,Z2173⟩,⟨(R u127 Z3153 127),(R (R Z7429 u28 28) u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4355 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4684,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R Z5819 u112 112),Z1088,Z1088⟩,⟨Z2219,(R (R Z6944 u70 70) u118 118),Z2219,Z2219⟩,⟨Z3216,(R (R (R Z7510 u28 28) u88 88) u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z320 15),(R Z4904 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1356,Z6156,Z1356,Z1356⟩,⟨(R Z2478 u40 40),(R Z7086 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3395,(R (R Z7630 u116 116) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z590 u4 4) u28 28) u44 44),(R Z5123 u112 112),(R (R (R Z590 u4 4) u28 28) u44 44),(R (R (R Z590 u4 4) u28 28) u44 44)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6364 u88 88),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2743 113),(R (R Z7176 u28 28) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3703,Z7755,Z3703,Z3703⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5340,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6592 u116 116),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z3012,(R (R Z7269 u82 82) u116 116),Z3012,Z3012⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4750 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1130,(R Z5857 u112 112),Z1130,Z1130⟩,⟨Z2295,(R (R Z6976 u28 28) u70 70),Z2295,Z2295⟩,⟨(R u127 Z3248 127),(R (R Z7537 u88 88) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u104 (R u68 Z386 68) 104),(R Z4949 u76 76),(R u104 (R u68 Z386 68) 104),(R u104 (R u68 Z386 68) 104)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6192 u82 82),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2532 113),Z7106,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3489,(R (R Z7650 u28 28) u118 118),Z3489,Z3489⟩⟩,⟨⟨Z671,(R Z5183 u112 112),Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6402 u28 28),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2834 127),(R (R Z7205 u82 82) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3761,(R Z7796 u118 118),Z3761,Z3761⟩⟩,⟨⟨Z948,(R Z5399 u112 112),Z948,Z948⟩,⟨Z2121,(R (R Z6680 u44 44) u116 116),Z2121,Z2121⟩,⟨(R u127 Z3056 127),(R (R Z7291 u82 82) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4795 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1191 32),(R (R Z6048 u70 70) u88 88),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2352,(R (R Z7022 u44 44) u70 70),Z2352,Z2352⟩,⟨Z3264,(R (R (R Z7564 u88 88) u116 116) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z455,(R Z5039 u76 76),Z455,Z455⟩,⟨Z1490,(R Z6230 u82 82),Z1490,Z1490⟩,⟨(R u49 Z2549 49),Z7124,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3578,(R Z7677 u28 28),Z3578,Z3578⟩⟩,⟨⟨Z720,Z5206,Z720,Z720⟩,⟨(R Z1814 u100 100),(R Z6454 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2883 u40 40),(R (R Z7224 u82 82) u116 116),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3814,(R Z7845 u44 44),Z3814,Z3814⟩⟩,⟨⟨(R u68 Z1004 68),Z5417,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2155,(R Z6888 u70 70),Z2155,Z2155⟩,⟨Z3116,(R (R Z7389 u44 44) u116 116),Z3116,Z3116⟩,Z4282⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4846,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1286 u90 90),(R Z6104 u82 82),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2384,(R Z7047 u82 82),Z2384,Z2384⟩,⟨Z3319,Z7596,Z3319,Z3319⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5076,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1510,(R Z6294 u88 88),Z1510,Z1510⟩,⟨(R Z2645 u116 116),(R Z7158 u44 44),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3639,(R Z7707 u44 44),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z748 79),(R Z5299 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1923,Z6538,Z1923,Z1923⟩,⟨(R u113 Z2958 113),(R Z7244 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3868⟩,⟨⟨Z1071,Z5502,Z1071,Z1071⟩,⟨Z2177,(R (R Z6906 u70 70) u82 82),Z2177,Z2177⟩,⟨(R u127 Z3164 127),Z7443,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4712 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1092,Z5838,Z1092,Z1092⟩,⟨Z2235,(R (R Z6949 u70 70) u88 88),Z2235,Z2235⟩,⟨(R Z3225 u118 118),(R Z7518 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4918 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1370,(R Z6164 u118 118),Z1370,Z1370⟩,⟨(R u49 Z2514 49),(R Z7091 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3420,(R Z7634 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z632 15),Z5137,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6372 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2755,(R (R Z7183 u44 44) u82 82),Z2755,Z2755⟩,⟨Z3721,(R Z7759 u44 44),Z3721,Z3721⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5348 u112 112),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z2083,(R Z6610 u44 44),Z2083,Z2083⟩,⟨(R Z3016 u90 90),(R Z7279 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4764 u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1167,(R Z5865 u112 112),Z1167,Z1167⟩,⟨Z2327,(R (R Z6981 u28 28) u70 70),Z2327,Z2327⟩,⟨(R u127 Z3252 127),(R Z7545 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4959 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,(R Z6200 u82 82),Z1447,Z1447⟩,⟨(R u113 Z2536 113),(R Z7110 u28 28),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3498,(R (R Z7658 u28 28) u118 118),Z3498,Z3498⟩⟩,⟨⟨Z691,(R Z5189 u112 112),Z691,Z691⟩,⟨(R Z1737 u38 38),Z6410,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2846 127),(R (R (R Z7210 u44 44) u82 82) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3765,(R (R Z7815 u116 116) u118 118),Z3765,Z3765⟩⟩,⟨⟨Z952,(R Z5404 u112 112),Z952,Z952⟩,⟨Z2133,(R Z6688 u44 44),Z2133,Z2133⟩,⟨(R u127 Z3063 127),(R (R Z7315 u44 44) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4188⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z4800,(R (R u68 Z188 68) u76 76),(R (R u68 Z188 68) u76 76)⟩,⟨(R u32 Z1197 32),(R Z6060 u70 70),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2360,(R (R (R Z7029 u44 44) u70 70) u118 118),Z2360,Z2360⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7568 u28 28),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z472,(R (R Z5047 u76 76) u112 112),Z472,Z472⟩,⟨Z1494,Z6242,Z1494,Z1494⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),Z7131,(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3613,(R (R Z7681 u28 28) u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z727 15),Z5216,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R u36 (R Z1840 u4 4) 36) u40 40) u44 44),(R (R Z6474 u28 28) u44 44),(R (R (R u36 (R Z1840 u4 4) 36) u40 40) u44 44),(R (R (R u36 (R Z1840 u4 4) 36) u40 40) u44 44)⟩,⟨Z2912,(R (R Z7228 u28 28) u82 82),Z2912,Z2912⟩,⟨Z3829,(R (R Z7849 u116 116) u118 118),Z3829,Z3829⟩⟩,⟨⟨Z1046,Z5452,Z1046,Z1046⟩,⟨Z2164,(R Z6893 u70 70),Z2164,Z2164⟩,⟨(R Z3122 u116 116),(R Z7400 u88 88),(R Z3122 u116 116),(R Z3122 u116 116)⟩,Z4294⟩⟩,⟨⟨⟨Z259,Z4886,Z259,Z259⟩,⟨(R u26 Z1295 26),(R Z6116 u88 88),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u102 Z2394 102),(R (R Z7051 u82 82) u118 118),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3323,(R Z7609 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z519 15),(R Z5084 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 Z1514 32),(R Z6330 u44 44),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u36 Z2659 36),Z7162,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3660,(R (R Z7724 u44 44) u116 116),Z3660,Z3660⟩⟩,⟨⟨(R u79 Z752 79),(R Z5309 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R Z6552 u44 44),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨Z2977,(R Z7251 u82 82),Z2977,Z2977⟩,Z3880⟩,⟨⟨Z1076,Z5506,Z1076,Z1076⟩,⟨Z2181,(R (R (R Z6912 u44 44) u70 70) u82 82),Z2181,Z2181⟩,⟨Z3183,(R Z7491 u88 88),Z3183,Z3183⟩,(R Z4500 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28501 ok28501)
