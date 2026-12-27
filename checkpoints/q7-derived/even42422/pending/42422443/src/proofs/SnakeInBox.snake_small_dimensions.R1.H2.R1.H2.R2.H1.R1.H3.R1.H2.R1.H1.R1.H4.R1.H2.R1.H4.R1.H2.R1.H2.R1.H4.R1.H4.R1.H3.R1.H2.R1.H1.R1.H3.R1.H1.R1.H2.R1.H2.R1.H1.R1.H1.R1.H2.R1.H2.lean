import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s34831 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 891794095449096212) (lf 57349)) (node (lf 1400995) (lf 8265096187314162008080) (lf 1400995) (lf 1400995)) (node (lf 7047028745) (lf 138550679928886) (lf 7047028745) (lf 7047028745)) (node (lf 15503777959) (lf 1004411579963850794) (lf 15503777959) (lf 15503777959))) (node (node (lf 756683911430455428) (lf 3441009) (lf 765703203366191142) (lf 756683911430455428)) (node (lf 90068884532267570048622626) (lf 981901273039798296) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 62128917192777) (lf 1135024762163740744) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880275) (lf 1004423676470984774) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 11544059948) (lf 1098987173078532166) (lf 5570453523)) (node (lf 7583686673) (lf 774711502401011752) (lf 7583686673) (lf 7583686673)) (node (lf 15034138836) (lf 860290892048072712) (lf 15034138836) (lf 15034138836)) (node (lf 141303956185273) (lf 9002677715489687502856) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85837127663781805736280084) (lf 774698303697911824) (lf 1099005860212703312) (lf 85837127663781805736280084)) (node (lf 138001260109995) (lf 138550008840236) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 909808494965243924) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 7453223273088327909388) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335435) (lf 3178821) (lf 9003001981259928535060) (lf 1335435)) (node (lf 1368103) (lf 10469212184) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 117661569302606) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136904835899561) (lf 1004413779524010034) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624500363) (lf 3187075) (lf 1044926379995037734) (lf 13624500363)) (node (lf 4094009387) (lf 94568469331996) (lf 4094009387) (lf 4094009387)) (node (lf 120410819158163) (lf 9298122896727891165262) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724936103172250566740) (lf 111057922941002) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10182981046450943836164) (lf 13087719478) (lf 891816085681651772) (lf 10182981046450943836164)) (node (lf 133603213631667) (lf 119858042454056) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410684874907) (lf 122604674187272) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 8560036922513145774088) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414157133615939732) (lf 756683907067609104) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11658900734477227884572) (lf 927836088755142700) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 942187) (lf 860278799299035172) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 990893082487259148) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3195219) (lf 846777896021753892) (lf 11074084997)) (node (lf 8486322024707362447522) (lf 11543085080) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315628045) (lf 138553095848026) (lf 7315628045) (lf 7315628045)) (node (lf 1126030764498567338) (lf 12819300432) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 774704907479523466) (lf 878287698908119056) (lf 846770195682263082) (lf 774704907479523466)) (node (lf 59926403915789) (lf 123155772080156) (lf 59926403915789) (lf 59926403915789)) (node (lf 7852499029) (lf 1135024762163953750) (lf 7852499029) (lf 7852499029)) (node (lf 8121147447) (lf 1044950569250971730) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159239) (lf 981891933365026870) (lf 990895279363031100) (lf 12282159239)) (node (lf 101717107957911) (lf 8265069178910537269288) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321749) (lf 860290892316508172) (lf 6510321749) (lf 6510321749)) (node (lf 139105067049149) (lf 1098979473275912200) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1826977) (lf 95667175669776) (lf 1826977) (lf 1826977)) (node (lf 175930450870304) (lf 102266258800686) (lf 175930450870304) (lf 175930450870304)) (node (lf 8929278100447367282850) (lf 1044940127917113380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 76973062357004) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 8560181053094384680996) (lf 13355901063)) (node (lf 92919941079177) (lf 95665028186136) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465225) (lf 9298113878533520130106) (lf 5436465225) (lf 5436465225)) (node (lf 1076488969238724782) (lf 945860937725395004) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187857) (lf 13086818328) (lf 1044932977064804402) (lf 1187857)) (node (lf 96218744414351) (lf 8043735265026314502172) (lf 96218744414351) (lf 96218744414351)) (node (lf 47834326425623) (lf 860264503768612872) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693419988264583272) (lf 134153237332076) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10537361547) (lf 1008919577168183374) (lf 990902974870585418) (lf 10537361547)) (node (lf 136351858475176) (lf 7822203208151649861676) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103322218709) (lf 1044957718492545036) (lf 139103322218709) (lf 139103322218709)) (node (lf 974959) (lf 1098953083654373384) (lf 974959) (lf 974959))) (node (node (lf 2214797329) (lf 9664593936) (lf 2214797329) (lf 2214797329)) (node (lf 127008023109831) (lf 963865985285799982) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 945860936248999974) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 6936741465019331723284) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 8117477200926966628372) (lf 155659)) (node (lf 10773348923201055662114) (lf 8265105194513416765456) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 6107553867) (lf 12483166266) (lf 6107553867) (lf 6107553867)) (node (lf 66527500754985) (lf 945849386612178986) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1138699) (lf 3178869) (lf 101166210482214) (lf 1138699)) (node (lf 96218878664843) (lf 136347495825432) (lf 96218878664843) (lf 96218878664843)) (node (lf 1728595) (lf 1135026961187029064) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 108858899685446) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 927848737165393964) (lf 115461069619280) (lf 14161191059)) (node (lf 925741) (lf 6862972514117985091624) (lf 925741) (lf 925741)) (node (lf 16644833492) (lf 909832137216704520) (lf 16644833492) (lf 16644833492)) (node (lf 8389615723) (lf 6936714436824497684488) (lf 8389615723) (lf 8389615723))) (node (node (lf 103914386186381) (lf 954842291477086224) (lf 9003056058540317540434) (lf 103914386186381)) (node (lf 9224227824150620029098) (lf 819749697698054188) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450695248) (lf 122605479264276) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067553) (lf 747674509326467084) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 6936723459416915230756) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 85769423388696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 761931) (lf 136353267253326) (lf 761931) (lf 761931)) (node (lf 1117020816129425576) (lf 990896933328093234) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 3020136461) (lf 3416479) (lf 8560280133385698639910) (lf 3020136461)) (node (lf 59926403964965) (lf 95667980976156) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605092909203) (lf 1117005965339525198) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028069) (lf 115455096930384) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85771907383428) (lf 14228676692) (lf 909830484191166524) (lf 85771907383428)) (node (lf 1089973376620322978) (lf 138549740404776) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029675162) (lf 666609717040283660) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889558125) (lf 6936741458422261956616) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 270359) (lf 756683909751963664) (lf 270359) (lf 270359)) (node (lf 139100905906333) (lf 954857686519414828) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990885) (lf 1004400584444756004) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 846753701128798220) (lf 3350935) (lf 3350935)))) (node (node (node (lf 738671712145571973) (lf 3359063) (lf 945857087824085028) (lf 738671712145571973)) (node (lf 1384489) (lf 927836086473162776) (lf 1384489) (lf 1384489)) (node (lf 43435743043599) (lf 16643981424) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194605) (lf 122609640865874) (lf 7584194605) (lf 7584194605))) (node (node (lf 3154239499) (lf 13087408144) (lf 909820588586516522) (lf 3154239499)) (node (lf 103915460059277) (lf 819740901605031964) (lf 103915460059277) (lf 103915460059277)) (node (lf 16443416787) (lf 1117012562409291866) (lf 16443416787) (lf 16443416787)) (node (lf 16712130775) (lf 1098993770618060882) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330320810210796666888) (lf 113262784528456) (lf 909835981749305414) (lf 10330320810210796666888)) (node (lf 100617327796375) (lf 9298113868637915480104) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 909832137485139980) (lf 6510321693) (lf 6510321693)) (node (lf 139104664395965) (lf 8560136001704948105224) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1826971) (lf 8264925050528321617936) (lf 1826971) (lf 1826971)) (node (lf 696393) (lf 11677859886) (lf 696393) (lf 696393)) (node (lf 860261) (lf 1098983323445657636) (lf 860261) (lf 860261)) (node (lf 3391773) (lf 1044912086612508684) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40133852209159) (lf 3162467) (lf 909817291930681380) (lf 40133852209159)) (node (lf 128104447402121) (lf 15033171992) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412361) (lf 1008919572671742024) (lf 53331750412361) (lf 53331750412361)) (node (lf 8657969257) (lf 105015977803836) (lf 8657969257) (lf 8657969257))) (node (node (lf 79724190736521) (lf 119859854393368) (lf 1098976173398786098) (lf 79724190736521)) (node (lf 855780147877691534) (lf 9298113862040845713436) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16577650899) (lf 860277697908342792) (lf 16577650899) (lf 16577650899)) (node (lf 16712130805) (lf 6124949611188743929864) (lf 16712130805) (lf 16712130805))) (node (node (lf 14698111123) (lf 963886881576763476) (lf 990902975944425546) (lf 14698111123)) (node (lf 33539064487979) (lf 9150368781461153497132) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520916) (lf 1098983321835044876) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105591) (lf 9003056017858387312648) (lf 2105591) (lf 2105591))) (node (node (lf 6509830161) (lf 7822257235954015617040) (lf 6509830161) (lf 6509830161)) (node (lf 963883583311200390) (lf 1008901981559586862) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274535) (lf 1004423674323501094) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 8560090972305744085012) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1044916484390387732) (lf 1204357)) (node (lf 95119098552453) (lf 8265123208911926280208) (lf 95119098552453) (lf 95119098552453)) (node (lf 58829979607051) (lf 14227767368) (lf 58829979607051) (lf 58829979607051)) (node (lf 66528037642281) (lf 1044928579018416170) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9597722763) (lf 3252619) (lf 8560136018197622521894) (lf 9597722763)) (node (lf 129205167055019) (lf 756690504137375772) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470404365078758055954) (lf 138546787516488) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 66528306159701) (lf 111057050402890) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14161240211) (lf 1008900885470511148) (lf 134152767570000) (lf 14161240211)) (node (lf 925713) (lf 8264925063722461151272) (lf 925713) (lf 925713)) (node (lf 50033349713947) (lf 945860934235734024) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599027) (lf 738665112927502344) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914654638221) (lf 85771570872336) (lf 103914654638221) (lf 103914654638221)) (node (lf 1548349) (lf 9150422824656682041388) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450596896) (lf 990873288258060308) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1056889) (lf 6936741460621285212172) (lf 1056889) (lf 1056889)))) (node (node (node (lf 73733) (lf 3424585) (lf 747687705345048612) (lf 73733)) (node (lf 100617059377319) (lf 837761893560287256) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315480589) (lf 14227996756) (lf 7315480589) (lf 7315480589)) (node (lf 7315742795) (lf 105015306715186) (lf 7315742795) (lf 7315742795))) (node (node (lf 95118293049483) (lf 3359103) (lf 8560090984400371990570) (lf 95118293049483)) (node (lf 4094009381) (lf 783712104586002460) (lf 4094009381) (lf 4094009381)) (node (lf 8929206032956583854226) (lf 9150566961834990714964) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618513108) (lf 12818677840) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 954848892909928580) (lf 1335408) (lf 945859281344397372) (lf 954848892909928580)) (node (lf 1499191) (lf 837761897184313384) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 860278797688422412) (lf 6510321755) (lf 6510321755)) (node (lf 68727329235005) (lf 801715505831755784) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 778267) (lf 6715389541134645952528) (lf 778267) (lf 778267)) (node (lf 1135011022429847708) (lf 9150566939844758159404) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1990887) (lf 1004411579561197604) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 891789699281633292) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 1098979475154960420) (lf 4765048839)) (node (lf 2751782921) (lf 1008900880973791256) (lf 2751782921) (lf 2751782921)) (node (lf 131405532717255) (lf 1008906378532159542) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 127555697705055) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745239183) (lf 1008895936393117712) (lf 93465736773674) (lf 11745239183)) (node (lf 95119165653132) (lf 963856087936204828) (lf 95119165653132) (lf 95119165653132)) (node (lf 134704470319253) (lf 1135043453861691504) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781975) (lf 120953527591004) (lf 16577781975) (lf 16577781975))) (node (node (lf 1261025489527668744) (lf 123156241842248) (lf 1044943972181082182) (lf 1261025489527668744)) (node (lf 9076653869361651925158) (lf 981877085260431400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556701) (lf 945860934504169484) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606779068) (lf 891787500258377736) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1564815) (lf 100065222246416) (lf 1564815) (lf 1564815)) (node (lf 47834058006599) (lf 8043618181331607306286) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693605) (lf 1004400584578973734) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 7748371182666264117268) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926082057) (lf 3178857) (lf 90167201890340) (lf 40134926082057)) (node (lf 128105521160329) (lf 954865381221548056) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412305) (lf 1008922871206674504) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679251) (lf 1099000917242314812) (lf 7852679251) (lf 7852679251))) (node (node (lf 79724123619464) (lf 878301993364799516) (lf 990895284463304764) (lf 79724123619464)) (node (lf 8781505959233624260750) (lf 1008892085954936860) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116164807) (lf 1004393985495842824) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130745) (lf 8559919828922833928200) (lf 16712130745) (lf 16712130745))) (node (node (lf 1286173) (lf 116561319690324) (lf 990907372917112912) (lf 1286173)) (node (lf 11585104749883086422042) (lf 11543314476) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1135028616763703452) (lf 747678908379611156) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056439) (lf 7748299120674179547148) (lf 2056439) (lf 2056439))) (node (node (lf 15100813457) (lf 1008885487811231760) (lf 15100813457) (lf 15100813457)) (node (lf 5436416071) (lf 1135002771931398190) (lf 5436416071) (lf 5436416071)) (node (lf 16040927463) (lf 105014501408806) (lf 16040927463) (lf 16040927463)) (node (lf 3326251) (lf 1044936278552674324) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 8560235087493820203028) (lf 1204359)) (node (lf 1026915284316102818) (lf 1134986279256981520) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 129206509461643) (lf 917576) (lf 129206509461643) (lf 129206509461643)) (node (lf 108807751488355205487820840) (lf 105015709941810) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476787339) (lf 3449251) (lf 909818389563260966) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 756690506821730332) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410953392339) (lf 9298113889528636407886) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724936103172250681444) (lf 1004423676739420234) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 46730922074131) (lf 11678277678) (lf 120958627971164) (lf 46730922074131)) (node (lf 63225878437907) (lf 102265856147496) (lf 63225878437907) (lf 63225878437907)) (node (lf 121510733439179) (lf 1004423672310235144) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 7453232278088559411208) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730837) (lf 9150287701274697891856) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860061) (lf 94565516771372) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 105013293449236) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 846777894411141132) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 172037) (lf 3408207) (lf 765702101975515172) (lf 172037)) (node (lf 127005875314855) (lf 92366493253656) (lf 127005875314855) (lf 127005875314855)) (node (lf 7315529741) (lf 14362214486) (lf 7315529741) (lf 7315529741)) (node (lf 16040943787) (lf 108864470450246) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049477) (lf 3506559) (lf 101166479147050) (lf 95118293049477)) (node (lf 7315365933) (lf 10469572636) (lf 7315365933) (lf 7315365933)) (node (lf 64327672045651) (lf 1135023662652325972) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135041812513980628) (lf 134148203995216) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5838675991) (lf 16913031292) (lf 1098981670956695612) (lf 5838675991)) (node (lf 1396180759362289702) (lf 981877083783888936) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 51133398294557) (lf 860285394758287372) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672121417788) (lf 101164197216264) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319067) (lf 8264916043329066860560) (lf 1319067) (lf 1319067)) (node (lf 1564855) (lf 9298167914032467279916) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 122606553006116) (lf 1925315) (lf 1925315)) (node (lf 3293461) (lf 9002920912068589207564) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 8117414159328276348964) (lf 13355786375)) (node (lf 7046766629) (lf 11677319192) (lf 7046766629) (lf 7046766629)) (node (lf 999912930287337614) (lf 1116992771199991862) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943791) (lf 134155385372788) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222791) (lf 94568939094040) (lf 8117414167024857743410) (lf 11745222791)) (node (lf 1433647) (lf 1134992876326420508) (lf 1433647) (lf 1433647)) (node (lf 134705007206549) (lf 12819300447) (lf 134705007206549) (lf 134705007206549)) (node (lf 2039929) (lf 127556167499880) (lf 2039929) (lf 2039929))) (node (node (lf 3959660571) (lf 136352529055816) (lf 1044943972449714246) (lf 3959660571)) (node (lf 136901614297257) (lf 9298275998224501112872) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709890977949) (lf 990868890211549196) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056887) (lf 945830694042075144) (lf 1056887) (lf 1056887))) (node (node (lf 2214830105) (lf 116557896908816) (lf 2214830105) (lf 2214830105)) (node (lf 12027664488512367419398) (lf 95665028399150) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16443580645) (lf 1004406082137194534) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 747678907372978196) (lf 3195173) (lf 3195173)))) (node (node (node (lf 92918464454791) (lf 3178861) (lf 9003056033251550101540) (lf 92918464454791)) (node (lf 1044936279962468488) (lf 123151745351704) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5436416017) (lf 981902372551442504) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 108858027147334) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 981891931620196380) (lf 108863999836230) (lf 1204243)) (node (lf 7583686701) (lf 6420241649148895789096) (lf 7583686701) (lf 7583686701)) (node (lf 16711868629) (lf 860285394489851912) (lf 16711868629) (lf 16711868629)) (node (lf 16712114409) (lf 7305577260705321746440) (lf 16712114409) (lf 16712114409))) (node (node (lf 51129237020685) (lf 117660831318102) (lf 1044956066809086032) (lf 51129237020685)) (node (lf 103916399583387) (lf 119858310889516) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 122607895740436) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 6272631652368769122316) (lf 2023663) (lf 2023663))) (node (node (lf 352291) (lf 8265069165716397735952) (lf 352291) (lf 352291)) (node (lf 44535120453641) (lf 116560447045686) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 860285396771553322) (lf 16040911047) (lf 16040911047)) (node (lf 3162419) (lf 8117414150532183326740) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 8560181044298291658772) (lf 155653)) (node (lf 1466531) (lf 954842293356625936) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 12482838586) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 909832139498405930) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92368171745412) (lf 3457393) (lf 801731998506172454) (lf 92368171745412)) (node (lf 90068884478223274941366282) (lf 116555749425176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750363153) (lf 1008926169741606984) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880243) (lf 1044943978019749958) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 13087637548) (lf 111063023091786) (lf 10134659219)) (node (lf 368681) (lf 9297933724652820332584) (lf 368681) (lf 368681)) (node (lf 136354475983060) (lf 846751503112175624) (lf 136354475983060) (lf 136354475983060)) (node (lf 17249018041) (lf 6125057697579801018376) (lf 17249018041) (lf 17249018041))) (node (node (lf 85837127663781805736280076) (lf 783705503086870544) (lf 134148204101712) (lf 85837127663781805736280076)) (node (lf 138001260109979) (lf 819749695013699628) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827031) (lf 1004413777510744084) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 738667310071709708) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597579) (lf 3195205) (lf 1044916484659019796) (lf 1597579)) (node (lf 30239724216359) (lf 85766739034136) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 119860592590926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355080093924) (lf 105015306485810) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1155085) (lf 3219847) (lf 91266713518118) (lf 1155085)) (node (lf 3020251149) (lf 774704902646890524) (lf 3020251149) (lf 3020251149)) (node (lf 133604958691475) (lf 8265123242996786741326) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104933028083) (lf 122609103372362) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981046451145187332) (lf 13087752250) (lf 8117459208518689669180) (lf 10182981046451145187332)) (node (lf 133602945163411) (lf 123156577386536) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003407855771) (lf 1098983321566609416) (lf 138003407855771) (lf 138003407855771)) (node (lf 9298289549712696230074) (lf 747672312182259720) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117414157133615939724) (lf 7822176171160722800656) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916399599773) (lf 9150512896649229615148) (lf 103916399599773) (lf 103916399599773)) (node (lf 13060808272824844976162) (lf 1004393987374891044) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3187075) (lf 1044936278015803404) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3277139) (lf 891813892295540772) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 819749693805658136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 15033303136) (lf 1695823) (lf 1695823)) (node (lf 7584194667) (lf 12348809296) (lf 7584194667) (lf 7584194667))) (node (node (lf 774704907278172292) (lf 774708755769425936) (lf 891806190077001770) (lf 774704907278172292)) (node (lf 59927477723149) (lf 10469900316) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241820693) (lf 1008926170815397978) (lf 6241820693) (lf 6241820693)) (node (lf 7986667575) (lf 115461539594322) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 107214598438966) (lf 9003002003250161090620) (lf 14429642887)) (node (lf 135802102669491) (lf 927833889731887144) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057749) (lf 1004406080392364044) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719069) (lf 7305757404690416893960) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269911) (lf 6862972500923845558288) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 11677532206) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 105014367191076) (lf 1876069) (lf 1876069)) (node (lf 3473689) (lf 1098955282677628940) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 891802893421166628) (lf 13356032135)) (node (lf 128104447402149) (lf 12214255640) (lf 128104447402149) (lf 128104447402149)) (node (lf 6510223439) (lf 1135009369001164858) (lf 6510223439) (lf 6510223439)) (node (lf 7584194665) (lf 990896933999181884) (lf 7584194665) (lf 7584194665))) (node (node (lf 1140957193) (lf 113262784528408) (lf 97863783284786) (lf 1140957193)) (node (lf 131403384971431) (lf 8265096193911231774748) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856248672278) (lf 1004379691844468744) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693423836756623464) (lf 134148204101727) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 12550643867) (lf 1008919579315667022) (lf 1044946171204337738) (lf 12550643867)) (node (lf 136351858475176) (lf 7895990184446622285868) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890928797) (lf 105012756578316) (lf 123709890928797) (lf 123709890928797)) (node (lf 974943) (lf 9002956938666584981512) (lf 974943) (lf 974943))) (node (node (lf 270361) (lf 136349106503696) (lf 270361) (lf 270361)) (node (lf 118211393151111) (lf 8265123225404600696878) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449944167) (lf 945847187588923430) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 765693305882492948) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 9518673074317735018500) (lf 3440955) (lf 909808495837659156) (lf 9518673074317735018500)) (node (lf 88255274378863047984037892) (lf 963849492611383312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7181295691) (lf 136351925076026) (lf 7181295691) (lf 7181295691)) (node (lf 57731273269289) (lf 990896932791222314) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 2885787659) (lf 3277173) (lf 1044936279760633894) (lf 2885787659)) (node (lf 129204361732267) (lf 138546787516440) (lf 129204361732267) (lf 129204361732267)) (node (lf 50033618231379) (lf 123152819290184) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224480056519836713138) (lf 122608834936902) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 954870334929666092) (lf 120958627840080) (lf 12013723795)) (node (lf 7583670289) (lf 783718698971414568) (lf 7583670289) (lf 7583670289)) (node (lf 1794139) (lf 1004413776705437704) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 7305649318299359805448) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572230797) (lf 981863889643962384) (lf 1098999263142969436) (lf 121506572230797)) (node (lf 9224227824150620029082) (lf 9150404810258172526636) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12986944728738600452128) (lf 945860935041040404) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1056893) (lf 8560036924712169029644) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1089541) (lf 3162439) (lf 7453232293481722200100) (lf 1089541)) (node (lf 88859811120685952419553314) (lf 1134992876326060056) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 893003) (lf 117661971955796) (lf 893003) (lf 893003)) (node (lf 136355080093864) (lf 990889780932476978) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 1044926380263669798) (lf 80999653353768227677749252)) (node (lf 33538124898317) (lf 783712101901647900) (lf 33538124898317) (lf 33538124898317)) (node (lf 8929206034056162730178) (lf 1135020364117442638) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028053) (lf 120952655151184) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 954848892909928580) (lf 14362894422) (lf 8117477222917199183932) (lf 954848892909928580)) (node (lf 1089971177395601554) (lf 819747498674798632) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029609626) (lf 1004384090159480844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558077) (lf 765686708812726280) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 778273) (lf 9297915697060171284496) (lf 778273) (lf 778273)) (node (lf 103916332482716) (lf 9298113870836938735660) (lf 103916332482716) (lf 103916332482716)) (node (lf 1876163) (lf 105015709827108) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 8560136003903971360780) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3424599) (lf 990893084097871908) (lf 1105927)) (node (lf 2751782949) (lf 954857684640038936) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644900102929465414) (lf 16912449648) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389500973) (lf 120959098355804) (lf 8389500973) (lf 8389500973))) (node (node (lf 5301985295) (lf 107212047974416) (lf 945849385739747370) (lf 5301985295)) (node (lf 103915460010125) (lf 7822257242551085383708) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916693) (lf 1135026961187209306) (lf 14295916693) (lf 14295916693)) (node (lf 16712130743) (lf 1044956072647655516) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261025489527685140) (lf 116559171977288) (lf 8560199086184591867974) (lf 1261025489527685140)) (node (lf 135801968418983) (lf 8043744278822639026216) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057693) (lf 909804096918732812) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975708) (lf 846751503984590856) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1237135) (lf 783705507516235792) (lf 1237135) (lf 1237135)) (node (lf 598021) (lf 136351119769646) (lf 598021) (lf 598021)) (node (lf 7047258149) (lf 1099000915631702052) (lf 7047258149) (lf 7047258149)) (node (lf 3440925) (lf 1098955282677858316) (lf 3440925) (lf 3440925)))) (node (node (node (lf 22541666230281) (lf 3195235) (lf 945846087204864036) (lf 22541666230281)) (node (lf 101716168319113) (lf 917528) (lf 101716168319113) (lf 101716168319113)) (node (lf 62127843434569) (lf 113257214492744) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584161873) (lf 103361341546556) (lf 7584161873) (lf 7584161873))) (node (node (lf 88520417976457) (lf 13087146008) (lf 891816092660973628) (lf 88520417976457)) (node (lf 1071961176664260774) (lf 8265123215508996046876) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134423) (lf 1004392885984198664) (lf 14430134423) (lf 14430134423)) (node (lf 136905775554745) (lf 828739306377019400) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550627467) (lf 981901280086278228) (lf 9003002010946742485066) (lf 12550627467)) (node (lf 67624059232307) (lf 9297942734051098345516) (lf 67624059232307) (lf 67624059232307)) (node (lf 1008927827197329564) (lf 1099000914021089292) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105583) (lf 1098953083654602760) (lf 2105583) (lf 2105583))) (node (node (lf 794657) (lf 954842291477479440) (lf 794657) (lf 794657)) (node (lf 1035941177349128326) (lf 9150593962542034059310) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927719) (lf 1044940128051331110) (lf 7449927719) (lf 7449927719)) (node (lf 3326247) (lf 101165002522644) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 81371108868116) (lf 1335429)) (node (lf 125905692598437) (lf 981863891120898064) (lf 125905692598437) (lf 125905692598437)) (node (lf 12175328519692063694858) (lf 14362001480) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 62129453998121) (lf 105014769844266) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10403029131) (lf 3375481) (lf 846767996659007526) (lf 10403029131)) (node (lf 6862972516324592599178) (lf 7822176177757792567324) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12470512451469814947858) (lf 7896161339924160348238) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 68727597867109) (lf 945866978798223434) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161436819) (lf 94568939651116) (lf 990907379091210322) (lf 14161436819)) (node (lf 11216124825265393434640) (lf 783718701655769128) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 67626072629275) (lf 945830694914506760) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980599019) (lf 9002749773083725561864) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506840682637) (lf 702640711539064848) (lf 121506840682637) (lf 121506840682637)) (node (lf 4094124077) (lf 927836086473392172) (lf 4094124077) (lf 4094124077)) (node (lf 17248821469) (lf 1004423673115541524) (lf 17248821469) (lf 17248821469)) (node (lf 8657969249) (lf 765688907835981836) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483134469) (lf 3457353) (lf 828755800930730020) (lf 2483134469)) (node (lf 96218610196615) (lf 92363808899096) (lf 96218610196615) (lf 96218610196615)) (node (lf 761937) (lf 136353669906516) (lf 761937) (lf 761937)) (node (lf 7315742763) (lf 122607492759602) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321394720901) (lf 3383707) (lf 846777896424407082) (lf 86321394720901)) (node (lf 3020201997) (lf 9297942725255005323292) (lf 3020201997) (lf 3020201997)) (node (lf 8929206034056095482002) (lf 1008922872280514644) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 7248535632) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 116558702747780) (lf 1597552) (lf 990895278289190972) (lf 116558702747780)) (node (lf 30239992635415) (lf 927833887450136616) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057755) (lf 1004393985764278284) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 8560090965708674318344) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 188431) (lf 6862963493724590800912) (lf 188431) (lf 188431)) (node (lf 1135011022429847708) (lf 9298140892434703007788) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892547) (lf 909832139095752740) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 909804095912099852) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 7305757420083579682852) (lf 9597689991)) (node (lf 7046766631) (lf 94565516541976) (lf 7046766631) (lf 7046766631)) (node (lf 113813078204559) (lf 100063074910262) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449960527) (lf 12819300460) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892722831) (lf 1008913528579162128) (lf 9002956957358282653738) (lf 13892722831)) (node (lf 103365704237196) (lf 981870486714122268) (lf 103365704237196) (lf 103365704237196)) (node (lf 16443482325) (lf 105012756471820) (lf 16443482325) (lf 16443482325)) (node (lf 16577781943) (lf 122610311331932) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 123158389325896) (lf 108858899562566) (lf 1269787)) (node (lf 9076653869361651925142) (lf 1008898683024703528) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369885) (lf 945832893937762316) (lf 8389369885) (lf 8389369885)) (node (lf 1139548161054572732) (lf 9002902895471056437256) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1826959) (lf 102264245534736) (lf 1826959) (lf 1826959)) (node (lf 56630151028807) (lf 8264979110216524578862) (lf 56630151028807) (lf 56630151028807)) (node (lf 958565) (lf 105015709843494) (lf 958565) (lf 958565)) (node (lf 3490079) (lf 8117306064141126238228) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605864921497911300) (lf 3211625) (lf 1098968476817162276) (lf 79791760605864921497911300)) (node (lf 828755251310133384) (lf 116553870278680) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62127843434513) (lf 116555749425224) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679219) (lf 909835989198389318) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662170764) (lf 927848736091652124) (lf 1044938479991849020) (lf 87970662170764)) (node (lf 3154485289) (lf 9298167905236374257692) (lf 3154485289) (lf 3154485289)) (node (lf 118211661586583) (lf 860280996443275272) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283625) (lf 630578721870413832) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 33537051025429) (lf 1117009268907638868) (lf 1044950569250865232) (lf 33537051025429)) (node (lf 103916399648939) (lf 113261241024556) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232471708) (lf 860280997248581652) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2056431) (lf 666609717912698892) (lf 2056431) (lf 2056431))) (node (node (lf 123156108116112) (lf 79172353982480) (lf 123156108116112) (lf 123156108116112)) (node (lf 7047028807) (lf 102266795671606) (lf 7047028807) (lf 7047028807)) (node (lf 16577798375) (lf 122606687453222) (lf 16577798375) (lf 16577798375)) (node (lf 3178801) (lf 101165002752020) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 9002956945263654748180) (lf 1335431)) (node (lf 8412490009117514285188) (lf 756690501989793816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1053962173398212802) (lf 16643981384) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 108807456308923179341512744) (lf 860290894866645042) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624270987) (lf 3473785) (lf 8560199068592405823526) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 9150341751067296202780) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605092925651) (lf 8043744299713359953998) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936103172250681428) (lf 1044946171204460618) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 46731190542357) (lf 13087653934) (lf 1098999267706437724) (lf 46731190542357)) (node (lf 11289920813158002606098) (lf 11274879016) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003542139083) (lf 1044909887320743944) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 747672310303211528) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719730829) (lf 6346436645261274316816) (lf 121508719730829) (lf 121508719730829)) (node (lf 4094009373) (lf 1116987273641525292) (lf 4094009373) (lf 4094009373)) (node (lf 942181) (lf 81371108990996) (lf 942181) (lf 942181)) (node (lf 17249050849) (lf 891813890684928012) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 303109) (lf 3440975) (lf 8560054952304818077732) (lf 303109)) (node (lf 100617059360903) (lf 1116985074618007576) (lf 100617059360903) (lf 100617059360903)) (node (lf 893021) (lf 123159932829786) (lf 893021) (lf 893021)) (node (lf 16846250187) (lf 108863999959110) (lf 16846250187) (lf 16846250187))) (node (node (lf 6346382602072256233604) (lf 3539327) (lf 846770193803214890) (lf 6346382602072256233604)) (node (lf 7315234829) (lf 113260167282716) (lf 7315234829) (lf 7315234829)) (node (lf 7852433491) (lf 981902374027870294) (lf 7852433491) (lf 7852433491)) (node (lf 1135043461982748884) (lf 990907379560972370) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5838921751) (lf 107214598111286) (lf 945859283089244220) (lf 5838921751)) (node (lf 1396180759362289686) (lf 1008898681950765096) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 8389369947) (lf 1004400582834143244) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792886373586534460) (lf 990893082218823688) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319063) (lf 774698308261478416) (lf 1319063) (lf 1319063)) (node (lf 1564847) (lf 1116987273641852972) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 945860936114782244) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 945832893065330700) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 8560136017098110894116) (lf 11208351879)) (node (lf 57727112224777) (lf 95662343831576) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770998050958) (lf 1135007169977909302) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911055) (lf 1004411581171810364) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706439) (lf 107213926793240) (lf 846774593728774194) (lf 13892706439)) (node (lf 3154468903) (lf 7822347314543632957468) (lf 3154468903) (lf 3154468903)) (node (lf 1098999269653364884) (lf 127556167467103) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926621122665) (lf 127550597431391) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6107144219) (lf 138549404860488) (lf 9003056051943247773766) (lf 6107144219)) (node (lf 12416630952) (lf 95669054717996) (lf 12416630952) (lf 12416630952)) (node (lf 139103053766869) (lf 1004423672578670604) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056863) (lf 990866690986868744) (lf 1056863) (lf 1056863))) (node (node (lf 2214830097) (lf 117657408552976) (lf 2214830097) (lf 2214830097)) (node (lf 12027736546106405347334) (lf 1135002771931070510) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15638241445) (lf 1004411579695415334) (lf 15638241445) (lf 15638241445)) (node (lf 3227941) (lf 7748380189865518874644) (lf 3227941) (lf 3227941)))) (node (node (node (lf 92918464454789) (lf 3244397) (lf 1098968476817391652) (lf 92918464454789)) (node (lf 1044936279962452104) (lf 7516782616) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7584096337) (lf 1008923970718318664) (lf 7584096337) (lf 7584096337)) (node (lf 16846332147) (lf 122608834707526) (lf 16846332147) (lf 16846332147))) (node (node (lf 1543675923) (lf 107212853608476) (lf 990900782021443654) (lf 1543675923)) (node (lf 385065) (lf 94569274638376) (lf 385065) (lf 385065)) (node (lf 16711950551) (lf 105015709597704) (lf 16711950551) (lf 16711950551)) (node (lf 136905641238713) (lf 666607517010395144) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51131384569877) (lf 1008926174237950042) (lf 120953527566416) (lf 51131384569877)) (node (lf 138001394393259) (lf 123156845821996) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 860290892853379092) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 828752500785184780) (lf 2023647) (lf 2023647))) (node (node (lf 417827) (lf 927820695592353808) (lf 417827) (lf 417827)) (node (lf 57729259986953) (lf 117659958689846) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 105015709876266) (lf 16040911015) (lf 16040911015)) (node (lf 3195187) (lf 8560136008302017871892) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 90119) (lf 3506487) (lf 891794097328144404) (lf 90119)) (node (lf 1351717) (lf 9150539902853831098384) (lf 1351717) (lf 1351717)) (node (lf 12101532530700077023240) (lf 116560715481146) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1908841) (lf 105014769614890) (lf 1908841) (lf 1908841))) (node (node (lf 92368641532038) (lf 3482023) (lf 8560090982201348735014) (lf 92368641532038)) (node (lf 90068884532266470469812234) (lf 1008926169741606936) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843385361) (lf 119854284357704) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846315731) (lf 1044943972181205062) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403094675) (lf 878301994438541356) (lf 990902981044699210) (lf 10403094675)) (node (lf 3020234769) (lf 95668786282536) (lf 3020234769) (lf 3020234769)) (node (lf 16644751572) (lf 891817738707189768) (lf 16644751572) (lf 16644751572)) (node (lf 16712016057) (lf 6272631650169745866760) (lf 16712016057) (lf 16712016057))) (node (node (lf 86322065875085) (lf 9663873040) (lf 9003002015344788996178) (lf 86322065875085)) (node (lf 138001260044443) (lf 7600878308063751618604) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827023) (lf 105013293219860) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 8560027917512914272268) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335443) (lf 3260741) (lf 9003056024455457079316) (lf 1335443)) (node (lf 30239724199943) (lf 954848888546885656) (lf 30239724199943) (lf 30239724199943)) (node (lf 663627) (lf 123159127523406) (lf 663627) (lf 663627)) (node (lf 1117020816129425576) (lf 97862910869554) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1946296333) (lf 3375485) (lf 8560235097389424853030) (lf 1946296333)) (node (lf 7315234859) (lf 8264916049926136627228) (lf 7315234859) (lf 7315234859)) (node (lf 133605361377491) (lf 9150566958536455831630) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641320661) (lf 1098989372571549770) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117108525670547) (lf 1597512) (lf 8560181066288524214332) (lf 117108525670547)) (node (lf 133603213598867) (lf 11275206696) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675210) (lf 1099000913752653832) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 9002758780282980319240) (lf 2072701) (lf 2072701))) (node (node (lf 8117414155484147122316) (lf 8043537100045640073232) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139100906021037) (lf 9298086849239174463532) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892581) (lf 860280998322323492) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 101164465881100) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3293523) (lf 909828290805055524) (lf 11074117765)) (node (lf 8486322021408760414342) (lf 837764092583575576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523139655) (lf 136354475212896) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389501035) (lf 14966784080) (lf 8389501035) (lf 8389501035))) (node (node (lf 774704907479523460) (lf 878297594512916496) (lf 8560181056392919564330) (lf 774704907479523460)) (node (lf 103915460059301) (lf 136349911810076) (lf 103915460059301) (lf 103915460059301)) (node (lf 7852433429) (lf 9150593986731289870426) (lf 7852433429) (lf 7852433429)) (node (lf 16712130803) (lf 115455969452114) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429905047) (lf 107214866546746) (lf 1044938474891575356) (lf 14429905047)) (node (lf 101717107859607) (lf 8043735271623384268840) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767837) (lf 891789698409218060) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719037) (lf 846751502105542664) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269903) (lf 783705504831881232) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 116559910174766) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 90167202013220) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 9002956940865608237068) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 909817290051633188) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 589848) (lf 101716168335497) (lf 101716168335497)) (node (lf 7583965263) (lf 954876376337989704) (lf 7583965263) (lf 7583965263)) (node (lf 8657969261) (lf 1004423675799896124) (lf 8657969261) (lf 8657969261))) (node (node (lf 5435957261) (lf 117658683621400) (lf 1098976173398556722) (lf 5435957261)) (node (lf 131403384971407) (lf 954848890426392604) (lf 131403384971407) (lf 131403384971407)) (node (lf 12618104422856248573974) (lf 666607518017028104) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1693423836756607080) (lf 134155384815724) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 14698127515) (lf 113260637323342) (lf 111057922818122) (lf 14698127515)) (node (lf 16644513960) (lf 8264925065921484406828) (lf 16644513960) (lf 16644513960)) (node (lf 139103322218653) (lf 76973062479884) (lf 139103322218653) (lf 139103322218653)) (node (lf 14093889000144529899614) (lf 8560280116893024223240) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 6509830169) (lf 138548129792016) (lf 6509830169) (lf 6509830169)) (node (lf 127007486173319) (lf 981880383795314734) (lf 127007486173319) (lf 127007486173319)) (node (lf 7986815079) (lf 1004418176765280294) (lf 7986815079) (lf 7986815079)) (node (lf 3211559) (lf 765693307761541140) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 945837291111841812) (lf 1106053)) (node (lf 10773348921001831055364) (lf 9150548910053085855760) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7181393995) (lf 138550948364346) (lf 7181393995) (lf 7181393995)) (node (lf 66527500738633) (lf 1004423674591936554) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5033287691) (lf 3309941) (lf 846767994779959334) (lf 5033287691)) (node (lf 102815948431499) (lf 6420223628153316507676) (lf 102815948431499) (lf 102815948431499)) (node (lf 63228026216531) (lf 1117015860944044104) (lf 63228026216531) (lf 63228026216531)) (node (lf 2007157) (lf 1098987173548294214) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 963877534184423468) (lf 127555697705040) (lf 14161207443)) (node (lf 335889) (lf 7822203205952626606120) (lf 335889) (lf 335889)) (node (lf 51133398278219) (lf 74773166686216) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 738665111048454152) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521223348365) (lf 79172353589264) (lf 1099005860212736104) (lf 88521223348365)) (node (lf 9224227824150619963546) (lf 9297978762848117375020) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450695200) (lf 945837291984273428) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034801) (lf 747674511205515276) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 747687703466000420) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 783718697226534936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 614413) (lf 119860995244116) (lf 614413) (lf 614413)) (node (lf 136355080077480) (lf 1004423675128807474) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 86321394720907) (lf 3506557) (lf 9003056034351061729318) (lf 86321394720907)) (node (lf 59927477723179) (lf 7822203199355556839452) (lf 59927477723179) (lf 59927477723179)) (node (lf 8043744303020015894674) (lf 963886876006727764) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641205973) (lf 127556167467088) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 116558702747794) (lf 14631329882) (lf 909830486070214716) (lf 116558702747794)) (node (lf 1089973376418857106) (lf 837761894499958824) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956382669815962) (lf 860277698176778252) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 8560054936911655288840) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 221207) (lf 6420241635954756255760) (lf 221207) (lf 221207)) (node (lf 138551150198956) (lf 9150548925446248644652) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876131) (lf 860290893927120932) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 846753703007846412) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 1044936279626416164) (lf 2617319431)) (node (lf 22542605918217) (lf 963864884028997656) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465358) (lf 138555109113976) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623630630956) (lf 122610311954524) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9731956875) (lf 927831143100301328) (lf 990885382684540970) (lf 9731956875)) (node (lf 846771849111306380) (lf 837755300114546716) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134705007206611) (lf 1117015860944175200) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880279) (lf 1044956066809110620) (lf 16577880279) (lf 16577880279))) (node (node (lf 1261021641035644936) (lf 117660831105096) (lf 909835983628353606) (lf 1261021641035644936)) (node (lf 135801968320663) (lf 963862686750916648) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369941) (lf 1004413776973873164) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609606975676) (lf 891787498379329544) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1564823) (lf 9150368766067990708240) (lf 1564823) (lf 1564823)) (node (lf 1459221260487163908) (lf 138550143057966) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7852630117) (lf 1004396186532397094) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 6272631656766815633428) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133852274697) (lf 3309923) (lf 990882084149657636) (lf 40133852274697)) (node (lf 128105521160357) (lf 16643981336) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535523123217) (lf 963886874261880904) (lf 44535523123217) (lf 44535523123217)) (node (lf 111225898279995991999184976) (lf 122608163848252) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 720655664502898824) (lf 878296495806578716) (lf 909830491170488380) (lf 720655664502898824)) (node (lf 1071961176664260750) (lf 981870488190664732) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16577650887) (lf 860278797419986952) (lf 16577650887) (lf 16577650887)) (node (lf 16712130793) (lf 6936606350433440595976) (lf 16712130793) (lf 16712130793))) (node (node (lf 14698111115) (lf 1008922877850550356) (lf 1044946171472969802) (lf 14698111115)) (node (lf 32439015923739) (lf 100067101294636) (lf 32439015923739) (lf 32439015923739)) (node (lf 9298167940976811344028) (lf 860277698713649172) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105567) (lf 7453151215494289850380) (lf 2105567) (lf 2105567))) (node (node (lf 10805813393) (lf 963849490866438160) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575395639430) (lf 9298167915131978907694) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 1044926379995160614) (lf 7986798631) (lf 7986798631)) (node (lf 3162411) (lf 945857086750343188) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1098959680724140052) (lf 1597573)) (node (lf 125905424130181) (lf 1008885488885170192) (lf 125905424130181) (lf 125905424130181)) (node (lf 129207314800843) (lf 14630469704) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500509225) (lf 122606955888682) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476770955) (lf 3408249) (lf 891803991053746214) (lf 11476770955)) (node (lf 8633913991695816810658) (lf 8043537106642709839900) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12470512453668838203410) (lf 8043735292514105196622) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 68727597867093) (lf 1004418179181199434) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7748434236364146507923) (lf 1116987276527599660) (lf 1044950574619754578) (lf 7748434236364146507923)) (node (lf 1466419) (lf 9297942731852075089960) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 1004418174752014344) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 6272640657369000624136) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386137229) (lf 7822122127965194256400) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094124061) (lf 954857684640268332) (lf 4094124061) (lf 4094124061)) (node (lf 15101304993) (lf 1044940126843371540) (lf 15101304993) (lf 15101304993)) (node (lf 1056881) (lf 765688909715030028) (lf 1056881) (lf 1056881)))) (node (node (node (lf 106501) (lf 3162443) (lf 6936741473815424745508) (lf 106501)) (node (lf 127005338443943) (lf 981877083783626776) (lf 127005338443943) (lf 127005338443943)) (node (lf 893009) (lf 138552693194836) (lf 893009) (lf 893009)) (node (lf 7181262891) (lf 1098983324385181746) (lf 7181262891) (lf 7181262891))) (node (node (lf 95117487743109) (lf 3408255) (lf 101166478917674) (lf 95117487743109)) (node (lf 7315234853) (lf 100066027552796) (lf 7315234853) (lf 7315234853)) (node (lf 1744981) (lf 9298167936022699835476) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863572) (lf 14966161488) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1237015) (lf 16644333688) (lf 1044938474622943292) (lf 1237015)) (node (lf 65424633258023) (lf 954855485617012776) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555816989) (lf 860280996711710732) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 846777894142705672) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 778263) (lf 774698305577123856) (lf 778263) (lf 778263)) (node (lf 138551150084252) (lf 1008900882047959084) (lf 138551150084252) (lf 138551150084252)) (node (lf 1892515) (lf 105014366961700) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 8117477196528920117260) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 7453331372673524531236) (lf 10134560903)) (node (lf 57727112241161) (lf 1116987273641295896) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717199) (lf 954863184077553718) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449731119) (lf 14966784108) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222795) (lf 89619862257680) (lf 1044928579286925354) (lf 11745222795)) (node (lf 846771849111306380) (lf 1008892084880998428) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14832803989) (lf 105013293342740) (lf 14832803989) (lf 14832803989)) (node (lf 16577650871) (lf 1098999268176199772) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946378259) (lf 10939662408) (lf 1098987168514834502) (lf 1946378259)) (node (lf 9076653869361651826838) (lf 9298167911833444024360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890978005) (lf 1004418175020449804) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153060609204125884) (lf 909801896888844296) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8191210140627507527822) (lf 9664266256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 43435608825863) (lf 837765195719196718) (lf 43435608825863) (lf 43435608825863)) (node (lf 7852564517) (lf 122607895887910) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 738671709997269012) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760605869320014209030) (lf 3309929) (lf 8117513238520078680100) (lf 79791760605869320014209030)) (node (lf 1044936279962468516) (lf 117653516124184) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6510223433) (lf 1117009263874179144) (lf 6510223433) (lf 6510223433)) (node (lf 8255332403) (lf 1004413780866187334) (lf 8255332403) (lf 8255332403))) (node (node (lf 87970662170760) (lf 954870333855924252) (lf 103366441926716) (lf 87970662170760)) (node (lf 385069) (lf 1116978477548830748) (lf 385069) (lf 385069)) (node (lf 9076798001593970114710) (lf 765686709819359240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018101) (lf 6124985639985762959368) (lf 17249018101) (lf 17249018101))) (node (node (lf 33537319477269) (lf 1135023667417153620) (lf 115455969345616) (lf 33537319477269)) (node (lf 103916399648923) (lf 116559775957036) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 860285395295158292) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 9002677717688710758412) (lf 2056415) (lf 2056415))) (node (node (lf 303139) (lf 1116971880478736400) (lf 303139) (lf 303139)) (node (lf 4899528713) (lf 12214403126) (lf 4899528713) (lf 4899528713)) (node (lf 15638257863) (lf 1098983323579875366) (lf 15638257863) (lf 15638257863)) (node (lf 3211569) (lf 1098979474081218580) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 8560280123490093989908) (lf 1597575)) (node (lf 1026913085091496068) (lf 774704900767711256) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 981897982089117834) (lf 16912449608) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 108807751456828358694338600) (lf 891817741525762098) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476885643) (lf 3506553) (lf 909818391442309158) (lf 11476885643)) (node (lf 1417261) (lf 9297915703657241051164) (lf 1417261) (lf 1417261)) (node (lf 118211795902611) (lf 963883577471844430) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724918087124272316500) (lf 1044957722653294666) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 83418980732527781374738436) (lf 954870335063883822) (lf 127555697737832) (lf 83418980732527781374738436)) (node (lf 11289920815357025861650) (lf 116559507521576) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733373595) (lf 105012488142856) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 7748380183268449107976) (lf 16846250203) (lf 16846250203))) (node (node (lf 6936696433977169445004) (lf 6420223621556246741008) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8389107757) (lf 1135001672419442732) (lf 8389107757) (lf 8389107757)) (node (lf 876647) (lf 122605479493652) (lf 876647) (lf 876647)) (node (lf 17249018081) (lf 909828289194442764) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9463472261) (lf 3490127) (lf 765702103854563364) (lf 9463472261)) (node (lf 127005875364007) (lf 1134999473395925016) (lf 127005875364007) (lf 127005875364007)) (node (lf 761869) (lf 14630649946) (lf 761869) (lf 761869)) (node (lf 16846250155) (lf 122608835559494) (lf 16846250155) (lf 16846250155))) (node (node (lf 702640716170477700) (lf 1597475) (lf 8117414162626811232298) (lf 702640716170477700)) (node (lf 33538124849165) (lf 116558702215196) (lf 33538124849165) (lf 33538124849165)) (node (lf 5704933397) (lf 1008923971792142422) (lf 5704933397) (lf 5704933397)) (node (lf 2023543) (lf 1004423677276291154) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 927848737836482614) (lf 9002956967253887303740) (lf 12282159251)) (node (lf 1396180759362191382) (lf 92366493515816) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 6241869853) (lf 105015709630476) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245789) (lf 1044936277747367944) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319055) (lf 9150359758868735950864) (lf 1319055) (lf 1319055)) (node (lf 499745) (lf 1135001672419770412) (lf 499745) (lf 499745)) (node (lf 1990851) (lf 1004418176631062564) (lf 1990851) (lf 1990851)) (node (lf 3375385) (lf 990868890010124300) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 846766897147379748) (lf 13355835527)) (node (lf 7046766601) (lf 927837185984806936) (lf 7046766601) (lf 7046766601)) (node (lf 1071978770998018190) (lf 102262098165818) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911023) (lf 105015977574460) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892968591) (lf 1597464) (lf 945853783786258482) (lf 13892968591)) (node (lf 7449468971) (lf 8043708243428550230044) (lf 7449468971) (lf 7449468971)) (node (lf 1761367) (lf 12818677855) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515496) (lf 127558314983528) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6107389979) (lf 138551552344136) (lf 1098987168515063878) (lf 6107389979)) (node (lf 136351858475176) (lf 6862972516317008347180) (lf 136351858475176) (lf 136351858475176)) (node (lf 121510733455517) (lf 1044940126306500620) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007735) (lf 1044909887320621064) (lf 1007735) (lf 1007735))) (node (node (lf 270365) (lf 119856431841296) (lf 270365) (lf 270365)) (node (lf 12027736550504451858438) (lf 927837188266770478) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16443547813) (lf 1004413778718703654) (lf 16443547813) (lf 16443547813)) (node (lf 3260709) (lf 8560036929110215540756) (lf 3260709) (lf 3260709)))) (node (node (node (lf 756683911430455428) (lf 3260781) (lf 6936741474914936373286) (lf 756683911430455428)) (node (lf 1400875) (lf 981897974504865816) (lf 1400875) (lf 1400875)) (node (lf 6510223377) (lf 117655261069384) (lf 6510223377) (lf 6510223377)) (node (lf 16443662547) (lf 945864786217418822) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422724115) (lf 783718705078321192) (lf 1044943977549987910) (lf 3422724115)) (node (lf 385041) (lf 774711499716657192) (lf 385041) (lf 385041)) (node (lf 16711950549) (lf 101164197339144) (lf 16711950549) (lf 16711950549)) (node (lf 16712114361) (lf 7748299118475156291592) (lf 16712114361) (lf 16712114361))) (node (node (lf 51131384569869) (lf 123156241973344) (lf 1098999263142838352) (lf 51131384569869)) (node (lf 138001394393243) (lf 11543642156) (lf 138001394393243) (lf 138001394393243)) (node (lf 778319) (lf 891817739512496148) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 6936714439023520940044) (lf 2023615) (lf 2023615))) (node (node (lf 1351843) (lf 7896161305839299887120) (lf 1351843) (lf 1351843)) (node (lf 7047094345) (lf 123157516910646) (lf 7047094345) (lf 7047094345)) (node (lf 16577781959) (lf 860290894329774122) (lf 16577781959) (lf 16577781959)) (node (lf 3309875) (lf 846758101054357524) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 155655) (lf 3522871) (lf 909808493958610964) (lf 155655)) (node (lf 10773096719422698307588) (lf 9298113855443775946768) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1663051) (lf 123157785346106) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 945860936517435434) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 92368641532036) (lf 3506545) (lf 846777896155971622) (lf 92368641532036)) (node (lf 102816082665643) (lf 123152819290136) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192721) (lf 1117012562409111624) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315699) (lf 108864469827654) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 927836092177694764) (lf 111063023321162) (lf 12013707411)) (node (lf 368657) (lf 6715398561528040243240) (lf 368657) (lf 368657)) (node (lf 16644833494) (lf 1004411577682149384) (lf 16644833494) (lf 16644833494)) (node (lf 9445854497302812360888) (lf 828752500516749320) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506572230805) (lf 79169669234704) (lf 1044950569519480914) (lf 121506572230805)) (node (lf 7010609527555859234970) (lf 8264961094718503436332) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843297) (lf 81370236452884) (lf 1843297) (lf 1843297)) (node (lf 8658067569) (lf 738667311950757900) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597587) (lf 3293509) (lf 828753601907441700) (lf 1597587)) (node (lf 56628540203047) (lf 1008892084880637976) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315529803) (lf 13825343566) (lf 7315529803) (lf 7315529803)) (node (lf 128108541542568) (lf 945860937054306354) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3020038157) (lf 3391869) (lf 9002956955159259398182) (lf 3020038157)) (node (lf 33538124898341) (lf 9150359765465805717532) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410953375891) (lf 1008919573745631310) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664576213) (lf 115461539381328) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108525670533) (lf 13826023502) (lf 891816087560699964) (lf 117108525670533)) (node (lf 837769598262853778) (lf 136350717116456) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8191345281055680184474) (lf 860268902083624972) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084845) (lf 828755799051681800) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8117414157133615890572) (lf 8264898028930557345808) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139100906021021) (lf 8265096202707324796972) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 860285396368900132) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 1098979473544347660) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 3342675) (lf 101166076264484) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 94562832187416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028197556295) (lf 138553498501216) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389533805) (lf 115461540216914) (lf 8389533805) (lf 8389533805))) (node (node (lf 5301739535) (lf 10939924496) (lf 891806191956049962) (lf 5301739535)) (node (lf 95119232770189) (lf 138548935098396) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832804051) (lf 9298167939321234718810) (lf 14832804051) (lf 14832804051)) (node (lf 16712130791) (lf 122609640243282) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870385950048390) (lf 102265521045562) (lf 1098981670956924988) (lf 963870385950048390)) (node (lf 135802102669479) (lf 954855487496159272) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389402717) (lf 1004411577950584844) (lf 8389402717) (lf 8389402717)) (node (lf 141304224522429) (lf 8117414143935113560072) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1564827) (lf 7822203192758487072784) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 123156980039726) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 122606553235492) (lf 7852597349) (lf 7852597349)) (node (lf 3522841) (lf 990868891083964428) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1122313) (lf 3539297) (lf 8560199067492894195748) (lf 1122313)) (node (lf 128105521160359) (lf 14227767320) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436465169) (lf 963883575726948424) (lf 5436465169) (lf 5436465169)) (node (lf 7584194641) (lf 1044940129527726140) (lf 7584194641) (lf 7584194641))) (node (node (lf 5435957257) (lf 117660831105048) (lf 1044932977333436466) (lf 5435957257)) (node (lf 131403384938639) (lf 9150539909450900865052) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134471) (lf 1004384089891045384) (lf 14430134471) (lf 14430134471)) (node (lf 136905775554793) (lf 6051162634893771505672) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550627475) (lf 113262784806990) (lf 1098989367538090058) (lf 12550627475)) (node (lf 1531963) (lf 783720900679024684) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 122604942622732) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105595) (lf 1044909887589253128) (lf 2105595) (lf 2105595))) (node (node (lf 270353) (lf 7822239221555506102288) (lf 270353) (lf 270353)) (node (lf 1035945575865442498) (lf 9298140893534214635566) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274567) (lf 990896932522786854) (lf 7047274567) (lf 7047274567)) (node (lf 3260711) (lf 801722102901522452) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3277117) (lf 990873288056635412) (lf 1138821)) (node (lf 10773348923200854310916) (lf 9298122862643030704144) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 13825065032) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642313) (lf 1044940128319766570) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5033517067) (lf 3342709) (lf 8117414160427787976742) (lf 5033517067)) (node (lf 102816082649227) (lf 92369446043676) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668972429395) (lf 136347495825480) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 68727597867123) (lf 1099000917913403462) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013756563) (lf 981879287706239020) (lf 12348915792) (lf 12013756563)) (node (lf 925737) (lf 7895990182247599030312) (lf 925737) (lf 925737)) (node (lf 67626072694859) (lf 122604673957896) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255135803) (lf 8560027915313891016712) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506840682645) (lf 6198808649475800924176) (lf 121506840682645) (lf 121506840682645)) (node (lf 9224227823600260169882) (lf 837764096207568940) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095471648) (lf 990896931314827284) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034785) (lf 9002758782482003574796) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 8560036937906308562980) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 11274616856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315628107) (lf 123159530176596) (lf 7315628107) (lf 7315628107)) (node (lf 1925227) (lf 1044940128856637490) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743115) (lf 3539325) (lf 801734197529428010) (lf 95117487743115)) (node (lf 59926403964941) (lf 8264925057125391384604) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929188018558074372242) (lf 8265123246295321624660) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 127550328922192) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 116558232961156) (lf 15033983072) (lf 9002920938456868274236) (lf 116558232961156)) (node (lf 8929061901273685835922) (lf 8043618178033072422952) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810525) (lf 1004392886252634124) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 765686710691774472) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 221199) (lf 94567664025616) (lf 221199) (lf 221199)) (node (lf 138551150198940) (lf 9298122878036193493036) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925351) (lf 891817740586237988) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 891789697402585100) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3539287) (lf 101166076493860) (lf 4764803079)) (node (lf 57727112241189) (lf 981879282806915096) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929432590) (lf 837769593765707830) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 127556168122472) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 954870333050617872) (lf 1044928579018293290) (lf 9731956871)) (node (lf 103365704237220) (lf 927827290380369948) (lf 103365704237220) (lf 103365704237220)) (node (lf 121510330785941) (lf 1135030259722092640) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880247) (lf 120959097733212) (lf 16577880247) (lf 16577880247))) (node (node (lf 1261025489527685128) (lf 119859854393416) (lf 990900775847329862) (lf 1261025489527685128)) (node (lf 7010591510958326464662) (lf 9298122875837170237480) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820701) (lf 76972189941772) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513900345000124) (lf 8560181037701221892104) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826967) (lf 9297942718657935556624) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 7822257252446690033710) (lf 1630279) (lf 1630279)) (node (lf 893029) (lf 860285396503117862) (lf 893029) (lf 893029)) (node (lf 3522845) (lf 738671708118220820) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40134926016521) (lf 3342691) (lf 1044925280483409956) (lf 40134926016521)) (node (lf 128104447385737) (lf 100063074762776) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192783) (lf 981901273039798344) (lf 62128917192783) (lf 62128917192783)) (node (lf 1990771) (lf 1098983325056270396) (lf 1990771) (lf 1990771))) (node (node (lf 720655664502898824) (lf 13087506460) (lf 103366441697340) (lf 720655664502898824)) (node (lf 1071961176664227982) (lf 9298140883638609985564) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430036119) (lf 747672311309844488) (lf 14430036119) (lf 14430036119)) (node (lf 136905775456441) (lf 630578719991365640) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698373275) (lf 116555749425187) (lf 1098989367538319434) (lf 14698373275)) (node (lf 11585104750433446215706) (lf 102266124582956) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1135030266232520860) (lf 860278798225293332) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105535) (lf 666609716033650700) (lf 2105535) (lf 2105535))) (node (node (lf 15100813469) (lf 981863889644355600) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 1116988373153480750) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 1044957720237375526) (lf 6912794663) (lf 6912794663)) (node (lf 3195179) (lf 990893083024130068) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 8117513229723985657876) (lf 1138823)) (node (lf 774711505958748292) (lf 1116971880479064080) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 120410416439435) (lf 15033172040) (lf 120410416439435) (lf 120410416439435)) (node (lf 108807751488355205487820872) (lf 1098983323848310826) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624254603) (lf 3424633) (lf 8560181054193896308774) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 8264898035527627112476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12470512453668972421138) (lf 954876378217087054) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 112434676557187077582389332) (lf 990902975072010314) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1220629) (lf 1116999921515298860) (lf 1098993770148298834) (lf 1220629)) (node (lf 63225878470707) (lf 100066832859176) (lf 63225878470707) (lf 63225878470707)) (node (lf 104576584825608357357895706) (lf 990896930509520904) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 6936723444023752441864) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572181645) (lf 702640714223419408) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107771) (lf 1008900880974020652) (lf 8389107771) (lf 8389107771)) (node (lf 1153045214564941984) (lf 1044916484390510612) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056865) (lf 801717704855011340) (lf 1056865) (lf 1056865)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 7305676355290286866468) (lf 2483200005)) (node (lf 100616656707719) (lf 1008898681950502936) (lf 100616656707719) (lf 100616656707719)) (node (lf 663565) (lf 123159664394326) (lf 663565) (lf 663565)) (node (lf 16040943819) (lf 105015978426428) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293082253) (lf 3441023) (lf 1044936280029069354) (lf 95118293082253)) (node (lf 4094009357) (lf 102265050841116) (lf 4094009357) (lf 4094009357)) (node (lf 6241820755) (lf 1117009263874408532) (lf 6241820755) (lf 6241820755)) (node (lf 1117027414004498644) (lf 134153237332048) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3691192343) (lf 16644595832) (lf 103361341423676) (lf 3691192343)) (node (lf 1396146124410372118) (lf 963862685005971496) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 6241869909) (lf 1004396184787566604) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672658288700) (lf 891813890416492552) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10551960966120767406094) (lf 7600833256674315042832) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1564859) (lf 9150593961442522431532) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 90166329475108) (lf 1990891) (lf 1990891)) (node (lf 3277077) (lf 909804097791148044) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 846766895268331556) (lf 11208302727)) (node (lf 2751766537) (lf 1135001672419213336) (lf 2751766537) (lf 2751766537)) (node (lf 1071978770998051014) (lf 1008906379606097974) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943823) (lf 134153237889140) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706443) (lf 107212048302096) (lf 101167015788594) (lf 13892706443)) (node (lf 103365704188044) (lf 85769423749148) (lf 103365704188044) (lf 103365704188044)) (node (lf 16443416725) (lf 105015306608690) (lf 16443416725) (lf 16443416725)) (node (lf 9150697582724241866934) (lf 1099000919389798492) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1946378251) (lf 13087146056) (lf 990900776921169990) (lf 1946378251)) (node (lf 9076653868811560468630) (lf 1134999473396514856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 990896930777956364) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056891) (lf 909801898767892488) (lf 1056891) (lf 1056891))) (node (node (lf 1318945) (lf 113259361976336) (lf 1318945) (lf 1318945)) (node (lf 12027736550504854519879) (lf 9297996778346138517550) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 827429) (lf 860290894061338662) (lf 827429) (lf 827429)) (node (lf 3178789) (lf 6936723450620822208532) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605869320014209028) (lf 3342697) (lf 1044925280752042020) (lf 79791760605869320014209028)) (node (lf 1044928033423917192) (lf 119852807815192) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7583965257) (lf 1135023662652096584) (lf 7583965257) (lf 7583965257)) (node (lf 7718199347) (lf 108864469598278) (lf 7718199347) (lf 7718199347))) (node (node (lf 87970662154376) (lf 963877533110681628) (lf 1098981675520393276) (lf 87970662154376)) (node (lf 3154485265) (lf 1134992876326748188) (lf 3154485265) (lf 3154485265)) (node (lf 15101255893) (lf 1004396184519131144) (lf 15101255893) (lf 15101255893)) (node (lf 141303956283577) (lf 6936642379230459625480) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 33537050976269) (lf 981902379597906006) (lf 1098993765584617552) (lf 33537050976269)) (node (lf 138001394393267) (lf 117659287601196) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 105015709696020) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 6125057699778824273932) (lf 2056383) (lf 2056383))) (node (node (lf 319523) (lf 1134986279256653840) (lf 319523) (lf 319523)) (node (lf 57729796874311) (lf 113261912113206) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 1099000915765919782) (lf 15638257831) (lf 15638257831)) (node (lf 3244337) (lf 846758099175309332) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 990873289130475540) (lf 1204363)) (node (lf 1026915284114751620) (lf 783712100156669976) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053955576127045770) (lf 116562057658446) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136904835915945) (lf 1004411580500721714) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624369291) (lf 3539321) (lf 945847186716491814) (lf 13624369291)) (node (lf 3020251173) (lf 6420241642551826022428) (lf 3020251173) (lf 3020251173)) (node (lf 133605361361107) (lf 9150548944137946316878) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936101522781798484) (lf 111063493083210) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182981044251920580612) (lf 107214061568046) (lf 134152767570028) (lf 10182981044251920580612)) (node (lf 102816619585683) (lf 117659019165736) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855819) (lf 74774039224328) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 8117315064743311228936) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117288054694580748428) (lf 92368640737296) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8389107741) (lf 8265069181109560524844) (lf 8389107741) (lf 8389107741)) (node (lf 942183) (lf 1098983322371915796) (lf 942183) (lf 942183)) (node (lf 141304157634784) (lf 101164465651724) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 10000343173) (lf 3162451) (lf 801730900873592868) (lf 10000343173)) (node (lf 6715398561535624495238) (lf 783720896249823256) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 892941) (lf 136354072559706) (lf 892941) (lf 892941)) (node (lf 15772246187) (lf 111063493705802) (lf 15772246187) (lf 15772246187))) (node (node (lf 774698310208405636) (lf 107212047581200) (lf 8560136020396645777450) (lf 774698310208405636)) (node (lf 59927477723173) (lf 119857237147676) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327135158293) (lf 1117010363386036310) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147479) (lf 1044950575089516626) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 954870335600754742) (lf 8560280145480326545468) (lf 14429642899)) (node (lf 101717107957927) (lf 1134999473396187176) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 122607895674892) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245757) (lf 101164197445640) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1564833) (lf 9297933711458680799248) (lf 1564833) (lf 1564833)) (node (lf 1056829) (lf 9298276000423524368428) (lf 1056829) (lf 1056829)) (node (lf 1990819) (lf 990896932388569124) (lf 1990819) (lf 1990819)) (node (lf 3408153) (lf 1044912086343876620) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 891802891542118436) (lf 11208417415)) (node (lf 101716168335525) (lf 1008901980485435416) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092016033906830) (lf 9150539925943575281722) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 103360469008444) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842263877932630150) (lf 107214597963800) (lf 990889780731052082) (lf 7600842263877932630150)) (node (lf 7449468967) (lf 927827292662120476) (lf 7449468967) (lf 7449468967)) (node (lf 65426781003847) (lf 134153237332063) (lf 65426781003847) (lf 65426781003847)) (node (lf 1693423836756623476) (lf 1099005865245966440) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10537361555) (lf 954876383787122766) (lf 945866977925791818) (lf 10537361555)) (node (lf 16644513974) (lf 783720897994670124) (lf 16644513974) (lf 16644513974)) (node (lf 139103053766813) (lf 1044912086343999500) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007711) (lf 74774039101448) (lf 1007711) (lf 1007711))) (node (node (lf 6509830173) (lf 123154966773776) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504854511622) (lf 954858786031042606) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 134155989721252) (lf 91265841102886) (lf 134155989721252) (lf 134155989721252)) (node (lf 3309861) (lf 9002758786880050085908) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79174032212100) (lf 3285391) (lf 765703201487142950) (lf 79174032212100)) (node (lf 32438747488267) (lf 113257214492696) (lf 32438747488267) (lf 32438747488267)) (node (lf 7583965201) (lf 1117010363385823304) (lf 7583965201) (lf 7583965201)) (node (lf 16443662515) (lf 1004418178912763974) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570207763) (lf 92369916395560) (lf 108864000065606) (lf 5570207763)) (node (lf 925743) (lf 8264916056523206393896) (lf 925743) (lf 925743)) (node (lf 136354475983060) (lf 122607895642120) (lf 136354475983060) (lf 136354475983060)) (node (lf 17249018089) (lf 8559955857719852957704) (lf 17249018089) (lf 17249018089))) (node (node (lf 85837127537679366701088780) (lf 136352529055856) (lf 127550597431376) (lf 85837127537679366701088780)) (node (lf 102816351084699) (lf 136350985551916) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843423) (lf 909832138022010900) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 7305649320498383061004) (lf 1958111) (lf 1958111))) (node (node (lf 1368227) (lf 8043735258429244735504) (lf 1368227) (lf 1368227)) (node (lf 5436416009) (lf 12214730806) (lf 5436416009) (lf 5436416009)) (node (lf 16577781927) (lf 1004406082405629994) (lf 16577781927) (lf 16577781927)) (node (lf 3326259) (lf 9002857866071852417044) (lf 3326259) (lf 3326259)))))))
set_option maxRecDepth 524288 in
private def p34831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x496a90fc203243d47ee1dc91faa3b707fc8ed52dd81ea016c12152db82964b6642f87c191321f0296bc10902614b5617480d925a7034403e52d180720f32967c4d70d694b362d886b2909b219442648039132200a965c05b03a94b261438386a58f08fc120800d0b4a0872962c69d079a3f7e413888c9fb73f6c7ef52c389aa04b2960c7b911194afe3c182e703a94af6031860107dd4aee06c80d500514ae62bb87970b19467e0b5919ea56f1e5c2a2811b255a491495944af878e12ba7edc4bb098a3f6a95ac5a501894ace0ee839502b20602958c0cd03a91f3e40f87ce8a2b0574387848b0a2916462bb85908dbb15dc3c7858d0dba4abe42f88979132225a956c57703be15142c652ab8bee18927dcc42b087e3ee28c2d021097a4612936c7690ee21d2a89ec039023e49b41e644af8d1212ba853c161016206727efcfdf097a429a7ffcfff097a44f2257c113095d4aa61e2863f0b810e2e1db838a8fe320443f852a7821212c2952c5830afe140a951c76b0ea14a8602b8244a53f16042c184aa8bff17fc2fd878298bf0a1c1c4431b83f60c6a573cae7072a317a94ec3c7021212ba83ac71707153f4e83a8fd1096e3f4a83ac4c3097a41d294dc3c7095d21d643a87af90b21eba94cc03f01054a5e1aa814101054a561e185f507d54a4e0ff85f704810e361db838ca5230edc38b838ca51f18fc05082989f2b07b405b80f285df0eec177421f83fa177410f4f919f2a3e441528fac9f2b0ae41508f94a3670adc8d9528d8b921872945c2eb2513197432c85c0a50f07e404582849f6b3ed4943842b1f8d4a1e2148fb4a50b10042e483cca50707f412f8353048d3ed67db843b1f694a0607280e71dd549fe02381289f1709741288f8aa4fb3c8c1298f66a4f707e40478284a4f307f41659272904f216441352778bba1aca3dcc8590f7149d60228216a4e7011410f52718dfa0d92937c74909a61ad2936c8290f7720443dd526b8b5e16c439152698b4e16a439151bd8c0246f222dc57f01a6116a933c0d101e549963c583c08eab02dc058875500b600a2931c7ed0fad498692187990f05497e1e185850b060fba380c1f124811bbe37787010f05497604782828ff322843fc40f78c92191c5dc40f181ee06f4078525b83fa011c10e40ef81a603ba92cc11309651eb63d68822a4af176c06252558786017406e83eea4a70cfc8de5251805247041918352a49f0114062524d812e1072925c16502c21072924c583238600a40af81d4a48f15dc2c7817f248b21743e4c8a90f91490e38987110b81490606880f4843718dc33040c583fa086a060c0c1001e0312121c1ff048548fe04b841ea37b07fc8de523da47a10b42158fc0a47b459421f8fb2a47718ec20f841b00421c642e052399ebe48de2158f54a46b1c542af8750a467056c28b51d18b0a03748e85231812e1082917c719093e14a2916c55f07521d4a915c43b087a3f02914cfbd087e45ea913c0d101e1489640d886390ca218a911c04323a600a2910c581076e1c843c1521f8d12044c19541a78cf2170436386b6834b06940dc81a6a43b131407e8120a437172c1065219813a16d42d985af0536059c014424d849a485e105921580e61f643d6c8a30f59484e15f820ea42307d43eb820ca41f066c061520d853a030a3dec84911661ef2905c25b041548263d18820a40f096414f820aa40b05c4090520380aa014c00691ff24030de40ea487b912221ea8ffc19101d602ea8fec72f0d3d1e9e3d3888b0d3d47ee36a814506a547e62d685a906e60cb28fbc4bf01fe04828fac5d5041d47ce09091f18fba1ede43f87b6a3df1b9c3798782a3db04e435f91eb829e1b8c8f4c7c510ca22728f3c4d7025947960de81bb05de1de41aa51e3826e1b0419e86e3100222cc44951e18e2a14a2099c5db043104b6099801102593b9e77382b505663bca773cee705763c42043c09501750216043800d0109477e31191dd8dda1bfc3c151d7878a475a8edc5f704ce0d1402f8244a3b3474c09451d78c7e028420f51d5a1ea097c84951d3820a040c0ea487383fa097c10b47e390e61f8a8e8c65f08b546b61dd865f05dd0bb61dd82eca32b161432f845e8eab06140c680b103aa040c8ca47538ea61d9c3aa519583fe02f40148185031a465241ac20323591fae2c2845a8f531ea43f5482b914220d23d1c7a3105521ce45088708fdb22843f648438f4e210a416c5e707b51e963d288728ff71e9441647e58fca228c3fd51cf91461f92174c3bb05d147363c686dea39722843f151c983fa087a8e3c5e90c39471608484cb0261470e09f8143005147060a0813d005146fe38a81650a5146f60318244a377202445988a4a373041c19551b780f201ec01446bb8ede1dac14482ec8d6b1aec2d486b4a36b0ad4159829f1f2946ce15d82a3218146c63358667223946be7af843b1eb546b6083867f065546ae0dd81c3034546a6216843f220d469e1e2842d087e44b28d2c1bd038a068a8d1c33f06bd082e0fa820aa34307fc2d88321048d467e3b78767051a0e32462c8c5123e0bf446b49c38622270a8cec6670cd645124fcd19b13f2322c23e89f293f311d423c846113f1466e23b919988f6119463448c585fe0c44462519780b6465602f81d4939b0bfc18889cca327097c16b5191808604c28c7c1eb0781) (ReplayFast.packedGroup 6 0x1c7c1c653658e2a155c3a8536384620baa9b0c28726060714948535f82b20e540c1535d90be20c4202535b8ee60e32993c15918671c341b74c1b9836158c61952e3a5c61642992c1eb0f2e164261fc7391853222c40a4a6d906621824f1c2691ddd0526614932503de15fc6248391264e278c3ca830905fe2dfc5e583a9074602dc1dd80d1189a302c07686470e1a29b403381e324ca205c40a87c111161ce4297853b187e05940ea819f026a05229acc84b09c94c1e3cd9306a64f0c446244149822e0522992cc4918523114992932707520c245bf535783d201b49aac59125b2053a9a4d34918894d4e17482ef0cb20a629a8cb7f060e278a9a7c1830f9221742c5534d841a4d2e3f08828a5e71c3c204851698534b849798c4518524d263cd8c1b03e2165c2b08c33879230ca9a3c07b016a03c29a2c7c9102a0f02973c3c125ce053a9a1d1c106a94bce624932518922b142a492f2a683032c22752f38f2a07741c892f2a5c34b8462453298e4214b2992c481183530a66148c45265231346148c45158a077c2a5878907224c9299fc0b5015e00a299ec52d0a5612642b9533b87a24ce636193378276139299ac04301794cc638d9330a667033c07a533182ce0c941c7532f81e6033420f923c98533124614876b076a0ebc17f8bcb25c24cb60689303850e0bb2614cc49076a313456283af18524b8618889e2985307c42cb93031852034c07982c905fe4b82981c1f1076e15fc9818391126e24d49868c3f05fe05bc2aa8bcb0e02034403d80f303aa141405791c2a61b191c3c3855302b61c2c2048739261a145a457c7390f9f1f3c457532b83e2034c07a532988ea306a993cc4503d631343c483910a8e4c962c7886726472074932532185360b4298fc30305f60c345bf8bcb13c64c760688f94a637015c12153198bee090a98bc139029d4c560b2852aa627194422653118c020fb2987c70b0a2d4c3640888aca61711dc60d530982de1c842954857823606023e3c7c710ad4c1e2b2930583de165a981cb27061e3122980c5470b114bfe40d88630b214bf606882eca5f7010410e52f98d5e1d2a97bd24503054bd63cb92f38b1e4bc643392ef903a0f02976c03d25d7025c06152e98082491a3dfc7c90f7d4b9e3e2881aa5cb0f4420252e390ce20748c752e197964b2632f82eca57f17dc95052978bea18a2945c2cb24e9210e4218824a50b222c42e528390c64ae292ec8270fa51fc63f887d4a4a3011c923c5db043948ee029805503a948ce0db886e80fb005c03e522b8ba64b12914c041042d487604380bb01aa0ba290dc1130d120cb23aac0430ea9481e2e99210a4070eec95f51ffa506090a8fac3b924a1479600b920298bf0ee494b48bb87764a2a45cc1df248d0936017824c916f17548fe48b5a45648a2459c3b7259114562bc8514915300c494248a78776317a451c63524b922862bc9232913306fc8f24891806e47d2442c1f52435219601e91fe90b30f1491d48558072487240fc5cb240d081e0fa8206850307e4140428583f20a12141c1f90505163e2bb858e845f07dc117422b83ee08aa116c1f7045908a60fb8228841b07d4106420983ea0822107c1f5041d0c760fd831c8a2f15e428b444d8afa11323e8c81f0fa1207640f881c900f207c40347c7903e1f1a0dbc865036d1f3643287cc907b219441e481190ca21523e2c8650f891f8640887e08f6320443d847ff90221ffa3d9c8590f65211642c8844910722144414833910a20ca425c899109520c644c8830911722a445348539152214a435c8b310d51e8645987a090a322cc42848499166212241bc8b3106d20264598808900322cc400487f90fe222a407c87f101d1fde44887f68feb228c3fa4869914221a2005c8a1001520fe450883e8ecb22ec3b248b1916a1d92437c8b90ec921b645b876490d722c43b245a390d6168a434c8690b451f5643785a28fa721b42d141b78fa606da3e8c7d5036d1e863e881b680171e84005521383ea173490944e38af6138a272c57b09c9112e2be844a889f15f4227458d8aee16322c4c5770b11162e2bb858aa57307ac95c51e18b024782951c77325454a860ff92a0a55308049545075876e41d2953c3c7254d494e3009252a4e707f4939527583fa49d293dc63524f5492e1e2924aa49b0f1492652598d124962918c3c5246104ce0fe8132a47f0f1491f522f8b0248ba8dfc55f237d21ce023887285d70eec17542f187760bc210ec1fd0439085e0fe8216843307f410c445f8b0a117a149c20105250a5e1008296852b080414a45258b021492211c3c5084510761e2841c88370f1420d51b9840646e222cc58508b1115e2c2845688bb161422e435187720d421aac3b906a90d5e1dc835689570f1c255438f876e0e3a1c4c3b707110e1e1db8386848b07fc122424183fe0902123c1ff048d0a661008298864f080c193432b84060caa259c3c7096512b61e384ac847f07fc11f43ed87860fb227ac58309e90d3e1dc834e86a70ee41a946bb81aa1aea197c203065d0ca61018328865b080c196429b84020a6a1f7c3c307dd0fae1e183ea87cf0f0c1f343e987860fa220fc3c5083d10861e2842089630f1c258452d8b0214b2294c5810a51149e2c085268a57160429545978afe165a95ec3c325794a7e1e3929ea51f080494752df8bba)) (q (ReplayFast.packedGroup 6 0x18cc221841f1d3d51a63198868a8cf1ee4090546584be496aa31c6d906be3862908c00b242151862d8832ea8bf19c4249545d8b964dbc442545b852637e214ac2951bf1516642287dea8af0ee41dd94558c02018c123545387720eec20d841d0b5e005c123545180fe512600b80bc87af179c1eb54418a3248c2a0dc4e71be301641f64deb8cc6193234cc7dd10fe1a626ebc67d0d61374e1db83b902261a241974da190f619326b7c3b7077650f2676c3b71be251246eb8ced057235bc6f594410cc62df460480b7072a2b0a6b7cd6f1b42506c1368dd2a88337c41dd94411bd551266b78da1289233b43bb83b70ede0b2c93c83ab0bba513e0cd874a9a630bf45e44ced9ba634c46f88d6f1b42506c0e881bf04d609b467680ed1bd6038c33189e0a89337c46b78da1076e51241d6544d8cfe0ca2a25cac7072a3032a24c2cb087e34c2a12cbcd05fe312aa0ec4d9032e04b2a08c01f025d37d6a12820c9adf374c6b78de787723786382835e9b9f176435b4d6f9ba650746e7941b04920ee46f585cb007622143ef87dd104e21fc6f3840119da0d7c36c86fd1bea19cc34e84c5096a12ec6b78de1007e50a26f3c3b707720f345fa8c03096a0c5ca238df5098a13046b78de7025a0d7c0cc86d91bae504434c54478772511637e835ea887065c8c854418cc62f2417e89e0a87f2adc1cb8ac6a87b0254149543b8db20d7aa1cc3fb0bce013c1ee5437806e047c8f8820ca86b0fcc2f3928ca53b139c94e543389ce50c62fa83eca85f19dc0808492a85b2f0ca15c2ff183150a6084812ea83b506c12483b707720ca490f93590cfe37846b78df5097e00dc2ea820d0fba21fca0e86d906be374aa13c20f284b1a74a11c87f0fb950861db83b906520c9c2d480110439507e339869ca83b0edc1dc83290cde19fc34e8df4a8370ee41ad8dd2a8330104a0bc5dd043950561dc83bb00ae08faa09c70d10d550461cb8c02a6974d2c105540f8b620faca05540d840207fc175540b895213d2341c6870d051ce63868738989b00a495d8c4ca81300dc103540783e2165aa02c6a70d5e4a22a01c2ed05de0a2c11a85c0a8031afc09c84e4a7ff05bc3908528a50b1e2494253fd819a033c01453fb874a4a429fcc6d306ad4fde298840908c645829fac6c302760cf29f9c54b03054fc609c86bf09c54fbe82e82571e9522be0ec8553115d4fb63f087d4915f0e6445753eba7d6097412b904ca7d73cf412c8f06a7d3217c430889711064f9e37187610cd9201e2c893e3100e219a9f2c4c909e9488e04a820124454f6e04a80c281ef4f6c07b8bb48a6b077c0ad853525ef4bdc2c653e3826e1b0419e4f8585760ad47c253e185760ad47bd53df9f4a0acc82753dda0ee0acc7e453db81ee192c6674b598c1e2d629ecc14509e94f5e0f2814ea7ab1afc36f53d3826e4efa9e8cfb5085a10fc8b453cf822204340ea53cd8c92191c5df4aef8a8e15242988aeea797295c3238a52a793192c3248a8aa78f075409a814ea78b151c2a4854115d124d63c98934a787003c9e0c01701054efe3c7935583ca4d529dec00d002e030a9ddc3b702c607529dcc5590b2d4ede0b1838ca76b197c06e845ca7673f7c34b52f182764bc29d8c47b08c632a29d7c16320e918b633f86b68c5718ac2d2862ca70f058c9c353ad850e0e329d5c03d01754e869d08169064d4ea6026822ea617197c98553a783960d5a9d2c06d029d4e8690f93a106514e8e31e8298a7431a1c294539f807e01fa1a7c13d069d4e76174828f23814e2e91d807ea6e70c7c95d536b82be04940cf5359820e0c9a942c58d250a1cda3b2c8070ec94d5e25984daa6934aec177531f878e0f14293530b81ba0bba978c6c30675120e2419356a5c347449478b7ea5b30064094483ba6b220ea964c16903a949163b3876b0a5607143f54c498ed21dac62448af82b21c3445781828f9f1f3c39b4c4d85120bb2622c23105d60ba43bc8c44989308c41778c4583960d5260dc28716ff0374964414982923122593d1d3025d2b161db9372926f00fc91d80288f7f071407a4149a61605220bfc1d9023605443df817e926b077c08d92d9255905269708ac5029202dc5bf4149958a4c7c59392e103da052449b893501e203cc03d8079038a46940668029033a049460d8508981705942ac81a29797041c0974ac5958a2dfe5bf830918912b1662492e1189a4d2497082ff17960c3c5938795188a2b140ee85490b1e49146054c45a5c22b140ee80f118921e5417f8bcb24ce07c462285490b1e052418782ff25e22c9c5e5839501a24dac9c5539b8b4e16dc35b53978bba0862626cac5189a0e7c626939718914e669cc9136a71b0a349c65399887e3ea29cbc1490c8e44da978c1dd25e14e5680984c523054e4e9a583cca7231dcc981518f8f2e463a9c7c23b271b0c7c014538b85d20984166538982be05848db5387850e4a42605c0d1029224dc49a80a326be302c99682870ee60ba41c6823302ce4cfa9c2c0b3249130ce0ac8c32a707057c0b0802898670e646195381826e053a41cc85310714dfe0af812503414df62c892d9a5b205429bdc7690ee21d429bbc79b26ed4de608484cb025d4dde38b8750a6eb102432a844ca6e71c6c1c586838d061e0a9b8c04723914dbe30e936d8f4a1f629b5c28718154da631e829aa6cf) (q (ReplayFast.packedGroup 6 0x21a424984950d3e076409c840d0e1614f445087c7029d34161db83b91a0a51346b44d05807608fc12788850fbe209c6828db5076e0ee41dd8095053616dc1944db59ba6381c25e8daf879a0ff47024d05807608fc1278885047e17a41db83b9065219bc33f823f03ee1f5c43486331dc10b06160820a99db19ac30d4ce99a6a51e46a4482d8bce186a120c67d253508fe6768241047d1eb60ca80c28b471be431143dd81fe0edc1dc8dd3065e19fc764431980620f343d68072852b392c21d8e5284830ee41dd929304ce09a467d94571c720fd41318dab0076175c2fb82470096092412087df041909063d7807301ce390211fcced28ae0ee41dd82951b5e38746da823f053a0904124825f19f638e4a478d050bce013c70c81fb105a1e8c1ee84dd063218bc2d785b710d2091c33986770032395c72384c925350c66a2b8e3919f6013c3d183dd09ba07ec01883b9077639f472b83190112005c0058247020216c472385a301fa35da18cce390f460f6c22187ed03f60edc1dd829b19d2107c6fd88691c7e023c93d8319001539f6a2b8e3919f6013c3d183dd03f600c43398e7d1aee21a467484dd03f633eca2b8e39009e00c41dc83bb0112005c00f82470b62002c0808e4709964a6a416c871105939f633981fb01fa13141e688210f4621a4005808919d30edc1dd829b1c7237ec1ed86350886107c71f47f18c6a1fc493d48778d6e1b64946424183fe0ee41dd92c6847f36d470e823f04be09246d7945707720eec68288771cfa00c46748e390482013c03980e1017e005c12385a5239133a601894571b5e341411f825f04920114120ce391a7a013c674423f87720eec11f800d048139f66d78cfa9cef26bc17e8b5a84830ee41dd92b5048134161f984011a0921de3d8887728ae3a0c73e8e769d07515c1dc83bb0b4a090473ec24904be20b67298e390bce20b273bc3b9077608fc00680c49b6b36d47274e1d8b92173c76c4db583fe0ee41dd825f258d36be1309414852b0a542e485d71b810a5614a8cec9a2347a40a54d098a3212aa67cc3b906b533ce1dc835e99d3038c03946918b6e1aca2d1c10909a24a6a205c00d003204ba14ac29528ae33a473b8e730b46370c688803b07e6179c33981fb009e096ca3d94810f4621a41e683db098212ec221840b1d9e3b0c74f851928a5168e7398db50ce60edc1dc83bb0d22092412d823f048250542d180170b5e18cc14d8cf299d30a54a2b8ce91d063704717803b1ba6342475f8249097608343ef8827079a0fc47564ce9a8ae33a46d78e1d1d0e07d401d8dd31a1239f41248671097608343eb87df0fba209c43f88a90d3e5224322886899d30fcc67c8dd31a1209246748dc31d8600ec25d8da7a7260832674cd090492374c1f985e7076e0ee41dd86911b7619c425d8ce9048e16bc2d8832f003e041c14d8d6d1b4a00e40fc863324ba0f32674c3f3076e0ee41dd804b002e006402b832f19d216dc454829b104236940fc946a9a130edc1dc83bb047e090400c94608d2300ec0fa83f30bce083490387df0fb2209c3d283cd286a186c348864310d10a56684948529160a5267cd45707720eec70e8da71c6200ec67c823f049251cc4424295a8ae0edc1dc83bb1d1a523c6d38e310076516c2d78cf9047e0924a39820b053a0aa414a54738492179ca394cf9a8b616bc01d83b70776005c02b829b19f237e412d947f0552082aa2dc03b076e0ee41dd8241048e092400b805719f251fc105829d0552516aa47c3b707720eeca46c329064e16c400c82469d1b0edc1dc8e8ca917515c1db83b907e63a3670e944d1d1952161db83b91dbe51347174d099a1239caa3ec095053551d60cd82ce9ce73b6421a8eac9a1351f4a428d091a233474a0a82651ca534262158d0928f234443198cf3282a09946fd4d11885634242d1866f0cee3442684c03b2912515c6848e73056a50541f9824928e9520e3d2861a9a230ee41dd9483049208fc1209415002e16bc68884210a3210ec68b5483a8f200eca2b83b90776522c6828cf31a220fcc154820b0fbe209c1e6843b087e12d468b948319c1522e01d948928ae0ee41dd8057048e169415a820b0fb61f6443d87a50cc6186c30c864d07e61b643928e8d1cfa1324358482d9c720fcca3845a3885600eca4481fb0b461f543fd87e1105a092415a820a905b515c1dc83bb047e0904a0a804b002e16bc6828d09083e0fcc221882ca913515c1dc83bb0bc2179c12380571a095216a3e945707720eec6748daf1b92370c1f9941500ae179c12482470cc616c430d8871290a10ac6d9548583f651e46d28633290a21a2a3ec1fb28ae0edc1dc83bb28fa092412d823f048236bc6e48dc30096005c2d785b10bc2100414d8da50c6610ac6d9841f088620b43fd94850b4551f6a2b947d1cef3a1ca2b84351ced51f6a3e94879b8636d621a8db4a90b19dc6dd83b9077610ec21f8dbf1a5a1334a41c519012e12c421080190b5e091aa40c02f0bce0fec027882910461ec43f087a500e6082c185861aa8fb00bca3e888528ff179c1fd9472a8fb00bc1fd804f28f61e8c41688850fbe1ebc03984671d6151ee2f383fb077221c430e86d906be394aa3cc3b7077651de31f80a1053551d610594738fb21e94a38c6630c3551bea2c8492a8db00bc442546b8bce1e8c434882d0c6a) (ReplayFast.packedGroup 6 0xec11f81f70f0207440ad820d0fae36cc76f8ec91cae39f4691804d0016023c7528519288249342db84ab09ce1172140c23f1b1e36cc6cf824b0976362c2eb803b047e08343ea87d70b3a17842f7882b1afa139c1f383ed08860064256850b0a3235fc0478412845708fc12785e904560a046c787d51b66367a3eac5d7007608fc0fb8673097608346c587d710d218bc31a94411afd0a062608d9f288e35da115c3b909861314115819b1daa5114725422b847e093c2eb803b041a1f6c43d87d723961fb43f083b7075608fc2f481f7053a36bc770863305b61f541408317045536be1db8db3075e3b3c39286331bd536b66df8d73098613147058db31c2d202e6df85d7007608fc6dd8d731016093c10687df104e36ba405c80b07762f1417a8b74901736fc6fc80fd0bae00ec1c8823f053a083c70987d70fbe1f743fc883f0f7221fc090842b087610d47018e0b066a36b470b43358ce60c6c18e869f0d3a0cd499387290dc6225c4054dbf859235ba6ddc23f07760b6c5e247cb8bae00ec11f824f041a1f7c41383cd07fa388a1b6c67301fa1f5c3ef87dd0ff21ee443f831b063a215408f869f0d3a0cd41b681d90aa61e140c186e3112e1f2a13fc27f044922162eb8884844b175c01d81f7044608949084d85820236126dac43b1c5136ce1db819b0e920eba6d6c19b0e9215c428585191d4e03fc7118d858cee12523ffc7ff1cd210d472e47ffa90e06fc0e387ff033a0afc6c24da58856358a113c23f03ee0edc1dd82269b0b0b5c6c24227844e08943ea800b0c5e022414d4d85876e35b65b7839515410afe15f8d628fff0f743ff4d2d853a0a9c6b78df88013002418e4d05860208b2670c3fd1d6122866c2823e8fff1ffc1db83bb180a2f141c9839516ea2af405b82fd13b11ffe1dc87ff1aea131471a94451c311ffe3ff88a1097a13142618d2d08563b847298ec31c2619f437e8ce11a0934b669694791a0a3a9471f85a70b6e354637e86b69a5b385c7038dfb1c16380c33e94410dfa33862d386b697e71bf435a48a19ae62236a3c8d7f085636623ffc369076e0f2460147d3903a227a28bc31d0ffe1f52206c3b707722fcc1ca8ab487bb0f7420685171a5a374c6dd83b707720eec1939359065203e400f8d6d0b6219bc2db85a90cfe0a6c6e48da5114222341d7819b0fa636fc3968dc2911b37246dd8d6d0e4a1f4a422d44f07551f4e25e8dc30c66211411f81f7111a1f4c34b85e90db2188c6e04845897a211424a850b085648c46d948a1876e16dc1dd829b1b4a36ec6b684bd047e36b416d83b707762f145e084db072e0e545e685671551145e2068dd3047e07dc1db83b9077636d428b88a1064e0ca4a10801f0cde16dc14d8ce11b3e3b2470b84bd0c66395c135826d1a46379c76f4ce1876e0ee419383290b5216dc1dd801f0536508445085171b6a08fc3bb876f19c2349c6bb8d7324f209b43a68d7b1b2a1cbc16d866317e133861db83b9064e0ca42d485b70776007c14d866f01f250844508517081a374c11f87770ede0eec2628ce124f21d346a88e611c0e0b6c3978bcc99c308fc0fb8d3d1a6a09ac136863319c2379c6ae4d51898a08fc0fb87770ede1d346a88e371bfa09ac13686331a02399c6f3c8a90bd249726a8c4c500720edc3978e05181a22341ca94669143145c7708db51b32358c26288a11ca533ce1638d6e914308fc1db83b9065250842db824904d609b46828d1d1db2384c02688a90bd20b6c41091cb045910362e983b70772173ca268ee087bb175c2068db511420f746f38db5081a22841ee8d271ba63544669803b02b63a0a1eecdd3047e47f41ee8ebf19e6092c66d803b1d0533ce28b8ede87bb08fc67986d9240a092c6e98e8d07ba00ec1db83b9041a1f7c3dc812102e2481c197867f0e0a395a902c03b076e0ee4262815b041a1f7c3ee87b910fe1a74337832f01f248149034e8d897a1be47644cf38076374c679815b1d1a08343ef87b9256a05c48fb8e46a58f005c05f52b5876e0ee49038326a4f700f4a2852078022007c05e4e8d876e0ee474651fd876e0ee46ca83291aee1c14756c5a90b62188a743c3b7075a02dc1d743dd81f20f72450cdb5081a056c4504de78a2e35a2450c0e10076374c1dc8de71d0e228475684c523fa378475f51fd841a1f5c41f80ff1d0619c42bd84929d5b145c1dc8de11dbd228601d8205047e08847278cd91c8e33ec25e8e83009a0c6472b83f50bb238e437c85f511413a1e6f3803b1ba60edc1dc8e8719b2391c7418e8da89a395a743c03b1ba6145c73e8cdb1d7e3b7c741c08d0419379e6ca8de71aed39f6138836387721c141b14e1d87fe0c6228bc3b7077251320adc24b047d023633884bf01fe08fc0fb87d70fbe1f7441f87b910fe124c24a91f7023e1a7434f86bf02721c2c29f815b03b21e1437191ed113a013440881b70016023428b4e05897e19c48fe4db5876e0ee49ac4d8584960832682c3b7077651f2450c2730c511f1e25d8e46881b0edc1dc93591ba60edc1dc840d1b161f1c25d944d1b3d1f1e01d83b707720eec1938329003e16dc14d8d730f8e0f3441487e1103d221601d823f049e22143ef8827079a1f1e1fe8d84881b00ec11f85e9049e374c0fb88850fae1f7c3ee87b9104e21fc68284c511520f341fe8ea7107e03fc33891f7023e)))) (q (q (ReplayFast.packedGroup 6 0x10fc21e8ed2815734ec26a8e9d0fb621ec3ef87b3056600cc2e5857f0b02161420e856b0ad2106c04481710e4a18bc05580e51bd63ad2753c10702513a7601985cb056609641054e318b06160474e44319c6210c426a8df89d4b17a4026825504593a765018a130916282a747c5cb24153a362e5820a9d073a2c95e8df289c306642bf858109b2138273ec40107e60ff473d8db31a1d39862678ce89cbb17a42f38da3257a36c2218cd8308623672718c43d1c6138fe02b80829c6b160c2c28df7257a3a3a69ac5830b0234d2718c42d1d31389e33f8e23820e0cb270dc26b25f505d62eb81749c27177402091c89c0f16042c2924c9a7734ec76e4e03896a14026fec4b51bf315fc2c185009bcf4abc3714dd382e211226e4c6970db213549524dc3827207943c492db0b1937061658d7c9b77132c6744db580b2497a6d9c5830b0a22826d7c5830b02161420e841b003e16dc2594dad85fe2f9a6cfc38f075d36661698d569b2b15fc2c085689b1f16042c280a10c7e108a270c7490ad9137e33f832c88931c942b7444789c2137c22484472465362e269874c9a7734ec2158e9c9aff225c3714d7d8bba49ca6bdc5830b0233826bbc5830b0216141f383e90b5e005c2114d7586e60eaa0e7c12d0eea073c3b6877b24fe1d2c08385dd0d5651946b9c35706bd35a62bf85830a0d358e960869e9ac30d541944d57808e087a69dc5810b0a49346b0843f1db934e62c185810cde19c46aa8d35821212ca696c5830b0203e407f80fd1aaa34ec34484b29a4f1b642814ce98b0616046744d23820e49fa682c67d253d33a608484ac99c30f1c92c4cdf8c3634140394cd78db2141a66acd47257a34ca450c05907d1223627283fb0dc52216390816f071919d633a870d063920ae0ff81fd04e9203e031931090170974a3847ff867e468419547d586ce0a623e9c05104591f469ff852902ca0eba394c367075d0af615e87288f9720fc3da45258e2a1492395c6d10b811ca60bb91f3041d1c9e2d782428c8b18fc21045eda6da082a2f5c3a905ad16763818782888715a40b28572882714243648500881b1b6428443db84b619c4080946f28d90e862f383fb009e0f6a1ccc80110260f0219ac33f04890cce2f493a8862f179c1fd861c811f023c10542bf867e0caa154c64718e508ae0fa8847107e1f8444488910c961a7a113c6d527b1089600b841e82eb00ec1074173851a05ac1c34123808604c407dc01f01850326125820a811f473c3ec408da90e0f74047808d019203ec2eb803b096a048c6bd88a101fa1f5c3ef883f0f72048425a84c909a639841138e62824703ec2eb803b096a0ee445087d70fbe20fc3dc812301fa0484a22822a824708fc1db83bb066903ee2eb803b1aea386c45087df0f72104c0bd84428193175c01d84b5057e032470d8d2d1c6a22843ef87dd0f72209c43f880f079a03ec70d84b507720e5c0b940fb9c3635d425a83b7037e071c5b7817501f608940918ab7074206842b180b70e56301c24189d2844b35d407f8e2702f60c5a0bac3b902420e7c0b9d4630d4103262eb803b096a08fc1db83bb0552367c7378cdf01fa22843ef87b9104e04841e6817102f605d40b9840d1daa0ccc1ca8bc1073e089460680c90ac21f44603886708ea162a154c23f076e0eec1548d7b066b22346b9836905b62f02154c6730bae00ec1dc82a911421f7443f869d0db20d7c71b42a981fa19cc2eb803b0552228215fc5d7007634e46938d41057e35a407e820f0ce60aa63eb87df0fba1fe43dc887f04ff0c7442a83990d3d0236047948707ba023413f83910bae00ec25a836d1c32394c11f8d77066a395a13fcd3d055236cc13f42a986da0aa4718843b0887134c7144413896a048407f84c91c4d0db62eb803b11410aa607e803b096a1f5c3ef883f0f720484115c4b50992134c7238e4b044f14f46c2408da90e175c01d808f096a0f740468d391a4e03f41548d69044e47c411542a98722175c01d823f1ac60cd410782a9085633a2046d487011e0f7404642818f220f043e986de811b36fc2eb803b096a08fc0fb8281011a35d466a8d731b32367c15486330ce6083c44287d70fba21a443f85ed0bd61a7c34e87270e5221ac1aec8930dc502361408dbf096a02341ae8ee1086a3ada1aecdbf0722175c01d823f06ba384c209820f0fbe0db44138ce10799104e6df829f1c250d761c885d7007608fc19a82b5041d0cd633980fd03ee1f5c3ef87dd0ff21ee443f88550d3e191443485e906da0cd2046c5d7007612d411f81f719ae37e47188e350f960aa4448808d1c4e10ec18bc4c71c510a066d985d7007608ac3ef87b904fe089c07e8db51c6109fe6c7843b1b3108ae1db83b9041e083414e8249075a1aac1ae4227896a0edc1dc812102e20ebc355835e8447007c05f408f8ffe521c1ee808f1a4e34f411184c3098a355c6b4874917e5088e1ee8d39045634d407e85d7007608fc1db83b907762fe46028bc5062e088c10687d70fc2089a115c0fd045608fc1db83b907762fe4602827f178908ae26184c51aae35a469e815b8dfa49ba047c80b011e35d426184c51c5236cc71a408f901636b4115808f0986130425b8d951b3e056c6c5408f901636b41158281097a13140478ed51d963aec0adc5d90cfa1be435b408f898a12f407e8dad0bae) (ReplayFast.packedGroup 6 0x110469944ff9bfa02ac30285c909a20fcc2c18581078e49646e8857f09fe13246fb867319ae4b1227fc5830afe13fc682929f0db237dc33792c489c309ac04144d1807200ec10f8da2896707d444892631145123614393fa881f17746a840ab8b9237e425a80ab19e222a441187a508020ce440585830b0a3a0a15ec107026107ee8f88d34815736cc73d8db30966396c33586051bb607ec3ea85af0672182c6d885cb015609641588cd510e639d420782bd0fe1103e0fa85830b0216142688d07184e30e461e8209081e12349f644b39b6619ac3028ddb03f61f542d785810c1636c412c84b3049a1fc466a84d109c221cc6838e811cea14345a8826519d912ce6d981fb1bb6182c6d882bd806e19ac19c857f0b0a309c621846910d902ae0fd87d50b6218142e580ab096600dc15e84b51a0a12f468344b38b06160407c80ff0966341a0fdc7d50b6638d42f28db303f517962c185810ce219cc68392590bc907ee5f28db103ea376c02b8e350b8e1f542da85b30b5e0ce43028d2b1a7209343f8825919aa00fc4398e7510d218d47008095005203e408381fb0bc934e65f28db11c6a00dc2e38259041a1f7443f8d690db2131434e4d2b8fae171c12c8d19807608325f2cddb0faa169413092fa8fab36d43ea8cd5087e3a2a3eacdb50b0216149268e75084a39ea318c4bf0d3907ee0fd80950c620b243fc81fb10d20c7431787d48c63363c73a8e5b056208243eb88690c623a2a5e9c70702912ece5a98469168521b62e5825917664db4106460b84c250622f2c5830b0a34aa19cc5e70bd22f4c19c84b5098a12f471a8d051a0d0ce668c85e70bd20ce471a86fd1ad10ce65e980390bce17a468c85e10b0616143058be5067210041f38cf11bb609ac2ccc0411c7d0ce65e980390c162f942f385e91a3217942f185990b3e17842c18585258a1b6c304833907ce376a19cc039079a209443f869f258a160c2ba8585257a097c69c886d100634fc70f8339067e2c5a69fc039079a20843fc80fd06364f8c89e4d3984be16043858b208c1716642cf860a97a7179c2f48d190b32167c302821f0fe22f946dd8bd30076341c71a84bb0c17182c96283cd0c124d32305c5990b3e181c3058df49a6f508c1064d35806e047a695ce1f257a374268cc5e90bce33b2683c5830b0a379495e8e7e99e3160c2c28d07257a33c2676c5830b0a38f495e8dd499ab160c2c28cd499d3099495047aba3961eaa5f3c03b1b4d2f962c185851cb92f8604a829697a71bf45e9482f8f6220ba5e9c57f0b06135c27f44d189a233a23f8c7f11b392f4619f83289767172c12c8cec8fe3093469585810b0a1fc2439c5810b0a025c211421f81ee367407b8585043e16043f8d24d0856360a3d9c1970afe1604217c4d50ad503de07b821f032e15fc2c0842f0ad514460e981c101e9111e2228c6a885f135407b43bd8e9a15ba10fc0f7049a34ac26a821f077a0efe0cc812c877b1dd43b6857f0b021d342b4421f843e351c69f8d671cc2355469d877f03a6160c0e085750b0216142ee92df1aae1364270946504d6350c17780ed05a6198c7188d8f077a0efc17e8d4d17ba2f845f285110a1e111a10fcd3f1ace39846aa8d3b0efe074c2c181c10b02161495e84d5043e35ac96f826b05de03b43318e3105fa2f845ef848b17c9087e2c28583257a34cc26a85c51cc2355469c84bb043e22246e4857f0b021c94397856d0332350a10fc5e903ee171443481cf0c6234dc6c78d4c839f07e42e2946881ef09343ba876d085e03dc3a587510bba355c93c83a9039e34fa07bc42f049a34ec3bf877503a615fc0e4858101ee1ecc68c87f1043e0b1c176838d10e62ecc2ee8e2728ca2f9c7698df31cda385471982db06d22f442998bd297cf07243ba838d03a61dfc1768be71c5a39947068de91997198c1b482db17a92f9e0e9877f05da15fc2c087331bb2332c6ff421f808e087c5f34d199a761dfc0e9857f0b02356c6b3872d0e6635ac6a185dd1aae0b14a3282ed1a6e34cc665c2db0cc62f942998be88f6734fc3bd876d0f66332c38384d71bf11ece023821f0f662f9a665c2cb10e64b3c5d94be790e62ece7728ed70e6639c2439c8730e5a1cc46b387f11cd921ce6ad8ed30e5e39943f8c2cb0f6706541da44cd86560e3a07bc42f049a34ec07b87b3099a3b4c3318c4a8f671dfc0e985811996198c6b382c705da36b2266c29d0b06160426686631ace1ecc16582c71c0e39b470a8ea3176607e41e392591a6a38cc33783690b921fc2266c57f099903de69d80f710e6198c72a48739c9a15fc2c08ccb099b14c466740f7808e087c3bf81d310e64dc410b82ef0b86169c2d4824904d634d407b8ed31dae37a468c8ebd0cc6013420084bb177a2fc417b831881ef074c3bf82ef0afe16042c2841b099a2ecc29880f697673a8c2868ec6899b2ecc66582f917cd10be6c98d9d049a34ac2c08585249a10bc6c14439899a3412126c43f049910c636c92a4849b34ec2e48d3b086236740558dc71b5e3b1c6c78e15049a1ecc05185810b0a106c31785a7006a10e441083cd087a12ec7698ee509c2366221cc1f908720a749b84d77803e04c23d9c5830b0a17a42f38e8288731fb443492870cee19c41b38e331c4e3b92126cd7707e63a2a072c04d049902ae21880ab1b3a10e46c440ab8156)) (q (ReplayFast.packedGroup 6 0xe7c07681ed153d47ce33686e323e3225c44051cf87fe41c24d9c9b3276e473c54f839f16d526ce4d989bf16d60e5c5ae49bf81a20ba24d9c9bf072e26ca8f2c7730ed61d34735826b04be1dcc5be8b6f05fe0c445ad91cf23ab0b945c0839f135e3af455051cf871a071417451bf8ee61dac3a684471dc239ac76151a190c244ae441866c9f031c143154ee1a28a176c82e4447888e3b8476b82b91f0217748204f819dc2111c76b87730ed61d3415c86630c9632441fe90ee9efb192c6254f4f85fa2d9a770c4471dc217748274ee19dc2111c3b587730e9a39ac87a4ee1888e2df4758c66b221d18461718660888f169c2238ed705720a943088e8f206a025414b865f23ae37ce82a842720ad184622386111dae169c3b9826b042a37cc77084351d613b867be8095017e030c14b8edf81a23af60f680f49be7169c21a8f4e8db710fc2158f80888f184430285a70f023b8436d85dd20ba3a3c150903d012a0a5c32f82e323ae09dc8348df320e20ff4831866b088d1b6e77086110c0a1dcc3b5874d0bbe097c13586db04921dcc76f8ebd0cd60c2c17c8f5f1d92428a76fc2150492169c8ea8f4b226e10dc76f8fac8db7169c7a7826b0492169c3358ebd23aa3d2c36d80e721820b6c7644f4f9d0633547584ee18c223d3c7709070a12b025405f50298cd641c27c7c01700fd3d3e12487730bba097c13582151e9e2df433590a320523e3a81fc1b9038a03b2814c5a71ebe3b7c7e0901d81e2038c4d74edf9dbe3df27c7c7730ed61d345b74f8582160caa7bec38d276e05ac0614b6f97020e5c5b74f4fa26e3b863358b7c9dbf025414b80bf05b2038476446db99aa4a3c7d6842d2259184636d86110cc63b7c1298b7d05720a948148b9120693b7e58082b91dbb10d482b46118db6169c82e8edd0cd6184474782a1207a025414b865f084a475c8344edd8db641c2764c03108021eae0268ea50f5601ca66fc1ed03391b6e66f84350db53a2e76e8b008db7337c33587730ed617743a686db1d7a2df236dc66b171e17742e191471ffa0ff401c84c50db60f3484988230bd2094ca414cdf8ee61dac2ee874d1d92198c76f82b915f62ef466f82530e5e3a2c21f92751f1d3b7e76486630ee61dac2ee874d1dae0aec76e8253211a2e4493a8f909dbb192c5ab4ed78cc62df2764c7730ed617743a68ec3226e39ae1848ebc8db72e3c7fe80390b8617748a384c5079a209443f88210ff239ac32782211d160cbc86d867301fa1b6a761cb7d061e2bea75dc13926a934fe02c83ea8db748ac18e831b0d3e1b6c3608d3f0e1a1d92308d05d0ee61dac580825304ba40c475d86110d521d3275fc39d16ad3a2e2d485a70ee62e44745838d067e043c1954ebd873a312a747ce8f05720adc7c34e8f9efa0aec82e4b918b4e16947474b8f808e085a308c5a70b4a3c4402b931b066a0b8c745903f207a0da45c7861117213aee2d385a51e22015c19a8e8b061e337a75bc1ed01d918d607e863499bf2ef41cb8b8e8f63013441088291046472c3d887a519bd3ad6180861a9d633ac415c82b71f813ac67d482bb226d3a763978bbc9d1f0b8c1218017052d3a2e3b9838907160b8c04e8296865f16a42d2833f066a00641974e839d060ae415090d09d0744dc15290ba8eab07fc3aa4c4da81a3132740d289280539fe0f2937c9cf7080c9c74e758b7a47d2405c5c5101539c67c293dc9cdb077c9f942c180660b02305c5c90c15399606593749cc305749794e5d8f1e478a6f5c2af1bd537661348dd89b3305046cc48e78daa239a72dc02f1d1d0cce12a83329cab1b34a054e4d89964a7271ac3a5270d38c60f793b8981707bc60548a383f2228a6e3c0411b8d03de08b80f69bdf16048df4441888237ba716d0cf05b6428270fc1b9038a03ca706c5e70bd24252700c203040237fe1d68df7876a058c1c74df5886a3ce26f9c5ad0b56169401e8059018602fc1f780eb01d249226f5c08b0c660a0a6f4c5190841379604a82c900a6015c8f28ddda6a60a4a098d1d30261376e01f812e9bb3176437c92aa9bab17c42f987829ba309cc2ed82789b9b0a1c4424dc9812a02441764dc784de495a6ddc1650a5136d62d985ab0c4536c603083e89b5f006409f940e9b5b18dc2114da784e202126d1c5f907d5367602e81d49b3308dc1aa4d9383da033c0ea4d838982131480e4d399a72350e1ff8d429aa30fcc1fe905e9a9b35341f983f1230135368ad83fd22a9351e2f4822c9a8710041fa91509a7334e47ae83f31e9934e61fe83f11e9d34d613792e89a671a0c1964d2b8b0a034c0ea4d2783c6052a473c4c927b1239647288e70b81341e21d842b225534161ca8ac099e3195c2e04ced8b2e06e40de852b0ee61faa66bc09f0a3a108266ac095053130f63b587730e952f962c092c8912307c4079487383ba4d7a3eac78f27a918d6339831a8c170fcc96845e58cfe1aca29ac03723e60832286c849112513fe2ee825f043913463c78534888311046fb850d254a1bf46ea44418a1a37f405583f30c0a13442e483cd104a21fc27f8de50afe160c33884410e4a349c34b44418a1a15fc2c085850ad211046f4450d9be613fc6f28dfd01560fcc30284d10b920f34410850d1bd2134c6fb86710bca10ac6ee45e58672363c6e681cf1be514362c08585088310a46ee924d1be6) (q (ReplayFast.packedGroup 6 0x3a943f1c7e30c353c1678882a51e093de615d82a51ef1518e83893b905760b8c5f08f8287331e440f18398a77341c41529038a5d30c24900865f27520bcca2d85d904ce4ba49ba93b920be515e183846113f54ba632f89f925d2417c15d9456a8c3078c6bf505fa0be3c32a2dc65f04ee08cc1718da31daf3b5c152903b2072100c78254579f064ee4043d295001a021aa29d2251965513e9128a86a84748946214eb18ee61dac758537583de16549ba52c9838a4b24174539d80c213bc1f6484586ea0cb210ac2152846111c3328e1d0bb64ea4900825f05e6211469c5373a6e6072c9ce53738f021dfc3bc81d526e60d5aa0ac30713c121162ee85a50ee61dac18281ef076a16543a542f3860e27ca10bc38f1089085622386650bba508c10b825f05e608541c885a70b4a1dcc3b594150cc2034c07a81ed076a1d2ca27945185ea2fa2a27c52f244950d617a8bc8a82b03c44df8edf012a508292acc19188629ac9f98c26a4030c1c17a89ca85e70e441794305a4024952179c30713e628544c693f305ea27ec32f89ca842f176c2d2821724ea00340788305135227cc179941513950c1617b830516262cf4a0ac65f07d634e29d4c307060626a23d5c02d0f55495632f87810efe0fbc92a80172751408e8119414a403197c3c0877f09de368c00b80d92401508e18486649b07360c8125421818603c2811c66b0cce408aa0ad0130cc64042a07c501281712c427a54039e0e0ffc82353f383c611a492f53ed86e60d5a979c78f03ca1642332c66516f94b8e9a68d2a8ccb199497992e2a59f4b3c78353dd831202ea9ecc2711f014f5609b9354a7731e043bf865f252a005c06c93a980c248069a9920105d14e3e006934ca70f1bf42ef537d8c8e2e72979d2f3088e19948fa8f8104e21884133937d0cce0e442d385a50ef203c470e902d24fa2f84330903901a60b6c07a8b6503ae497a6bad27d1ae94df61388f11239e2dc29bacc3d07694bce3329029a5e640a29afc06307d54d36049818901854c9e93885dea62348fc8345029a05241da979c66725e53b5e83b8ed71e214bfe18889b4a5e7198c8374f8f801e3e3a974c9f920e128fe17f8a3ea0bf0fd482f52e3a09e199c823439987324f8a967c3f520854a7617f8b6894db29b42c84e1d83e2169c2d287012539226e0738e1c90671b8c419889aa5930de404e93529daf0fec83146658cca2df26bfc3c11afe205a334c1e324bd199633286690cce3b5c2ed910ca58b10fc7d152b58f021dfc195832906ea47e608581d4a37f07ac9084665888e19a48df825f04d6085433286d923f147f604a82e8810f06f40c8808705d147e63bc91f505fe47f45ad4665a37e1994333839123f147f68fe8d74a54b4b6c2c851f982920d6417f8b6d14822d6c09b81e30cbe0f0492f8b73102e2dec42584fb16e22ddc36183d109c926061888980a37f085c0208011001a49d43bc899b06b640fc8df81bb03da0eac952835723f226fc57cc2ff061e2be280ec1eb24bd3b5e76b86698bb6111c334911d203a4ad42ed826b1ece2e641ff917ea56b47d480e826b01e247d42ed901d04d63d9c12f90ab009a177495a918ca5830e9c06152b581c209242e1917f07fe0c6425a84c520464abe0ca812ca03b176c10b927500823f2480e8f66a54b16943b98b91066a0e3a8dfd1bf253f072c076529d81ea4a1e06986608cd319a45be527d81a226fc07a8cd506e606ec6b95225a57248948c7525f8f2e4b8a43ac87500e53ac62b0874a8cd319a4758523385fe2d7a581c7730ed608c41718b030e96066c1d592330185496618889bca467007c04984cc96070b8c3b9877f0ed61de41d683b502c6064458192029aeb26fc06880ed06be06ec0f68d7506ad47f62d585a70efe26fc0688cd5012a030c0c893bb23820d7a8fac311135d19a63348f1385fe2d6a74ec5a90b4e1e043b983ad076a058c0c88d2b015a0a5c581cf85071d26b617f8311135919a622386690492097c13582d90cd6428c7af83111d9119a61c89275042e010433449b384ba49f2334c6690cd6266c17f830f15f2034407681d703e20f0497f8afe888f111c4d98b031d3a0ae482082b91e253a763b5844713662c0c3b991f523fa410482685d90e9a3a7482851fd8ed62c0c2d3877323fa17643a6864705fe2dac32f843f08563dec91f9044a423379c2c8520b8d7e1b045d78b8d028a48161188354a3fb2c0c82651f58ed61dcc2ee874d16fa47563238b809e27176c8794b03960617642ee905b05722df458185d90bba3c4a8dfc5a70b4a1e0481f80ed1a5603443304f138cce41ba770c4d30a113b7637e850896071dcc3b5874d1dc23b7415c8b03237e2ef4397907904e23c4c5cc83ff20e546fe3b9876b0e9a3b8476e91bf0e5e47528f2c6c10dc5475615c8b80a37f199c8394b0385722df415c8b029dbb3b8476e50ad80b24a524cdc311061e266a770c5db1dc20ae421a91349dc31dcc3b5874d1dc22df4856872f170142b633385db23013b865be85db0cce44d2581c30f0c8e2c0a735d0ad04a23da24d9c4471cd626cc82785db223939ae2ec85dd20ed26ce2238ee10ee61dac3a68e6b088e3b848df91e520ee09c478889b3239e2e624d9c4471dc21dcc3b5874d237e479483b827104ce0bfc18889b323aa169c2d28661052e26b45b580d3012a) (ReplayFast.packedGroup 6 0x1f5c3f6844b0c8648f48eb841f0112035414193dd05d1112e9f9862124b21e3430289ad0cbe4be497f89b70c9e19b4443883d1f823d7c21683f508954fce4d6865f25f24bfc16c8249040a170c13b82e327e6198c931cfbf219e0b049318deaa7e7197c10282770466368c7af917f07f6454a4dbc311136d11b64f0846d184d3c8e79782e31e454f7632f82e30466368c422538b9ece0fd48ac52f9a5f22e4c23989b4a70f0e9c3a84da19b421f6a432c6631eba433c017820b0fae1fb4451923f22c5021e10a815126ea4f7404390b705620ad49c5865f0efe0994432938713f1021e14f82b50562081485b865f05e6515c04353dd86124dd2432c865226d4f6686a84011e5d021e2d28f5f226e43441718277010e4f061fa9152a7534ea49d5c03b011d4ea684490f90fa717bc3e9538b807a16a43b9877910ca01fc7c7801900a608cc6cc93ab26a6058c195838aa70f00f403f8f8f00a601549d5935303de4eea9bad1f516f94c46118835ea5f3121423589b6a0773ce45c8c3f521f1211686183f51e5512be087884482a3054410a87731d860ac415a91b50566266ca2d8b910cbe4b247c691d704963edc1848b4308122d44295945b0cbe4ba4257855520630f245a34de583ba0e7c9324b01a8b62be458044af96862d4c9f98a3883531c149c341519d860c0c33290311d86516c32f8215053e0ad415885a7095e40ec91f81511bca38720a8c773035205440c4819b16ae14ac5a8853b223140ee1848ec2895f07c4a2d80d10cbe169c3c087730efe430466a8309168648fc896840916a205bc295852d071607542aa84eb095d40c67618303042a3b0ca2d83090cbe0ac45a18b5308c64be26f2c03d2782030a0a8c0d10b5616943c0877f03da02b40598189074e07540a88de49e4f07c43b585969bcb40ec9a9423b806e082a0d4c0d10b5607b405680b306b605463c0877f23824eec0ea935302be08ec014414d82a206a40a64b03835a06024cdc2b1056a0acc7d64665a752266c580830d1375111e1f580d905d1085ea3680630cbe368a10acde5160608543328447042e40c479352e38612323a914c4dd0a0d40c62ee85db245201e48188f7f8b4e16949338f7ea06340c48d887790ed61c1c3b981bb03da07c41da874b2622197c9719326a62316941f592b58a12141c26384f4a45317741308041216e4b243c0877f20624e2c85b865f26ea27e2818cf9f0576443a10bcde5160608543328447042e40c2819c2a52065085e01e85ab0b4e16942ee85db04c248a403c80e901d64c4433082170312024c1d58e9d82ce46da10bc5ab0b4a1e043bf81d5042e05148e083ed012e116210bc5a717c216a43b9876b1d3a4ad410b531181d203ac01e87790ed61c1c2d587810efe4b244df81d5012a470c973c76b0a0e14142cb8eb1250f066c1da522984c242dc01e947b007a42541744de5960608543328de524523c9a900c1371eed40c68278435208d37962238665042a2c0c945803d0f021dfc82782a5206637940414f058f223dda581c2150cca2c0c7824f27a7c2413a782c0f1275242dc6e882e3060a176c9004b03842a199422390311ba22c0c2ed85a728c63c9c78290b69e4f169c32f8435084a4c42581c27b0bba01146e885a90b4e2c0c9938be11e4d46c68d8910f0cc64432900c2f31a72018c6d1865f216f0c24900503b80be0912818c665042a40c42ed940325d140c62238665042a4a2c81892e8a06f41dc2008f10a0633c1c200904c9e4f3de415290b708023c9a7bcd11d08023cfa182cf7928d5085610a93d906093dfe94380f29eef078c9734305842a40c49ee85a500f2199418290371ce235d42e1824904ca3ddc814903b07ee3dfc1f5865f1c3e1e049ce8d2b290b07c4971c47528a140ee2f493270c360bd432f88711b46472c7bf80511a8d40de2238215060a4f7407480eb206201ec13286650b4e16943c094850cc24c9c5f093b920760fdc81b939d25c552162d587810efe4b244df81d5012a470c3b59485241e165aa42d3870a0d4b061c88a7b03c6053c3e0881724ca4b046485037a06e0a9483142f386120bca9eec2152062111c9ee8664a907025c05f5481860e285a9eec2650b4a5202432cf8f007a4f744325481860a40a490082f30cbe52047388d7507ee34fc7bf5481a59221967c787810efe00f4432938a9f0f3e1c2169068a8ff015427a5031a0620d927bfcf7f0576418a818c2150dfa0c142ef4f77a0620aec7bb53a986124ea2a3dc0d5017d51e621a84371f0d35d683882bb1f050c161359228842b199410a83051aea3c162d380f117c23c149dc83ff264f0c24a3c4d75888e0c149938f8104ce18842d387791ae9508694a800d284151be6488c8b15ae152c91251cfa39e3c42a2dc30928dd4ba618492e8a64f0c1410a8665088e516c993547985ea2f62a2dc5a704ee518c07883090b4a1dcca2d866117c2034c07a81b903da177c37e83ab23460e3aa2dce1d0cbe516c6358463191551ce0b7838ea5f31dcc3b58b53231e1e5c0f5881b10c6163c29785410a8e2d1c97c8b56a8e3192c6485327842a4c9a81dd03b20ed51be18182f5162551b603182429e073c0c1298f0ea5d30c0c59e4bb397662cf2182c2150cca4ba422340878cbe021c182546ba07a0a8c7c3503b854a40eaa34c0bf23fb03548fe54678bd2))))) (q (q (q (ReplayFast.packedGroup 6 0x3c8e0f288069cef1e4c2c84e1d8f1a47ca5d5c5570a552e1e13b823106be09ea5c2cb87170a11bc80e4b678c1e08b2580d0b71ced2be6580945b15f20bec5b348879e1a100483742158c1e2e4a0a8c30914f5023e18482f514c100ce2d680331efe034432f82d9241643fc10a808f05660a7c15a82b102a209242e185a5175609c41328d3f137e221c70e8f8d1f923ec4043882c9c3b01ec03385ad0b56169c3c087730efe03ac04a8cd5236e059c0ea813502164b041c548878b4a3dfc32f85ad042a0544019808f05620ad414f82b321fe482c5d58d3f04e2221c13289bf00f608142d685ab0b4e03ac04a8cd5236e059c9b981a906bd2eae32f80e1049208142e18bab04ee088411982e31e46368c86a91a1005e431c027887510592eae07882670b4e18842ec87730ed61de470e8edf175651bc93e874c97571de493e8bab07fe3d2a8d4d3c11ebd3dfe90590ff011e16b410a815100660ad414f85a70b4a19848d493271efe0acc06980f3290a3f027bfc2710b4e2f847bf83fd21a946a62d68033042a023c14f82b523524c9a905d0ff0b5a085404782b3053e0ad4158820500660544905925f2422081491b80d10bb218841349259137e3e940f8807b0b5a16ac2d387810ee61dfc04a8cd5236e059c0ea810b23864b9c1c5525f8ed616b40198215011e0a7c15a82b102a2169c2d287810cc24c9ca2880d3235207c42cb807b01e62f843e1920f2181482e2d690ff042a023c158858724b2482a908d21104e9496632f9254a46f09cc908c2e32171482e2d68215011e4c9c159829f056a3e942d384751efd46a62d391a117c203c28d0cf2f07fe434287fc309011d3e768e981469eff2f848684f4d86fe07525d5d27d226d2e4e3c991a10b211cee2a6873a953f151c5d54a3f8f2e4d52430c3130fea1f64104408f811e2df2419c10f03a91f0e0698a9e811f2dc42d687c3042a081423b81a90b5a00cc0a8808f0f861e5413285a51e9a28fc52a88610cbe26fc69f860f00ce1de41af8b93149a1afc41992e49e9b16b40198151011e1f0c789835f0b4a197c69f8265137e019c3bc8b930cbe3d34331860f17462eb47a7c3d122a53d360f18795029247b45bb4b9384ca16b42d58227028a0d5c089921b051e46da5b4c79309024d523e1c5ad02a21f0c31091b096bf4b1488e47c38f8646c254fc093012e34ac9ce84588f8716b40a8808f049208542e185a504d21f0c17f8b5f0cbe34fc5c9846527511f0e23b85ad02a2023c17f82150f8609a412485c30b4a2a7c7a68b68953f0bfc2d68151011e09a412482150b86169454f8f4d8cbe34fc9d44bafa3523e942158f9c97231ccc397911a96c7191c5d74a9f8f2a0bfc2d6803303e218140a8807b00f2019c2d585a70b4a1e043308a3f01a6078c7bf910f23da2d8c91980972492030a430ca3f0cbe29223e1c2690bb2181403387730ed6193c3bc82ff0f2a21845db8a5116ca078c32f8b9f08d62a7c782814f07221f0c3e2874d110622745dc866d0e5e1b9254fc135026e0d545c348618f2a0bfc134860500ce1de4240886114aa4d5409a813706aa2e2a430c1eb09021e543b9876b0c9e1de4908859124be217c4308391112e220c3a686e50cda1cbc9058b6a811f023c5be49b787ea43fa047c5ad0066054410a82050b4e16943bc80f11c3a26dc047827b0c422a7c7a7866101a603d40dd8b911ebe3d3422892369723443c5c88451246710ac8814f4f840a09cc4db87790cbe034411980f51b4606ec5c88f4da56a46ba54fc5a705fe443c5af865f085648fc88149b7936e11ac2408b9f0cbe26ee17f8b64936f2e5c2378b930cbe48ca1efc5ef07bd26b616d88a290cb05bc0b384b0811f219413386210bb209242d385a50ee638744db808f0cc22f8406980f5037207b417f89ad16c9023e70e85c30ef20b6432f80d123fa3b7c07a81bb1376508454f8f4d1e3600ec04787d2953f0fd495a843b229d26ee7af83f52842454a4dbce1d0ee61dac5cb82ff16be3b7c5518a470cd20e441cf874d1739219617f80e10b4e16943b98e1d10ca19845f08b6501a603d40dc81ed135b2a7c0f5925f07220e541c68b5c90cb081413b82490b4e170c32f823305c6368c432917f1ebe454c0178e5b07f6013c90a43d3829e47a436f408790e2472c3e94033842a054404383d30cbe42dc32f80331e9e26ea440c2db21450f4e10a8151010e00cc10283d3056a0acc2d28fc111023b9c69f8fb107e20bca440c3ff0897039c4f943d5828a0d521e9c21502a2021c0198b7c858313541df422d8f1a478a019c309135a197c22582490b86169469f8033058209a421f89ad0cbe4be497f89b705b222041ea83d31f124eac1164881935a197c97c8fae858300cc33185a5089626b432f8d3f25f24bfc4db82d90492170c440925905821f5c8e590a127ba454292cc663135a197c97c8fbe9103198c4d6865f25f20b6412482e324c500ce22589ad0cbe4be497f80670492170c32793f30c0a09c4310826924b21e34336888110621014a2b91cb0fae082c0198fa4a8af26b432f92f925fe26dc16c93dd2145500e00c807ea7e7169422589ad0cbe34fc97c864325fd4f761ea83d30459221e7e483f31f61190e8bf83f322a5112e102844b056a0acc77382f307fe3f02225c9ad0cbe0b6412485a70b864bfc97c803b0416) (ReplayFast.packedGroup 6 0x161c32c865d0cbe1de43d38c1908d2259c5c592888fcb04e478247a7843200cc48b927d23ea196432e865f0ef23c6c3f2949b23d108668fa8218823304645378899189d04660f2937310be225c3c785770d824f4c79191e50dbe01a46a3860d0fce522c08c87a6a46f1eac6294ebd8b0e19a4627839b00ce3af447d51e980ce48da10cc0330b0e197c1b2821923d2495293ec13b282a47d6184813a900f201c15c82a12171201e85982a521e91eae0f2937310be225c3c78137100e1eac9e951b3854a40d27c8d1b31f213f969f093de8e130ad414f8fe48a2f03f438485168fcb034407a80f103761f928f4c13b22af0ae4158904e9e3700cc78d86e5251204ec18489329bcf4dcc35f8de69e3704ec0198e1d2512235c09d4e1d86120c1c46a48d786120c1c46b4cf184060d5a5dbc139147d2ec678d825720592eb62f88626974b006c1f54ba38ed6158c9824b958b6216dc330488d82721afc0f18791073e49947bb88171096225c44648538afa39843878852829707640a583c0971b0514282490583c61e443b9876b026e2e34693868d12092e4e08d81e3073e1544932814b902e206c3e087cd02952e3609b86c127552e168618bb696d3156c917413b82762df25b2c35306a205041214b63839603d25b0c1cb01e52c0e2dc8660954f010c0944a4983fe080c1a84a438c722f82458c7730ed61d322c6c1d90b1a217c42e87c10f92052e581814a90a7214c458413b82763c4a48bc5f10c45245617f8b6091b7196c678489980ce3af2289c51308990ec60f093ba86d71e1434a86de82772df409d83b109fa0daa1e8c0150046030a1d8c65d006604ec8fa86230dca197c1b583b11132291c30788db149223b452b84f70c8e0f9c9808a4c8763196432e865f0ee62e6c5d18917122a23b45df93cd076213dc2b183e7175a0f448ab853b1762127c6dd43b1977e2a9c1cf930d0aa60ec45d848998cba188c0f88b710cbe193c27b88990ed624362b08596913311dc307878d11322d8c8bf43b18aaa48bc8a0816f07610dae1b583c916e9242e8f48d269213526c282436b86d62e52482d4210e9923b6a028eb091331afc1ae8e1d0c8e2e921b5c3c916e10d761ae8f7e82772dec520836b23ea1b94068879305b22dc45b28ec30cb2197432f803303ca39dc42f87c11096226409b88ed26aa349c0338ebd120a49f45bb86a5027524160688ebd09f249f2476c1371212170499d890d09f24d54693890b00ce046c75e88ec91331b943c9890525122db406886590ef208c41ac89bf06aa22641a8813506423354a3580ec920b0f1c1e18015120a089c1188359121a04e48e4827300ce2da21b5d1f50f260b645b88b651d86196432e865f00661de40f58e7710be20c444b8b8506d62e4c52a436b8c464b6c521836b2936292452a8067149a183c9724b8585b22dc45b281eb1cee217c44b87930cbe2e345c281491727183c8f24b8d8066197c32e865916e21e4c8fa86e505b22d940f58e7710be212c44b949d0c463b0c3bc8b8ba936141a5c2c1eb1cee217c44b87730ed6193c5c58b850c1e2e4c1c886e10d1a1cbc5c6549d921224542e08f7f0c1e47941e383c3121a089c482549b84620dac0a28d3f06ae5264113535384620d641ea47e584620d5c4df832119a90dae068823104ee49cc8e480ed001e06ec9a9832106ad0466360813703c6217c42d88670f82200c44b886b103a052c0a7833d067647941e08119009a0dac6a387e506392e363a68b8c8f571eac8f2549984060f1c34485c0a5e308c444c52db91b2236c2e04915922a245c2e04909920e24242e052ad8316030a244c03d010504ee361813b0ee61de44258803091121260f2811b25b64ab21aec6bf10920d723acc49b0a111b9610081ff137d138e93e8a408913138c9788489062a1a2a370c6e50eb21b82a49c6bf0dc54ee6a4993b8a6030f448ac47898f124c02a4bc3970e1a1a5439b40df81be0752a4ac3a70e99399604c82969073398441c8e64a9270ad4a49444f82362aa2065c0cb0276113aa49d0d1053e41c2a48c22104e9523e1ce9264a9170e74334444f87a21b0c227548986060bd458554638a0e518c284548584b2092c790547b82721e249aa546b80ce4d52a2bd10d07e643e29afd35f28ad518e24c8226a8af41bc12590a0a5bb4c6c96e54398fea1f629afc25904a640b2817c25d04a2095c81752ef9a724d7c13b473b8f0a1a5439d51b587224bba182d1b5060950863e08391102e0f029f9c05700fd4f761c8901ca783157c98a53bb80da46829d5cd110dbd4dce3c78590a5ff0294551458ba5b6162a97cc14506ad4b9e8fe9352a5832b0c08d8c30a4fb2a8408d8b748f571eac952526380ce09da92fc23104e93aee3c98eba905f013ca1c882f00e5496677784011f7d47c633691f10dc9085624082148ecb1b0c3b293f490770c0c5be444f9076113a8fcc16723f20e2a91bca3f027230e2908c137147d313e3348a3f27a60e4c09a8a6f189e07b49dd520b9aa241ba8f9c1ed1a55468609c8f7f0f7b1ef40a750c38a960e7c9124b9f87e6430a5b2c47b16ca2e5c32f846b173d3dfe09c8f7e917306b445c50ffa1fe097412c8f0ca1ff41bc12b8f5c9727183c0f58b92932f1dcc3b5839107361d3c2b289969f631e3c7914f7f87a21afc2724a6f94de315c564839b0cd1)) (q (ReplayFast.packedGroup 6 0xff45ec4cbf843247a408c80af00f232fc8fc81c3246e35cc3bc83530f7e09d26b9c219023202bc8f491f9246e070c3bc82651ae548de101810f236d47e608c8219015e03ac07491e923f20b2465f80b700f61e043b9877f0ed6075494f92370b2e0d7c0a283410a0a0e3c2b083aea46f086403d8119015e47a465f878101d21dfc07581d5246e4a7a956c5b50b76198294fc82b04ea47047bf52378f020864074877f01d60754283814506bd47e616791f9040246da65fc21923d203a40758119015e02dc051807b0f021dcc3bf876b0ef218146ea891704e209a45f58cbf0b4e16b42cb91b70a5e47e41c8923703aa0d540a981490aca20540c18d7f0d822ad240ac7c9102a49f63c883c0a46f470c9ce850508b2155491851e9878647a265fc21901d203ac08c80af016e1e043bf89171b6a3c6c2d691b723f20e4491b81d502ce32fa91bc13f0a0d47e63c087730efe0b3c8fc8f76a3e3183c3c691f0a34311d480e4a8b9452430c5454337826e0cda62dd1370cc644d25f6c2ff17d9315e8d0852c9593316c56490c318ad485e90b866b0cc63d7a90bcf5d0cce3d9a8fac67f065547a61e289fb2377034c22c51b585fe29726bfc7911afd468629584a10ae5466e0678064a1db1dcc164838b1eed40c60279007805e485a7eac79128c13f360179215040d3dfe02f87be95db15242988aec9eef18e414d4f4fa34609da78dc5d9122d3b5e0f680b701d916363c9858c9d7f17e41f34ebd83764a7a5fbc0cf028201925e3c5a5178d086610c81f10f022d8c3068d2b01ea033c6d18beb14b734e4a164a1f85fe296a2b2c1dd03c628a417f8a1e843304643bc85070a1203c405785650cae034c10c8b6308b213d424c84208433159432b865b0432046407880af016a02dc28485070ee60f0c228939d07c6139c306852d17ee245c2ec85ad00523af43b9876b059e1d3414d856f1d7e0e2a75ec9170bb21dcc296850902320b2475e83a5071e15bc75fc10709b53af61c88cbf8ee61dac1d7874b0a5e48944bc4c8d94d60bfc52c4bf78ee61de413b827b03fe1efc014833f022a479c34585df11b5159610c811901e202dc28485070ef227ec5f58bf704ee16bc2dd863916c6088416792ef072232fc2b292b509ea30f424e933f046e51bc8cd8c8c997f018c6d14219823203c405780b50a0e1de40fe8213122e32fc32d865716c608641e183e311b63af413c8e750f7d3af61098ebd06bd08663bc8218997f0464078821324f2245c16381fd015e02d428387730ef22e544fd91c30c1a0e3475f8d3909ea486c65f91b118313afe3bc8da300c6006413c832d197d2a1e14683ae94bf297c543421989ea08641e388da94bf0bfc52f4c8da03a314453c8399191939d66cc8e749d7b32fc745c2030b820c8c99f4b6383762d8a70ed0070856404a688d0ed085643d2668c2d105ae0e8c14d4cbf86be097c1ab4c558426177a627c20103fa0b425fbc66117d62fda537c10714dd2fde2fd8276955f2abc5784beb8f021dcc3bf876b1baa245c5e3c5a70cc12e2e625839f15852abe17f8aae94df29bc9fe44e5a44a463c2978817187a225c2724b618d5e30f2581d233221d128e3b987790b7a1a2c251802894df16f41954a5d95520e7c5e64a0b95860e5460449fb8b662c0a3dfc7810ee61dfc3b587be932f18dc20f497f999a0bfc5f54979988625be17f8bc69213024c04881d480bb01741f5490581264ab2476c639052d235e76b829f056a435486383fb1e5d213e04e81d48f7f17fc12347a98be217ec13c473b830a030a39cc46114b918360dc87be8b1718dc91f4565a7ca141a28bc1c5071d04668fa8119286a04ea272c68d0dc1118e0dd8b60867746ec39c43078a8a162a0a5cfcd054a3f5208cc4630cbe1dcc3b591f5067604643728a6f029623b42b0897f0a2e1d440f18791236a213a0a5d1f509ca47d40198119067629bc372813b0f220c1c2b28c310c1a4c1c0a5460d922e196432e865f0ef224220a5c14b15924b04482414b8f22052a303c7a9111d15969448971029623ec2b286b718790c1e181903125d1052e1cd811b0a9e052a08cc33b23ea046432f813b2902235c70e860705e60c1c0f1879113f61834a0284f7132e282c1e08f7f109a206a306d1f502760c1c17983c91405181e1838a14867747d432e865f027629bc19d8ca919a2323c27284f7197e0f9c32584611e9d139664783c9196d0cee09d91f514de078c32f8791067613946558c9109ee33048d0840106b9139627b839d03c6499440b889710961e4460c8c390d7e04e427286e307f63dda28bc95712ce3dfc27b8978867700cc09d91f524fa0c0c48b873b18961e440f1839d24ca205c40a889711160cec34a836b0eba153439b433b873a078c9328817112e200c42587c110261e4437286590cba197c327877918e625c464b896f1efe4a242be8cad0cde526c62a86c1026e479419d886b2826349c303860d0a2d1cee0f18b57168e3afc932881511163a2c39d4a6fa3ea046462148998d7e04e468886e28fcf119420491648f4f2fdc1ae8bfa8eb3046c58e41198232118e8fa8a6a823304640a442198eb213d208cc13b006649f48fa821904921e9c08c84750cbe118c63541198dca034416c877f0c9e3af408c866f2511046607092370b0e04623d3c21923ea49f43728033122e) (q (ReplayFast.packedGroup 6 0x527600880190105526e31b841a9f6f10dc2128fb6a91700849445485897a05d2a40cb3d08f62cea00dc0130036020a5ecc0591b452c2e585830f05f62f627e8cfd11fb551be23b8b529fa30ff47e89024a8d711dc659518987e20ff48924ca788ee11d42308ca6979f17e42288d3e95bf14f42a48cae959f2b7c5674aad979e0e545565025a31212f48124fd1897613147e8824f20313f4625d84c51fa1518617d830f17bd2b3e567846515ad513e06880ec97d30bec1878be8965718e41694a2d94720bfc5164b07960e0bfc59546118bf6184290ac5cb07f6013c90a430783be046c183544988023baa1aec60f0f1a0d729c9c20103fa0b3a817c2db1d913c0e81794851e052c3658682ff168d05d60ba85d700764e4a83cc5d320f13f3612b8fcc9fdb3fd425d8fec9eaf48e421284351ead48ae2e785c920ed445e838842b20c93d8e018922a9d9309547644f01898a12f488b4efd9ec63bf425d8f009ec7131425e8f62a84313d428154138086133c96b40fb802203ea9f9c6710d3d4d3e2a481df269d2cc6598839515312c465a982ff16214f965b1860d01ea34ac02e4b0b96160bfc59e53e1967a119459953dfa79a25449e8c47b12a94f3623a847712f94f1e32b923123754eee79c840122194ec69d88f4907fa3d129d8c40107fe44d29d4c2e311d94856017921504194dce228821a9bcf080c6f3533b807213149154bdb8d122f6a6bacd75056a3f041598d74a65f0c1409d4adf88ee118456f530d87fa515a155cfc1226e0aac8685301a79e12b280bc4bb202d0dc64048370a5df1d741b752e5851202bc1684a2783d6078c0ee8a26a5b7142424e8506a5970a1c0b183a307194b1614383a5059d4ac63b9816704320e3a933c2c924cd4a7e084868a98af05a462b512b8e5a44aa24fc49f0ae53e9e7a080e31f4d35ce3c0877f0c720a6c6b9809903a92fc61888bf0a50b156c3a545438d2a150c9424fb59f6a10f49e8525589d6051a8f4cf9f01c63ce28dfd21b044d08be028822ea36b135428448578aa2215a19dc33b1865455604a82cea1e70c448794bf185fa2fc2879c2fd17bd271e50182ff138d42d60f493729eff183c8864ee18ee61dac165874c9d3b222c39a4de7843200a2698c7810efe3dfc9658246997f00f49f94c8d820e2a9a62cc78f1bcd2fbe9038aa697b7044c2584b618aae1d2a581c3f51e812b268aa83f51ec10f7e02883de955700f403f4a298f2246fa50fc1b90b2d285e2b8859687c70f8c032414d829a28561888d30939f273c17f8a188e730c4439c49f3873e35fa0a6c14d139b270417f89e0938b27144f949c993920c444e649c9939228524e6c2fd17d1271617f89c4931b26344e682fd17dd26364e68a169307263418882ff130526364c682fd14c1272617f89c893f71b046bf497f8026008405e49798cd63972419c00d289120b6903832c8e730bf45ec466d834613540ce4661a112411c2eb93a905b642d48eb8b02851b0fcc41642198f021dfc0858832829b323410c8661023232fc0a681ed189e01ec03c80670f021dfc3b58779051a2a2c6d189fb27120524336873903aa4ff42cb85630a0a13d40848cdf07223c1409b8bfe8cdb07b409a8a1f03961e043bf91ab033a158c593428d8432198408c8cbf029a07b403387790cda1594146854b12fe50b44bc8c2717fe11a49e9497f92fe4ec49088c588e731e043bc8d2b0a960a32330c6610432046465f814d03da19b4555828c8cdb32fc2314661823205342b2c0d31f2905360a68c8c851b01ec16882d7051a1ce20a6c14d197e2a2c5ca8bc70cda15941c886611715159610c8565197e053433684630292019c3bc8f0524fa04dc40b87c11452152c5ff4a29997e2a2c10c807b02320b5c1468ac8943f0e4478247398f021dfc7bb8d73256119b60a68cbf15162e545e38a290cc20e4410c81490f1a2fac0f881190c9e159493e82ff1032220c5b08a1f0e72183c33692c504d60b4431c932e96c3053465f8a8b172a2f1c51486610722052410c856524fa205c3e08119074a2aac564ccbf03e2086403381190f021dfc1688f771ae603349e34a29a36a32fc0a68a8b0432046403d8a29075e2aac1464a5f82d63a72330c7730ed61d343a885610d6d0a364fd8c4f0ef20b4431c828d06e6297c3304a8b83e2034c0794a5f84ca0d7c8e0835694530b5c69a826b21ea198c87944e58f2a0f020a6c119197e313c10c80670ef205242728a8b1592053452f8a290a92513a0a6c7730ed6159493e88170f8205349608979244a14bc8f48b610e961a9c46d925495931de408c8219197e05242728a8b0ee61dac1c8874d0ea232344bc852f00ce4ae442f87c1029a134c9604a8b97162b245458a5e9593019c7828135026e2b242a582d105ae0ebc1b991f88a9709ac130835489cb05243c6854b14be287c0f5860f09021644433881d1dc22f6c1c884e49dc307ac8da927c8a9705242a58bdb07223b844bc51f986a609941ab4ee18cd219ac2724d73813a3dda5edc7730ed61d3477087508a97086408c8cbf12f22aac16b83910a952aae69a826b2361152e33482ff244a12045ed854b155519865f586610bf609d2536ca6d080932fe10c91e9023202bc05b8cbf03fa34d4135826105960b1c8db91f902ce35ca8fcc773071a35ce8d88a0b21de421c85990f305b6) (ReplayFast.packedGroup 6 0x32ea2b4c477198510362fa845c805700ac7448569081a210e04f84208ad300ac1e285c31dc615f42bc85750aee06ec0de81bf0b2a25ec65185690e56117427683e1142232bc26284bb1b1a063c4214a118aee00ac2ca857919060ffc20384f9150a331448bc763035606d43ad91ea908715b493085088e571de422884f48ad300ac2bc85770b2a131c66185690ad611fc0f68a10881b00ac744841b081a139c39581d10f021172395c40d09d63a242ba81d5013637a2206c02b1d123b8c2bc8575081a1354918841b1aa612ec21b8c6f19a60fc46a286cd89de114c0ea440d9dc600ac744840c8a3b15f42bc8577194613dc64a440da462108404d8d53086e174c2ba8d2919a600e40ea884309de0fc46a2402b9d12101c77185750a32146c28e85d328d6105c20684f70b2a164c27d85590d9a336c7608917080e3b0466d83c50b8615d4953802b23860754229845509ea533c395402b9dc6174c203802b007e210c6afc3ff1a351b362e18575086a3374581440d878a3a24a35840d09f21b3248bcd970072210c21b83f107fe357c7428d1b09de53ea366c4070b8615dc87994ff0c46245c36685f51d4110367718519081a540e25d84351d89354e21b8d52881b10d428c8ec51dc610dc21a9501108e1eec6b2840d0ae605c40cb8d9b007247da206d501107e222433885d30e4a103434b546b9d1248fc21a84371ac94a9e0098025025535de0078d76a1e74f344a84c698afa15dc63446cd8be61b342e04ea1a1e64ad274bc57718e351ac6384e899d2e146420a85af086a3a22634cca718d13a262038ee30afa15ec76d8ec50ba612eca8088410ff63a84421800100620f6468f8d3f1d113a861f883ff1d1242b468f4e978b5e101c2e184351db63a5c27c86229d2f170c2038edb0b5e3b8c74b85790aee32bc2b58437098a35940cb8d9a9d2f13ec3114407886a101a749c4e7098e14646f485b70955360602c8aaa8177011405d4407886e0ff477185c7080e12ec42180391b3610cc3358ed109aa31ca203c407099f109475044078866101c7628ed12a0614642db84cf254e366a6a5c4c51a963a5c74994131b01138602084e0991b065464645c38b863712a7ac4351da1371621a84331da1170e21b8dc51dc653d42d685ab0b4e170c2ba95072a1212ec4219501005600c401c88410ff60f5c21a84251b363a2466e8d1f1d42065ca828097247e00a408194faaa1314bc2d38435084a540aa83c4351ac94a9e26284c7254d371677194f51b894a9e2bc8c6e899f133c95355058afa15ec025805907b23a22421c4bb108537166e284c1097610d421b84252a0937162e18437086610d42128dc52a0a210e1e688432a0154162d395039da2359475094411d8954062bc857b0ce2123a6e2c03b29fe176c6e254ff886a3b6aa7ec0eb1a5553ee01e923108a6025c28e81d501d602f2a7cc197258553de04b8028a9eb0ffc1f885ad0b56169c2d28437086a10946b28cdd1d12347c750923f08a600f402c939d2462025c0148be501d601fa1ebc57d0af60f5aa79c84329dd53c60208082a9df15e42bd80ff092153b608480289dc710d4771431b8cee0c6aa75c019046e0c9a064c5d70191163e3c9858ea9d31cbc2e6864ca5eb07ac97a54e78d461aa446d54e587721b2c3c141e183c201ac8f6464581421912038c06300e1538e36487068447004411154e18026008405f5197a32e091a97fc0a725fd537e4cf806d145d01c630083ea80df01c40378984a9bb0dec9d154db8b5e169c31454d98d060ca2a6bcc1d29a63042a13c5d5284d535649c94d31251407e80f84292015534e34a8148a9a30b2406046818d0a1a043c154cf8d9a1e0c34284f48fc717a43f154cd81aa0bb2a65c5f704894a5e3829296a99319ec33c8782a98f099404252ab84ce4aaa9d2c5dd0d71308e38b838e984348c438f863f0719122e2c185810b0a3084611848b183d1b1e36386c50b8143ce0e5845c9ac707849d24b138f321d2a279c021084101de279806107d901d603b800100e921562e988550ce6358a4cec99d16260bf44d449c7a1e6271aa62c5fd0f052c0e6ea8622938b52f431547398e72271250acb032201273650a89cc933b0c4417f899c9d7f203c177865f1d7d530ea0680292576015c1774d83a04a13146c1508b8496422aa60c1ff05e1303ea608c0f13aa11ac4eb4c0f890a11cc60754c188da3062a52d4a5202152fe30789faa97b09cca5dc5f70c4552e617989b506222e62a5bc60f0dc52e962da8ba4a96b2dc41ce8c1ca82b0c24a0a54b38b620172040c08100a6016422e54b180b20202a57c6ab295b159c3a94a11a60e11ec50854378bae12f407f9436a95717d431354a984ce3e020d7c1af08992a3654682ff1531529e2f885a28887110c66f8572a94b0fcc800523d878648f2596cb2d072a2a425f4c39715ed2c465f48b10a8af13140ba530da8ae4c341f890fc9c0b173470246118c721842915c5d72455504e0cb9412921b1e6c4864bab8e2a2eaa9a9c6cb26a54d0632a93409b5f1b346d753c18e2a4f021eac6d507a951b6300946c9cab04fc72a53af874e4ebaa3fc05928fd528e01e94a2842f17ec10b4c5f98be0d5401e8462a9474c1c061523d8bf217027dbd23d086a3edaa4fd49f294310d421f8f9ea93f443c21b8fa4a917197c1e2948b132d)))) (q (q (ReplayFast.packedGroup 6 0x10cc7e341f9a3a6376a065c6550195022e0fc808b00151d7e769875f08563a623afce070ebd1eb62c185850d991d7e6ad843f1da51cde2ea8d3727e51cae02187ac8b1f11ec2c746ad81fe12fc338849482d305a408a43178b96096c72d936d062d170ea3680dd00e114760b281ef0ab20682279c6ad0d4a1702278c3bb0cba1e0a267c1ed016e068a0a7c1df25ed00ae2bd875b036a06ac2bc857d0ec600ac346814f09e2133c64d851d09f629f465284f30b862b72279c57d099e053c2bc84f10af6326c27d84f709e600aa366c5f507cd13ce98386b4899f3714278814f005615f42bd84f309f61be463386cd1142133a279c4f10aae155427945758aae47820b6c16d13dd15a601e94f689e3053c63444558e6e30a493e414f9b8a00ac269814f00561bd42c98508829f15dc22a814f005637142698c7088ab00ac6e284d308aa053c2bd8c6c88ab371401584d3029e11542bc84fb196231bc540802b0d1a1d8c0d581b50eb613c44ff445589f6371422a802a89e3100c1e9440d82de1c841c541b1897a3b120a7c14f141e053c2068e310362053c01584b50aea141437486f90d9a133c6f885a50b62196c35c87150aae1e0c0df8596836300ac346875f036206ac3ad857b15a229d408d84f1141a32042ab89ec89e30e7c3e744538bea37c2206c14f0af215ec63c8579029e15ec4bd414f829e114c06985790819133e1fe8d5e88a7053c0de84b50056114c27d859708ab155c35a445388aa053c22984cf08ae10541e286d103a215d401594c901a600ac2bb89510b82176436689f108fe322a267c77109e2262a229c1d1039615d43c1856908a6133a2b4c4f50a3e115a22ac14f08aa133a0a7c569029e00ac267888b0dd21cac2ba843310ae1e0c28d94f48e57105c1e2857721e610cc21a872a911712d42b4850890af10d466e472b9da2146439591c31d8a12f421b8d9b008635922b4c4fb096a00ac2b486b48f9f15443e788568ad315a4015814f09f638c43468763035606d43ad855713e6165ca0381b923c2139c22e8a07111611fc56b85c314f5222e4c989870b87046c9d54569829e13ec2e185690aae165ca0381b923c2139c22e8a07191e11fc4fa456989f615a22e1c4fb13e615a625a84f38d6a00aa0a7c4cf078a053c25a802b0af215dc27984b109ce009422e88db0bb21b3464184fb111513ce2bc85690b8613cc445c88b14ed22562ec86b0911715e4643802b0d1a1d8c3af81ab036a1d6c9d586df02362254569888b03de4c1c2cb8c890a5e282621a873489e715a4503845d07c213ca503c02b08a23c6c366c3fd197513ce1fe845d09da170c25a814f0ad200ac2ba83ff140e1e0c2798ec11a3612f425b8d971d9a00fc2ca86cd23a6061c09544f38c760f142ec84f2940f336c4fec5d90c45170e25a85090ad315e42bb84fb0ad1053e01585790aea27f460a814f0dfa1be466c8e5129920fdc2288e3a829f15e460a814f0af211dc664414f8af230542db84b50a12053c9188a8b0b85053e015868d0ec606ac0da875b0dbe22743e283ff029d27f62bc87eb182a00ac2d494a707fa281a267c435099d0aa61548c7693df05a4014498b838a114c29640ef83da03ba48bcc3f078113ce27985c08b8711e44c5440d8b86103464245c388f211dc509440d88fe27ba015c577005610342bc85698ad2320a203c45708b21de40e584f48057245c015840d080e28241e385c30aee328c87989fc941315ec2bb87eb08ae034c2738a0908f231ea203c4072a063b8a507c57b0aee30da4f5c16f2651245e2068c68880f10342bc8577187610342be8577184a170c015840d13d615dc20387eb08ae034c1e1891712a3254423c88d0880f170c01589eb080e15d43b587730f02283c27c8b031d3610ac76d4a0f881a3a5a4fec4a511b527ae2bd8577081a31ec2bd8577192910362bd840d13fa13f44f58c6c941b27cc2bd8c8108ee33024f9c79b13e5281e2128e9a93fb1034015857d0af6281c2c98a850aae15545068c9313fa29cc22d4a0d941a3b8c34a8a0e941b15f42bd8c9f18fe29cc23c845b1419283e771857d0af63204650847914e6116c5074a07881a15e42bd8a110056281c9228cec940f32bc206c9eb081927ce2ab8a1f175527ae0158ee3086612ec21b84251a95245e22b87eb09ce0f840e2871d0a59103627d84f7080e103448b471d8e321c742e0440d881a13ec27b84070ec615f40d589ff0aae15644f58a07193227cc56d4a07805613dc27d840d080e27fc4f585590aae164c3b181ab08f229cc22d8a0713e62652539c4070b8615d43b98781160653fa4f5c477196d103620384f709f6245c20385c30afa11dc23c8c97197a1034a038a02922f245c63a440d8ed6280c31180d30819245e2be8c6514e6245c03380e7265627aa015c433005512e62ea84b90e624fca015c02b29e932f62198ecc93db12d42bc857b0a0a1e742cb940703de0f2463c89ed15a2105c052854f1ab24cd46c84caf8afa15ec633857b0afa32ba4ffc4f70af214746588a8118de245c033806d265627fa65dc3f11d0932b6069845c805700ac2bc857b194632b45084ca38af615dc6514caf88ee3272656c02b0a321554771857b2a0631b663684771959283e5078695141927f6636847913f9328e63d8c9588ee32f2542c5790af6284663c897b88ee) (ReplayFast.packedGroup 6 0x36cc1418cc10b8601c43008217237a32dc4078145010a01642448083007e139c53684f90b3a2a2ca4e81ff077607b422191fb12a2137c5098b5f196525463cc8bab29c5110e1418cc100e2085c2e18085078636cc30091bd196e203c0a280590912020c01f84e714da13e42ce81ed151607fc1dd86fd088606a49304443875e110c572459d96fe0eec1488cc903aa32941c2859d12a1332654581ed1992254437e87030f06488438b856d15cb310c5728fd304b2360a664c1ff06420e042e0878317671bd42ef4b5f94262b9665c90c315c92a2635785de94db330440791bd050629dc66091bd067e01c4042805909122a2c03383cf16be2a246478ccd03ca1e5c5d98cc914d92ece647825907fa411a5afccc1237a0cfc038808500b212245458b5f1766332412c8c70999310dc7d14b5f991618545af4bb38f22019c1e781eb17663062662cff1097a4452660c28300b232f69858da305de034404242838506021265dc681096132de2fe86d51be12cce2378b329963405425e917698bf3b6421f8d5c976718545364ae18a6215242a08ae085070a0c02c848906ca527a587d33d0add2c1e21f842d1d3d289e56e835a91ff17f43648df08d874f0c20f428380b24a641418af90d86159438286f90bea52ac6f8941b0b4e176c27d84f91622020c244840505ae0e945d98a1328c11b0e14180d300b24a646d98489278603cc0df86c30dfa1c0c37888ff09f20fb42d785f90fd61e0c2108ad30a3e136a47fc6c3050601642448a8b0a021bc438180d301e606fc57c80830082006ca4e946d1b660d6c56e88ff0cae010457c8a2706421012513c1a9247923fe3c1868319611b0e1418af90aca01642448a8b144e020c020946d18de1b0c27384f911fd1b0e516946d00b2019c1e783ed161e17f462f86c3160d23fea36805901060104637828301a6122407981bf15f215945458b1100364a646d983c30a02104c1f088ff17662eac38348ff96161bd43cc8bb326be3f44a30428380b251b46d98067215a0a0c45083eb1b4613ec2d880830912010465b870318be2c4447f935f197628b265bd49d09f6019c58888ff26be28b465b8c5f197748445834cb7945a2be451f8137160e5394658c35b15ba0cb41c08377059924d65918b25145e24d45474bb3951a430c65848ff96222c2c234848117ba0bec5d948fd91fe0bfc47e4b05964a0bfc5824cb1962a0bfc5ab4caf826e4f5a06fc90901bd325e2eb8c96992732bc64989e0995f0c3c4cfc311133d28661868a18994b0d247a64ca3a58229aa631d38303da075407980ad23812fa6181830916a52b365f48acd073e318a5f4c39517d13286985899719411a462d386908f7b10747db46c38d8604e43de93369943475c1754c9f8cfa12c220cc0d70831326e35186a90b81325e01d8c969933310c23e89e0992f4d2c1e64c95a08e0ad48874c93861a2c92644d30b23ad321e1cf943e98b7467462d4b0f969a0bfc5874c838ee60baa640c297052618f41c542838bfa1b241f74005854a0b6c3198d47000a0a0a63fc26b2831281e5038fc9140e10d47df4c7b8cc6428a63cc5190add315e62b856e98ef31dc12c824b213531de8338253205526d62db89b493970c3c17d830d139531d606980cd083d31c67bd8437208d31be637902704a64132637c259211531b66e480c298d302c46bb4c67a2aa0b5a142c2c717c100261b480090509319616d8c3f86d22d7220cc4190fd52f9e2eb8be6986f04e43de9400985303441774c2580fe010413a4bc389024d7473b4baba9ce1aa49304add8daa4be256dc51917b526d614588ba8feb4bfc4da47ef8fde1fd41894727884228a43934ad38c76146c2104a298c8a2dfc20e49af80ae09a404148318a3212c22c8c23105dd152e35f94b6889b46fc8fd4405801e00f40209320842b1e5c033821508f64d5210ac30f05fe0c240f583110f2e019c2c38135026e2b742408591203a217c1c88831112e152c0a4860f1452101437086bd0ec20f3c3468215089a4ad439787531801152e27c8adb1639113636a81eb0f2e0c4418482ff061e04d409b8add0902164442d883700ce39fc0d9822715a627345688085135e08c49a988e7093a126c8fc854b06aa4c2c0a4832d1b4e275c3078287241619442268d4d0966433a569c31106120bfc1878135026e2b742408ad3044e0f1c36a83b90f2e120403385830b0e2b6c8fc807b256a4b6c101921b27fa297c0ea80eb11692b7658d8b71178627545fa80d10daa08c48fc91ad05d20bbc1438bd9237d2b6e0f184f9185e2f142c8935310be2fe43e0938095a72c7427c814906ca18ac7bf4ad198620c444ec49ab861e0c444d54a8599e60232314c5b10b5218a2540d1d71f6d29f61cb92f494ef051436a91fb06ae08c41b2445b83e2025c22d87810cb61f0a53ac1ed034129ce01f94ec943f095437146b98b4a16c435c484f852602644274a139e023fb2506ca0d1f9610d47e14a1197b6089a18dc1010635283e2e58208941b10dc21f9182940f10dc21f917e93ff187c31085c093eb3e740ea49f18b6a16b43114655886a19524f7c5cf0b92174c8c649ed8b9241e24c5c437087e41c24c3c5af0b4e188a4bdc20129812546365835292171dcc1c5488b8f2204e4485949290af4e0c0ce47cf87762d6a094c01f001e04a232ac8b5086e)) (q (ReplayFast.packedGroup 6 0x1ac4a6a896d0a8e23d40f585470e1a0f14141836b1f72066c1cb912e86d71cd494188ac8507151c212842b19a61e220f5c3c5050505760ae8407036607ac497415d836600540c0840711de24fc2de85ab003a1ac41b5854d0d2a1e14386850f02ba14521b5c54d0f0a525c455889706d514561e28515261e21444528a0922cd1456215845f884a460a141d16b0856462a0f5c70d03d60a0a203c015003a25d4180c3c912b906061ca81b3030214bc18091a70b110c0600a81710e5106061ca8171030200543944181878a008e683912d0852450200ac01515fa0e8200ac5b307421e6c00e8023002a0f0c1e293070602165ca0381bd017a11640c088f511e6230429b840908ce45820c0c01d0a7a0604467895f014a119c7de41818a7a0602180c407060214bc1d093070b66145422f818111f51456180891f060214bc28a85b283030e540ee81b30f2205741e0881b0f9a20440c08e610236238a28ac3c3078a23148dd8967107211844ab4407860200744b843018a5e16cc0d9801d07860f143c684070a260c04327865108ae257a289c1b3003a0f0c1e3851286030f0c1e2885312be117c8dd891d0602233a203c1b30f1a14bc1d093070b661c3c2bc83c3078a0f1c29288f10b7221bc429881111e6145420388f68b730f0c1e2864f0ca2115c47941e983d23eea292c39503ba14bc0d9883b014614922d9c3a1036600741e2896b260e23e42a78fb701460e542c4c1dd0a4b205443945138d7e1b04370450f87860f1c35f86c112ed0e8600e850883d312ec7e141b3803a25cc1e48958804f1e6c2b09406803b05241e183c70d1e089c2f1892f0742009c29283c51b6a101c00e85b901c21e3c29281b325e6162429888e883671e3c2bb852507860f141e3885f10b61f040f48d3900ce06cc47485b311d6238c307865122e6458c287886a836714946578941128606cc49e41e990b620dc42f88970f1e238449d8949026e1b0479191e527a61acc50f802d0f5620bc9a0401d8f1e15dc00e8015078601fc4fc87d514fa34e442d81e911c2255c4a7893b129220dc09b86c10ca2031c3d0851310d51f5697990b5117d1ace0f292a4836711ec979885b106e102498981b3277d1a4e2e4860b0bce4972347c5070bc70e8401384f7129a36d4486801d002a0f0c0f8896888fb11f446545b98b7233344ab45b988d212044b345338ace136a1d0c3a111b914962ad8524874348a4013879b0ac224941d0940711910e861d8892708be246c180893285bf07b405b944e804f24e446e81490f0a22f446f84b50b7a009c1e183c703c616e449785772186227c477885f10ce218c2f187c11096200c44b881d125a4994385853307220e5c4918163074224ac113832b124222cc36093e312360b7c43743a18aee1e1435f81390faa370c9f8949310de4f5c349868f074116e60a487850b7a16ac35984f7124a24ac44688ef0b721f1444e854b1265237e2de85ab0d66240c0a488dd03c6523c40b881b0f82218c44f892f0b7223bc27b8925111a24aa2dcc3c70ac6136c27b81170b7224aa44fd2b90a66430c49685e311dd16e609c8d268b6716f42d585b90b660f0c1e386bf0d82239411388de907b03442c84653817a0b422f1c55d113d06be41e881108ca10240d7930e87a30f447db43a1805a178c07f91f70f6a1e8c41f88690926194c1d0940091e30f0c1e386bf0d8223c24bbc977044e2502669ce9d10b933361e183c508de46ec4a447c98f9221ca664c9eb0add33060e48782997b2484113892a994b175c68c43518d960d42643c163070d2fa62bd8579092d2f0e643944a9767098c12243198ba60c62117c5ef045d2eae3838b5f8ee21d3257fc6ab0e992bf62ab852495cb1de41754a7d9196007400a83c312d301fc69c495188564582478c8f1044e23da292c3c5078e149249fc559113d117e32f83c3078a037422f4935838606ec0d0489f82ca4c7a41dc3c51f6d1c9e06e91948dc324fc11389688db7137c90d810f23c1150e34284aa8887183c0f186e123e2227c3999322879f46f498543858db63e1a141c3970a850856407930b1141020e14180830c5617d485694ab11fe37c498580dd0cbe16a495f8145042a4c0ca4e832d29520d4a10ac665010618ac2fa8df1050642b498592bf11fe03745bf865f29564f0c2d38299028a181453e83bb1b6601641e784fb09120e1410a830f079e0a0c53e80830c0a52ac31585f51be242b498592bf11fe03745bf865f2786169c14c80591b6613ec24483bb028a0e1441d821592a2085459243859a5632941c286ef06a5085603381d7042a2f0c57f421597d212046ba40838506016465e8085101e46f4141872724a629dc393807100b236cc141880f042e46f45bf8cb709122a2c041803f278629f422183bb0e061e0c31e8935053253741c28cdf042924d6038880f00b2170c2448a8b14fa110c7ca821580ce2c8c5178b25126a08524a8d2e915f91c9e10b85c300e2203c8de814505060eec5728d2b0fd607b48fd8059078636cc5bf8cb709122a2ca4e93c30c0229f4393895125c22a261d782d692a30eec190838125521e0c5d9879e8e4f47ec0ff89510a121c9c1908a8925511c9e1968b690e4d2b9602c84891c3d29f602c94f094db4c2c6d182ee8b3b302453e8c4a88870c3c66085c3010a016424480f30786) (q (ReplayFast.packedGroup 6 0x2ac41487bb011503de33881ce815722a4055408b9f02087c07b8d3b129a1d7c26981c9077a022c055c43f1a41022e25a803901fe04840b88391129a1d7c26985c9015610044548821104a1fe4045887f0f623b9470a867127e60b1499d87250f0a0cec1d9831d12a51ec625a86939152208c3d284010672202a224c8a9104a21fc2e4894d0ebe15fc2c0844927e50ef64a6875f098e12d47c08d3b0672345476384011152208c3d2880a839325343af8581038207240ce857f0eda1dd41de44958b621ada208c42b1a1507de129896a8113257c69d405180a207dc07f83390b021614305869310421ec4317883f0016125404484110846342a4b8c94d09a61d7a4b6c663141525ae20087b111510a8e16d8663054525a600692d892cf1be431649658bb6098c92d49638bee2eca44dc251113525862fb862681ef001c07b495f8afe160c382850692b319c433989591b7925762c185811c42338474a49599af636a24abc1d30afe07042c280f513f2343a309c60f0c262a6a4a9c3731c6502ae026804f0155253e00692c6929b253421d84291d4525362c08585249a10ec21e8d669293078c1cc89fb026e088430292631e09251e2ab9406928b2384490407d801e01f24a1cc250109001e2ed8006928319cc2e6872f0c661a7c44487ed0ff2002249fc0ff097a124a49ec5d90df61792463c5470a7630ea17ec2fd118d24ee56e835e85fb0bf41b3406180c2367246ec8dd033d24e6050863f052d24de210863b0ea11fbe06d8028823f02e405888ca800f09b492d40018002001c08f42a385461fbc6f5449581fe1252499c5b50bee17d40328028925f1c543a6473b81261cea328d23f13d506be29d8651035d24b6226807107a924ae3bc876b0e0d24a61d481a4924f17dc0ff85d90de647bca64863d0b8124962fc94c4802b00546314923802a326a490c0152691247e00a89b4923b0054539491b802a27fa279c01509e515a600a85688e3b005438e416d802a05b242bc01510ad246600a94c2920700549c24901802a4e0a363c0150d8d23f600a934291f70054a7348f9802a379a47bc015271923d600a8a5e91e700549c448f1802a3a2a46dc01511b523be00a940491d7005462648e9802a4ff2472c0151d01238e00a922291c3005494448df802a39ea46ec015126d235600a933e9177005445d4755802a1d52469c01524c1234600a9248834f00540d348cf802a490a466c0152381232e00a91c2919300548db4029802a00a22e0c0150b8123168eb8a2929365332461c2e305a24cba460c0370ce6509a45fd1e1075d22f60e38cc08d671acc47e48b3874a4d822a5c78d0a9522b638a9284819300ec06448ab8bb2529a3d5c0950f551e862df87a0914b380423845b382ce16ca44fc03b040d21ce2eb89ec86d702541b544198cae1062015c02b1b0d21be0158d0c90d700ac757486780563aaa431c02b1bbd216e0158e2490a700ac7214851805636da41dc02b1a9d20e60158eb2906f00ac748482f80563aa240ec02b1d7120560158e789023005416c83672575128e2df84a28fab4f1c65647aba1da290a3d0c6cf1ce91e261018a6e8ecb15ec3b247358a9e2b7a394c25b242917ee2fd8d308e1f1e448f246e181a61faa359c2fb06cd1a3e20f8fb68a2f1e6c9b2447188e2121e17a836688e34e4c4804351840607fc1ac835088df00ac72f43679232121c1b386e508de1a3c23888d486cf121c48c83670dca235428b83091185145e80e81fd04020e441674367890e145c188836703fa080480e8391059e1b8228bc9190622080c0ff8201281a0ba43b98517128d1a3e3598964890f1a3c48c897d0dca0c44468447398460eaa237c68f12321acc239846f11a111ce34789190d66121c239896088df11bc46646f595ba1412370c9130726251a359c0dd0cbe25ea2d6c1fd0b5a07fc2da86270d631c14139468f8b5a246437281ff0402503417481bd0b7e522c347897f1f6d1a3e3b581fd0402165c7db947529c1193e8d9905c8bc711ec97a43d189da0fb20b7c16f07a116f600a80d30772051436a91f91a5648dc04980f28b7332244df45b3863e0e3a2d5c78f23c9162632f89968a4b17dc13492a08a2b139c407451387160e1c287c63d17c11436a49850d280111f637486f50f05117e0cb80972669101e26184bd2225093e2f485cb049e18720bccfa9226605e47fb43d184060804390838e878f272c4ce43c3986a0e7c55e4301828a1b5495a418187ea0fcc7a44015830224bc180801509fa24a2180c3c91249060618088dd0b0e0604499879307860f1c9aa93d5027232f2180c30112490f162e983cc8303060449983c512a506064998481090a06044694301802a0f0c0338d390e0a0fd418043c5999a11f21d0c7930d650dae16494dc86030f0c1ff90f885073cdc1f98f3c83d70fd420090fc83670b1c13d418187860f1423584812376258a0aec6710976509a00ec6cb06a9005649983a1002a16f42d5801d0d6205740d983c506021a54323845f22dd00560c0815d002a0f244a241818e2e06043cd801d0b7a16ac35b874c83030f141d283a707a1057600e8928802b0074203815d002a191c4b84015880e057400e818111ea07ac49f896b0a76144c0d987850e1a0054a6a87351156225c36f41eb82ba00740c081b3080e1e142de85ab002a) (ReplayFast.packedGroup 6 0x96404a91370c1a03d40f684250866030c07d912d2282010c9478ad3109e0e2c33f82bf21e92d0617182e1228a172c2f0c095077600f402b891901d6110421c8ffd227612f42f090f4909f213c7fe444b856a0ac48a282b31f5a44dc2258403197e3d2a225c2b1056a451489b866b053e43041598fad053a425401e844b1e952cce89284011e852c9e1848c7295bf0eec17185f715bd2c0e1848b2495fb44841fa8f4495bf188c54dc6c706710cee19d829d15360a8415c903d127241a42129070958b160c2e04a9b86760a7482e82a5206a24e46f94a89882201fa53ec3f720a529ce15082b9207927ee132931a933713bc1f4461ba0ae100c78442f7809a17a412e80310b920bda19dc9fb053a0ac414f82b50566186c8608e691f5a290c5f085af0b4e18f419d86228c37266c15a82b1053a42dc30d893914862f8489b91450dc216bc993840307ee3d2c69f91268c370ad414f82b121810bdea33861b05ee21d2537c33f28a9297e01e9094943f0ef41234a098bde02fa4fdd15713f527fe083802893f7410415a90f493eb27644c2811b132127b68bc866322f5272e0e281cb022926d67898b7c917b1c7445e41fb83f650224d4c8cb09e9269e0b68528934306fc0e880f2933b13e4085814688d716bc14d446988d211aa4bfcd3515111cce3998731230525f627c84f50ed21dc43be85fe841b175401b820c92f74ffca3b4977852e16bc3134975a08e092c844446996220bec1878b0b08d22f724b9cb7b08d22dca4b8c44906552576653895c917b18ec21145238a4622f24b5d21b261233824afc1d50e960edc1d7495da33230624acc16b12af059c01445118a224ef24a9c13d022925366fb8388810332b4040446b929a11ac4d08b3b195a2cca235c48108d6269c6568b40929b2cf45a989a908d232b45a14927851e05ac9ad82ec924b2044178490980be016c0e948e3898a00dc2ea820d286e1cdc3eb8785107e1434436468982261a2415f48dd8802096c5f348d3858e35f2436c671127d21a62e391c68bc300e41e688210ff21784198833f0636436a427d147098a2f9a2f0c525228a09948de912719d217841f98039109e44dc436905c909f099467485a525f520a62e992d0904b06140e947f189b2510a3ddc03f04991ede3db84b70982406a3dbd01720411ece04e81d28f631ec49be8b988f631924a3847ad883e107431d85288f0703ac07481c903a501863bc85fd0dc20faa028c05100c11dfe02889268ef70144492477580a2237223ec05108f91db602894d881bf014406f475f80a232ea00ac05100291d5602889f48ddf0144593469380a24772341c051109d13c602884f083f301440fc468180a24c0230bc0511a6517fe0288b028bdf0144484458580a21a022c1c0512991160602891968aff0144a72413180a204c2288c0511b25122e0288dd488930144341444180a2238a21cc051279d10c60288ac48823014491d440980a2480a1dec0510bfd0ece028875486770144377433980a2234a18ec05123bd093602891d8843f01448e941d580a21e0a0e9c05103a9073e0ee8395268a4aca0e4c051030a4762045c05100c20faa028c051086a10dc6b384251c0e3a8a028c05112be3912028c0511cfa34ea028cd6901161b644a6875f0afe160c028850109aa131c6c48e59267619c472440518db225343af857f0b06140438284b509aa34ec3f883390b9200e41e688230f4a185c02880670afe160c6098c171d7629920e0c5b10b52189a044c5ef10d101460448051039234bc67581c11ad21b6438286fd1a7609346e5840112b213147b141c98382255c6b4802f0db21c1469d833904b61004a2e408980a225343af857f0b02073c67585d70076074c673821f1bf2134c2638d251a2a03fc04487df0fba1ee443f81c9024102260e7805119d6070465282590111087e4a6875f098a12f469284391a29073e0e781c100a2257c69d83391b7200ec200825b17ce517425a843083a725343d9875e839f15fc2c2851113f107266e993f2838333fc4a6875f0afe160c28084d30381014604580511bf233fc0e0ce59129a1d7c3b6857f0b061dec26384d50a0e39246bc86d90e0e19c43d6933b07ea38f2045c57f0b0625c42804051929a1d7c02884d3129a1d7c0288439011609b410f825f088234ec0e9877f05de16040e08d15097a122c6168bc505b633dc6c784091a1507064a6875f0872172401c83390b0216140fb84bd081e16dc763841b08563a52028cdf9011609b410f825f088234ec2e48039067212d40fb8d25011609b469d85c904be1104124821f00720ce425a81f7129a1d7c2638d151cfa19c407f85c900720ce40fb83cd00a244f499d8821105220fc3dd893f23ee076461b40ab858e2f842d3927281173e0410f8d3b129a1d7c3ba876d0afe16042c280390116011494594170e9a02ac25a84c7249a15bc0b881c102421edc41288a9082234820e0c0fd01fe25742158ec681c70b1c93a40ab929a36543af408b8116348421f8ce2811702ac6b3808b085a3a8a045c0ab1ace022c7c0821f03a607040e48ee5098a03b407189d8839316042c29417081e003c2db8422815737f47c086931a7501ae03589d881173e0469d821f007225343af84b509a6131c0458ce31a5a35ac6aa88a910521eec09081710891022e25a8f811a76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x232421c807900f6031414e826518520ed43bc80330cba196447088f912461a2a10ac2f3053a04646148235046233a47f2829d023230a411882f3046a33a411092fd00f2034416c8367077603ac04a844b0c9e240c10a930c8c9f0a7408c92fd012a0bcc03d80c2889703141c8815125c646c422542f384ee1ac446b82e304f603441dd80c5053a2e1c1798eb7076a193c1d542f385c60bca46bcb7f00e2235a4bcd2db0229246673884011dcd21262db86d6900f169c66a46b18d6209da37bc6fd0d151ac606880f50e023b7c0eb83091091193e38b81328c370c2422545998dd61bdc0ea42f386d60bca225c39918a50bce1dd8132856f01e403d82d906ce0a3c1b988c9094636bc28042b198521dcc3bc807900f6034416c8367077647f407588c911f210e434542a5803e051a150c47b13bd0a6608a881085270b641b383bb0532232c1bc81d2849f0dac127428592f23ec2127c35f02671bc438181d4818b0a7412782a5026603142ed9257249e003c7c888ed052e0a4c31e94db076e1a4a062c133049e0a7415282851f220a8402080c50b4e4f0c14b42a182660a94a4482b7050b04cc127829d054a0a141509488850b0a142d3924e8267093c14e82a502660a74238824f054a112c17c82b105e5112e12782a50b320ac415282f3a7624ba2158c24f053a0a9423882f305620be602080c500662484177801925a50ac6179824f053a0a9497486650562034492782f780660bba179c24f054a4ba42cc824f053a0a9493a82b085732bf41ff83f11e850ade1588c250c9d0ac615c82b71de610047e442a5854a093c158826d08950ac6152844b05620a94127826b0c9e309407882f285630a9422582b705720a94127826d04be09ac7e482f908023bca152c24f053a49cc2d382b117c20a9440342a185420bdc4d742a185420ae486a82f787fa3a0a152c29d049e49cc2d382b117c2176c12f826b123226bc30d82a505ee1ac248cc2a105724f6448c42b1853a093c9398033008a372405f829d049e49cc01985db1852098415893b1053a093c93985db18b63062158c24f008a11c414e92730066372461482330052098415882b9053a093c93985a700664bf466a816701a237241dd85db008a11c46268ebf1196074c0f692eb17650ac614e824f24e600cc614825f04c2176c76f91b1056132be79a83f521d5329677583f51f35326e0df81d101e9323e07a81d127c9308e17a8ab0854b1ac46118401054931f68c4913507e64482639c8cb1b61318e23888f507192e7e5cf90ce989b4e2c20083f31ea130de6508fb6984b308c15d84011f55308e200914496671b1c38349938152029c4c9418183022cca5d9c7eb00e234e253ed4491f450a9615290be935f42fc152914492330a8415c908121aa0bdc79746b19e960a94794464f9e960aec776430b808a487217cc2b9056e3bcc7e48f8d05ef0c2c17c82f68c3741f415290928bc3025428982928897112c15c82b71f49112e7cc82bb21e91116110823f03a623342c044038f321d321fbc03324e50ace1228901119a074a127c3f70c9e025414e82b3007a093c05f433b80322462127c33b0d624c2c159861b07ee193c04a824f053a034497382ef006619745ec844b0c4e4ba42018a7d20b5100e127829d0d620cec06882ef006619741fb864f012a4b9c159844b0c4e40a4985877308062f6430d82b90bc2418c22290688d630fdc159803d0d6226bc30d824f17660ae41fe905a97670ff483b46b185661ac412792e904ca4102358c24f05724ba4132904e8567186c159824f053a52e435882b907fe3c22358c24f07fe3c4230dc24f20ae0ae483842b386760acc127829d01a20bbc01981190c361ac45d6461b9e0609dc8148b248567093c1598bb305e50ace19d824f1dbe186c1598bb3a39e0ae478483ff20ad2d0627c880e8567093c97482670566410230dc64f06760b8407a81d71dbe1c041279029109240dc15c861b20b5212611092e919160ac453d8ad704621e5c62983c1073204dc40b8c8f1092200c63993f509f231f256cc1c5037a0682539c7710ece1c1a443c88707fa0ffc7874a5f873a0e6c56c44238326062c0e944038c7e108c20185210c7e4a3c20194990715193e1278a730c9d213e05f8edf0185194627392bc8bc30c0c5a14403812a18fc947865108450fde1278e8e85670c24158c39b15ad093e19d829d05620a7c15a82b31f5a430404a824f080603441fb82ef1bba00cc08c8bad0d62112e3b98471007a03ac03c88f511f20e2a1fbc24f056a0ac422583f704d244dc04183f1224d112e19d8403049e0ad4158829f21820acc7d6829d08964fbc2fb82e301a2025489b860d01ea07b42f092e10fd60a44061923100861c84427838b0bb219fc95445e1884a475c896444b8bae0b8c06885e088070ad4158829f21820acc7d6829d05e6297c1fbcf4b07fe44da127c2b505620cec16c829d228a0964225930b21260fdc06882ef02321b6420191cb10e22d0412744039d4a1f4c7a58bd9224d0fde15882b505663eb45d99145226e0fdc20191271b023d2a185c2f706163b225d9c2b505620cec16c844b21260ac415a91450b96096414f90c105663eb414e91370cd6519c52f8f4a88970ac415a914508962d061fe91368897112c15a82b1053e430419d82b31f5a0a745a082e1228a) (ReplayFast.packedGroup 6 0x295c1cf8a1c95472e741cf8aa288e711cc1da4cdd9b42083a1dec23f0779336e80e8b9699b32b74a368226977316bc9184b278ef62c9a5d3cbb914a22e9c5c98aa4953f150454f4cd382da149a666c39d158d2a5629885491529330605680b319790df62a3837c956f0e4c1cd8ab6997b0ee4466802903a6043c1ab4cb9802e074a64ac56f09fa15c2421c16d108531b628d8722986f15242a08a9286fb154c54b42f385e60df440346d18da2180a5d6c3b703a5290e23889230e9904c6021813093374eec1ff83fd1e7925de1a0814686030c0428342c388564262157c2af05860ab47c942af9f520abc85d48d78c7a0752427d295271e022a403c0511336074a39dc92f0ae5173e55c8549182d0ade18f83ac853f24ec283415181d6173a062c0dd1d7e4ed2019c033282902ee15b8356811f052c1394033853e023c39d80bb100e0a7401983bb02a2371c18280c5278653743494807811e516a39dc15101e10a7e14e8151017603c46e3829f1fc9127e24f856e82a30544047836502a21c1405d429f811e0d920a8c29f01a20eec047829d01760314315803305de054497e403380662eb214fc08f0e760a7405d829f0bb6493a39dc08f053a02ec04a8be10b4e25da371c78d0dc5173e074821f1191121e5e48bff184e032c61c444f889e296218ec5d30bae173c83d42f7871e1c6c17b42f58b4e0c7215ac5db26e10ac66e8927904e5052e2fb85808247010c39d408f811e31b208cc85904361a4a047c48701760a7408c8269011e30a401988e111560ac2047c11901760a746e380c5011e4c9c15a86ff05ea4ee423a8c3709fa501c46b819b100e048c0a542f59ade0bd215ac119017609c414e8dc7130e2f8414f41198176031414e82b507760464310870524f209cc14f815186d602549d4869282330ad438082b5053a04646e48edf109e010c05d829d023230a4133823504c60eec06281510c46141c28485d9076a325465393b509da145436984da85eb0dac5218692856b32f40f880bb19720a7464d860d16c614446959295264e0ad4230847705e932fe4c38be0997b30dc062839123424c9a65dcbe1277132e605d80c50bb649e248ec2e304e51c7e48e808d0871186e38d871f1235052e08d814a82a30a7408c80c507224b8c0a89327185208c4110861a856b46a415a905e8c831dc43204c6d98da03c24dbc9b71e7d31b605d829d1b8e09c47f24c4d92d24e7a5eec8a126190bd617a8bdc986f0c24a284903815a240a320c641056d309639094729847354490583f120c10a7e61190b9053e413a611c2b520652f7e2f780c2854b059c0e9810b071d005e00b82a4976706fc0e880ec964f01441f646d78b061adc2d286d68f6f07b40cf40bb81761eda581c77106ee0d5a53ec3bd0b0126be3d68fb491af0c2417a8bde900f0c2461146d38e821b4a3dbc30928690aee00b82ba860715cc2b784c713d502ee05d83028cb34ed4540449b8f3215fa1fbc0fb154d0c0e1818b0286f707c42834379877a091219dc4c30f6d0c2e3db84c523090aee006833a851f0dec1d642158d1610e424d814681770a7410a828f057602eca0a82bb01a24bf41fb8eb68577010413082eb0066472205dc29d042a0a3c06283b5061609e411a837925fa0bb406a80bb053a0aeca5c437985b20d9c08c8659124624aa185c29d042a0a3c12f89bf05d20c2c06a8c3685ef1c7c2e042bb94fa0aec7bc4293808a4252148c4c9081d0a3ea0a8215018a0a74068829305220a3c1d38eb7100e49e2147c29d042a0344149828f008a03c2147c29d018a0eac1478291042a034414982d906ce47242ee80331852097c119802905ee03b40f880c5053a0eac1bc8ebd06e6235c08a89af0942131c35849af818a0a741d583791d7a0dcc46b811525b6140448cc79929c5235e08480c5053a0eac1bc92c323c21ac63228fb485ef0a740198c6c85230a7410a80d105220a4e020826105ee4722148c0d1018a0a741da81ed075a0a3c148821505b20d9c1dd8eb7008a0fdc6e0819b032a0a4c614825f046600a421c84db101e284c3584709897a13147e246f788724a6a375cf7509763dc2369c74703a910b6216900a8d9f3dcc2158f6c8d632c9c626864b061232e2327c4c3098a446a278c4c11fdd0bce3bd83ea856f1b4c36785c082971c240a54215842a0ada127c79905b20d9c37584f112450856127821505e609d41198aaa889718ec0ea42f3853a0854127803d04ca51a215bce71042a0a74a5c83fd1ae9093e10a829d049e2464a5c424f84ee08c413d82150776031414e94b911ae0b8c12742158c9e3f9417982150d6201e406882d906ce0eec062829d04ca0d649648c290ef21dcc019865d0cb2238415b81ed03a6112c00f828f028e0eb4193892309d61a2a225c2d906ce0a741328c29006623843b9877901a201e403d83bb119223e421c86f6856f0b641b3829d04ca30a401988e10cb219743b9930b0d6203141da83ab12460a3c61e82b70b2a112a327c2f3042a1ac403c80d105b20d9c1dd80c5053a03ac04a836b0882193c46481890336240c21c81d3021626bc13a82e308fa136c2808afd8f3a165a4d7c2d906ce0994614877900661bdc47046b185b20d9c062829d137e4bf411a823119d21dcc01988e1125619fc3518dfe8c9f025403d920c88970eec06882d906ce)) (q (ReplayFast.packedGroup 6 0x1dbc3c083b70eee020457c82f9161602dc16583c9161a1e0c29184fd08d22bfc57a4af980fa122402c803d02a61e0404083bb16161e0c67b8b431c811e0e67c815380fa122402a8085007a1e0c0a945238c564c3227ac47528dd0aee23a8c4282ff49a45e3813282a7372403e808501d603a427a84fb09fa054c0e087050df21bdc27e8a131b19054e03e808501d6122420884f51b921e742cb818b0a5e13f40a9817f010a01f401e8e3f0036028c03382f9162e0b1c4df417f80fa02140758489082213d46e4879d0b2e062c29784fd02a6016401e8e3f0146019c15d8c6f261a28cc548817f16690aee6e4808500fa13d437e80eb091210443ce8597031614bc27e815300b203a401e8e3f0146019c57c8523184634bc6a689751686529458b820d05761f6c3fb8dca962f28b46a58a8c92eb1164656865719ad148e042807d09122be401e8e3f161626fc6e185b9059231dc59e8b2d18b513d66e4807d0912015402c803d1c7e019c27a8705003a34d45db8523194e25d2291cca7162d13d603e8dc5007a38fc27a82c725aa2c1227ac07d091201645db930d00fa122402c8bb7007a38fc697806709ea329c58f44f580fa122402c80851b9237145db8c230dfa35342ea86f10e0600f471f8d2f016e0a74075841100aa03a427c84f50a46329ca52823b0fb61fdc6e58a2d151a046c5864dcb8ee6021403e80b701c200f471f801b05b226fc48f8dc30cba0c4c1648c5b14862f0a653cca708ea4ed45884dc9810a01f4315848900b200f471f8365261a2c2c2dc8d589b8b01f457c84889b8701f401e828725a936f60b6852c83c31e340f04db988e206549534db78d9632f26d4c1910312074a1a7c3b906760d3a320c7790c812e562d292cc8c2f0cb45ca861694c30f7419d4a2d945a0c3c17d8a609a9705fc586433b8216352a185c33b06152c5e58b8b23242228ba6c6cb1d061e30c25d6c16517592ede60c830f16352c165db8b049a8b36d42794bad8aba1eda367ca8105a110b6367843f08592d4e2e5936f0415281e0198259192d05ae1ab816b09bd1d7e225841a8a47148c3af498ba3ea19fc087c10f02162eb419448ad88961082361c98b1f051ace9608a8280fb1acc97d85dd0b4e010492380830d863edc033949f116a281c1b2835b0d9601f42318c7511224f0c6a284211bd216243b584f51616140432188ad0cc62edc5a9407d80fa36e420f4bb7861e2eda383c7990e0d1ace35980830d863edca4f836506b61bc438186fd03520ee42258085116a36a463a82d11502028432c845d1bd22b4c6b48d8c8d871b0ca4f456d89e6248c2b646c39f6e0d941ad86f10e060ee422580850d8636dc04193b5161611d45884db981064ed41e3444b8c6e112a191c32306ad21664cb88589b6f224463a86370c7604ca256c51909592be609d82bb15f12ede17d8bc8963f2c7c5918bb7145d22864508df10cb61b8224dc49b06b50de62bf83789ae7116422b93b5037a072c6b94db58c7a18e42cc4d45995a3512584c2ff16112d0e23b846116852cce3cc8b329b6744cc7de8177201d36a609d8af90cb24bf26d3cca11b212ac6206864490b321640ea43cf879e4ed2546cab1061e2a326d0c9971b3b2b4c0ea4d978abe069211ec28b0479365605082d29b2716bc2d38626961b518458642f985f22be26c8c645081a51da6c7c7731b1b1a2c46d4af5978643ba574c2ff16291ace37286b295972b2c1cb8ae88c2b06fc0ce46138c262bd430a8a9896a72d345ab8b5328f628e26c4c8db08b935b647082ee95632a3417d8ab0847b08f42e04ced8376067244dc04d1135215e238885698e700cc7e646498c92475255bcab71ad92e965d28c7292435034490491f8b4e247a42ac4c510a9239637288e491771b9445d431380660c4a493c68719d90a4e163829281ab035449349478f36251a064c03301911b9637282fc877b08841de4d878f1a4fa22d6c5ad13e1360e25a8ca29b030954a3348f7840623da09dc033027532d69e28cb515c535666ac8435246535668838425221d353e6ac8d4e9afb44e42628ff69af73fac262911099ff19fc67f4d799caa1412524c353149223326b4c2d11ad20a6a6b5cf3904ae411a6acc4331ab135a6168837305ad359e64b90469acb357c46a44558f0a11526afc50725b6089a47eca4911f9356e87d83f51e753566887843b221535561628d9e9aa710ac8824d51a1ea10d4877449d8be617d42848507119613d424e89329a9f446421a910a9a97043c0e94d4792a245ea6a2c6c31f6d34ee729843f1a7933de67b823e9a6f19fc9d24d3395220e7c59f44cd803e05ac26642f3876e01641794d31887e3cfa682cd05180d34be611935f04b2092c1f8909698ef4d7c2128c76996b153c2a98cb49a5b059c46a4d29872e245a692c3271b5e0ca248bc78b122d348647a809c9a331d4c497856a9a2b1c743454d0d9a1a3d1a04ec09d0535343e55c839f1839019646584e700c9343689f9059062e448a3afc4390ebd342e7ad840122f1341e94a90ad2665015e110823f00ae18344844b9d973a2e0210cc219064d33fe33e811499ef092c6d54ced86ee0ca204fc09f083933ae3978f6099cf02b40598028974f141c28484cb044d2a7e6738a9f174d33a61bb861699cf48945d34ce38286240a66fc39f20392e761cf8aa0943b) (q (ReplayFast.packedGroup 6 0x32e2617c5470aa62b025aac54916a9049609283b2893f15bc24f8d148a831504617854d188d15062a085471869026e04d8d8895e32bb457843db863e0f6a74bc12d07110c5e8a78f5b20da0c5c8bc45118a22253a0e4c1c7039107de01881f6800b094c0024a2b9456417a6b6c8331d2d331e2a48cc695471be45514ce98dca35b24a0c76719d10ab6156894087c3196c1f04c6f8aba31ba48fc6e5123d3afe31c8ebe93ff080c4ff42158396085224ec5b50939213e2fa884e8e3f009438f42b383fe0aca032c00d00c933060f68cc08daf1da436b4adf83fe2b7a00ac3b9002911160ff8444839306e40e441f78bd207da768c3b9049924de04b893699d31dcc6744a438f32290a4f4ceef04b63efa0d1c901034505864f481610cd936ce0938125005105e60bc8db290af07bc42b4ec782760bac5804ec580664dd275fc2e51cc93aee11883d49d7312ec9f94bb79ace2edc88843b3844208fc1d94cc78aa6331a29cc60f1eb9073e29c81ce83a307443c087ea9d6714c42a48abe87db1fac22c865b07d9332666483ae9d5f0d6413b82e30f7d28664c8854913bd0f6e8cf802882fb45f48b890df22f23d6c1ed906c82f305f40bc49ab935628645ab4eaba2c241b4866917d0966403a754d331075d39ee1198e7a91d708cc475433580220afc2d883348deb1bd41af4e5191ee0e2c3b88e509d470044a014ea1a8fe1412236c47708d93a7e1a1837703a9035e06b845c892f19c424b4e9d8d8204dc1e94e9b876e0c9a74cc2891cf91a6634c820883f307e40ce495586ce0bfc4aa4e9785fa481c2b44e95a36a0232748c27706c93a3e3cd94069d17178c5e14e8985fe2f12741c0db0a0d3856223945497e338541fe83ff1ed1273e5f889ce888f2dfc22340d99d7e036406e83e89d0322ec9988e7c9cb33d9412890a8888f396403885a5088d389627b9356994f06346534cc78a7a331a6b9c25104963c32644d4771ae505f60bd817d1edd0c6618c8e248b9f14dc2e74c73991251da18ccc73063241ca10cd48d0eda0b9c10c4e7f8b0209da73ec81105d139ee17188ea9cf3094c12e8f248f1f475c16646df8f1e1b7a73aca8306222622738c1f1289d36762c98d9c8e4f2dfc32287269cc3080411a82e31535397e13b835928a9305e1888c42966302c4584c0b900512b8660c831113a92ab619f948c8bc7010c5538ea7020a0e1a2e7cc19182e173c2f14aa985fe2ab229bcc03072a2ae2234cae10a6e11a217dca8d072a2aa459882fb17a92aa61878b0894b30bfc5e28a5917824adc5544ccf9fc23fec77b902f1fad2fb65f68cce983b307460b90c31571396e80e8c2e9cb32dfc03888bb29660ba271ec04728ca38f21e1c04717950e261e18bc307120c2a49dc93b0a0539460b98df29c9308c413b4d239a4649fc081835681771a4405d835e85330ba40e281cb05312b960e281bd03390c8e57283229c8b088411f4e4384ee0d642c0437583860dd41ab4e3fa11e3d1c85e902f227d38f617588bb05d21de43b98811020e4a7a71dc81105d938ce4f4812f119a041c1ab432391760ba40e58323102138c61db8bc29c4b05d478647efa26a3d1482b83172241035e06b87ee9c43016c22e4e15a30210047b046d188f6282a1f0c3e10da1381e1e285d32765380660c847f13a937f677e8dc906663f6a4f4c00f282126564ca839513d137e62ea8699041d37de9ac91b90d0e4eda1c1c1d307062bfa6f9c8cd06ad37ae27384aa8a871c542a14de780320cd25accb5916ad21962a7854d153911a65708468871322145ed8389070e1a1443245378a6e153c5754ddfa2e212ec8be4dd5918e311a6e9c7170ed932665ed8885243501ae0358b1c806b00d47c1410f821e0caa150c2a11931372e31d923e9413063450440df8326062c06f4b1996320e545474dc9a04a131425d90188a5b1c742964709833249b2375c7090dd52ede25d9108954b26e40528aa4961b2edc8784aa389ae373a52fc8cf0e991ece04c87b2886310c45864a2b87e20ffc78543e7873628aa112c3e707d216bc112499389f60fa2141ca5f154507ae0f582828feb264c3fa4dc5886e45d425e90129b8748fc6ac4db187e23be26d3d47705a5352e25a929b14252bee6a58afa97232e4488f8731223128ae1ce8a2a81b7050c06d4d81a25210ac89b4d5387e23d4a66ac0a11b4d193e16d8d8087c7065c99a40db81b60f8a278c64f09e23fd246bcd6f11ae3352698cd311dd5353604d84209a970e745944d359a6a10f421f91189a6b3e9421d8fa09a5f1c5c1d54cf789aa15ca63bcc770876354a676c7710c05329e092818500a200a263bd1190852441a637c4a11b75318635386af0b8112ae2c284aa980f039c6394bb7887643d25b2cc250add2cd6392864c86ab01c41aa4b1fa76a27e258bd28123d117f624585c086ab0f541f38db10bfa0d52586d3670b811a865b292928d371a842cd869a9617013c18c4aff86760cb257cc779274d0a8623f82a095c7236c22b4acb89a615ca45acc07072e311a3c1c4d5280d020604083ec8e6b11ec2a38c9082d705ac65e46c3a0d612f47e746558caa22d2291cacb073e0e5463044698e6a2b8a0b6c16d013d0be61a0837503a505ae00f816b03a5054ea3c86c2810349ac3bd407d838633b200dc07d007a021400d84891c7e038402c81530776) (ReplayFast.packedGroup 6 0x8d477944b3867e026419583ab0e2e04ec099433f845209dc195835f046226d2195c32b045209dc04c833f0f320b3c2018ef30e2608d438b947c867f09dc0ff8b630c1a0d7c8d18237047223544bc879b1de50cae1148277013202bc14e824907220b241d2832b067e468ca758aad124e1c0497e865f1626368c29788731a7212ca195c099074a0b24114827706560d6437886511c2a34e42e744b381c20b6432f858912ba1bdc81484b3242d194630681f11d1e1c042fd86d2865708a413b81ff16c6183404c835f046e0d1c46a897904ee08c47478219829a1b4a04cc2190ca2026411493bd01f61a241ac870306560c9c4b8871b0c1a3abc1c64689813208a47a7421984520264328827723461c0c3448a6f067e08644604689859e09dc119833f1d5e0a1c3b642198c1a07c427e87010b2e08642b8872114f919461da8099045209dc19f892723461c0c09983bd13de09dc34480af05920a743288a6f118334e460e4651958e0b645bf858912ba3324755446596fa11945b940998452255c04c86511c9226d2328c471059e09dc724860d0f56364411b86e111aa254c3288a5a8133255c04c839b27620c2204cc22912ae0a749a380af059e09dc3068b6306be1c0c04c8ac7118215bc2b9840d09f22f0c2e7880f0301230636c88c10a02285c27381151dc9285e50b8d0c91831b6425a84f91182203c50bcd391a1d02660f884fd0e0227bc2cb84fb0ae216bc206809892af08a44ab83b5075e1834164827703fe08e42ef82f692af0ed4114829d0c1a0b24057827706be1b641d787030de230941c788ad0ee60dac370945512ae07c427e8a1692af2d544ab895d062d27be0f887011ae5264e2fc9372850b00cc142496f867e043a394c14916da2df45208b6716e112ce803804f0e5243148a590030966456a394c6630e52418c8a690050966431a4b5c2c91d510dae3b9836b25f9226e0ff835f046e35923f1cb6b05fe2ef2142cb8317362e5c523828517311d3633183128e8f50e41894487a85a121c80e896e8def4bd4621460795e22bb476c4603a26a42340fb8f448453097c114843182761bda114c7e30e8e03c412f81fd016e084c16382290c1a10c45e18606886322146108387071a1dc43b3877308621b84301874d0ade07c402884f707d11d3626d84e712d5181e4df93b1285908a63a985610ab612d43a9852f058e18349fd88b104be02bc05b8b63049227bc4c98a0b242e408c55480d30fd62b4c201874d06be1da41988357243608a43358667113642aa114cc7b03ee01348c0917f1c5a45cc11486071c092aa6505924d12ba31ec0fb8a59a2fe10ac8b1499398b6508a3f1c74701e2011412f860d0fc61d4c53a8a592392169c4c94a598c1a29d43a982c71d2e29623f1c74701e2011412f87e3155247242d38d5513270e6c4c98be1027630a2554c0b7058e15c44428bc314b3038462d8ca3199d1f8e3a3825f0fc622c437b499381c224546be919d1b06333a3f1c25f0e8e22c46148b630c1a03c40fe8249016e084c16393fb14b207c43cd855701ea34ac6768deb019e264c1af83310fc6282c0708aa9242e408c7ed8dc9098a12f481790d28fc74ec40708c5b199e27bc3f186b294b322c4614852f16c61cec3b4879906be0cc41ab8c991df2341452c8a0a9df34ec462d89ef0fc6514a3a3c74701e20b2c1da8d559dbe26d23a3c74701e20b2c12f8c3d0def30a44da44eb89d61bda3a3c0f124f216a4165804503361d1c3a080c3269a02541d58473099a04ec74f4ba99aaa0ed248ac03302762ea4614891490eb112c63a473b8e7615aa30ec8750c3939fe61886471869373e3148dce9ae7183473f4bb19ae62ec24dac033136936262d38d88884f4154213905c9def1c5c3cd874c86132dc41848c189de711c42ef8a5e9ddb3ab46e7446b88e241d42358a5e9dd7097c16382e88a5315ac32a44698eee071c29484691c953b9e5e385fe9d133a246184b799fd612f48844a11942247ea047c08f04f513460a48b7b16f2134455045e197c217842db810e9dcb07fc03180288e5341ec7b5872922b91f1e3e38e569a5f1d2c697875299e31be431544958b4a1252393c0d90e4d2b5e6788cbc95ab2b5c23d8ad49b171da43b88d8b26f53b8e7b38251215530be1fa9000958f30bc5634cbf87fe0ff47994b9da0720b6c8164b7784ee4c2c65f4b5b901e1b3413b439b87362e72065cb7116e62ddc5b680cb16b53ace5be8b7b09022dc245fd3ff117d311e2ea9006958f2b1c2a48c4695833acc5604c3b95ae154c64844f589ea5202460d14320b23fe446090d895832b0429e8c3a82d70ee40b54ed98a7a330a769c8d501d93a6e5f3902898f731ec8504e59808a08723aec2c705d50abe3ae845485570abc1554dfd886a37f2676c74d19da297a6fec4371f5905de7e0901302ee44da6ead13322fa45ec86f82ad2199345672c825d04a63c7a666c43b085640222c8c13b0b222c02663c23126150e6e1cd8ccc997304ec58083bb03a91f8e7ed8dc90fc637f2620c22315e525c674d8970941303040218a0896cb255c293c7ad0a4d2d565b283ae918f231c6ea4af3808604ba577c12517dd07de2e481f6918f231c2988c4086fb0df45aa8a9c95d73d24128909092af331c5778af30a762baa3c7d23f0f1d02761c3817312ad026614d809d0132)))) (q (q (ReplayFast.packedGroup 6 0x1e4137807b04e24c2c06982a508a605343708843293e353c05188d5027e3a54a7e42a5829a117211cc03304710a7e65d8d748473006c138807b02fa27c4a4f80eb01d23acc03c8e411ab2025c28388d125d505f600d817d1516224406682390c3e18843ce86ed134221647db423982fa08e4448417d82fa006c04b82711ab105f607480a3003609a414f89bf03e201e413782a51192080c2df847113e20d4427e879d09f61bb46dc929b280e114c0a3808d0336074c4ba817d255a1b4a152c2a5003609a414f85ac854b07c400d80e9053e09bc05b82cf06020d1c2cb87670ede0a941d743bf887625421a3c301003609bc14f82cf1d0e0d1a1c7ce41086a394a1a3c0e903e20c0414f801b04de0b3c05b8271075e0a945698d588603006c13780a3053e0b3c138879b004e251c74783bf011a0c044c392311ab10c0600d82710dda22b46ac429f803609c41348319053e4c2c61486391b850a7e18c801b04020c0400f826f053e02dc1a380a30ede02341c0c78302590d1e00d831901d207c41008301003e0a7c164827104d20cec66a8d58853f2f844768d6f0a1e0a7a18cca8b15010c0603d88e91192025444842f7886a10ac8a4417f83aa0d0c3b6417d875e15c44f591d7184904a6750807e824751547108246813326cc771404b95d609741298f168047008c382804b0132048c0948753032e03c2094c0f100461bc4381804b013206140cb80b7008607b4920812308e20d645b180f50a2234ac474878910ea04242898cd302fa05fc8e441238132012c0ca80f0820b231c6ea40998046012c078809902464b0c04c81290086030c0968aa709f2041408484fd12d2038417b825f058e3a2c62d93b1187638fa17bc29d0db20b3c13b8eaf101e32b45b28a16813304a402180c3025a13f41ac824905960b2413b8e151a7202641d285ce813334e4094804301860b2c1648391154e0424753812d096a0ebc5aa93ff01310bd60688c2912164b9a14fc5af05e908e64c38c751f6d008e01180f082474b0c3a9408b8ac21d4a032c1d5068e287a011cb630c1a012c03284710086022c1fb851103da02b40cb8edf13fe339c69587530a2604243d680330045036e320835680472dbc011408b809602dc55380650116010c7538267000e0b3c66a8969025a2d8c1af83570ed201843c18d5e8117019402580db07ee065c3a980ad03da048c238804316c603d42888d2b11d236cc08487ad02fa47242d2808b1a721ec4a6b918b085245ba0bec277006601c469c8b7081b7012c05b806501b6097c0be80431d4e0a7a0bec12d0f060d7c3b48d2281b7010c05b8ea704ee0b3c06d82770c1a0d7c72487ab1b221b84038889a81b704b40218ea70c1a07c49958783121a01c43b3838b1786316c0c08c1880cb012c0ca83f7154e040c0828969191a0d7c0328267071e0d5c160926c80cb06541fb835f059609dc11c8195154e04246468025020a0fdc16582c900c902665608e9b284501960968065096a4b0c28388bf09ba177c17b85cf158208a40be406583e21e0c48687671b3d012e04c870501e20f6c04c82670a56012c1af860d16c61444032930b1369019694a8300809714ac1ed8099130e036c133826d016e02d4167835f0c1a012c985947d06323a0c47b404b81323ab44c383db0a56183405780db08e202d41af88cd04da0b3c05b829d04ce09244ae923f00ca2faca3e8319068623dc1c081d5019e2fdc3cf86cd0e4a012a18cd075081a15ba032cc29050e1de43b988b106ae315c196404b88e2012c070850900ca12d418c833f079616cc21590710e6e460a2d9d0650e6e459a295c099130e099c0f8852b0b5a49045f045ad937e26d2295c1f10132261c06d847104ce09b405a82cf06be183407a9241019e3944a3e43db81b602644c383db0ea6099c136860d14ea03ec295835f073616b45bb923f004516b63a9860d14ea0e6c0198a9f09b6141c27386508a572d8c30689871d5a07c499594071a0e48fc3b487670a5616b4712940a87b7026413680db059e02d405b898704ce2d8c1ed835f0b66142428384db15ba139c8cd88f68b671d4c5e18c7300450f6e30680b508e207c4380940701ea51f43b380cf07160f6c1af45ad9c4a1412299c03313762ed217cc2ff1225036e078809901b6099c13682f90e0a16b428485071d5a0d7c0a28add095e14442d98689074e486c29946898a0e2b7436a850907220eac1b9865109ce136c09d86d28ca3028ca3187d512ba4ee426845b3875a0ed418f8ce685f307c4995884f0e0a16b44c3835f247e2fdc17c850515ba089c0898bdb19ce27cc1da42f983e213dc48683ad250e0ed498484db016602b46738ce1119a10e458180d11cca253210cc787115d036e04c87050b5a099c16489bf015e02d41af88cd05f2142428386d515ba036c1d2921b0432136a06dcead06be2b7425780b7075e1e7c1c78b031d3e036c77342f98b5a1c141af8267059226fc05b81f126560be41d7879b1d1e24343a085050bfe1b545e386d285f34cac0f880af016a2334164826704da2c0c2d988d511d22fdc17c8add16b50e3e16480b706be0ebc581838f0b66080c46a44b388ee11845d0433fa2ea10ac8af432b8f3222c46e98402857729ec23d8a78845311dc15d409981e2026405b8d54813308a404c833f09660cac3cc89b504ee) (ReplayFast.packedGroup 6 0x1ddc3a7872b0066151c2a48741016e2e023a0cab305fe2bda395c9c90a8e273a0e3c0a307ba0b2c0e3471f87765092312c23f076e0eec16d836917ad04ae09580071c9510be1b48bc0825708fc6798e0b05b603847658ec91a2e006c1358e4a81cb03946ab88d31b821894072812b1aae37040fe876f09ae1be435a842f00fa481c3f8412b81ca234c6e0812b18fe0ee441a823f076e0eec71b8e191c9e394c6658dfa8257039496f823f0442511c13c4129876e0eec4e18bd481cb1c7c0948cf90256393c6d5823f01ca33ea390c0b723cd1c7e094801a825733c4094c23f04421c7ca2387210e3e1be426b94470bb208fc110877d008609cc09581290a124c1c6eb4721804a09ca38fd4470e3d071e6b781c702630654239412b808604ac751802502611c7ea48823e8e372e4487b90f10e5a43d2098c0eb01d204c472284148e330a241718779123a084447e46f79be60d5c05a8ebc8dcf3a8c55585092322015402981ef10491b3606882a487271b345c0839318191b36392839d16dd1b260b18df7070d116622b8ebf08b11b1e64b8f0720862c2c828469d80460d9234cd1791eb623748364689804609ea330c959252119463ac8a8e8c8337f49cc45558de2141224cc4990aaa4ffa31dd391114d18c633886308c731314414462589ae04b405b82d28c2b098c4b0424b8bb2168a072c5e901921f643d287d72396175c125803308023a9475a80e48bfb09a400d45eb8d961c1a2f0c80f23f638522e7c025010916fe874843521c916ce13692468b5b1464322456f8bb609b494b452d84d6006a295c265003507264b48053001a07240c684108a5309ac0114513873e2a3a287ce791cd513ce90d82271a4912062ec86f909a6120444a44b184be0d920d0c4b1034252820d3c1d508fa4e6c0d341a18342353c6ac85670abe1cf4918924d2736195c1c7847c8963527c05b93070542443a254c4d71bb5068603e83a9090e1c1c0d0448b887e39a206fc0b701bd057e4708f7680fb0ea403e815f0916128e23887990c3e188452f449f804a3b5a245c3a902be0686a5693070a11057e37c8ead02be0684551892882bf057c0d0c5671dd9057e98380b1017217643118ead00fa0ea46a7827109162a8c49a815f0341122e0de849c890f1da45af407d80fa02dc649407d875201f42ed82d680fb01f41d494af0c5501f62f59251248e004424394ab00f9121e1d48487038e1852243cdcf0dce0ea40d2873d0e8611c40ea848b1656248a03ec3a9090e1e645af83a900fa365c98381c1281d121e1d4807d1b2e4c1c31286290be612c4a1044818e861cf42c185fc82bf07140af893288d31c5c9c3445d892a1774562442f8ea61d4424a85dd119d1066666901e881b1d2c20687130e22246a20ac27500351036539874a87ef11c467191aa833f1bf4316409fa49a027c0cf42bf8b5216946f382be87b7487c9ff93a08783206c1e043cb8272358a1d0c07900350d4600d80f0854b006c07a423989020e8208ccb071b4a3522065c5d50d31009600d82690472009406586210c3e3edc4d085b90231032e11c86f9019505f64b583b48197032c01290ad003608e40be826904de09c44ae82a506a20e4400d80eb01d2028c03c807b01860c0446a82c91b6e1c7c4df8347090d0a961528351a3fa02bc4da42a588e203ac07480a300361b6403c807b0492232438f834701f6257414e8e4106760a921a3c6c913510a967019111208e175410487dd10fe1a74a0f867121b9032e07580e9004a006c0be826900f209bc03d80ad1f2a2574152834708e22324479801501960bd61dd89b4819711c47ca890306760bd42f080ca868f03a47ca80ad0e56066c1a381d1806607421a3c0e91f2a02b407580a3003601e4464871f0616136c48a42f988e2297a152c6f90471032e9dc80ca804b08e437c802483a30a94489402585f2028c11c801b00f209bc01283470f0207440468cad0ad236e427c8452868f006c03d823905f2009430f80eb0f8601e4192c02906030d9c17f8930804b0be407580a301a6298400d826f01a601e417c80eb003e028c38f823900f618840128301195a114c46584f911fe1b84134930b064a3e544da432584721bfc00d807901a603ac00f802504de028c38f817d04e20c943bb808d0d16246c20a842f08d10c9600d807901d6009403d81d30896210a180c77911f2363a17cc0d3003608e4310861f02fa01e403d8e1f134203cc0f682f9003e009437c830111b60d1c25184f9064a0fb43b58779115a2da44bf813a868f009446d80d301e607b470f85011caa12a45e7852d0a510c0600d823913420be4012801f0dc20c042db86930e321082180c9a10dc2246c31d869285f3034c07981ed0472006c138826908c60074310861f02fa09bc17c88c90832246c180834709e615cc32a4347803609c413782390c3e18841348463003a034c07982f91192106448d830103da0d441a3813a86a308e400d827104de09a40be862108c6007406980f305f2232430f841912360c0437f86c703da2684224849f0ca90d1e1688a8718cd0c0600d88c908321b1c06989a11536248c458813b0e220b441d280a1064e1164a0d868a85f30d9c10082d1060a0be2152c2ff06cd08e611c829d02fa006c134826f04e2092415290ad12ba1982152c23913e2261c0be801b04d2)) (q (ReplayFast.packedGroup 6 0xad408c85a50b0247ec1f781eb285904c606880ab03fa01144748107038a0b2c098411981d249d493985db011b001c2948278809b12d434d40078776273415180a3000e023417a82cb02320e3c296823f04a60edc1dc80e1016e0d7c36c804d1a3a25b468042a387760edc34b82a307760b444da42a387ba03841b18119047e094c6fd8d3d0546394a1eec36307ba046421783f30232181411f82211286016471c442f877650b21eec1190c0a08fc11083bb04f22ecc1e343638a5a0eec5d989cc823339cc30e8609076e0eec1b18da702310d8e24580a3000e1ddc1ee808d06c610bc3b7448b8c12122a30ec6090c3a122e733877d091635023bec0a3000e02341b18e368c3b08fc1db83bb0c3a028c003943d07ba0234019877d1c1e3194717477d86c637ec11f83b707760b6c61f8e188c3b317c30e877c8eef028c0038a84885f08fc16d83b7077610bc70c476f86c637ea304c8750c120eec3b7808d01461874580808d01460edc1dd87ce8edf18243b787768efb0eec580477786c634ea3b7c6090eee1dbc3be82cb1b8e326c65c436384da0d8a43ac609000e18741dd89cc8f9f0b4434bd477023118760128bb28c1318240518c5e8c1300cc11f8d5d000e36fc0468e0f05960b6c3e7404d809a00c42e485e9080218722e3c67d1c9903de43e887f10f2171c33880f70c121a5a439c73d0e860ef2350c5f70d41067e269819e81cb011c0fe86fd09ae0394094486984da3e02256c4e70959213e558928e84ab09544344847808a0b1c9ed4835808a493404b932b017920a665f90e1080232fc79844ad898e12b400f8e9284ff131413f482596b22cfa2e9c4c51ffd09fe2e980fd0ce609fa34fc6730b921a7a3f4c7e907fe30ba3f4cdb11df500263f687f90ce6002234fc69f1fbe22a21abccb706ad192e2e88847107e1f84444864b041d1f6605e8c670181192e32593f28f8f10ac21a91628b9b1d2456544bf897e15cc2b5850908261e64369892e897f134c56587430e7a104c0ea41c983924e7a115c5cd0ce212fc11586ac8f674f249e546d78ef21b5a0a8c00702a11b3636692dc8cc311c433041c9800e07220afc20102bd0a362e4828c877f10d41df43838eee0e0a220c00708811cc63cd87308f630d6400d45e58eee250205dc5e501750e26721827a842b0e441c441cd839a08523d5ceaf04f51e260218ca68f030eec730476d9cbe09ea3acc43f1b891d560f689028daf1df436b41a388e2068a3a7c2011a410e0e343838287cf0f9c50e423d840208f2233c47f08ce31aa3a5c92316251d063558b128e631c545b0472b91e640fa391c2db210d12962528500852f1ecc14b4199833215ca04dc4210136106a38fc435086610948b4471b8c2209e2364c35f1c920d92352c02306b5189604a94a28c2b13b406c45138a262ca22dfd4bd04f5132e6f9835e8983034467444b981a2239222bc4e5231e322a1f2cfb70cb6115c1f286e11555102e32d86e123a227321f1c94304f10db62ed861486d300ec2e5803304b23a349b6828c8667092400d432384c2006a173c03d29050a56555927b00a60154211405b844208fc419805b00be108a111c3af15e9071e26b8edd025a4c1c5f941818182135c0ca94ad008602fc04b84d505fa132c4a78cd3212a001c50484b5030213dc0a282a11bee04120c0c195008602fc04b80071412072c84a894f09aa06349bf81850eaa06042cb8c770ed60d144928b008303135c0ca94ad008602fc04b84d505fa132c4a78cd30542231c6a3412589aa31da06dc29301b6088c021812501b649d412f8e7d1601049606d8d5726e216a40928197032a060493a8dd1038e001c0c2818d121206540218c870d924edc4ff834901220e0a0e3c75300662dbc5864181824a06340c2800700862a22092c0c101b7273406d81330302097c10982c7059638f417591fd07c64a8c5f940db8266060412f8213058e0b2c17e8043139a3bac5bf8e3d064622ec17591fd024a071426c88350d4a48bc6d680da834f0ccc0d387e8837f065c3a941a7904e22a2092c18d032e010c092937f1cf904ce96f82cb02662fbc0cb875306b61c6c4d54133826606065f781971a9d04ce0998aef02660d9436582c70596010c6918197031a4dfc73e89cc82670d943658e590b52169c2d292df058e0b2c17e800700862f2c0968af3285231a42058e33032e06140c68c870206087c8ff875316fe0b9c2938723026504ae13c8e15030104a61af836504be38ca06dd27f06be040c06d40e58ed21dc43bc81a6800f001c09684d5037e18943b78596800f065c1b69487000e006c1358294800f03940cb80a306da521c1ee80070256071c679823f076e0eec2df8e1700660b6c1b48129016e2d72095c36d290e0eec09589cc838f001c31293070e621c7a003c19706da521c0e380e5047e39bc6808e63098207dc73380071c6d0db61b683b906be18943b781bf09fa04b40cb859686db1cac072804306da1f7443f93790776395c3e38e371c8e3a2425c84d51c951cae95784d50e551896a7c86250e57065407287770f021dbc3be895e8c4b03943958e6301460f747148ed50ede1ddc3a783bb0c4a273405b87408c4b35bc7058ecf0e5e18923a0ce630ede1ddc3a78e308e571dbc07287770e9e0eec39587410a662fb405b8553155d1d061dd876f01ca) (q (ReplayFast.packedGroup 6 0x299a095c875178a04ac344834f17e609ea095c12d178a023411888750426097c1c2834f0446211c93c812b055243d21c2c92b25fa0b1c913422381a2084c472867f0cf6084475e903f19fe2ea473d82d2811b21d45e28367070a14d406882e9185202342b883ef06b2088c0034571858e03c229ac0d105d20a1c614865d0ee6247c98585350e960ebc2b8895d196a44ca2b8cf27185114d611e88c900f601e406882e9185219743b9891f261614d40f891d7087236f42b89267148514d6985895d1cb50e165e280d105d202dc16f81ed06ce1cac0fc82c5047a232407c86ef261610bc0b8824923ae48ac1c28535085921f617482c507dd21d61b38bc50a120344294835f10ea084c47285b710fa098417485b9058a344243ed32b1ce20b2c91f8d1090eb14a41af83ef044221621f7c0d118520fbc174452983e2034412e8231185208f43bc865d0a5221d472489fd004521d603c807b197914a610982110a5218b46f9485994ce05241cc8bf8909b075438a875e84332af461a8c051cfe0862377c6ef007e010c0764831804a008c31541cf8292304455c8c15180629943c8811b039d1a965c38c92800f001c35240e5800e039225fc007097d201e00391f28dcf001c3734689800e1a2234ec0070d390a56003829481bf001c06f445d800e1172294c0070a511206003848087ef001c1fb4023800e008a195c007065505fe003817e80cb001c03244eb800e13aa047c007011d20160038d448fe3001c74f41f9800e07e23c4c0070f111f3e0038d9c8f8b001c6f54389800e0e22255c0070955108e00384228103001c04047c3800e2bfa3ddc00711590cee003833a8eab001c3aa4783800e36d230bc0070c2d1dfe0038da88efb001c42c444b800e112a3bdc0071b411d7e003875e86f3001c1bc4777800e2c9a3bac007100d1b4e00386d28edf001c5ef414b800e052a2ccc0070b31144600385108567001c1594723800e1eea028c00700a11c86003877a8e33001c3ba447d800e11f2377c0070ddd1a0e00386828d9b001ca7e4681800e1a022ffc0070bfd17be00385ee8b0b001c2c24583800e160a2c0c0070b011a5e00387c28d27001c5f24449800e112221cc0070871104600384108673001c19c463b800e2342126c0070499087e003821e83ab001c0ea41d3800e074a30ec1f10f3d182600382e30efd17b652a860f14a5178e9fa8805109a1f1499c83fb262d144e0f193808a1f238497e44b9861e2ba224fc5ed0c31122e003869288b3054400d442f81a2127a1d1c00f003e04ba11ec00f04790b361d18287059a0b3a151c3a305450fbe32f8611123a009413a43dd82b20d6e40b881310062024977833c859b097c109821105990d3e35486a30971059e06886e502cd097606886e5188a08c41a782891852232438c425383de158c853937f1612069211ec01f1d3104ce038836d1a7104be475892081ef13e450840e38d461aa411e835a8133004418f8a48811b09dc13c86fd0119012e124801b009610fc04c404b9e06092402580f7025e094c0718ee9098a0114a0b850e825f03dc1f7804b096a3c0c1248ef1008a505c287812f098a3bfa07bc04b096a3c0c1248f8b04ba0944022928b282e143c09784c51fb9012e1ee83ef01ee012a071c3ef00963c0c12482531dd23bd45c7813301c6026405b86630bc6282a1f7cf0304920fbc129928b1dd10fbe781824925163bc207bc3dd00663c0c12483ef04a63ba402280e31cb20264a0b8f150b4e198c215843b0a1e18cca748f191a2a1cbc07b80971bd23c721f7c3dd1e0609247908ef1008a0264a0b87c70876143c0718e59012e34543978f2d0b4e328416d9231179a156c5e243dd84ba0944855843521410a4633e82908767001c0c6947718e60b8410f83b2877f131c41842bf84be0afc10e4107820e1fc21ddc3bf22ca10a48bd412f800e010c06d80ab025e04b40c6821e877333a41e343b7a76a24e422c40058fda472c002438f87ea40c21b1cffd086a3fda19bc02501e10a3609d94b925fa50b2043c08705190bd62c492fc852f001c14b41af97160e6c5e1839106c60e7c510838f14ba03446e682870c76035417682e9157e2dfc18a877304422aec1c681af076e201419b82f4876f034414382e911be08c405a801b207d0e3e17f8b8a86c72e2c1cd8bc3072211c418794250a2603440b3c28705da0ba4119877302ce34b41c642f5956a0e7c60042cd850e3a0215ac3a51ded0a8e1438387038a18ea0b3c471050e03541c682cd02ce0844014823f846639f2111c6fb1e3504c608c81fd008a23a406981cb037a07140988cff0446103c37e9277121a2572111c131008a04640fe88e90396071467f80d101d2034c06685b30dfa177435b84d309921eb491c942d077e10048bf4131800e01142d980e9004608742d280d301a2017452d4119826202aa082cb4327c102ae15182b5023207f402288e9020e071406880ab070e0a8c15a80e901a6033405b812d020a009c5e18223216643d4333823f0e462f22082c4b5020e02ac084895d09aa1d4c2938104856b1c846ab42a3800e0a8c00381fd008a23a408380e9019a06f40118b8f043a1694366835b0d3a1b2c37b42a38bba039211fc965047e2924a2a8a5a847f1da43c1895c8233001c0de81fd008a23a408380cf01d2034c06881c524e6) (ReplayFast.packedGroup 6 0x2ce0f680b301e6033406981bf0abe1ef20dfc0b30ca906d60ca81be816702cc06880b7136906c631086ed067106ae0748277026209e2059c24d048202b40d881ed054a03d40d580b7036a01e4059863b07d20094983828d261a0994299813b05e1093605681b103da0a9407a81ab016e06d4464833b275e01e4059863b07d200946ee8265261a0c22120c1ed054a03d403c81b1015a02cc0d580b7036a18ec4798151260e090453a85670a0109060d593dc836b4c1c2dd81fd08e21b9491f819b27820a7c487891127ee241a0d8c0b7035607b498380d3054a03d40338241036a1dfc2dd81fd0dca04d414f88d9147e24420d5c1ed260e06ac0d880d3054a03d49ef81b5848206240cd807901a602b405981ed119218ec21c83ed23c206d2120c07901a602b405981ed08e20544479863b14ea0fb42af81b5a4621f542d78df083634c1c4ae41ab81e6034c4ae40ab8156036a0a1c13b082620f44da411d8066290208cc79311720c1a089cfbf0cc63f02083c4c9048103960c08c40819317642c185c08007000c08c8113005717642fa85a28007000c40a80c901ca2144435825b0802047401581b1105e2f9c2618867095a041a08ec0c910d61004072885107ae044c2e38a07283a20bc25b886681930394429886f0226032408c882f0dfa132427385048233000c40a40c9800620541eb811300b2214424481c704ca00ac431856928b20322083c837085620e2072c853022617741eb8dc1008a1a343b181ab036a1d6c63f941709fe092446991c9053a046468d8d03020e33bc67a8d1f052203942f487b510e221e42e286330cc6344c67286190c9a12f407f803907a60e7c08e411982320f5c08988d3008a13fc14881431bda06c46f141438006044c0a18e851c223b6c76082db097a111c5e284d308763b320a1c1b1028638220d8c4bd29e622a20a1c4010b9207dc32786630361046608985dd01ca00aa083c3d70226011427f88d319de33d40028d1e8203042402192d71b7206140c68ce711d2050c0e9400380060f5c41781010b4e20e42158837087651044334101800620bc08c886f02020fcc126886a8203046443781070f4621c4001882f049a21ac2f38333251a1b6408984c91bae20e408984c90cfa0f5c2158100849b044c26483d70df200946eb82fd107210ac324883700fa0b9a08cc113000620bc264811910d61be46eb88390876219c39e87430bfd04661ec87a310e20fd40898003105e132433e85e710ee044c12d88510522214a083c11307be14d42b84101906e10ec04b88670a3209346844003800612dc25e84b5020e040442087fb0aed041e08c82bd020e0f643d185e710e20fd44058d9a820f0f5c089885b020e219a15ec3d70056010c2478197057a216a247c1131d9a38ac2ec8966823321bc01583d7007a2f2c42d4003800620843d1883f29de15da001c1130af215ec08c94ef0922123c00180f90b3619bc1e683f307ea12a46728aa31a3512a601584a90225046642087fb023215de29a83df07ae044c2bb886b0df237640128d7109ae1b9a2bbc3d919ca044c0e38cfc823321043fd83df07b2044c08c85771a3633bc2ec86f9255633f22bbc11910821fec1ef81130ae3218c6ec886a8ad312f4a7742c5858a2dfa1ebc57d10750efe27681d4820319dc0808be8849b13a43a187ba82330fcc1eb860a822715f440e883b0c7a044c25d882f098a15c2089c63d103a20e42be883b02262144126882f0ad204642158837288216dc90383be8ad310ac41b846f8a32493425687d4849b00ec3259500822718f42be883b10722074089846f105e0934a7c802a88df046402285790aee10ac4238837012e1464a2080bd106a18dc97e8be305fe330a08cc171032e066c015846f0e5e215442d84c715b61aca089c57d107607f431e881d10720464015824d105e19740b881930316066c208846f0e5e215442d81130ad21ace21588368cbb07f4324c42b106e025c6b680e901d6006c21c88c8849b0114a80883f0856222441b8e05012e11bc165920e823315f441d80450c7a065c06d811901d6093231ec8390876219a2bec43f10710f7e2be857b07bd0f5e90483d68ae3504c015453587e60f5a1ecc57d0af6013c1fa83d886d3198c1b443838ee20e0c1a940df8326062c20880de8a5318f424545238c923df45be441380663b0a1c2cc05072e30d21a7c77315a61faa154c7671bfd088e16c821998620c3c0468b1c83f300a425389a682fb1d5475b412b804a384c92f408d811a00cc5ba408d978a0d9c046839102ce0344095852302fa4c2c61482e9123e08f43b9865d1162290c0fc83ef0426239410c8d3f1af2232210cceed0e3507e61af85291db905f6118817d0a560d7c37e800682fb0e440b3812b0a4607e40be8e7105ae098c2848501069e24620bec1f90722059c09585230e021424209834f02fa1c1a0fcc39102ce04ac5058523004a088c29b8ae70c1e11dc886412b81a207b416f80b70e5607e2046cbc501a23e545e2808d046621d41b3812b00f614ac130822301a24b9401482a9075e4c0c143821901d64ac2154c025025a0d8c62d86b284470094068834f0e0e1b1462a88e484330a1c168412b978a023443a8367025603c40bec0d10c4223942db823311aa05f456f8b7f1b5e1c04280417d814605f40b38c310432))))) (q (q (q (ReplayFast.packedGroup 6 0x3222173c61b09150b964078272857b0ddc63642b3807a010416b429f82b2000c406836e84b309642e5849e853728f43238a38852f3dbc21f901284b7096c7f54293a8560c4a12dc4351fe508f611e8ca0849b00cc5be41198236151408c42438ce64cea0d2c243049a288a0d1c3ff1aa5049e39e874303a901d60f6937f08e2339c0d28127034501ce03a8073005a222a127cf0514d5093608d8a648487046c55c41f9a57a018c0fc42418a52246a108c02304e508361b6861105a106fe09681ed0ddd06ae369816080ab1eac167405390660154029419f8ca228ba0c7c1d50e3a1eea0c3c38510b105fe21d843520d905ae0b582d082f308343ee887f0fbe1ee43eb883f0baa03fc3388737092647dc446863082d724e4954863f1ad21a2a0afc271293d014e029877e82530e6c5b883b5195d042e26a8d3481ef19941e38287059d033e4e682871d89004610180110b4a176435486af0bba0d7c8d1836502520d0c1a0807900f6033c0b581f11db9033e03d820301a623a469f831f09e61412008c01d021619fc38b8bd109820cb400f9369006600441948e270406233c39e80cf03e206f402d815f059e1bf455080f7004a127207bc2cf03e204a407580f702f250b41f0897282bf042c33f8717065a004438a873d019e07c400e805b0b66061c62d86072845042e06781f10372007402d80e10cfe042c3cc874323460d9435b84b502be386c13680f111a60e3436d817f030f341450586d1158227b20bfc603086638fa0afc01d02161e648d180cf02be03ac16b843082bf042c3cc80cf03e206ec094867f0d6e132412585070bea25f2094d1a31d21042e00e819f0ea103de07887b10a0d033e33f801d019e262c3e183410e2e074c1bf80f518c6006a067c67f01ee007410180cf021604a409888d5059e1bf41af91a306ca03cc4c381aa8253042c067801d05ae0b4c09486fd06be0d9410888f68253007408582d3019a19fc07b815f26d251dc0bf87431f69042e0e2801d02164a44094921b01a603340e2819f135d04a633f81c5003a042c948832d0022016c0e5876e821703340e5867f01ee0a5c34185af0f06468c1b2810b0c4606aa085c35f063e080c1b288c901e103de26080d112dd03ce00f831f0535037e91886e0803b1cfc3a28749030e0074a0380f30afe037a079c7450e920074a0381291b82061c39f867f040622ac07988db11c2042c3a086fd0a020d5422683d501ee0ef410d93088217141c28488e70e4234fc1aa80711d2103ce35486af0a1100760c387490e8a19fc079818f074a0cb436d801f003a0d0c0db401d831e0e943a486db01e6007435882d0803b19fc0c783a5065a00440858019030e1d1439f85dd043a06fc00e85ff07c506fe33f8745031e0e94196801f0e921b6c0798187069606de3dd8fb4831f03cc3a48d3500b60eac0c3874502761fc20c3c129289a0e941d3874907b61d1439f8391014603cca038187027611f20c3c03309a104a63a4865481e7016c07983a5018103ce33f805b1059038e16c836711c1037e28386d50165000e00181b681671d1439f81d480b709340d0812901c6159c02d840f00b6037c108825f01c604a43a180b305fa19e43518583029a08f412d40df80b604a42ee80e30e7a0ea4059925b1cb20b4c57280f301be0d92079c5b110e60ee202dc0f307520b3c09480e30e7a1d0c297868d01664c1c0c3805b01be05340ea89c9131a1af436f92831139037e3c18a4280b7061c1d48c6701660bf416b80b901c6062c0c9807d00b609dc2088029059e04a439e85670b4a16bc2d8829b275e0c7c7c2862d01be23ec2cc418780fa016c13b80e301664c1c09483a9059e0a2c39e824f1c6a319c17e82d70172062c0c984110052065c3a185670abe061c0e582e503aa05fc08a84e90955061e17e84110c76140a02dc0e307520b5c0c9818b01720b3c63381290e7a1d0c2b3807d01660bf4439805b030e0a2c17082e3049e06fc31d81d504621b5a0c3c24313f601941c4814c81c701f409480b3031e0a4c14f818f02520a4c1d482cf04821aa43c180e3030d0a7e2958365170e2732149c5dd04be519472c8928831f0a4c0c740aba34a02ac56c429387524a8c05993071c6a0bac98582ef234a2b641d9827993f20eea12dc67f0d46132a120c0b11b2a3ed20c7c0b31399061e3cc878308d20a6a071c78101c505863cc840c825309340d0825b01660904094818705ae2b940b0818f01e50906120825b87520932120c16101660bf43a98241012a096c211835f068223341a293af0172377212dc18702c202cc762807d017227344088ea30d490906458818702c203cc05982cf06be4d8c580418f8b220d7a0c3c0f304be09b4135816101664c1c0c38d39031e0ea4a568508831f04ec5808447052609020c3c0b3285a52e411e8ca107523edc458875c82c31c1407983590f3204a405982fd049a0ea462a922d295a22c4201832b0e221c4c0b0825f042233b43e289cd11ca272c097416187520be445894ad0ea648b40b080f301660bf416b82cf0172062ca3e88e5025e08d40e581150f8a33b20b0c717292904a612d81b501e602cc17e824d075201f462a82d705a6464c3a994ad1162011c0c78187078605840948799048211aa12dc709090d09360598ec484830bac9858a80837f0b8415940f39926) (ReplayFast.packedGroup 6 0x1cc41c08a8b01f6169c8e4830501b903ee20d8fb681cf016c3cd83810c4a2a2c8eb80e70c4a2a2c8eb8102811f016c3cd83810a2e023c322862501f6040e2b08fb481f7016c073c03309c610b206ec4e304b5023e019801b00f201ec330805b0f360e04047802709c5023e55b8362811b2324074833a80e701cc17f8a8280bf00644b1808d208e017c046825b222200cc00c94cb0492258c29280391ace00cc07c81fb02f2006488494332075023602f8019299609242fb82470a4a258c01982d904b602341ff8f070bae08ec3ed84770fee11e4189408d8066096c046880f09ba325c8288639104220fc4369433209102369da846700661b1a039c2191ce9017e00c81a30bee013c123805f00e6096c7808111011a13c425a825b032606944fa8ca3090a35ea039c1a300be12d400c94cb0bee091c4b1825b0442181403986211e02052404782e1087214240f7829e811f3f94168810280e717dc31181ff00e617dc00c824711c2068c02f94cb04b6013c7808111011a06f412082ec811b074c06e8ae108da35ea039c1a300be00642fb824704b6013c03986c51e0213c40888685011a1e742ca8408811b0a846bd40738b5252ea02fc5f7049600642fb824700e6023402f81ed01f5023629280f080e710bc25a825b00be07c478084f11af615ac28c91d112b9017e06884391425013e0ff81c30376476c02f808f01ce068c0278125299614940a582d900e60c7c046810d142501ce09281c30376052c073804f00e6068c04791db0396088409a810d067604f403e82a31426061a09ec14904b61814651878d1426299c8f18bf8826b017c073804f23b6023c0ff813516620a7c12d413580be0494a6581c30376052c073808f0651049609a813d028a013c03981a3011e017c8ed8605263218a416c8d4b043230c453389d9163a30ac0f0814880e7039c02f81cb0376049409e8073024a04d609e80e700be072c0dd81ff04d20662092c04f024a06ec0e1814b05b2086456841258346476c047825b00be049427d8135028e04347804135824a13ec073805f039606ec0ff813d0bfa04d40ccced306a904d60d1808f23b607046a54125809e04940a28500824b068c8ed808f04b63c0402f810d24a901ce0ff8072809f017c073804f0bee091409e81ff0376072c039c5fd1da6324a027c125033208c413185fd23b604d42fb8221009e01cc9ce92cf17e901ce0a486050d820cf440088930e1d013e0928149033208c42fe80e723b6023c02f8135044207fc302804f0d820cf4400889300e6073472e86e3188507360a486050b5629a2039c135044207fc8ed805f011e039c2fe8125033208c40a4804f0d820cf440088930c0a13dc0398c390f22524a039c6c10dc5013e124825b006e0a7410387df0f5e18145318bff0f1a07345fe81e309ee2fec28691ed0622013c4e8807326561e9a0e6cbff0f1a298c0dd81350c0a073409f831f13a2120c5fa41cd94c607945fd850d18b247b402783f9180d06662fe80e700be072c0dd81c30bee07fc0cc41258bfa039c02f81cb0376070c2fb81ff024a06662c089cd027a3b4a092c62104c609242fe81a301ce0a7402f91db039606ec2fb823111ca1b144ce81cd0d0a4e7427e80f505420d02073c5fd01cd040e5208b7d045a2db2073cb631d89023e04780e70086011c00791db00be17dc122834d2632104c46182d7175e34d43e784d50da60662073d1db00be040c04785f7263207fc01486270bb6104c14482d1012e0494634408f84d2476c04783491a61023e0ff91db00be040c131808f18e2010c579802909aa025c82584292089023e0dd81cb23b6040c13480f50492098c2fb824b273a0d0c01980e70692023c623804f1f3610dc87c408f81ce00cc12491db00be040c13182690bee092c9ce83430baa08243ed87f704720d2c047814706ab08c44e6408f8376070c0a284fb011e2c7c81d434b896a4e7412481bb038614144db8145011e0b6481d8667062508e613491db0bee4e741a48ca500be040c08b813504420d2c4c48a03047228044e38231028e279c27d8b6714090d2e26a843d1ab50d260818af309aa0d2a073d1db0206092413485f7273a039c81d8348869707fc081805f008600a404b91db18ed0d265f384b515e62c5a1a1c03320a23d0450a91010bae2f9c1c784b515e63e9a1a0d03b176d0ca6134826305a2012473d431f91aa513a14fc9f50622328a0d1c5f70495067692581ef0a3a49340ce41a1800a1f5a095c35f1a6a493463b40c783462b22001cebb187208c453581e3027204ac56181a113c200cc5be930b188a309c13e8287018e30245058159053e000c3ab83c0834320f4113813a825729ac75d8c3904620b641b381a101a220f41138c4900b61de45be8c4b240a3664660839d1d7a019c012812b0fca2f4a0d0c1a11d89097602d8c4a834329ac0f18ebb187206841138c45189627841438c09072e499440b87c107963062113d2f104b9083e24585fe831f1bfc376818e80df01bca6f41af959e11dc2308c9d195229fc4468caa821f30e453581af0fc901a600d80eb01d201e4087833b044e232446a85ef00d20d2420a4069a77a25dc3b7400b983e30c473f87e7185900060fa802d041e1f5c3ef800b0f7201a4000430789360d9217cc889111e1fb43f0820f20ca228c81c42f1a76a)) (q (ReplayFast.packedGroup 6 0x994075807901d2092401e83311da21ec400a80af00f61414283890d035e190ca5282c304761f5c8e5822f05ed01ee0a286d515ad018600d82050c0a021c93d80eb02ce099403c80e9007a2284030807b028a17bc56b407b803649ec1028605010e03ac0b388a1007a01ec370815d09de1dba0aecd3f00f209940748a6d01d6092401e829d015e2e940e99219141e1f5c3f683fd02ba0b0c2158005219101ee00d927b040a181404380eb007a2f642fc807b01d6059c01e80eb00f203a405788f900c22284273944517b2195c3b985df0d160c0491e416780f24c3413a88a100e21b848e885bd0f7d057685190d1135a4592043d27b003605740438425221e0994a1689bf023a04a41649136810f05748b2815d0036021c1329106810f006c03c80e9049219aca1682d914da4274043914c82bb03a400d842b086a01e4881826506d250b453682f68297377c34c404785de0d140e940138086004c02382d7028f0b0432a41438c7e3eda088c3111965042e48f930b0d1d00fe2f4825880273b142098111002600fc0218ebd024a042a09ec6cb0c420ce209ac0330fc5049613380230df627f41af8b9500224fe2088c413008e00fc13d8ec5038e008a009cec50026104c023803f008640fc08e8023025a07b402d86b90d6a1bec1c44013807e010c078803f008e104c13d82730bee04ec0218013001e2c0408886210296122c5bf88bd1f6d0446209803f008e09ec1398b0104620444110860526a21e448f18124806b00ec01a412b8bee27f4304942c82530e440b38536802f335c3dd8d4d002e074a040c03317764d44040929c822300cc08889b0824b00cc4c08a52823b0c240408413027630a411a92fd0dca002c08e826704be008c5c38783124504760408413027630a411a86e5023a06c4209813b107a30a411080330e510476005899a8103002c08e81290276104c0928c290466088406886e502561c04019850702fa2a840408b67170a2efa095c13b082620f46148221023a0a1400587008253047409d8c29006604a4012852b148e17b43d9911c8253047401980f10146049452a86c114a604ec97e827d082630a4119822101a21b940948755149a4fd440088930a96291a094ca5715420f9c0ee8de5102e206c40988030f9a20249fa833d186629340d68a45030639b42a8853f14a2292c24c8a4e823b047409584fd0256104c09d8c29046a4bf43728135025220140114129826a3b7c09486e5027604d4209944f25fa051c0a14129826a04ac209813b185208cc01981ed027a13e4a188128827b07b4095813500d200cc27c813d01b207aa0a5c2e72746122a0a3c6ff05ce1bb446b4143908e09ea09ec28319b504d609d8c290a5600940958125026e4bf40198b41076e25748d88067147e2ed2076c21f08822324076412b86120b641e48218824b104c09d883d00662db2088c3111711043600d807909c1040e27b8b4e81f7052453587e51871039e13d86f90bb2271206ec04726f103365d881a321fd029e01d815c814b02940538aa0812b04b412d8093834a3042040cbb521862ef2005c033001501ee34b80c28017002c0338eb300f62904992885f0f82144c0a18b6c80f7002c5bd406980663aca00ecc5308f6314200ac52b0861002e00d807b0016005400e87b100d22244066808080d307c427d808e802b0054005801d03e2006c03d835f00d22e343b74069951601a400e852b00160054049855706be1e6c28286d50ebe3eda049c79b1a5e004437a4069802a002c096802500d1023e06180170edd0056005802701cd002e00e81f1003601e403d805b012603a4005856309fa165c1af8767114a0052005c093015a03a402d81f1003601ec0479287120a1564211859308e2002c46587d5069e1dda005c08f0ab2016c049928701d206fc04a819d0015023e00e809303e2006c03c859703a21c0c047409580b600740498bf301d206fc291803308ca4e52049c89100b607c400d807900f6071406680950ac619b404987190402037204ac0cd00b60074295801b00f201ec040835f0dea080c5e588e9056e215a040ca8b0f3a1bc4a03877b1f6d007604083190036009441580fb010200740f8807900f603a46738755002a10e404a828f250e1f442cb86450f3a0fb4095409581f6006c0748025105601e40f88081012a02343aa844111e6007428e8c81109e1c9c6888bdd2969020604080fb803a039e1da80330736009462d8b7c810302045458891019a039c60587bc81cf020444880cd0036009441588f31516007403c807b01ba15643de40dd83e2165c3db876713fe37fa049c56326d5020600e801b004a20ac0f8807901d20204049856319ce165c03a833b0551024e074801d03e2009400d807b07360ed4061809308b60a343ba8c7c810303a400e801b004a20ac03c81bf01021e740478069876a01a2047c0e90eaa1412040c0e9037e007400d8025105607c403c807b280e4a1c48280690ab2339c3aa833b070e0e4c0408c7d051901a61cd836318b6328a00ec01b004a20ac0f8807900f6016c3cd808f07561c5c4ac80e708e600743988d2f0ac22f6c06e94a301d2116c17980690b52177c266826107aa17ac282406980b6006c012882b00f64724034813b089103763cd805b011e006c03d8025105601e41d5895901ce11cc00e8d2f0ac2) (q (ReplayFast.packedGroup 6 0x13dc0b280e5145e1e14054808f102e206459b8b4d112e220c23b864727cd03961c884cf15f5023e35f81e3111635fc08b83910a39009e0138553151d009e013837d011e2a745ab8a3d0f2a076408184fd02921afc4128d7f02f62262047c02710ca2a4c2a98b48804f023c591852f0f36501c01340ad8c1e2d42013c0270a9e02b44d18311168d02b6013852f0a9e14f4056890d037247842648730815b2d1459c89a5146a01b427e84f702922d2c3f28391072a4ddc59740279522009c1e48a92804f023c54b8027131e0c4454c408f8a5e152454a8c370e2a286c0f28741153211ec73b8a9108762a640a486131b0d01d637c824b172a17cc2f880b2808725ec3224007800e023c2828043031a065c38185968087001c0478500800f010c003808f01ca141a021c18d032a065c9bf8471000e060402184fd024220444e6400789ae06542388197030a02dc03a80ad08b214440a08006811f0654238811f038e023c27c8181015a116434e408f838e06542388197030a06340218bcb0246023c08080ad08b2074c01180d119b2001a091cc41023f010c9bc811f008613dc27d80b70245047e058819508e2047c27c8789174e0d7a08fc0b70392036c0c68185032a11c408f81d30162010c5e585090e0a0d1c09f85c3144d04fe1ac82770eda0b8470a412397960d7c1b283550de904860c2818d043e074c598814106bd0396072818d032e1c0c2cb82a10e0a1b640e481c7032a036c17e8043053a02c40da81210f124de42a0814a82430c5c69c87ef0e6627dc1888c9081fb315459940ef872e3022076c02904662482043c0871271034e38f83ba8187003411f40998dca143a047c1bb011d01ee03d801a80a70e84029401f803e0262054c1e324f902969db81630d0e0e1a04ec1fd08b9023e0e583f680ef11c404e40698dca2512028c5870152029403480c30b0e2574069808f0a5e05940f680ed082e0144656877318de03bc1d080f480d3161c9e693d080a3023c2c3895d0a5e029406980ed082e059440381ed0186014403487151bde31bc03b85b501dd01a62c3895d0a5e023c05280d301da030c0f6816500a2105c39a93cd1b662eb405b806881db1fac3b9931481870294047858712ba030c0b2805b01da32b4370841701fa4f344ad854d129503f60f680510a5e03f428040ef99ce03ba07ec80701a604fc3aa80ee81db161c297808f014a030c0b287731b76129407640ef83da1c6407740ed83da257406984eb100d030e2c380a98a9211d456a40a58b0e0a82047c47508f614c4642408d814a26f405489988113006c16f4079947228ec3078a3280c30eb402d83aa806f00f404b8d6d01860094074807901d601ec41582750052054401b864523ae021c349813f018900de2f080370b120bb201bc0370b5e16dc2228d8902d900de014841f108632b44a985fa802b006c102803d002a025c6b680c301d201e4075829d00c20994650807b010e0b3c0448723006d022604b80c3087223542da85bb0842107ca20816f0a42147c0e98077195a053437e8b13075d01ee0758203011900de01e8015012e030c6b6801b053a01841328ca1010e00940708249285a00dc23b807b07fa439c7f490852162174411d82db0e8d01ee00a8d6d003600f404b80c3053a01841328ca1285a00dc01280e1049202241fe8097194250b423b807b230e42942e882db10c101ee04b8ca1285a227c1f8843507921f5c8ac883f00f5022600a8d6d003600f404b80c3053a01841328ca1006e021c0128089086a4352044c0151ada006c01e809701860a74030826519420ff4a164037807a005404b80c3040a35b400d829d00c209946508087059e0e440128249011e022486890cf20fe3f8c86585d10cc617a401b823b04b21f5c3fc831b129250da044c0151ada009400d803d012e030c14e806104ca3284043808f285a09240fa80ed22e642848bf90110cee1744319823b0fae20fc0449151079201ea076c0151ada009400d803d012e030c14e806104ca3284043808f0492227c00a8d6d007a025c061801b053a018413287d701da404c0028fd881db1f5c41f91cb0b9600546b6801b007a025c061829d00c2099465080e1049203b4851888122ea1f4c8a9844f00f503b607e87db10f61fdc3eb883f0ff2198c31980050e9a193484f82dd0f1619d433b831b0eca24fa047cfe721c2420c87190af006e068440f40878592364203dd42f1b0a13742858bb91be10186075807901d2009407080970492081401e882b04ea00a40468151044203e421c8061221a2de488490d704b6175c11d87d7107e50bc50387df0f721fe401b943702420c6c0ec85e280c3096c2eb823b0fb61fdc030930d08ee203c300807108a20c4c8fd82d90245018612d85d704761f6c3fb82930cd6331464b4015a4f600540128a590f8e10948b6401580360814302808724f603ac0b38061002a002c30280330036099407580e901c2172c124803d015e0ff432182c30cc603b43eb87db000a1fdc43d8b9f0e9a080416482d9119631f40e9874f11ea18bc59a8acc802b18142e5808724f6081400d80eb02ce018400a803301d2092401e808f07fa01ec3eb80ed84761c8ca52407b815e1814019820501d6059c132807901d2190c70682c30cc600145cf820101da529401b943b04b1005601991bb0036) (ReplayFast.packedGroup 6 0x122c4c341438f3e07520a0c35706bd04f60908ec4824b00940158210824304744da4009854e002208fc5891325035e47d833880eb174466e4043880e096a015c02b00861be4315802500d32d8c09240438df2092c2f885b5130e16c42408d4e805701d408f824b0be216d437c89870b62120401580430be217dc2da85b1130e1764040862b0caa03040348045059e09cc06b85b50b6217640908ae305e236449bb893c81af48fc60783ba80d3481c05e806901ae025c1dd846d0e71010e08f824b0be216d437c89870b6212042fb802b0bb20a841dd86550182481c063930b01ae0114167804319aa1324316411f84961be402d8b948197016c2b540c793f248fc1dd408f8faa493203ec02d249a1902027c5f7009e188a031c14305a1017e8eb8278809f52a4026c04f0b4e013402f804d0bb60b44171804f1a6a1b4c30a865880bf0b245bf8dc2809f017c027826700fa012429b8d50809f017c024807d009e22c42d383070e2a14dc09f404f8b4e017c2ed82d7059e51f40318487009e0f3c3c78d58809f013c1a940638ea6017c2ed85a9065e0b3c90d8e231ab2284c322855b1b19017e2ed92c5009b50b4024c04d04ce09a4063808f0462111c03181ff00fa012491382c911aa047c3a94049809a099c063808f00e24744223828b0142012416487532882117c51487310ab60a845bc8ad080930134047823106da031c223807123a2028432f826704d207fc065804900be03b2065c07d25861952047c0c700c601c4407804d04ce09a42fb81ff28aa47ec065808f027a188432b89cd11e203c2047c3a523f6486c36a8ead130e12bc711808e81e74cac114408f829a1b4c18591e109b6023c4e340cb84ce203ca2a91fb00c60db40ff810b05ae0b3c4c380f30281031e026826706da07fc065815d046e031c085848705ae0b3c4c3947d003e050646a89cc818f0574026826906da28ac133831d03fe01f439283a5089a057c0de81510db205840638249053a08243ee887f2586050434d415f874a05740268267089a032c13480c706da28ac18e815f139a0dec07a415f84920a7439286d9041227343ee80f510fe07c4701869a82bb032c026826904ce17dc12389cd00ae07c4114903a819701341348267276a032c458875302ba08c4133807d023e04ba065d3b5009a0db4134826700fa032c1d1815f02ca0bb41648a8082cb0344170865282bf4ed40aed34708da40ea065c04d04920db41348a2b063a0a7413380cb04121f5c3f68987276a08cc11882d903fe01f448e820d187a48fc08f88d508da21144518f5707ea452208fd2c300bd032e026836d04d2031c5158267049207fc14e87250db2128c31086ed0356038c33780ca809b0204315879900fa013440791bd28da170c031821706f2047c27d815d028a07cc7c0838282bb0dac913411f8ea618ac3cc807d023d013631587991b2617dc1b681ff1f021bb4026800d0032057c4588a4302ba035c38b86170d41057e02680190c561bb47c08d9303820e9419686a1276a324c6e19226809b0db47c0931902ba0e949da85f7048a24b416c80c7145618ac36c8d93063a0a74392815f05c6083491f8c930e022574280803b05f201320afc62b0dda122c369865506d6324a0aecf8100fa22c415c88b314162c6423b8d6a82a3141c4868504829729c41ca8a248283031c26287e8827f1904918802c827323ec059413589da1552091d3b52859048611a930a823f13e427d873a82171e642518baa820304b44fa825a8193032437989fc81fb177472c40bf88a60b92040c01b010209c46a78025052902060af85ce80a70e4422880530106324c99580f105924bf401392f51621014e041804b21fe0b14a36402180a600840058b0080a70204029865881030084986800b1a72531c7634053801634e47c7803d017e008669c80810042002c1688659139900860058d390042014c07e89cd059e4ed4607810081fb34e4040c52d261900860058aab1a71002e00580812619002e0858cad0cae196c3b9877923764ed469c800b00424c3408686fd0352308c08186551bd205aa010c56500360084057841701422a2c32a82d1192a15b408680fc821734e4005810b2619045e1118e88821734e408681171845039621f8fba810334e400d826b184602049da80e5022e0472072c081276a34e400d826b1f1e047c09d810b01ca0b42085cd390a5602049da811f0276042c3b5801b04d6308c14a93050029042e7c78ea312ba042c01e81011cf9047e69c8f8f1d4602049da86e5003614ac07682eb007a0392040c9cd1a72006c0a68cad04d6308c019811f16fa12cc3218081087e037c3e3805b25da044a08fc01b04d6045e3678103816e0052040c03316fa04d4040860f0c8e12cc8bf4101852a475c1dd40e582861a3a06fc663049902b61748af905d5023e06f80f081130afc006833480f30b44209402d9b0210d4212912c804f009c02d802d133e2c92016c02700f200b401385470826006c16f8b10805b00b4044854d1b1902260168b4907922cfa016c027005a01e65ab8413011212e2016c02709fa052429781710a76023c03c80ad09ee059407280a9102e1f04425889702022cdc59e81390d7e1f949f891cd1a4e00b48fb87cb0d59040605488171096183c5a687e507f65002056c0ad1671023e59084fd0292)))) (q (q (ReplayFast.packedGroup 6 0xc8c167401f95c250b408e802f003e14ac0788701059200a2017c0d126160ba401382c91121007e5708955285a047401180d10722007c60c8b1b18060774113815917ea1394017822110f900be40b880314ca04dc1cc93f506b60524609827d09f600a65bf802792ba0002011c00101a24cb40b68287137e25740f888912562015c46a401fa63a2ae2008c28719064b2a002c5d306c50006002806701e2001403380b7015e183400082cb058e007c20083f5004e008c014913522fe10ec8bc8ad3071a0bec008899a8053000405a9247005e0004165802b094600a2017c00500ce02d400085b30bb6007c31185f5207500a630f8001000a176c01182c7003e0fd401382cb03fa02bc05b86ff0dda063c3dd8993110a2f0c89040238002001400f8401016a29642d98d58803f00040028067058e0b2c30680af016e50b497e82f50ee600b41c6853680030004057800500ce007c1648023110e445c17a942c804700040028067003e41c416480af016e445c0bf8ad305ea50b451585f5023e00ac2458c8f0c56261c75688310b7e07c401b804d017e17842768074803f0004838801f0056008ca16800120ae02bc05b817f059e445c143858915a616e45e1848b009d008e00f8001015e02dc0028067145617d464782cf20e2445c0f8817f0c8a047c56984bf0916156c283861d077d007e0009057016e001403390ff110e1834a168129005100060028257040a02bc05b80b5000a019c070829d005e0b2400085d7071e009c01180371dca5154407942d0802007c8bf843b0075007e36a8069003e00ac02483ae80771a243b6926f1a1500de092827680470014033802f0592081400080e1053a175c1c78027015e02dc8a9843b05ee02ec5698023195a107c2d380370b2650b41078020806f17340a886888047162c99585cd004643e2013c44725fa2dfc8a9858b05ed000601782c9000a019c30680e1053a00dc31585d7071e00ec1e48d8d09fa0004516817d088e454a000c0370c5600bc01d83c91b1a13f400285d70382009c59282c90722081405b80a3053a014c5888a8d269e16340ab81550001014e0028067088e02640d4903a80770a7444f87df104e175c592800500ce02dc0518a33152205bca1681190e022cea01bcb25000a00bc05b829d0bae227c3ef8827006e28cc548816f096a046c0969022806f009c59282c9000a019c05784010042342c52c917f088e014c4cb864728da089471684ed0da62c52017c0af000a038414e802f006e2c9462d8027226618ac6c9813f005a175c1c7851b2242047c2454037805e11c410280af016a001403380e1053a175c44f838f0fae1f6c890883f0fee00dc03481250bea02fc167802d1dca137431f8421023e03e4064850b094e44e424b9130806f4ec462d8292805f00140338205006e02dc167802f007601a4015812d1af6045a01dc00500ce081434481b304ee3b74033932b0e0201c46a1942c805f08140028067006e0a7425a8c97080200bc8bf86890876134c8bc402f853a001401b8067040a0b3c25a8c9707ea227c3eb883f005e02bc05b80b500d200ac09280490076454c8c180bf0a2a3b9426e917501f2517a01dc4b51ab218fc91f932b1a9e444463c872f0e6e442201bc205059e02dc58c8287160900a6a168b2d091a34ca002c03b011e00f4075801b01d20e8405b80af014e00140ff826104ca00a421c8036800b0ccc04780a7015e01ec01280e11942021c03b810320de40b45ce903920e200143a64077811e029c057807b1942021c05b83a1003600f401282cb04d601dc8d88a0b21dd029e05b801b014e09ac6ac40a7802a445a047c04b0036387c23182d7011e099462782d10caa3edc63980a10b5a0dcc46482c10229023e0258025011e008409186ce811f00940258415101e1374038856515160ccc00d8fb7179e20ac14e815305a2195405086450b5a232428580f9011e12d425f408f913e1f5c41f849101ca45d203ac573057a13e40a1404b821a527a01dc03b02f603340bd91af0076012c7a2815b0302039c592404b82f646bc7ab80f100760e4416785ad1eb200aca0e92171df612f42698c30807703c47b080b5016e057c057817b1e1a00ec14e8f5f00ea3d5c0988f5901fe3bec6468f310c96029c6c2942f0db2142c26e808f0842203c4c3804b02c903fe338803b045603fc285864b014e107424986d9265648a20afc4bb098a3d648e28efa80eb3d7c7b085d700763d140af92130fba21fc75c8f5900ea12d426292d71df501d62eb803b24261f7443f8eb91eb210ac7aa8175087622dc34d8f5b0b421b646f48075130e14e20bdc1fd03063d8407880b7015e0b2c1638f5f1e8a3cac5b1860d1eae46bc569838d0a6e2f0c50583c90806121c90b82ad10623ab44c385db1e6205ec2e0418381e202dc05782cb058e3d143068f57235e2b4c1c68a0b030300ac90b41319eae11bc8d740bb81c241b41c7914e802311c401186fd16c602bc10984b102620d7c05d80f5002207c437b8d8b127505f601380d1054a075c59280b70146286c14d8a37091a163c51887c910b905ee2d885f71ac105e61d78bc306c505c632f883c82df00c41e6416d8cbe4cb20b5c2d701bd059e02d812c82cb09dc90b8b2482c3071c50640098c6600220afcf5f19d63d120aec2650479001600287f282a3) (ReplayFast.packedGroup 6 0x48fa02ec0151c2a34e2017c3f505ed0076048803d01ca01bc165808300ee01ec1d7801d005e099c03f8b7f046a0fac00f402f84ee1c141d7835f00fe1b5456e837516fe08f42f28b0f005d007607684fb06be2b74190807f16fe22ec17485a500ba005400e91a909ee0f2473f409181ca028c03782cb010601c404883af01ce03ac074826501db099c03f84fb0d9103ae038806b0bde05141af809709f20c0c06e841881cf01c4048808301ce03a6174807e81cf01bc038809701ca0b2c132826701ce392403f40e781ca099c041807b01ce2dfc205824681cf4af400f40e59f02020c00f84471609038618081388017002c3ec40d78602035a02fc00b00bd031e00580c681bf002c080408d8016023206ec00b053d036e0058ec681a3002c07b40cf8016033a066c3011661032618081f8818b0c04129409b8602026a060c30112b102fe00580da817b002c50c40bb8016380205bc00b054102d60058ad0815f002c4ca40a780161fd2051c00b17dd02760058aa481330c04630408f8016303a044c00b1899021e0058c92810b0c0448040838016534203fc00b139901ee005883280f3002c7c740778016481a03ac30111dd01ce180833880e3002c05e406f80160302035c00b03e501a600589d880cf002c4e940638016279202cc00b13a9015e00589d080a7002c4ed40518016277a027c00b1309013600589b880970c042e040418016270201fc00b13ad00ee00589e08073002c500403580162642018c00b13b900be005827880530104005807f00b20214137801e804f002c93d402588a6203c13a401b852e13145064009996212ec262900c800300940178fc100123efc06f8001130500267cf801b0492009c7e1802904e23bbc38280090096052200dc01b005e03c41e340278caa009c0148f9f02b60b5a013c03316fa009c0408112804f00ac013402f805200bc36c80350072020c7cf8705006100e6017801f0e0a3e7a01ac2d900723ebc12480291f06175c01a8033007500e6017802501b213e4273807303d21bf47cf402f85b200a47c185d7006a00cc0178faf0072092401dc20b0fae472c3e98f89002a3ebc1fa89e3004100e600a862b004100be0178083002a18ac92c402f888e3e7c7db80a1005e099c650402f9f6e3f0400a8fbf24b2057406f4029805200bc0134037a7360272017c02f005209ac01b402f86a20054014925900420104a58402580763e7c01286d9005e071c06e81e900720d92017cf6f0caa00ec017803f1f3e00e414884bd1f7500fe01d8fc3098a3e7c01cc26b04da097c7778fbf03ee3e22017c03b004a1b6400d8eef1f3e0d84198803f1f86131401c8f97005e3e240d38fbf0ade3ebc1fa86391042472c128822e80733f0c26280250db23bbc7cf8361066200e431a87fd104e0f1492c883100dd00fe01d801b1dde3e7c2699397052200047dd84bd00d500ee7cf803f00763f0c02680099f823ea439780351f06484c2158fb30bae1f7443f8eb91f761f7c3dc87d70ff211c416b86550276131c56d8f9704fe00247b78f930026042449c80a101d9013601f8249007600940268eef00973f0c7c186551f6e0b047b7804b07ea10047d788e3095a3eea026c03f1f063f0413882651f7e3edc06f836905a200040318faf00b208f403f80cf080900ee01d802b1f7e05ac7e0403f9f06006c01f802b13d2044c592403f803600fc7c0925880973f0c7c18f6f1aea515a01fcf83006605d432a8fb703d216b403c4037806e0052012c025010200947cf852d003600d47c18fbf04ca35d47c48113007d00de191802100b2002c4a140259f3e00940188705029100c67c18eef00623efc92c89e9006e3dbc0258fc3098a2372025cfbf1f8205ac01dc15b0ca900de7df81611f823e0c0a38fa900661cbc5a9859f1bf100967778031004a3f0c7cf8fc100523efc92c80371ede03747dd81e90ce2381c397872d1f520b047de40378c72090c4118f970f4a09547c4802f84be0222014c8691f3d009e92c8014804b3e7c37e8148803f008400a400b80160474000801f01e20344448895d261614aca4f4023864604ca005c01f01e20484005804b05ad002e00f80f10096007c32a801f02420b44627801500460d440788463066e002c7db80630d9e23fc5e780a10c8a16b46688a8b0da623246b48cf702d1008e011801f293d008e00f8351029a04840788463021a14ac1688fb70142475c31f8d69028232b200fc1210002005400f80f3016e03ac000801508ee019c114802309fa24340a484f7021d008e00a83c9022d007e00a8001003b11dc2308c26802b50b457080150492006c2098351016e028c000870112ba2b540b6830f191631743cb805102b20e540a7401595c2007ca16811d01a2005407882d711220c8c9858026802b2b84014827d003e11c4a16811d00460004068931d058e009455c8015044214ac07a870103ae009c15d84f502e2099c094801d18b6115c09b83dd18b90056000931d261608f401381050e0204a400a8426804b00a4570942d023a0b1c000802526160fbc082402595c2007ca16811d016a00a41638289051611c40118001263a009401384f523a20314119884311961b3413d8d5102562f0c085804e804b00a4570942d023a0b1c98e8701004a00548148c1880532b8400f942d023a26fc5bf80270e02)) (q (ReplayFast.packedGroup 6 0xeea003c06f0022001c2df40058ac21e6c3988eb109b616147124001802e02ec00b9307025a02d4002879b001600243ac939b000201bc008829d0d86003c2cb80d3037215d4918400f801e0072005c01b00163edc007865480174c1c03b8c9f020e155c0058d4e8037005c983812d016a0014398801b00de0ad40e74017879202d2002c0051822005c0344005a60e04b4021873109f6007c00286551f6e165401080390d0216dc6a640218eb21baa002c005008601bc0088007010e0054158804904f5007e98380890f36007c2b08557008e01e401380811f6e00543dd81350041007e98380270ca9007670e9485067d004e01484fb01020094010400d8ac607bc9bf8ba3025e003400980c4801f00ac00f87430e920074007855b0086025c24a811f024e48d403d83d0801f007402187430e9248d4007852f0d1a008c09d81270d7a02dc019800100be2df4550808d013a183c02686dc8047010c3a48743001e00742ad9235005a0b5c0118036805b105c0508d7712ba0aac1698001005a2a82011c58900c9007632287490086008c9cd8567008a007416940458086008c9cd856709b2003c3a4806f00662a847598001005b10fc0bb4023801e008c35780ca8047003c39e874301961a9c0168098801f1d2402185610aae4c1c32280232736335c2109291001e01142ee82d32391011616a8ab7027d00b6390809a8047155c32293070e9201bc00ec09700aa0b4a00cc2cf0023004402d807700fe004400e82c7008a38ec03a8ee0802301fc0088087058e01141658b7f0032008c039802c8047007402282cb01620334042804b00f9004601180b1010e00741638045059602fc008807f16fe00640628325010a22d44ae804b118e017407783970622019a02ec59d0622018a025c55d0942149a008c023010e084c16382cb02c6004403f4023808a0b2c0388bc301aa01fa00ec2c7008a02fc00e80230162505c02d8d37274a19f402587a100fe017414c404ba74a19f469b84ff053201fa011c01d0bba0b1c02282cb00e201dc011804b000a018435b86790cf6022c09380651cfa08c402ec26104c60172045c7510d7601fa030c0fd0039012e69b81731785008e0228073059600b200ec04b017e0b2c163801d010e011403f8019004603743b9817901824eb2025c0bf05960b1c00e8087116201fc011c2eb01ba097c12d401d80fe021c011818b0426018416382cb017e00445bf852f00b6012c00e83c90029007600e838525e9012e28e801500fa0f241c24011814a00449b382350095018616380e9011d008e1658753058e02fc030801505960b1c055807f16fe008c1744061842a018201bc583006e00149d24083872e019a039c09700e101ae6fa8f3e80ab0b3c0228070802f015400b83c914cd005e27e801680ab0154188824c80ab01fc02a806d00e6014403584fb01b20082039c08700864c2c5bf828b0f02188462a406b80861cc404088c51ead01562c38017800a0e4405b901d00a1001602d80430ea6100c002802700f22b4c7db4005810e01cc0218753090e128c02d84030e261c5c1ac832b0f3224bc39280051a3201ac05b84b509f2005c02a882917e2296434f8f56800b021c03980430ea6121c251805b2586100c38987170f3224bc1ac808b09f616542a18017000901ce04380430215015629b802c808700ac02180730dfa09ec9f580930d56016c0cf825a8087020c04a87990ea21e6437e80730d56016c3b9871500861f1402a40438dfa0254048804301271aac0b340838d52020c6e0821d00e6025435186e90166038407186fd0f52086c7da40838dd2020c07080b3008a003c04a89971f69020e3cc8095001e011437487510e2a06da039c0830dd202543cc8073109a023c1dd4073810611f438a86a90dd201cc3cc83e500f21eea041c05b0d5604b43b9802b0106008460c80932045020e3cc87211a7e23fc04140958d521a8c04a80e300fd025639e847c81231aac05a4051982e0142041c6a901ad006600c80c280cb0534582404d83be076c026406181ba0d8a02fc0a7000101560f58094808f037412d403d81de097450540399f6e342432a4005807200146e48efd080214da01cc13f1eae14dc0a5806d015d007608880388017001c00e800b008a234c02d807b0cc1002e00e87170056001c02d800b00f601dc03782b3258a0b3c0238277007a0e2c6c881c500aa01943a1879b0fd6017a02ad2c500aa0532023c01d000e034200ec07f288a016c03b84df15ba08c49384007810e007400380830ed61da40c4819100fe02441af8047046201840e593ed01b50246164931105d5020e381800780fe00740c8808303362bf409e80b101720b240038b7f12ba02441dd801f013e372c0648ca08123099c0484083803a04f4164819b0322020c133859700fe2dfc048c91f018d020e041801d00b604f4164819b0322165c03f869116fe031a041c01d027a02c41648189033601fc5bf808f18aa0eec91f87ad194216bc225823109d2039a01ec7ff15590076037801d074a03940418077007a099c0488327065a0d64756409180fe02b46f0403d802a020c010844700fd00be23c847700750076048803d001e039403782cb010601ec00e80eb28620054133807f16fe32840478f57005e46a2075c277101e34e400a40e996fe01fa073c77d1092) (q (ReplayFast.packedGroup 4 0x1b40038b250016004c035400b80fe0934004800118961e2c1ac82cd17fe03bc9004007861a00160048007000a13f4006400580120004031800709fa01a42a6803b0c8e002c09e807f002200c4002800e8023156488c400f801200ec00080630c8e013c0f1870b122d003606f800b8012001c27e8009009e00040318069172600d404380690012013c0f1803b0002018c2a6864705fe010409e82cd00ce1c346944007809e052401d805900120004005800700c604f403f800d000b0e441cb8005050e019a006c60f0f0e3f540548761103244ac221400b827a002c01a8149009e00240008063172601a402c888d09ee014a005c149010e01fc005800f00ae002402781e30076003402c8391297d003e004804f0076331c01f84f700b20d74029400b8012013c0f181490076001c000806300d21ad4a699111059a019c386839708a90026007800b000e014403f800900c6337c00880348013003c09e800b000e014402d8009006a019c1ca80bd25e90046007813d0016001c028804f0cd20e4402d800500c60a1c041400f8622002e05b800a80130e94004400b80a200cc5be901d072200f4004c0cf0009001e23f802f00b1001600c82d28003007c3cd9307000213f42b0890d0372195403b80870146001426486af0aea001c00a8937005e) (ReplayFast.packedGroup 3 0x50622001460c800b029229ac03680030002004407d4001801200046258011000e1a54006400780120004625800503ce003c003800c802300240008c4b073a03bc5be8c1b00fd003e1578280800f0024000854d1895000e60c800b029229ac002806d00120004625878b000e2c940f38c270762093403f8c39001e2b0c27b8c3129a63a745ff800314ee0b3418a84f3181203bc223870d049e02a413e81ad06e2204a007ca6b001200046258b93001b13dc618400b80120004625878b000e2c9460c800514d601b40058ac3073e01fc006920117fd00361ac8002801729ac60c8009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34831 : (runProg 6 (evenMask 217) (s34831,get4 s34831 0) p34831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h28 h32 h34 h38 h76 h88 h90 h96 h98 h100 h102 h104 h108 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s34831 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R Z7138 u104 104),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4885,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u34 Z1834 34),(R (R Z5520 u26 26) u90 90),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2636 113),Z6316,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3828,(R Z7305 u118 118),(R Z190 u100 100)⟩,⟨Z1045,(R Z5037 u76 76),Z1045,Z1045⟩,⟨Z2047,(R Z5778 u100 100),Z2047,Z2047⟩,⟨(R u113 Z2952 113),Z6588,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4258 u26 26) u90 90),(R Z7659 u28 28),(R u1 Z426 1)⟩,⟨(R u24 Z1192 24),(R Z5205 u120 120),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5986,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3115,Z6747,Z3115,Z3115⟩⟩,⟨⟨Z694,(R Z4735 u76 76),(R Z7831 u104 104),Z694⟩,⟨Z1491,(R (R Z5339 u26 26) u90 90),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6139,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),Z6909,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,Z7169,(R u65 Z29 65)⟩,⟨Z917,(R (R (R Z4907 u26 26) u76 76) u90 90),Z917,Z917⟩,⟨(R Z1922 u102 102),(R (R Z5560 u26 26) u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2688,Z6420,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R Z7380 u104 104),(R u65 Z239 65)⟩,⟨(R u24 Z1078 24),(R (R Z5074 u26 26) u90 90),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2116,Z5827,Z2116,Z2116⟩,⟨(R Z2991 u26 26),(R Z6623 u118 118),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4372 u26 26) u90 90),(R Z7698 u104 104),(R Z484 u26 26)⟩,⟨Z1274,(R (R Z5230 u26 26) u90 90),Z1274,Z1274⟩,⟨Z2339,(R Z6024 u118 118),Z2339,Z2339⟩,⟨(R u127 Z3166 127),Z6776,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z720,(R Z4774 u100 100),Z720,Z720⟩,⟨(R Z1525 u26 26),(R Z5394 u120 120),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2518 49),Z6170,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3317,(R Z6978 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3699,(R Z7227 u28 28),(R u65 Z64 65)⟩,⟨Z965,(R (R (R Z4938 u26 26) u76 76) u90 90),Z965,Z965⟩,⟨(R u38 Z1944 38),(R (R Z5580 u26 26) u90 90),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2750 u118 118),(R (R Z6466 u28 28) u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z297 u102 102),Z3980,(R Z7442 u118 118),(R Z297 u102 102)⟩,⟨Z1095,(R (R Z5111 u26 26) u90 90),Z1095,Z1095⟩,⟨(R u34 Z2153 34),(R Z5861 u120 120),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u63 Z3025 63),Z6663,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4452,(R Z7728 u118 118),(R u79 Z555 79)⟩,⟨Z1370,Z5288,Z1370,Z1370⟩,⟨(R u38 Z2359 38),Z6058,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3213,(R Z6828 u28 28),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4799 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),(R (R Z5419 u26 26) u90 90),(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨(R u113 Z2540 113),Z6222,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3434,(R (R Z7020 u104 104) u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,Z7262,(R u65 Z129 65)⟩,⟨Z999,(R (R Z4963 u76 76) u120 120),Z999,Z999⟩,⟨(R u38 Z2031 38),Z5692,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R Z2855 u120 120),Z6510,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z353,(R (R Z4084 u76 76) u100 100),(R Z7615 u104 104),Z353⟩,⟨Z1167,Z5173,Z1167,Z1167⟩,⟨Z2204,Z5954,Z2204,Z2204⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6710 u118 118),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z646 79),Z4634,(R Z7799 u104 104),(R u79 Z646 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5320,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2386,Z6092,Z2386,Z2386⟩,⟨(R u63 Z3241 63),(R Z6868 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4823 u26 26) u90 90) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1808,(R Z5496 u120 120),Z1808,Z1808⟩,⟨Z2594,Z6270,Z2594,Z2594⟩,⟨Z3496,Z7071,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,Z7148,(R u1 Z12 1)⟩,⟨(R Z886 u26 26),Z4890,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u38 Z1873 38),(R (R (R Z5529 u26 26) u90 90) u120 120),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2656,Z6327,Z2656,Z2656⟩⟩,⟨⟨Z194,Z3842,(R (R Z7336 u28 28) u104 104),Z194⟩,⟨Z1052,(R (R Z5054 u76 76) u120 120),Z1052,Z1052⟩,⟨Z2083,(R Z5782 u100 100),Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R Z6595 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4284,(R (R Z7667 u28 28) u104 104),(R u65 Z441 65)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5210,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z5998,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u63 Z3126 63),Z6753,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z705,(R Z4744 u76 76),Z7841,Z705⟩,⟨Z1495,(R Z5349 u120 120),Z1495,Z1495⟩,⟨(R Z2475 u44 44),(R Z6144 u104 104),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3267 63),(R Z6925 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,Z7177,(R u65 Z34 65)⟩,⟨Z938,(R (R Z4918 u76 76) u120 120),Z938,Z938⟩,⟨(R u38 (R u34 Z1929 34) 38),(R (R Z5564 u26 26) u90 90),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R Z2697 u100 100),Z6434,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u38 Z267 38),Z3875,Z7392,(R u38 Z267 38)⟩,⟨Z1083,(R (R Z5088 u26 26) u90 90),Z1083,Z1083⟩,⟨Z2125,(R Z5835 u120 120),Z2125,Z2125⟩,⟨Z3002,(R Z6631 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4396 u26 26) u90 90),(R Z7705 u104 104),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1283 u90 90),(R (R Z5234 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2344,Z6031,Z2344,Z2344⟩,⟨Z3188,Z6782,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z727 15),(R Z4781 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1546,(R Z5400 u120 120),Z1546,Z1546⟩,⟨(R u113 Z2527 113),Z6184,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3328,(R Z6985 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3716,(R Z7232 u28 28),(R Z87 u98 98)⟩,⟨Z970,(R Z4944 u76 76),Z970,Z970⟩,⟨Z1990,(R (R (R Z5584 u26 26) u90 90) u120 120),Z1990,Z1990⟩,⟨(R u38 Z2769 38),(R Z6472 u28 28),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z3996 u26 26) u90 90),(R Z7461 u104 104),(R u15 Z314 15)⟩,⟨Z1110,(R Z5124 u120 120),Z1110,Z1110⟩,⟨(R u108 Z2165 108),(R Z5866 u120 120),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3050 127),Z6670,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z586 u28 28),(R Z4560 u100 100),(R Z7769 u104 104),(R Z586 u28 28)⟩,⟨Z1381,Z5297,Z1381,Z1381⟩,⟨(R u38 Z2363 38),Z6070,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3222,Z6836,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z750 79),Z4809,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 (R u34 Z1723 34) 38),(R (R (R Z5428 u26 26) u90 90) u120 120),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6230,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3452,(R Z7034 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z150,Z3765,(R Z7270 u118 118),Z150⟩,⟨Z1006,(R (R (R Z4975 u26 26) u76 76) u90 90),Z1006,Z1006⟩,⟨Z2035,(R Z5764 u100 100),Z2035,Z2035⟩,⟨(R u24 Z2877 24),(R Z6526 u118 118),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z380,(R Z4104 u76 76),(R Z7632 u118 118),Z380⟩,⟨(R Z1176 u88 88),Z5177,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2218 108),Z5962,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3100 108),Z6715,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4652,(R Z7813 u118 118),(R u79 Z657 79)⟩,⟨Z1452,Z5325,Z1452,Z1452⟩,⟨(R Z2395 u102 102),Z6098,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3249 127),Z6882,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4842,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1813 u100 100),(R Z5503 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2598 49),Z6280,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3505,Z7104,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R Z7155 u104 104),(R u65 Z21 65)⟩,⟨Z902,Z4894,Z902,Z902⟩,⟨Z1891,(R (R (R Z5544 u26 26) u90 90) u100 100),Z1891,Z1891⟩,⟨Z2665,Z6339,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z221 65),Z3854,Z7350,(R u65 Z221 65)⟩,⟨Z1064,(R Z5063 u100 100),Z1064,Z1064⟩,⟨(R Z2105 u33 33),(R (R Z5787 u100 100) u120 120),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2968,(R Z6603 u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z450 65),Z4298,(R (R Z7672 u28 28) u104 104),(R u65 Z450 65)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5218,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2313,Z6006,Z2313,Z2313⟩,⟨(R u127 Z3151 127),(R Z6762 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z711,(R (R Z4754 u26 26) u90 90),Z711,Z711⟩,⟨Z1500,Z5361,Z1500,Z1500⟩,⟨(R Z2479 u44 44),Z6155,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z6935,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3654,(R Z7186 u118 118),(R u34 (R u1 Z39 1) 34)⟩,⟨Z948,(R Z4925 u76 76),Z948,Z948⟩,⟨(R u38 Z1934 38),(R (R (R Z5569 u26 26) u90 90) u120 120),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2706 49),(R Z6442 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z281,Z3880,Z7420,Z281⟩,⟨(R u24 Z1087 24),(R Z5099 u120 120),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2134,Z5845,Z2134,Z2134⟩,⟨Z3012,(R (R Z6646 u104 104) u118 118),Z3012,Z3012⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4410 u26 26) u90 90) u120 120),(R Z7712 u104 104),(R Z510 u90 90)⟩,⟨Z1341,(R Z5255 u120 120),Z1341,Z1341⟩,⟨(R u38 Z2350 38),Z6038,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3196,(R Z6811 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z734 15),Z4786,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1550 u96 96),Z5410,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2531 113),Z6200,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,(R Z7007 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R Z7237 u28 28),(R u1 Z104 1)⟩,⟨(R u24 Z976 24),(R Z4948 u76 76),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2015,(R Z5613 u100 100),Z2015,Z2015⟩,⟨(R u63 Z2814 63),(R Z6483 u28 28),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4034,(R (R Z7472 u104 104) u118 118),(R u79 Z334 79)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5151 u100 100),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2172,(R Z5872 u120 120),Z2172,Z2172⟩,⟨(R u127 Z3061 127),(R Z6695 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4574 u100 100),(R Z7779 u104 104),(R (R Z591 u28 28) u44 44)⟩,⟨Z1389,(R Z5304 u120 120),Z1389,Z1389⟩,⟨Z2367,Z6078,Z2367,Z2367⟩,⟨(R Z3227 u118 118),(R Z6854 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4813 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1770,Z5449,Z1770,Z1770⟩,⟨(R u49 Z2548 49),Z6244,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3460,Z7047,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z161,Z3793,(R (R Z7276 u104 104) u118 118),Z161⟩,⟨Z1016,(R Z4995 u76 76),Z1016,Z1016⟩,⟨Z2039,(R Z5770 u100 100),Z2039,Z2039⟩,⟨(R u49 Z2920 49),Z6532,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4140,(R Z7639 u28 28),(R (R Z402 u88 88) u104 104)⟩,⟨Z1181,(R Z5187 u120 120),Z1181,Z1181⟩,⟨Z2229,Z5968,Z2229,Z2229⟩,⟨(R u108 Z3107 108),Z6728,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z671,(R Z4664 u120 120),(R Z7819 u104 104),Z671⟩,⟨(R Z1473 u31 31),(R (R (R Z5330 u26 26) u90 90) u100 100),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R Z2399 u102 102),Z6107,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3253 127),Z6895,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4864 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u34 Z1819 34),(R Z5507 u120 120),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2621 113),(R Z6286 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3525,(R Z7115 u28 28),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,Z7160,(R u65 Z25 65)⟩,⟨(R Z912 u90 90),(R Z4902 u120 120),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1913,(R (R (R (R Z5548 u26 26) u90 90) u100 100) u120 120),Z1913,Z1913⟩,⟨Z2669,(R Z6402 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R Z7370 u104 104),(R u65 Z232 65)⟩,⟨Z1074,(R Z5070 u120 120),Z1074,Z1074⟩,⟨Z2110,Z5822,Z2110,Z2110⟩,⟨(R Z2987 u26 26),Z6616,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z463,(R (R Z4314 u26 26) u90 90),(R (R Z7683 u28 28) u118 118),Z463⟩,⟨Z1254,(R (R Z5223 u26 26) u90 90),Z1254,Z1254⟩,⟨Z2326,Z6016,Z2326,Z2326⟩,⟨(R u127 Z3162 127),Z6771,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z716,Z4766,Z716,Z716⟩,⟨Z1510,(R (R Z5379 u100 100) u120 120),Z1510,Z1510⟩,⟨(R u49 Z2509 49),(R Z6162 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),(R Z6971 u28 28),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3682,(R Z7195 u104 104),(R u34 (R u1 Z44 1) 34)⟩,⟨Z952,(R (R Z4934 u76 76) u120 120),Z952,Z952⟩,⟨(R u38 Z1940 38),(R (R (R Z5574 u26 26) u90 90) u120 120),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2739 113),(R Z6458 u28 28),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z290,Z3885,(R (R Z7432 u28 28) u118 118),Z290⟩,⟨(R u24 Z1091 24),(R (R (R Z5105 u26 26) u90 90) u100 100),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2142,(R Z5851 u120 120),Z2142,Z2142⟩,⟨(R Z3016 u90 90),(R Z6651 u104 104),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4420 u26 26) u90 90),(R Z7717 u104 104),(R u15 Z519 15)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5272 u100 100),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2355,Z6050,Z2355,Z2355⟩,⟨Z3201,(R (R Z6822 u28 28) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z742 79),Z4795,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5414,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),(R Z6208 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3418,Z7015,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,Z7244,(R u65 Z118 65)⟩,⟨(R u24 Z983 24),(R (R (R Z4952 u26 26) u76 76) u90 90),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z2025 u104 104),(R Z5650 u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2847 127),(R Z6492 u28 28),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4058 u76 76),Z7584,(R u79 Z343 79)⟩,⟨Z1129,(R Z5156 u100 100),Z1129,Z1129⟩,⟨Z2181,(R Z5907 u28 28),Z2181,Z2181⟩,⟨Z3071,(R Z6702 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z621 15),(R Z4584 u100 100),(R Z7794 u118 118),(R u15 Z621 15)⟩,⟨Z1429,Z5312,Z1429,Z1429⟩,⟨Z2378,Z6087,Z2378,Z2378⟩,⟨(R u63 Z3233 63),(R Z6863 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4819 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1787 u33 33),(R (R Z5470 u100 100) u120 120),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2569 113),Z6252,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3489,(R Z7061 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z173,Z3810,Z7291,Z173⟩,⟨(R Z1021 u88 88),(R (R Z5017 u76 76) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u38 Z2043 38),(R Z5774 u100 100),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u113 Z2940 113),(R Z6575 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z406,Z4172,(R (R Z7653 u28 28) u104 104),Z406⟩,⟨(R u24 Z1186 24),Z5193,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u108 Z2271 108),Z5978,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3111 108),Z6739,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z689,(R Z4684 u120 120),(R Z7827 u104 104),Z689⟩,⟨Z1481,(R (R Z5335 u26 26) u90 90),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6124 u28 28),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z6902,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4879,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1825,(R (R Z5514 u26 26) u90 90),Z1825,Z1825⟩,⟨(R u113 Z2632 113),Z6298,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3553,Z7124,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,Z7142,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4886 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1837,(R (R (R Z5522 u26 26) u90 90) u100 100),Z1837,Z1837⟩,⟨Z2645,Z6318,Z2645,Z2645⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3829,(R Z7325 u104 104),(R (R Z191 u76 76) u100 100)⟩,⟨Z1046,(R (R Z5039 u76 76) u120 120),Z1046,Z1046⟩,⟨Z2048,(R Z5779 u100 100),Z2048,Z2048⟩,⟨(R u113 Z2953 113),Z6590,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4260 u26 26) u90 90),(R (R Z7660 u28 28) u104 104),(R u65 Z434 65)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5207,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5987,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u108 Z3116 108),Z6748,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z695,(R Z4736 u76 76),(R (R Z7832 u104 104) u118 118),Z695⟩,⟨Z1492,(R Z5342 u100 100),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6140,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),(R Z6910 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R Z7170 u118 118),(R u65 Z30 65)⟩,⟨Z922,(R (R Z4911 u76 76) u100 100),Z922,Z922⟩,⟨Z1923,(R (R Z5561 u26 26) u90 90),Z1923,Z1923⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z6422 u104 104),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨Z247,Z3868,(R (R Z7381 u104 104) u118 118),Z247⟩,⟨(R u24 Z1079 24),(R Z5078 u100 100),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2119,Z5828,Z2119,Z2119⟩,⟨Z2992,(R Z6624 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4376 u26 26) u90 90),Z7701,(R Z485 u26 26)⟩,⟨Z1277,(R (R Z5231 u26 26) u90 90),Z1277,Z1277⟩,⟨Z2340,Z6026,Z2340,Z2340⟩,⟨Z3175,(R Z6777 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z721,Z4777,Z721,Z721⟩,⟨Z1534,Z5395,Z1534,Z1534⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6172,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3318,(R Z6979 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3703,(R Z7229 u28 28),(R u65 Z66 65)⟩,⟨Z966,(R Z4939 u76 76),Z966,Z966⟩,⟨Z1977,(R (R (R Z5581 u26 26) u90 90) u120 120),Z1977,Z1977⟩,⟨(R u38 Z2756 38),(R (R Z6467 u28 28) u104 104),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R Z298 u102 102),Z3986,(R Z7454 u104 104),(R Z298 u102 102)⟩,⟨Z1096,(R (R (R Z5112 u26 26) u90 90) u120 120),Z1096,Z1096⟩,⟨(R u34 Z2154 34),(R Z5863 u120 120),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u63 Z3037 63),(R Z6666 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4460 u120 120),Z7729,(R u79 Z556 79)⟩,⟨Z1371,(R Z5289 u120 120),Z1371,Z1371⟩,⟨Z2360,Z6060,Z2360,Z2360⟩,⟨Z3215,Z6830,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z747 79),Z4801,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5421 u26 26) u90 90) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,(R Z6226 u118 118),Z2541,Z2541⟩,⟨Z3436,(R Z7021 u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R Z7263 u118 118),(R u65 Z130 65)⟩,⟨Z1000,(R (R (R Z4966 u26 26) u76 76) u90 90),Z1000,Z1000⟩,⟨(R u38 Z2032 38),(R Z5706 u120 120),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u24 Z2872 24),Z6518,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4092 u76 76),(R (R Z7616 u104 104) u118 118),(R u24 Z365 24)⟩,⟨Z1168,Z5174,Z1168,Z1168⟩,⟨(R Z2212 u44 44),Z5956,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6711 u118 118),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z647 79),Z4636,(R Z7800 u104 104),(R u79 Z647 79)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5321,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2387,(R Z6094 u118 118),Z2387,Z2387⟩,⟨(R u63 Z3242 63),Z6873,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z4824 u26 26) u90 90),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1809,Z5499,Z1809,Z1809⟩,⟨(R u49 Z2595 49),Z6271,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3498,(R Z7075 u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3593,(R Z7150 u118 118),(R (R u1 Z18 1) u33 33)⟩,⟨Z887,(R Z4891 u120 120),Z887,Z887⟩,⟨(R u38 Z1874 38),(R (R Z5530 u26 26) u90 90),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2657,Z6334,Z2657,Z2657⟩⟩,⟨⟨(R u1 Z200 1),Z3847,(R Z7340 u28 28),(R u1 Z200 1)⟩,⟨Z1053,(R (R Z5055 u76 76) u120 120),Z1053,Z1053⟩,⟨Z2084,(R (R Z5783 u100 100) u120 120),Z2084,Z2084⟩,⟨Z2961,(R Z6596 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z446 65),Z4288,(R (R Z7669 u28 28) u104 104),(R u65 Z446 65)⟩,⟨(R u24 Z1198 24),(R Z5212 u100 100),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2295,Z6000,Z2295,Z2295⟩,⟨(R u63 Z3127 63),Z6755,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z706,(R Z4746 u76 76),(R Z7851 u118 118),Z706⟩,⟨Z1496,Z5350,Z1496,Z1496⟩,⟨(R Z2476 u44 44),Z6146,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6929,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3642,Z7180,Z35⟩,⟨Z939,(R Z4920 u76 76),Z939,Z939⟩,⟨(R u38 (R u34 Z1930 34) 38),(R (R Z5566 u26 26) u90 90),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6435,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨Z268,Z3876,(R Z7395 u118 118),Z268⟩,⟨Z1084,(R Z5092 u100 100),Z1084,Z1084⟩,⟨Z2130,(R Z5836 u120 120),Z2130,Z2130⟩,⟨Z3003,(R Z6639 u104 104),Z3003,Z3003⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4400 u26 26) u90 90),Z7708,(R Z507 u76 76)⟩,⟨(R Z1285 u90 90),(R Z5244 u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2345,Z6032,Z2345,Z2345⟩,⟨Z3190,(R Z6786 u104 104),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z730 15),Z4783,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5402,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2528 113),(R Z6186 u28 28),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,Z6989,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R Z7234 u28 28),Z88⟩,⟨(R u24 Z971 24),(R Z4945 u76 76),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1998,(R (R (R Z5585 u26 26) u90 90) u120 120),Z1998,Z1998⟩,⟨(R u38 Z2773 38),(R Z6478 u28 28),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4012 u100 100),(R Z7468 u104 104),(R u15 Z320 15)⟩,⟨Z1119,Z5131,Z1119,Z1119⟩,⟨(R u108 Z2166 108),(R Z5867 u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3051 127),Z6690,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4562 u100 100),Z7773,(R (R Z588 u28 28) u44 44)⟩,⟨Z1382,Z5298,Z1382,Z1382⟩,⟨Z2364,Z6071,Z2364,Z2364⟩,⟨(R Z3224 u118 118),(R Z6837 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4810 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 (R u34 Z1725 34) 38),(R (R Z5429 u26 26) u90 90),(R u38 (R u34 Z1725 34) 38),(R u38 (R u34 Z1725 34) 38)⟩,⟨(R u49 Z2545 49),Z6232,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3454,(R Z7036 u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z158,Z3767,(R Z7272 u104 104),Z158⟩,⟨Z1010,(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),Z1010,Z1010⟩,⟨Z2036,(R (R Z5765 u100 100) u120 120),Z2036,Z2036⟩,⟨(R u24 Z2878 24),(R Z6527 u118 118),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z390,(R (R Z4112 u76 76) u120 120),(R Z7634 u28 28),Z390⟩,⟨(R Z1177 u88 88),Z5183,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2219 108),Z5964,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3101,(R Z6719 u28 28),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z658 79),Z4656,Z7814,(R u79 Z658 79)⟩,⟨Z1454,Z5326,Z1454,Z1454⟩,⟨(R Z2396 u102 102),Z6100,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3250 127),(R Z6883 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4861 u100 100),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1814 u100 100),Z5504,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2607 49),Z6282,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3506,(R (R Z7111 u28 28) u104 104),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R (R Z7156 u104 104) u118 118),(R u65 Z22 65)⟩,⟨Z903,(R Z4895 u120 120),Z903,Z903⟩,⟨(R Z1897 u33 33),(R (R (R Z5545 u26 26) u90 90) u100 100),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2666,(R Z6342 u118 118),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z225 65),Z3858,(R Z7351 u118 118),(R u65 Z225 65)⟩,⟨Z1070,Z5066,Z1070,Z1070⟩,⟨(R Z2107 u33 33),Z5817,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2976,Z6607,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z452 65),(R Z4302 u120 120),(R Z7674 u28 28),(R u65 Z452 65)⟩,⟨(R u24 Z1205 24),(R Z5219 u120 120),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2315,Z6007,Z2315,Z2315⟩,⟨(R u127 Z3152 127),Z6763,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z712,(R Z4758 u100 100),Z712,Z712⟩,⟨(R u32 Z1502 32),(R Z5374 u100 100),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u108 Z2492 108),Z6156,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3272 63),(R Z6939 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,(R Z7190 u28 28),(R u1 Z41 1)⟩,⟨Z949,(R (R Z4927 u76 76) u100 100),Z949,Z949⟩,⟨(R u38 (R u34 Z1935 34) 38),(R (R Z5570 u26 26) u90 90),(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨(R u49 Z2707 49),(R Z6444 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z284,Z3881,(R Z7423 u28 28),Z284⟩,⟨(R u24 Z1088 24),Z5101,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2135,(R Z5847 u120 120),Z2135,Z2135⟩,⟨(R Z3013 u90 90),(R (R Z6647 u104 104) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z4412 u26 26) u90 90) u120 120),(R Z7714 u104 104),(R (R Z511 u76 76) u90 90)⟩,⟨Z1355,(R Z5269 u100 100),Z1355,Z1355⟩,⟨Z2351,Z6040,Z2351,Z2351⟩,⟨Z3197,Z6815,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z735 15),Z4787,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1551 u90 90),Z5411,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2532 113),Z6202,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3378,(R Z7009 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,Z7239,(R u65 Z115 65)⟩,⟨(R u24 Z977 24),(R (R Z4949 u76 76) u120 120),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2016,(R (R Z5614 u100 100) u120 120),Z2016,Z2016⟩,⟨(R u63 Z2820 63),(R (R Z6486 u28 28) u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4036,Z7478,(R u79 Z335 79)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5152 u100 100),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u108 Z2174 108),Z5879,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3062 127),(R Z6696 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z618,(R Z4576 u100 100),(R (R Z7780 u104 104) u118 118),Z618⟩,⟨Z1390,(R Z5307 u120 120),Z1390,Z1390⟩,⟨(R u38 Z2368 38),Z6079,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3228 u118 118),Z6855,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4814 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1771,Z5450,Z1771,Z1771⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z6246 u28 28),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3465,Z7049,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z164,Z3794,(R Z7277 u104 104),Z164⟩,⟨(R Z1017 u88 88),(R (R Z5014 u76 76) u100 100),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2040,(R (R Z5771 u100 100) u120 120),Z2040,Z2040⟩,⟨(R u49 Z2921 49),Z6570,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4160,(R Z7640 u28 28),(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1183 24),Z5189,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2230,Z5970,Z2230,Z2230⟩,⟨Z3108,(R Z6729 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z677,Z4668,(R Z7820 u104 104),Z677⟩,⟨Z1478,(R (R Z5332 u26 26) u90 90),Z1478,Z1478⟩,⟨(R Z2400 u102 102),Z6110,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3254 127),(R Z6899 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z4865 u100 100) u120 120),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u34 Z1821 34),(R (R Z5509 u26 26) u90 90),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2622 113),(R Z6288 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3545,(R (R Z7116 u28 28) u118 118),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,Z7162,(R u65 Z26 65)⟩,⟨Z913,(R Z4904 u76 76),Z913,Z913⟩,⟨(R Z1918 u102 102),(R (R (R Z5549 u26 26) u90 90) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2670,Z6406,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z233 65),Z3862,Z7374,(R u65 Z233 65)⟩,⟨Z1075,Z5071,Z1075,Z1075⟩,⟨Z2112,Z5823,Z2112,Z2112⟩,⟨(R Z2988 u26 26),Z6619,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z472,(R (R Z4316 u26 26) u90 90),(R Z7684 u28 28),Z472⟩,⟨(R Z1259 u26 26),(R (R (R Z5225 u26 26) u90 90) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2329,Z6019,Z2329,Z2329⟩,⟨(R u127 Z3163 127),(R Z6772 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z717,Z4768,Z717,Z717⟩,⟨(R u32 Z1514 32),(R Z5380 u100 100),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2511 49),(R Z6163 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3293 127),(R Z6973 u28 28),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3683,Z7199,(R u34 (R u1 Z45 1) 34)⟩,⟨Z960,(R Z4935 u76 76),Z960,Z960⟩,⟨(R u38 (R u34 Z1941 34) 38),(R (R Z5577 u26 26) u90 90),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u113 Z2743 113),(R Z6459 u28 28),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z294,Z3886,(R Z7437 u104 104),Z294⟩,⟨(R u24 Z1092 24),(R (R Z5107 u26 26) u90 90),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u34 Z2144 34),(R Z5854 u120 120),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R Z3017 u90 90),Z6658,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4432 u100 100),(R Z7721 u118 118),(R u15 Z531 15)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5273 u100 100),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u38 Z2356 38),Z6052,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3203,(R Z6825 u28 28),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z743 79),(R Z4796 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5415 u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),Z6210,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3420,(R Z7016 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,Z7245,(R u65 Z126 65)⟩,⟨Z986,(R (R Z4956 u76 76) u100 100),Z986,Z986⟩,⟨(R Z2027 u104 104),(R Z5651 u120 120),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2849 127),Z6500,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4060 u76 76),(R Z7586 u118 118),(R u79 Z344 79)⟩,⟨(R u24 Z1130 24),Z5165,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2187 u98 98),Z5943,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3082,(R Z6703 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z622 15),(R Z4586 u100 100),Z7795,(R u15 Z622 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5313 u26 26) u90 90),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2380,Z6088,Z2380,Z2380⟩,⟨(R u63 Z3235 63),(R Z6865 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4820 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1788 u33 33),(R Z5472 u100 100),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2571 113),Z6260,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3491,Z7062,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z179,Z3813,(R Z7292 u118 118),Z179⟩,⟨(R Z1022 u88 88),(R (R (R Z5018 u76 76) u100 100) u120 120),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u38 Z2044 38),(R Z5775 u100 100),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2943 113),(R Z6576 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4180 u120 120),(R Z7656 u28 28),(R u1 Z408 1)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R (R Z5194 u26 26) u90 90),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u108 Z2274 108),(R Z5982 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3112,(R Z6741 u104 104),Z3112,Z3112⟩⟩,⟨⟨Z690,Z4694,(R (R Z7828 u104 104) u118 118),Z690⟩,⟨Z1482,(R (R Z5336 u26 26) u90 90),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6126,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),(R Z6905 u28 28),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4880 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1828,(R (R Z5515 u26 26) u90 90),Z1828,Z1828⟩,⟨(R u113 Z2633 113),(R Z6302 u28 28),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3555,Z7125,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3578,(R Z7143 u118 118),(R u1 Z8 1)⟩,⟨Z864,Z4887,Z864,Z864⟩,⟨(R Z1843 u44 44),(R (R Z5525 u26 26) u90 90),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2647,(R Z6322 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3830,Z7329,(R (R Z192 u76 76) u100 100)⟩,⟨Z1048,(R Z5047 u76 76),Z1048,Z1048⟩,⟨Z2049,(R (R Z5780 u100 100) u120 120),Z2049,Z2049⟩,⟨(R u113 Z2955 113),Z6591,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4264,(R Z7663 u28 28),(R u65 Z437 65)⟩,⟨(R u24 Z1194 24),(R (R Z5208 u26 26) u90 90),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z5994,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u108 Z3117 108),Z6749,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z702,(R (R (R Z4737 u26 26) u76 76) u90 90),Z7839,Z702⟩,⟨Z1493,Z5344,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6142 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),Z6914,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,Z7171,(R u65 Z31 65)⟩,⟨Z934,(R Z4914 u76 76),Z934,Z934⟩,⟨(R u38 (R u34 Z1925 34) 38),(R (R Z5562 u26 26) u90 90),(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R Z2695 u120 120),(R Z6423 u104 104),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u38 Z262 38),Z3873,Z7385,(R u38 Z262 38)⟩,⟨(R u24 Z1080 24),Z5084,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2121,Z5830,Z2121,Z2121⟩,⟨Z2994,Z6626,Z2994,Z2994⟩⟩,⟨⟨Z492,(R (R (R Z4384 u26 26) u90 90) u100 100),Z7702,Z492⟩,⟨Z1280,(R (R (R Z5232 u26 26) u90 90) u120 120),Z1280,Z1280⟩,⟨Z2342,Z6028,Z2342,Z2342⟩,⟨Z3177,Z6778,Z3177,Z3177⟩⟩,⟨⟨Z722,Z4779,Z722,Z722⟩,⟨Z1535,Z5396,Z1535,Z1535⟩,⟨(R u113 Z2525 113),Z6174,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,(R (R Z6980 u28 28) u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3704,(R Z7230 u28 28),(R u65 Z67 65)⟩,⟨Z967,(R Z4940 u76 76),Z967,Z967⟩,⟨Z1978,(R (R Z5582 u26 26) u90 90),Z1978,Z1978⟩,⟨(R u38 Z2761 38),(R (R Z6468 u28 28) u104 104),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R Z299 u102 102),Z3992,Z7458,(R Z299 u102 102)⟩,⟨Z1107,(R (R Z5113 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u34 Z2156 34),Z5864,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u127 Z3045 127),(R Z6667 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4476 u100 100),(R Z7730 u118 118),(R u79 Z557 79)⟩,⟨Z1375,Z5293,Z1375,Z1375⟩,⟨Z2361,Z6067,Z2361,Z2361⟩,⟨Z3216,(R Z6832 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z748 79),(R Z4803 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5424 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6227 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3437,Z7026,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z139,Z3763,(R Z7265 u104 104),Z139⟩,⟨Z1004,(R (R (R (R Z4969 u26 26) u76 76) u90 90) u100 100),Z1004,Z1004⟩,⟨(R u38 Z2033 38),(R Z5761 u100 100),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u24 Z2874 24),Z6520,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4098 u76 76),(R Z7617 u104 104),(R u24 Z369 24)⟩,⟨Z1171,(R Z5175 u120 120),Z1171,Z1171⟩,⟨(R Z2214 u44 44),Z5959,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6712 u118 118),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4638 u120 120),(R (R Z7801 u104 104) u118 118),(R u79 Z648 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5323,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2390,(R Z6095 u118 118),Z2390,Z2390⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6878,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4825 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1810,(R Z5500 u120 120),Z1810,Z1810⟩,⟨(R u49 Z2596 49),Z6272,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3500,(R Z7080 u118 118),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R Z7152 u104 104),(R u65 Z19 65)⟩,⟨(R Z888 u26 26),Z4892,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 Z1879 38),(R (R Z5531 u26 26) u90 90),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2661,Z6336,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z207 1),Z3848,(R Z7346 u104 104),(R u1 Z207 1)⟩,⟨Z1057,Z5058,Z1057,Z1057⟩,⟨Z2095,(R Z5784 u100 100),Z2095,Z2095⟩,⟨Z2965,Z6598,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),Z4292,(R (R Z7670 u28 28) u104 104),(R u65 Z447 65)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5215,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2300,(R Z6003 u104 104),Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R Z6757 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z708,(R (R Z4748 u76 76) u120 120),(R Z7852 u118 118),Z708⟩,⟨Z1497,Z5351,Z1497,Z1497⟩,⟨(R Z2477 u44 44),Z6147,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3269 63),(R Z6930 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R Z7181 u104 104),(R u1 Z37 1)⟩,⟨Z940,(R Z4922 u76 76),Z940,Z940⟩,⟨(R u38 (R u34 Z1931 34) 38),(R (R Z5567 u26 26) u90 90),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6436,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨Z275,Z3878,Z7396,Z275⟩,⟨Z1085,Z5095,Z1085,Z1085⟩,⟨Z2131,(R Z5840 u120 120),Z2131,Z2131⟩,⟨Z3005,(R Z6642 u104 104),Z3005,Z3005⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4404 u26 26) u90 90),(R Z7710 u118 118),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1286 u90 90),(R Z5248 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2347,Z6034,Z2347,Z2347⟩,⟨Z3194,Z6790,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z731 15),Z4784,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5406,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2529 113),Z6190,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,(R Z6990 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,(R Z7235 u28 28),(R u1 Z91 1)⟩,⟨Z973,(R Z4946 u76 76),Z973,Z973⟩,⟨Z2001,(R (R Z5586 u26 26) u90 90),Z2001,Z2001⟩,⟨Z2775,(R Z6480 u28 28),Z2775,Z2775⟩⟩,⟨⟨(R u79 Z328 79),Z4018,(R Z7470 u104 104),(R u79 Z328 79)⟩,⟨(R Z1123 u88 88),(R Z5135 u120 120),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2168,(R Z5869 u120 120),Z2168,Z2168⟩,⟨(R u127 Z3056 127),Z6691,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4568 u100 100),(R Z7774 u118 118),(R (R Z589 u28 28) u44 44)⟩,⟨Z1387,(R Z5300 u120 120),Z1387,Z1387⟩,⟨(R u38 Z2365 38),Z6072,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3225 u118 118),(R Z6849 u104 104),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z752 79),Z4811,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R Z5430 u26 26) u90 90),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2546 49),Z6236,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3456,Z7038,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z159,Z3773,(R Z7274 u104 104),Z159⟩,⟨Z1011,(R (R (R Z4977 u26 26) u76 76) u90 90),Z1011,Z1011⟩,⟨Z2037,(R Z5768 u100 100),Z2037,Z2037⟩,⟨Z2880,(R Z6528 u118 118),Z2880,Z2880⟩⟩,⟨⟨(R Z400 u88 88),Z4128,(R Z7635 u28 28),(R Z400 u88 88)⟩,⟨(R Z1179 u88 88),(R Z5184 u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2223 108),Z5966,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3105 108),Z6720,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4660,(R Z7815 u118 118),(R u79 Z659 79)⟩,⟨Z1464,(R (R Z5327 u26 26) u90 90),Z1464,Z1464⟩,⟨Z2397,Z6102,Z2397,Z2397⟩,⟨(R u127 Z3251 127),Z6893,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4862 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1815 u100 100),Z5505,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2609 49),Z6283,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3517,(R Z7112 u28 28),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R Z7157 u104 104),(R u65 Z23 65)⟩,⟨Z906,(R Z4898 u120 120),Z906,Z906⟩,⟨Z1911,(R (R (R Z5546 u26 26) u90 90) u100 100),Z1911,Z1911⟩,⟨Z2667,(R Z6344 u118 118),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R Z7363 u104 104),(R u65 Z226 65)⟩,⟨Z1071,Z5068,Z1071,Z1071⟩,⟨(R Z2108 u33 33),Z5818,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2977,Z6608,Z2977,Z2977⟩⟩,⟨⟨Z455,Z4306,(R Z7675 u28 28),Z455⟩,⟨Z1235,Z5221,Z1235,Z1235⟩,⟨Z2318,Z6008,Z2318,Z2318⟩,⟨(R u127 Z3153 127),Z6764,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z714,Z4761,Z714,Z714⟩,⟨(R u32 Z1503 32),(R Z5375 u100 100),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u108 Z2493 108),Z6158,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z6944 u118 118),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3661,Z7191,(R u34 (R u1 Z42 1) 34)⟩,⟨Z950,(R Z4932 u76 76),Z950,Z950⟩,⟨(R u38 (R u34 Z1936 34) 38),(R (R Z5571 u26 26) u90 90),(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨(R u49 Z2719 49),Z6446,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z285,Z3882,(R (R Z7427 u28 28) u104 104),Z285⟩,⟨(R u24 Z1089 24),(R (R Z5102 u26 26) u90 90),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2136,Z5849,Z2136,Z2136⟩,⟨(R Z3014 u90 90),(R (R Z6648 u104 104) u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z512,(R (R Z4414 u26 26) u90 90),(R Z7715 u104 104),Z512⟩,⟨Z1356,(R Z5270 u100 100),Z1356,Z1356⟩,⟨Z2352,Z6042,Z2352,Z2352⟩,⟨Z3198,(R Z6818 u28 28),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z737 15),(R Z4789 u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5412 u120 120),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2533 113),(R Z6206 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3412,Z7012,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,Z7240,(R u65 Z116 65)⟩,⟨Z980,(R Z4950 u76 76),Z980,Z980⟩,⟨Z2019,(R Z5635 u120 120),Z2019,Z2019⟩,⟨(R u63 Z2826 63),(R (R Z6488 u28 28) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4038 u120 120),(R Z7486 u118 118),(R u79 Z340 79)⟩,⟨(R Z1127 u118 118),(R Z5153 u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 Z2175 108),Z5883,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3063 127),Z6698,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4578 u100 100) u120 120),(R Z7781 u104 104),(R u15 Z619 15)⟩,⟨Z1392,Z5309,Z1392,Z1392⟩,⟨Z2375,Z6080,Z2375,Z2375⟩,⟨(R Z3229 u118 118),(R Z6856 u104 104),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4816 u26 26) u90 90) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1772,(R Z5451 u120 120),Z1772,Z1772⟩,⟨(R u49 Z2550 49),(R Z6248 u28 28),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3467,(R Z7051 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z166,Z3799,Z7279,Z166⟩,⟨(R Z1018 u88 88),(R (R Z5015 u76 76) u100 100),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u38 Z2041 38),(R Z5772 u100 100),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u49 Z2930 49),Z6572,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4164,(R (R Z7641 u28 28) u118 118),(R (R Z404 u88 88) u104 104)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z5190 u120 120),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2241,Z5971,Z2241,Z2241⟩,⟨(R u108 Z3109 108),Z6732,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z683,Z4672,(R (R Z7821 u104 104) u118 118),Z683⟩,⟨Z1479,(R (R Z5333 u26 26) u90 90),Z1479,Z1479⟩,⟨Z2401,Z6118,Z2401,Z2401⟩,⟨(R u127 Z3255 127),Z6900,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4866 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u34 Z1822 34),(R (R (R Z5511 u26 26) u90 90) u100 100),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2623 113),Z6290,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3546,(R Z7117 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,Z7167,(R u65 Z27 65)⟩,⟨(R Z914 u90 90),(R Z4905 u76 76),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1919 u102 102),(R (R (R Z5550 u26 26) u90 90) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2671,Z6414,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z237 65),Z3863,(R Z7375 u118 118),(R u65 Z237 65)⟩,⟨Z1076,Z5072,Z1076,Z1076⟩,⟨Z2113,(R Z5825 u120 120),Z2113,Z2113⟩,⟨(R Z2989 u26 26),Z6620,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z481,Z4344,(R (R Z7685 u28 28) u118 118),Z481⟩,⟨(R Z1260 u26 26),(R (R Z5228 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2330,(R Z6022 u118 118),Z2330,Z2330⟩,⟨(R u127 Z3164 127),Z6773,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z718,Z4769,Z718,Z718⟩,⟨(R u32 Z1515 32),(R Z5381 u100 100),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2514 49),(R Z6164 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3296 127),(R Z6974 u28 28),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3686,(R Z7200 u118 118),(R u65 Z62 65)⟩,⟨Z961,(R Z4936 u76 76),Z961,Z961⟩,⟨(R u38 (R u34 Z1942 34) 38),(R (R (R Z5578 u26 26) u90 90) u120 120),(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u113 Z2744 113),(R Z6460 u28 28),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z3918 u26 26) u90 90),Z7440,(R Z295 u102 102)⟩,⟨Z1093,(R (R Z5108 u26 26) u90 90),Z1093,Z1093⟩,⟨(R u34 Z2145 34),(R Z5857 u120 120),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3018,Z6660,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z550 79),Z4440,Z7722,(R u79 Z550 79)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z5274 u100 100) u120 120),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u38 Z2357 38),(R Z6054 u28 28),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3209,(R Z6826 u28 28),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z744 79),Z4797,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u32 (R u24 Z1620 24) 32),(R Z5416 u120 120),(R u32 (R u24 Z1620 24) 32),(R u32 (R u24 Z1620 24) 32)⟩,⟨(R u113 Z2537 113),Z6212,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3432,(R Z7018 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R Z7246 u118 118),(R u65 Z127 65)⟩,⟨(R u24 Z989 24),(R Z4958 u76 76),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z2028 u104 104),(R (R Z5669 u100 100) u120 120),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2850 127),(R Z6506 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4068 u26 26) u76 76) u90 90),(R Z7612 u104 104),(R u79 Z346 79)⟩,⟨(R u24 Z1133 24),Z5167,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2189,(R Z5947 u118 118),Z2189,Z2189⟩,⟨(R Z3092 u44 44),(R Z6704 u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4588 u100 100),(R Z7796 u118 118),(R u15 Z634 15)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5315,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2381,Z6090,Z2381,Z2381⟩,⟨(R u63 Z3237 63),(R Z6866 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z4821 u26 26) u90 90),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1789 u33 33),(R Z5485 u120 120),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2576 113),Z6264,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3493,Z7065,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3814,Z7296,(R Z188 u76 76)⟩,⟨Z1023,(R Z5031 u76 76),Z1023,Z1023⟩,⟨(R u38 Z2045 38),(R (R Z5776 u100 100) u120 120),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2946 113),Z6578,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4194,(R Z7657 u28 28),(R u1 Z414 1)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z5198 u100 100),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R u108 Z2280 108),(R Z5983 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3113 108),Z6742,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z691,(R Z4710 u120 120),(R Z7829 u104 104),Z691⟩,⟨Z1483,(R (R (R Z5337 u26 26) u90 90) u120 120),Z1483,Z1483⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6134,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),Z6906,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4883,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u34 Z1830 34),(R (R Z5517 u26 26) u90 90),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2634 113),Z6306,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3560,(R Z7126 u118 118),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R Z7145 u104 104),(R u1 Z9 1)⟩,⟨(R Z885 u26 26),Z4888,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1871,(R (R Z5528 u26 26) u90 90),Z1871,Z1871⟩,⟨Z2655,Z6326,Z2655,Z2655⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3831,(R Z7332 u28 28),(R (R Z193 u76 76) u100 100)⟩,⟨Z1051,(R (R Z5051 u76 76) u120 120),Z1051,Z1051⟩,⟨Z2050,(R Z5781 u100 100),Z2050,Z2050⟩,⟨(R u113 Z2956 113),(R Z6594 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4282,(R (R Z7665 u28 28) u118 118),(R u65 Z440 65)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5209,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z5996,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3119,(R Z6752 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z704,(R (R Z4741 u76 76) u100 100),(R Z7840 u118 118),Z704⟩,⟨Z1494,Z5348,Z1494,Z1494⟩,⟨Z2454,(R Z6143 u104 104),Z2454,Z2454⟩,⟨(R u63 Z3266 63),(R Z6915 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R Z7176 u28 28),(R u65 Z32 65)⟩,⟨Z935,(R Z4917 u76 76),Z935,Z935⟩,⟨(R u38 Z1927 38),(R (R (R Z5563 u26 26) u90 90) u120 120),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6426,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R u38 Z263 38),Z3874,Z7387,(R u38 Z263 38)⟩,⟨Z1081,Z5086,Z1081,Z1081⟩,⟨Z2122,(R Z5832 u120 120),Z2122,Z2122⟩,⟨Z2997,(R Z6630 u104 104),Z2997,Z2997⟩⟩,⟨⟨Z503,(R (R Z4392 u26 26) u90 90),(R Z7703 u118 118),Z503⟩,⟨(R Z1282 u90 90),(R (R Z5233 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2343,Z6030,Z2343,Z2343⟩,⟨Z3182,(R Z6781 u28 28),Z3182,Z3182⟩⟩,⟨⟨Z723,Z4780,Z723,Z723⟩,⟨Z1536,Z5399,Z1536,Z1536⟩,⟨(R u113 Z2526 113),Z6182,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,(R Z6981 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3706,(R (R Z7231 u28 28) u104 104),(R u65 Z69 65)⟩,⟨Z969,(R (R Z4942 u76 76) u100 100),Z969,Z969⟩,⟨Z1989,(R (R Z5583 u26 26) u90 90),Z1989,Z1989⟩,⟨(R u38 Z2767 38),(R Z6470 u28 28),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z3994 u26 26) u90 90),(R Z7459 u118 118),(R u15 Z309 15)⟩,⟨Z1108,(R (R Z5114 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u108 Z2163 108),Z5865,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3049 127),(R Z6668 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4502 u120 120),(R Z7732 u118 118),(R Z562 u76 76)⟩,⟨Z1376,(R Z5295 u120 120),Z1376,Z1376⟩,⟨(R u38 Z2362 38),Z6068,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3219,Z6835,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z749 79),Z4806,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5427 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),(R Z6228 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3439,(R Z7032 u118 118),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z141,Z3764,Z7269,Z141⟩,⟨Z1005,(R (R (R Z4972 u26 26) u76 76) u90 90),Z1005,Z1005⟩,⟨(R u38 Z2034 38),(R Z5762 u100 100),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u24 Z2875 24),Z6522,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4100 u76 76),(R Z7630 u118 118),(R u24 Z372 24)⟩,⟨Z1174,Z5176,Z1174,Z1174⟩,⟨(R u108 Z2217 108),Z5960,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3099,Z6714,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z656 79),(R Z4640 u120 120),(R Z7802 u104 104),(R u79 Z656 79)⟩,⟨Z1447,(R Z5324 u120 120),Z1447,Z1447⟩,⟨Z2393,(R Z6096 u118 118),Z2393,Z2393⟩,⟨(R u127 Z3248 127),(R Z6881 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4831,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1812 u100 100),Z5502,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2597 49),Z6278,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3503,(R Z7100 u104 104),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3602,(R Z7154 u104 104),(R u65 Z20 65)⟩,⟨(R Z889 u26 26),Z4893,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1885,(R (R (R Z5543 u26 26) u90 90) u100 100),Z1885,Z1885⟩,⟨Z2664,Z6338,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z213 1),Z3849,Z7349,(R u1 Z213 1)⟩,⟨Z1063,(R (R Z5059 u26 26) u90 90),Z1063,Z1063⟩,⟨(R Z2104 u33 33),(R (R Z5786 u100 100) u120 120),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2966,Z6600,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z449 65),Z4294,(R (R (R Z7671 u28 28) u104 104) u118 118),(R u65 Z449 65)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z5216,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2312,(R Z6004 u104 104),Z2312,Z2312⟩,⟨(R u63 Z3140 63),Z6761,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z710,Z4751,Z710,Z710⟩,⟨Z1499,(R Z5360 u120 120),Z1499,Z1499⟩,⟨Z2478,Z6154,Z2478,Z2478⟩,⟨(R u63 Z3270 63),Z6931,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,Z7185,(R u1 Z38 1)⟩,⟨Z941,(R (R (R Z4923 u26 26) u76 76) u90 90),Z941,Z941⟩,⟨(R u38 Z1932 38),(R (R Z5568 u26 26) u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2700,Z6438,Z2700,Z2700⟩⟩,⟨⟨Z276,Z3879,(R Z7416 u104 104),Z276⟩,⟨Z1086,Z5098,Z1086,Z1086⟩,⟨Z2133,Z5843,Z2133,Z2133⟩,⟨Z3008,(R Z6643 u104 104),Z3008,Z3008⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4408 u26 26) u90 90),Z7711,(R (R Z509 u76 76) u90 90)⟩,⟨Z1287,Z5253,Z1287,Z1287⟩,⟨Z2348,Z6036,Z2348,Z2348⟩,⟨Z3195,(R Z6791 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4785 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5407,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2530 113),Z6198,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,(R Z7002 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,(R (R Z7236 u28 28) u118 118),(R u1 Z92 1)⟩,⟨Z974,(R Z4947 u76 76),Z974,Z974⟩,⟨Z2002,(R Z5595 u120 120),Z2002,Z2002⟩,⟨Z2806,(R Z6482 u28 28),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z331 79),Z4024,(R Z7471 u104 104),(R u79 Z331 79)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5149 u100 100),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2169,(R Z5870 u120 120),Z2169,Z2169⟩,⟨(R u127 Z3057 127),(R Z6694 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4572 u100 100),(R Z7778 u104 104),(R (R Z590 u28 28) u44 44)⟩,⟨Z1388,Z5302,Z1388,Z1388⟩,⟨(R u38 Z2366 38),(R Z6075 u104 104),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3226,Z6853,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z753 79),Z4812,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,Z5447,Z1765,Z1765⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6242,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3458,(R Z7046 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z160,Z3774,(R Z7275 u104 104),Z160⟩,⟨Z1012,(R (R Z4988 u76 76) u120 120),Z1012,Z1012⟩,⟨Z2038,(R Z5769 u100 100),Z2038,Z2038⟩,⟨Z2912,Z6530,Z2912,Z2912⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4136 u26 26) u90 90),(R (R Z7636 u28 28) u104 104),(R Z401 u104 104)⟩,⟨(R Z1180 u88 88),Z5186,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2224 108),Z5967,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3106,(R Z6724 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z660 79),(R Z4661 u120 120),(R Z7817 u118 118),(R u79 Z660 79)⟩,⟨(R Z1471 u31 31),(R (R Z5328 u26 26) u90 90),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2398 u102 102),Z6106,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3252 127),(R Z6894 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4863 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1817,(R Z5506 u120 120),Z1817,Z1817⟩,⟨(R u49 Z2610 49),Z6284,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3519,(R Z7114 u28 28),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,Z7159,(R u65 Z24 65)⟩,⟨(R Z911 u90 90),(R Z4901 u120 120),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1912,(R (R (R Z5547 u26 26) u90 90) u100 100),Z1912,Z1912⟩,⟨Z2668,Z6346,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z227 65),Z3860,Z7367,(R u65 Z227 65)⟩,⟨Z1072,Z5069,Z1072,Z1072⟩,⟨(R Z2109 u33 33),(R Z5820 u120 120),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2986,Z6615,Z2986,Z2986⟩⟩,⟨⟨Z459,Z4308,(R Z7677 u28 28),Z459⟩,⟨Z1248,(R (R Z5222 u26 26) u90 90),Z1248,Z1248⟩,⟨Z2319,Z6014,Z2319,Z2319⟩,⟨(R u127 Z3154 127),Z6768,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z715,(R Z4765 u120 120),Z715,Z715⟩,⟨(R u32 Z1504 32),(R Z5378 u100 100),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2504 u104 104),Z6159,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z6964 u104 104),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,Z7193,(R u1 Z43 1)⟩,⟨Z951,(R Z4933 u76 76),Z951,Z951⟩,⟨(R u38 (R u34 Z1937 34) 38),(R (R Z5573 u26 26) u90 90),(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨(R u113 Z2738 113),(R Z6450 u28 28),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z287,Z3883,(R Z7431 u28 28),Z287⟩,⟨(R u24 Z1090 24),(R (R Z5103 u26 26) u90 90),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u34 Z2141 34),(R Z5850 u120 120),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R Z3015 u90 90),(R Z6650 u104 104),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4416 u26 26) u90 90),(R (R Z7716 u104 104) u118 118),(R u15 Z518 15)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5271 u100 100),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u38 Z2353 38),Z6044,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3200,(R Z6820 u28 28),Z3200,Z3200⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4791,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5413,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6207 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3417,(R Z7014 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,(R Z7241 u104 104),(R u65 Z117 65)⟩,⟨(R u24 Z982 24),(R Z4951 u76 76),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z2024 u104 104),(R Z5647 u120 120),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2846 127),(R Z6490 u28 28),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4040 u120 120),(R (R Z7571 u28 28) u104 104),(R u79 Z341 79)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z5154 u100 100) u120 120),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u108 Z2178 108),Z5903,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3068,Z6700,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4580 u100 100) u120 120),(R Z7792 u118 118),(R u15 Z620 15)⟩,⟨Z1393,(R Z5311 u120 120),Z1393,Z1393⟩,⟨Z2377,Z6086,Z2377,Z2377⟩,⟨(R u63 Z3232 63),(R Z6861 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z758,(R (R Z4818 u26 26) u90 90),Z758,Z758⟩,⟨(R Z1786 u33 33),Z5453,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6250,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3488,Z7057,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z167,Z3800,(R Z7290 u118 118),Z167⟩,⟨(R Z1019 u88 88),(R (R Z5016 u76 76) u100 100),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u38 Z2042 38),(R Z5773 u100 100),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u49 Z2932 49),(R Z6574 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4168,(R Z7642 u28 28),(R (R Z405 u88 88) u104 104)⟩,⟨(R u24 Z1185 24),(R Z5191 u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u108 Z2269 108),Z5972,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3110,Z6737,Z3110,Z3110⟩⟩,⟨⟨Z688,Z4676,(R Z7822 u104 104),Z688⟩,⟨Z1480,(R (R Z5334 u26 26) u90 90),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6122 u28 28),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),Z6901,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4867 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1824,(R (R Z5513 u26 26) u90 90),Z1824,Z1824⟩,⟨(R u113 Z2624 113),Z6292,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3547,(R Z7121 u104 104),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,(R Z7168 u118 118),(R u65 Z28 65)⟩,⟨(R Z915 u90 90),(R Z4906 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1920 u102 102),(R (R Z5559 u26 26) u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2682,Z6416,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z238 65),Z3864,(R Z7377 u104 104),(R u65 Z238 65)⟩,⟨(R u24 Z1077 24),Z5073,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2115,Z5826,Z2115,Z2115⟩,⟨(R Z2990 u26 26),(R Z6622 u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4360 u120 120),(R (R Z7687 u28 28) u118 118),(R Z483 u26 26)⟩,⟨Z1273,(R (R Z5229 u26 26) u90 90),Z1273,Z1273⟩,⟨Z2338,(R Z6023 u118 118),Z2338,Z2338⟩,⟨(R u127 Z3165 127),Z6775,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z719,(R (R Z4770 u26 26) u90 90),Z719,Z719⟩,⟨(R u32 Z1516 32),Z5393,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2515 49),Z6166,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z6975 u28 28) u104 104),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3697,(R Z7225 u118 118),(R u65 Z63 65)⟩,⟨Z964,(R Z4937 u76 76),Z964,Z964⟩,⟨(R u38 (R u34 Z1943 34) 38),(R (R Z5579 u26 26) u90 90),(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R u113 Z2745 113),(R Z6462 u28 28),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z296 u102 102),(R Z3976 u76 76),Z7441,(R Z296 u102 102)⟩,⟨Z1094,(R (R Z5110 u26 26) u90 90),Z1094,Z1094⟩,⟨Z2146,(R Z5860 u120 120),Z2146,Z2146⟩,⟨(R u63 Z3024 63),Z6662,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4444,Z7727,(R u79 Z551 79)⟩,⟨Z1369,(R Z5276 u100 100),Z1369,Z1369⟩,⟨Z2358,(R Z6056 u28 28),Z2358,Z2358⟩,⟨Z3210,(R (R Z6827 u28 28) u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z745 79),Z4798,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 (R u24 Z1621 24) 32),Z5417,(R u32 (R u24 Z1621 24) 32),(R u32 (R u24 Z1621 24) 32)⟩,⟨(R u113 Z2538 113),Z6218,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3433,(R Z7019 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R Z7258 u104 104),(R u65 Z128 65)⟩,⟨Z998,(R Z4962 u76 76),Z998,Z998⟩,⟨Z2029,Z5691,Z2029,Z2029⟩,⟨(R u127 Z2852 127),(R Z6507 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z349,(R Z4072 u76 76),(R Z7614 u104 104),Z349⟩,⟨(R u24 Z1136 24),(R Z5169 u120 120),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2203,Z5951,Z2203,Z2203⟩,⟨(R (R Z3094 u28 28) u44 44),Z6706,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z645 79),Z4624,(R Z7797 u104 104),(R u79 Z645 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5317 u100 100),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2384,Z6091,Z2384,Z2384⟩,⟨(R u63 Z3239 63),(R (R Z6867 u104 104) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4822 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1791 u33 33),(R Z5491 u120 120),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z6267 u104 104),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3495,Z7067,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3823,(R Z7300 u104 104),(R (R Z189 u76 76) u100 100)⟩,⟨Z1037,(R (R Z5033 u76 76) u120 120),Z1037,Z1037⟩,⟨(R u38 Z2046 38),(R Z5777 u100 100),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2947 113),Z6580,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4242 u120 120),(R (R Z7658 u28 28) u118 118),(R u1 Z415 1)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z5204,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5984 u28 28),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u108 Z3114 108),Z6745,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z693,(R Z4724 u120 120),(R (R Z7830 u104 104) u118 118),Z693⟩,⟨Z1490,(R (R Z5338 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6138,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),Z6908,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4884,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u34 Z1831 34),(R (R (R Z5518 u26 26) u90 90) u120 120),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2635 113),Z6308,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3561,Z7127,Z3561,Z3561⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34831 ok34831)
