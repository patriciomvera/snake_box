import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s32479 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9663963152) (lf 90117) (lf 90117)) (node (lf 12349415590) (lf 12483035194) (lf 12349415590) (lf 12349415590)) (node (lf 50033618231379) (lf 990907373118521426) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147507) (lf 111057922768932) (lf 8121147507) (lf 8121147507))) (node (node (lf 1138699) (lf 9297933711458680799248) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 990866691188293640) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564376788) (lf 846751500763267080) (lf 14564376788) (lf 14564376788)) (node (lf 141304224719037) (lf 882806686598234160) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1237015) (lf 6346436651858344083484) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 6980100132) (lf 3825655833) (lf 3825655833)) (node (lf 106994141370981130044981282) (lf 108856349065228) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 909824988243640370) (lf 3375377) (lf 3375377))) (node (node (lf 1826971) (lf 136350717116456) (lf 1826971) (lf 1826971)) (node (lf 614467) (lf 1099000916571226162) (lf 614467) (lf 614467)) (node (lf 110016824881924623630630956) (lf 882796790993436708) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3457359) (lf 118759873118268) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597579) (lf 13087604776) (lf 1597579) (lf 1597579)) (node (lf 102816082649227) (lf 136353669906516) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056162730178) (lf 120959097733212) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528306077753) (lf 6936741474914936373286) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9887652990688889487364) (lf 981863890047156240) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959873587) (lf 107758515421196) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029675210) (lf 7231952413996934955016) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 909407) (lf 945863679390810160) (lf 909407) (lf 909407))) (node (node (lf 1269787) (lf 8043600157037493141532) (lf 1269787) (lf 1269787)) (node (lf 94902964506261946789871642) (lf 1004423674323501094) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876069) (lf 97859890708492) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 7453331383668640809016) (lf 3260709) (lf 3260709))) (node (node (lf 303139) (lf 100067101294636) (lf 303139) (lf 303139)) (node (lf 98531217821735768159698950) (lf 122610043551804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943791) (lf 103358119936036) (lf 16040943791) (lf 16040943791)) (node (lf 3375457) (lf 9002956971651933814852) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2617319431) (lf 1135014320024813612) (lf 2617319431) (lf 2617319431)) (node (lf 33538124898317) (lf 9298113889528636407886) (lf 33538124898317) (lf 33538124898317)) (node (lf 121510599237843) (lf 846751500762972168) (lf 121510599237843) (lf 121510599237843)) (node (lf 1121531563521802424) (lf 118758396723238) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11745222791) (lf 1080956277062172696) (lf 11745222791) (lf 11745222791)) (node (lf 7852154917) (lf 7248535564) (lf 7852154917) (lf 7852154917)) (node (lf 12839492374438441861204) (lf 972885280778911752) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1827007) (lf 990907372917112880) (lf 1827007) (lf 1827007))) (node (node (lf 8043618171440365453450) (lf 9298113862040845713436) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 105014769844266) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6912794663) (lf 945857082320945164) (lf 6912794663) (lf 6912794663)) (node (lf 3211569) (lf 891813888537444408) (lf 3211569) (lf 3211569))) (node (node (lf 127005875314855) (lf 9150548925446248644652) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175328519692063694914) (lf 107764958167108) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7852679219) (lf 97863514603556) (lf 7852679219) (lf 7852679219)) (node (lf 3178861) (lf 990900776652734534) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13745036271621) (lf 16107724912) (lf 13745036271621) (lf 13745036271621)) (node (lf 12617883818) (lf 1135039055815114848) (lf 12617883818) (lf 12617883818)) (node (lf 12618104422856248573974) (lf 74773770305544) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846119099) (lf 7305793452179133595690) (lf 16846119099) (lf 16846119099))) (node (node (lf 679955) (lf 13825064984) (lf 679955) (lf 679955)) (node (lf 93696104730989123407855638) (lf 107758515421220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 118756383457288) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 972878686527619122) (lf 3219847) (lf 3219847))) (node (node (lf 270351) (lf 774711501327269928) (lf 270351) (lf 270351)) (node (lf 139100905906333) (lf 134148203995184) (lf 139100905906333) (lf 139100905906333)) (node (lf 7584161833) (lf 990900775847247884) (lf 7584161833) (lf 7584161833)) (node (lf 3260741) (lf 990893080339775544) (lf 3260741) (lf 3260741))) (node (node (lf 31338833174537) (lf 136351119769646) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 1099000917913403462) (lf 1695823) (lf 1695823)) (node (lf 8389566549) (lf 990895278289027108) (lf 8389566549) (lf 8389566549)) (node (lf 3424633) (lf 115455969525842) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212852920344) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12349415560) (lf 954865382027067450) (lf 12349415560) (lf 12349415560)) (node (lf 63228026183699) (lf 120960776134748) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986667575) (lf 115455700910116) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033517067) (lf 100065222246416) (lf 5033517067) (lf 5033517067)) (node (lf 62125695688749) (lf 1098953083654496264) (lf 62125695688749) (lf 62125695688749)) (node (lf 16644776148) (lf 945830694041813000) (lf 16644776148) (lf 16644776148)) (node (lf 1153060609606975676) (lf 990893079265738800) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 5838675991) (lf 9150341751067296202780) (lf 5838675991) (lf 5838675991)) (node (lf 3825541145) (lf 14966161444) (lf 3825541145) (lf 3825541145)) (node (lf 1876163) (lf 7248052236) (lf 1876163) (lf 1876163)) (node (lf 3326229) (lf 945853785531105330) (lf 3326229) (lf 3326229))) (node (node (lf 1564815) (lf 8855401018067335692328) (lf 1564815) (lf 1564815)) (node (lf 1663171) (lf 891817741928415288) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314358828) (lf 91266444738596) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3227987) (lf 103361341620284) (lf 3227987) (lf 3227987)))) (node (node (node (lf 872488965) (lf 878301994438541356) (lf 872488965) (lf 872488965)) (node (lf 8633913991695816810658) (lf 136353804124246) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8929206034056095482002) (lf 1099000919389798492) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259417144) (lf 990883183661023270) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1171471) (lf 981870486713761816) (lf 1171471) (lf 1171471)) (node (lf 1089973376620322978) (lf 111063492804620) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956382669815962) (lf 8117396129536604045320) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 107759387836464) (lf 2105583) (lf 2105583))) (node (node (lf 3959644179) (lf 116558702215196) (lf 3959644179) (lf 3959644179)) (node (lf 103916399648939) (lf 1099000915765919782) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047258149) (lf 108856349163532) (lf 7047258149) (lf 7047258149)) (node (lf 3211559) (lf 9002857885863061717048) (lf 3211559) (lf 3211559))) (node (node (lf 1368227) (lf 113261241024556) (lf 1368227) (lf 1368227)) (node (lf 1035941177349128326) (lf 891820491177246788) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8855513644349823500462) (lf 115454224236580) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490145) (lf 1098997069488488516) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10134560903) (lf 13087653934) (lf 10134560903) (lf 10134560903)) (node (lf 26941055082509) (lf 9298239990318203011150) (lf 26941055082509) (lf 26941055082509)) (node (lf 134704470319301) (lf 990866690986311688) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389615707) (lf 846770192460939306) (lf 8389615707) (lf 8389615707))) (node (node (lf 1187857) (lf 819749693805658136) (lf 1187857) (lf 1187857)) (node (lf 7852236857) (lf 105014500835364) (lf 7852236857) (lf 7852236857)) (node (lf 14832853205) (lf 9002893888271801679880) (lf 14832853205) (lf 14832853205)) (node (lf 8658067569) (lf 14496366640) (lf 8658067569) (lf 8658067569))) (node (node (lf 6241361933) (lf 981870487116922908) (lf 6241361933) (lf 6241361933)) (node (lf 4094124061) (lf 107758515421232) (lf 4094124061) (lf 4094124061)) (node (lf 16577781927) (lf 1098979471933243404) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 909828286778523704) (lf 3359031) (lf 3359031))) (node (node (lf 8486322024707362447522) (lf 1116987273641721900) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14698537163) (lf 107759388057668) (lf 14698537163) (lf 14698537163)) (node (lf 16443662547) (lf 882806686598234148) (lf 16443662547) (lf 16443662547)) (node (lf 3342701) (lf 1098987168515063878) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1677860873) (lf 702640708586242064) (lf 1677860873) (lf 1677860873)) (node (lf 26941189349415) (lf 1004393985495842824) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804250415303) (lf 6789149491433807593480) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329366077) (lf 118758665191466) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013756563) (lf 786456) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669491) (lf 122608834625572) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827031) (lf 990866692060708872) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 7231970451485188653106) (lf 3285391) (lf 3285391))) (node (node (lf 778267) (lf 95668786282536) (lf 778267) (lf 778267)) (node (lf 1135011022429847708) (lf 1004406082942500914) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7315742795) (lf 1098993765584617484) (lf 7315742795) (lf 7315742795)) (node (lf 3293511) (lf 1098979471933669432) (lf 3293511) (lf 3293511))) (node (node (lf 26940786647049) (lf 954858784957300782) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 122610043666506) (lf 16040714443) (lf 16040714443)) (node (lf 139104664576213) (lf 891820483057057828) (lf 139104664576213) (lf 139104664576213)) (node (lf 3219847) (lf 120960775454812) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 1335320) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 13825212494) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020455122562727954) (lf 14496399455) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 14496399396) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624369291) (lf 117657408552976) (lf 13624369291) (lf 13624369291)) (node (lf 26941055115281) (lf 14965571596) (lf 26941055115281) (lf 26941055115281)) (node (lf 50033349713947) (lf 74774038839304) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056891) (lf 882808885621522480) (lf 1056891) (lf 1056891))) (node (node (lf 14429642899) (lf 8043555121041219354652) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297257) (lf 1004400584578973734) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892547) (lf 91266713174028) (lf 1892547) (lf 1892547)) (node (lf 3522841) (lf 1098997068280528946) (lf 3522841) (lf 3522841))) (node (node (lf 2214830105) (lf 1134999473396383784) (lf 2214830105) (lf 2214830105)) (node (lf 11953940565910645915652) (lf 122610043519032) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584211023) (lf 828755793682972708) (lf 7584211023) (lf 7584211023)) (node (lf 3473751) (lf 891820485607211076) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2483134469) (lf 13087637548) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 138553095848026) (lf 1417261) (lf 1417261)) (node (lf 6241820755) (lf 134148204068959) (lf 6241820755) (lf 6241820755)) (node (lf 136905775325369) (lf 9002812839971183280166) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5301739535) (lf 819747494782369816) (lf 5301739535) (lf 5301739535)) (node (lf 4094107699) (lf 14496292876) (lf 4094107699) (lf 4094107699)) (node (lf 53332555816989) (lf 7231970428395444469768) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 990900775847247920) (lf 2056431) (lf 2056431))) (node (node (lf 10537361547) (lf 131951865233436) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393259) (lf 882810541734133802) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852564549) (lf 6979715084) (lf 7852564549) (lf 7852564549)) (node (lf 3424553) (lf 972885284000137272) (lf 3424553) (lf 3424553))) (node (node (lf 88255274378863047984037892) (lf 11543511084) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294601) (lf 909834883244310596) (lf 4765294601) (lf 4765294601)) (node (lf 13577380161132323242088) (lf 7248150564) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3228003) (lf 1098986069003403332) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13355835527) (lf 13826023502) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416781) (lf 1080980466318442580) (lf 59926672416781) (lf 59926672416781)) (node (lf 134705007206597) (lf 765686706262540296) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980599027) (lf 93465468076074) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035244958226898321416) (lf 963864884028997656) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 499749) (lf 12818186276) (lf 499749) (lf 499749)) (node (lf 14832853149) (lf 9002902895471056437256) (lf 14832853149) (lf 14832853149)) (node (lf 8657969249) (lf 120953527566384) (lf 8657969249) (lf 8657969249))) (node (node (lf 121508719730843) (lf 1080949679992864796) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860061) (lf 14497079344) (lf 68723570860061) (lf 68723570860061)) (node (lf 8121032807) (lf 891820483057057804) (lf 8121032807) (lf 8121032807)) (node (lf 3359035) (lf 945857083797553208) (lf 3359035) (lf 3359035))) (node (node (lf 1384489) (lf 100067235512366) (lf 1384489) (lf 1384489)) (node (lf 14698504331) (lf 909835989198389318) (lf 14698504331) (lf 14698504331)) (node (lf 16846315731) (lf 118759604289572) (lf 16846315731) (lf 16846315731)) (node (lf 3441009) (lf 111057923014730) (lf 3441009) (lf 3441009)))) (node (node (node (lf 92918464454791) (lf 1134986279256260624) (lf 92918464454791) (lf 92918464454791)) (node (lf 91277957943849737030778894) (lf 882780300131205128) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 118211661586583) (lf 9002758780282980319240) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658419772) (lf 882803388063301680) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 204819) (lf 1080977167783411736) (lf 204819) (lf 204819)) (node (lf 135801968418983) (lf 122609640030244) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695200) (lf 1098953083654602760) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3350935) (lf 7305793456577180106802) (lf 3350935) (lf 3350935))) (node (node (lf 1319067) (lf 9150404808059149271080) (lf 1319067) (lf 1319067)) (node (lf 516151) (lf 891817741525762098) (lf 516151) (lf 516151)) (node (lf 16040943787) (lf 134154915053580) (lf 16040943787) (lf 16040943787)) (node (lf 3162443) (lf 882808888305942588) (lf 3162443) (lf 3162443))) (node (node (lf 57727112224777) (lf 117659958689846) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532717255) (lf 111063493050442) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104664461525) (lf 107759387836452) (lf 139104664461525) (lf 139104664461525)) (node (lf 3473789) (lf 134154915053676) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (node (lf 129204361732267) (lf 117661971955796) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605361361107) (lf 134155385634932) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781943) (lf 1098999263142838308) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944059559941) (lf 136349106503696) (lf 15944059559941) (lf 15944059559941)) (node (lf 11215841098488869093392) (lf 6375735308) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 138003542139091) (lf 972875385174114312) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007735) (lf 103361341259824) (lf 1007735) (lf 1007735))) (node (node (lf 963870385950048390) (lf 9297933718055750565916) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136351858475176) (lf 1004411579695415334) (lf 136351858475176) (lf 136351858475176)) (node (lf 1925283) (lf 891806189405683724) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 1098976173398753330) (lf 3522847) (lf 3522847))) (node (node (lf 6509830169) (lf 95669054717996) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 1004410481660166204) (lf 1630279) (lf 1630279)) (node (lf 16175194343) (lf 93465468026916) (lf 16175194343) (lf 16175194343)) (node (lf 3244381) (lf 972892981386952772) (lf 3244381) (lf 3244381)))) (node (node (node (lf 4630814725) (lf 963877534184423468) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416811) (lf 136355548954736) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327672045637) (lf 74769206706184) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956054201) (lf 972885282792177702) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11745239183) (lf 954855485616750616) (lf 11745239183) (lf 11745239183)) (node (lf 4094058533) (lf 12818645004) (lf 4094058533) (lf 4094058533)) (node (lf 68725987057749) (lf 8117414143935113560072) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023647) (lf 118760812396592) (lf 2023647) (lf 2023647))) (node (node (lf 14698111123) (lf 927827291588378652) (lf 14698111123) (lf 14698111123)) (node (lf 138001260044443) (lf 118760074985514) (lf 138001260044443) (lf 138001260044443)) (node (lf 16376438980) (lf 97863783038988) (lf 16376438980) (lf 16376438980)) (node (lf 3326251) (lf 9002893914660080746552) (lf 3326251) (lf 3326251))) (node (node (lf 100617059377319) (lf 927836087681400876) (lf 100617059377319) (lf 100617059377319)) (node (lf 180326886850568) (lf 118760409915460) (lf 180326886850568) (lf 180326886850568)) (node (lf 13577380161132188991536) (lf 882803388063301668) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3178857) (lf 972892981521170502) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1122313) (lf 14630469699) (lf 1122313) (lf 1122313)) (node (lf 59927477723149) (lf 9298239994716249522262) (lf 59927477723149) (lf 59927477723149)) (node (lf 1098999269653364932) (lf 846751500763168776) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846315739) (lf 7453313361573549899818) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956873) (lf 12214255640) (lf 9731956873) (lf 9731956873)) (node (lf 1499191) (lf 122607894986788) (lf 1499191) (lf 1499191)) (node (lf 139103053717661) (lf 972892977360420872) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304157634800) (lf 134148204101680) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 990895282853224602) (lf 6715389554328785485864) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570745373) (lf 14966128688) (lf 68723570745373) (lf 68723570745373)) (node (lf 8121032805) (lf 107759119400972) (lf 8121032805) (lf 8121032805)) (node (lf 3350935) (lf 118759604682808) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241189) (lf 117659421818926) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663173) (lf 1004423676470984774) (lf 1663173) (lf 1663173)) (node (lf 2007157) (lf 1098979471933243428) (lf 2007157) (lf 2007157)) (node (lf 3539313) (lf 118761349513298) (lf 3539313) (lf 3539313)))) (node (node (node (lf 756683911430455428) (lf 756683908678221840) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384938639) (lf 909832137216704520) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061472918) (lf 765686710423339016) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067245789) (lf 97863514603568) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 204805) (lf 119853210615832) (lf 204805) (lf 204805)) (node (lf 9076653869361651826838) (lf 120959097602084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876645) (lf 97859890610188) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 972886383109128242) (lf 3244301) (lf 3244301))) (node (node (lf 1826977) (lf 117659019165736) (lf 1826977) (lf 1826977)) (node (lf 1564847) (lf 122610043469874) (lf 1564847) (lf 1564847)) (node (lf 1126030764498567338) (lf 134148204101644) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3342667) (lf 891816087292264508) (lf 3342667) (lf 3342667))) (node (node (lf 57728185999369) (lf 138550679928886) (lf 57728185999369) (lf 57728185999369)) (node (lf 16174932113) (lf 111057922941002) (lf 16174932113) (lf 16174932113)) (node (lf 1117027414004498644) (lf 108858899480612) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 3473791) (lf 134148204101736) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 90119) (lf 10939924496) (lf 90119) (lf 90119)) (node (lf 11342758024) (lf 131953878499386) (lf 11342758024) (lf 11342758024)) (node (lf 47834460741651) (lf 1004423677276291154) (lf 47834460741651) (lf 47834460741651)) (node (lf 8121147495) (lf 1098989367538040868) (lf 8121147495) (lf 8121147495))) (node (node (lf 2885787659) (lf 95667175669776) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 1004423672310235144) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136354006221012) (lf 882780298319101960) (lf 136354006221012) (lf 136354006221012)) (node (lf 141304224522429) (lf 891813885987192880) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1677910035) (lf 92369446043676) (lf 1677910035) (lf 1677910035)) (node (lf 8120639543) (lf 14966128676) (lf 8120639543) (lf 8120639543)) (node (lf 1892581) (lf 14495809548) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 909824988512075826) (lf 3457297) (lf 3457297))) (node (node (lf 1237135) (lf 138549740404776) (lf 1237135) (lf 1237135)) (node (lf 680003) (lf 1004406083345154104) (lf 680003) (lf 680003)) (node (lf 13429734148749317144620) (lf 909818389160312868) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3490127) (lf 1098997068951617596) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1335443) (lf 783720904101576748) (lf 1335443) (lf 1335443)) (node (lf 129205167055019) (lf 138552693194836) (lf 129205167055019) (lf 129205167055019)) (node (lf 8043744303020015894674) (lf 120953527591004) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710259515496) (lf 828753594659766310) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9887652997286160605194) (lf 756690501989793816) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 102816619585683) (lf 122608700391436) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191345281055680184474) (lf 7305739390291907379208) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138689183988937637950) (lf 118760409694256) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946378259) (lf 8855256896282189807644) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550665754) (lf 122606687453222) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315726437) (lf 101158828245004) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 972880885953560632) (lf 3309861) (lf 3309861))) (node (node (lf 319523) (lf 819749696624312364) (lf 319523) (lf 319523)) (node (lf 127008023109831) (lf 103361341546556) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911055) (lf 107756703318052) (lf 16040911055) (lf 16040911055)) (node (lf 3408225) (lf 990910678431400004) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4764803079) (lf 11677319203) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723179) (lf 963883576398102606) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311307530437) (lf 882780298318807048) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153058410315055288) (lf 91266713714726) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 13892706439) (lf 1116985074618007576) (lf 13892706439) (lf 13892706439)) (node (lf 958515) (lf 14966161420) (lf 958515) (lf 958515)) (node (lf 12839366271999406669852) (lf 8117450172732132589576) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445859000902036996286) (lf 115455969345584) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286173) (lf 8043744272225569259548) (lf 1286173) (lf 1286173)) (node (lf 9224227823600260169882) (lf 1098971775352168490) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911047) (lf 118759604289548) (lf 16040911047) (lf 16040911047)) (node (lf 3244337) (lf 7748542339243313807416) (lf 3244337) (lf 3244337))) (node (node (lf 100617059360903) (lf 9298122878036193493036) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175256455500754599946) (lf 107759119622212) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7718199347) (lf 97863783039012) (lf 7718199347) (lf 7718199347)) (node (lf 3244397) (lf 990900776921169990) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1140924421) (lf 16644595832) (lf 1140924421) (lf 1140924421)) (node (lf 12617883818) (lf 74773166129160) (lf 12617883818) (lf 12617883818)) (node (lf 119311441748167) (lf 74774038741000) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298289549712696230074) (lf 882798992432857130) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570453523) (lf 14227767320) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 122608700391460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 118756383490056) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 828760194950823986) (lf 3227907) (lf 3227907))) (node (node (lf 778273) (lf 8855211866882985787432) (lf 778273) (lf 778273)) (node (lf 103916332482716) (lf 134155384815664) (lf 103916332482716) (lf 103916332482716)) (node (lf 8121032745) (lf 108858631045132) (lf 8121032745) (lf 8121032745)) (node (lf 3293509) (lf 9003002001051137835064) (lf 3293509) (lf 3293509))) (node (node (lf 57728185999399) (lf 138550143057966) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322920488879339945998) (lf 945866978798223434) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 112434676557187077582389332) (lf 103361072824356) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3449251) (lf 1098993765584797778) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 94568939094040) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 116562057658446) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 122610312216668) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130803) (lf 1098993765584617508) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476787339) (lf 102264245534736) (lf 11476787339) (lf 11476787339)) (node (lf 26941189333009) (lf 1099000913752653832) (lf 26941189333009) (lf 26941189333009)) (node (lf 1794139) (lf 118756382998536) (lf 1794139) (lf 1794139)) (node (lf 1153060609606779068) (lf 101162049536048) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 5838659603) (lf 9297915703657241051164) (lf 5838659603) (lf 5838659603)) (node (lf 8120639529) (lf 134148203995172) (lf 8120639529) (lf 8120639529)) (node (lf 1876131) (lf 134148203511820) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 990910677223440434) (lf 3375385) (lf 3375385))) (node (node (lf 1826959) (lf 9150566937645734903848) (lf 1826959) (lf 1826959)) (node (lf 1728707) (lf 1004411580903374904) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 91266713174052) (lf 1957999) (lf 1957999)) (node (lf 3277139) (lf 1098981670956924988) (lf 3277139) (lf 3277139)))) (node (node (node (lf 73733) (lf 11543085091) (lf 73733) (lf 73733)) (node (lf 8633859947400709554314) (lf 138552827412566) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1744981) (lf 12818677864) (lf 1744981) (lf 1744981)) (node (lf 13872528070710125199416) (lf 91266444820518) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1140973579) (lf 85768349646872) (lf 1140973579) (lf 1140973579)) (node (lf 1089971177395601554) (lf 111057050353676) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810525) (lf 828737105206640648) (lf 1810525) (lf 1810525)) (node (lf 2105567) (lf 1098986069003108400) (lf 2105567) (lf 2105567))) (node (node (lf 3959644171) (lf 117658213859356) (lf 3959644171) (lf 3959644171)) (node (lf 103916399648923) (lf 105014769352746) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852630117) (lf 111055640854540) (lf 7852630117) (lf 7852630117)) (node (lf 3227943) (lf 7305793459875714990136) (lf 3227943) (lf 3227943))) (node (node (lf 1400995) (lf 116559775957036) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 891820484734795844) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1974385) (lf 14495907876) (lf 1974385) (lf 1974385)) (node (lf 3514795) (lf 990899677141106756) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 13087719478) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416805) (lf 963886874932985940) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510599237829) (lf 74773770108936) (lf 121510599237829) (lf 121510599237829)) (node (lf 8389615675) (lf 882798990016774186) (lf 8389615675) (lf 8389615675))) (node (node (lf 26939175854093) (lf 11543085080) (lf 26939175854093) (lf 26939175854093)) (node (lf 466981) (lf 122606686879780) (lf 466981) (lf 466981)) (node (lf 139103053766869) (lf 972886380290555912) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067553) (lf 14496399408) (lf 8658067553) (lf 8658067553))) (node (node (lf 6241624093) (lf 8855419025868775440412) (lf 6241624093) (lf 6241624093)) (node (lf 8389107771) (lf 122608700391472) (lf 8389107771) (lf 8389107771)) (node (lf 15503777959) (lf 118759872757772) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 909828287046959160) (lf 3424567) (lf 3424567))) (node (node (lf 8486285992611741450374) (lf 1135001672419639340) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15772278987) (lf 122608700719172) (lf 15772278987) (lf 15772278987)) (node (lf 16443662515) (lf 891813885987192868) (lf 16443662515) (lf 16443662515)) (node (lf 3285391) (lf 118760812642378) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2751602697) (lf 756683904919994384) (lf 2751602697) (lf 2751602697)) (node (lf 91276186993368266130636814) (lf 105012487651336) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311441649815) (lf 7748380183268449107976) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329235005) (lf 93465736970282) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161240211) (lf 16107044888) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 111063492804644) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 9003001974662858768392) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 972880885550907442) (lf 3293443) (lf 3293443))) (node (node (lf 188431) (lf 8855220874082240544808) (lf 188431) (lf 188431)) (node (lf 1135011022429847708) (lf 882810542271004722) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7315742763) (lf 120960775323660) (lf 7315742763) (lf 7315742763)) (node (lf 3424585) (lf 7305793462074738245692) (lf 3424585) (lf 3424585))) (node (node (lf 57727649128485) (lf 102266795671606) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893197967) (lf 990902981514461258) (lf 13893197967) (lf 13893197967)) (node (lf 139104933028069) (lf 945863679390810148) (lf 139104933028069) (lf 139104933028069)) (node (lf 3375485) (lf 1098999269853921372) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1597573) (lf 548888) (lf 1597573) (lf 1597573)) (node (lf 90068884532266470469812234) (lf 131955220676686) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410953392339) (lf 14967046252) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880279) (lf 134154915053604) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624500363) (lf 119856431841296) (lf 13624500363) (lf 13624500363)) (node (lf 62125695672361) (lf 122606686879756) (lf 62125695672361) (lf 62125695672361)) (node (lf 104576584825608357357961290) (lf 1098953083654111240) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056887) (lf 118759872757808) (lf 1056887) (lf 1056887))) (node (node (lf 12282159239) (lf 774704904257503260) (lf 12282159239) (lf 12282159239)) (node (lf 12416630952) (lf 1004403883113906214) (lf 12416630952) (lf 12416630952)) (node (lf 1892515) (lf 93461709930508) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 990889781536456754) (lf 3391773) (lf 3391773))) (node (node (lf 2214830097) (lf 9150666016837537234984) (lf 2214830097) (lf 2214830097)) (node (lf 15369674949) (lf 105015709335608) (lf 15369674949) (lf 15369674949)) (node (lf 7584210991) (lf 846770192460890148) (lf 7584210991) (lf 7584210991)) (node (lf 3359067) (lf 9002902928456405270596) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630618117) (lf 927836092177694764) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 16107044960) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327135158341) (lf 134155384815720) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956283609) (lf 972878685722312742) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5301985295) (lf 837761893560287256) (lf 5301985295) (lf 5301985295)) (node (lf 3825623077) (lf 14967046156) (lf 3825623077) (lf 3825623077)) (node (lf 68725718605909) (lf 7305757404690416893960) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056415) (lf 108858631045168) (lf 2056415) (lf 2056415))) (node (node (lf 12550643867) (lf 136349911810076) (lf 12550643867) (lf 12550643867)) (node (lf 102816351084699) (lf 882798991828877354) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564517) (lf 7248150540) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 8117450199120411656248) (lf 3162411) (lf 3162411))) (node (node (lf 1368103) (lf 131952938975276) (lf 1368103) (lf 1368103)) (node (lf 7047012361) (lf 1004413780731969604) (lf 7047012361) (lf 7047012361)) (node (lf 13577312605488510992432) (lf 134148203610148) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3260771) (lf 1098986069003436100) (lf 3260771) (lf 3260771)))) (node (node (node (lf 11208417415) (lf 14228676692) (lf 11208417415) (lf 11208417415)) (node (lf 33538124849165) (lf 1135023662652194900) (lf 33538124849165) (lf 33538124849165)) (node (lf 990910679573217476) (lf 74770012209160) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16980599019) (lf 93465736511530) (lf 16980599019) (lf 16980599019))) (node (node (lf 10035244966473436872716) (lf 94564442800152) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 7852236837) (lf 14965669924) (lf 7852236837) (lf 7852236837)) (node (lf 139103053766813) (lf 972888579313844232) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050873) (lf 1098999263142838320) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719763613) (lf 1116978477548699676) (lf 121508719763613) (lf 121508719763613)) (node (lf 4094009373) (lf 120959097602096) (lf 4094009373) (lf 4094009373)) (node (lf 7047274537) (lf 945863679390810124) (lf 7047274537) (lf 7047274537)) (node (lf 3391803) (lf 945857084065988664) (lf 3391803) (lf 3391803))) (node (node (lf 26940786663461) (lf 102266258800686) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772246155) (lf 909835982755938374) (lf 15772246155) (lf 15772246155)) (node (lf 16846315699) (lf 990893079265738788) (lf 16846315699) (lf 16846315699)) (node (lf 3457393) (lf 1098989367538286666) (lf 3457393) (lf 3457393)))) (node (node (node (lf 92918464454789) (lf 85771570872336) (lf 92918464454789) (lf 92918464454789)) (node (lf 96218744414351) (lf 1004410478170505224) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061571270) (lf 765686706665242632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658288700) (lf 891810587452260400) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 237587) (lf 1135020364117164056) (lf 237587) (lf 237587)) (node (lf 7010591510958326464662) (lf 14497079332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695200) (lf 91262015537164) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3211529) (lf 972885283597484082) (lf 3211529) (lf 3211529))) (node (node (lf 1319063) (lf 102265856147496) (lf 1319063) (lf 1319063)) (node (lf 516143) (lf 1004411580500721714) (lf 516143) (lf 516143)) (node (lf 16846250187) (lf 120953259130892) (lf 16846250187) (lf 16846250187)) (node (lf 3244363) (lf 9002893916859104002108) (lf 3244363) (lf 3244363))) (node (node (lf 31339370061833) (lf 12214599734) (lf 31339370061833) (lf 31339370061833)) (node (lf 8781650092016033906830) (lf 111057654505546) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298276040563618513108) (lf 1098986069003108388) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3506557) (lf 120953527664732) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597575) (lf 11274616867) (lf 1597575) (lf 1597575)) (node (lf 102815948431499) (lf 119860995244116) (lf 102815948431499) (lf 102815948431499)) (node (lf 133604958691475) (lf 120959097700444) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577650871) (lf 7248609316) (lf 16577650871) (lf 16577650871))) (node (node (lf 24740957921293) (lf 138548129792016) (lf 24740957921293) (lf 24740957921293)) (node (lf 11216124826914795126824) (lf 105015306240012) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 121510733439131) (lf 801715507442368520) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007727) (lf 1098981670956531760) (lf 1007727) (lf 1007727))) (node (node (lf 3825410071) (lf 95667980976156) (lf 3825410071) (lf 3825410071)) (node (lf 16644513960) (lf 1004413778718703654) (lf 16644513960) (lf 16644513960)) (node (lf 1990851) (lf 118758664650764) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 1098976173398786098) (lf 3178789) (lf 3178789))) (node (node (lf 6509830161) (lf 783720899605282860) (lf 6509830161) (lf 6509830161)) (node (lf 5839118407) (lf 909830485197799484) (lf 5839118407) (lf 5839118407)) (node (lf 16175194319) (lf 93465736462372) (lf 16175194319) (lf 16175194319)) (node (lf 3277149) (lf 8117513256112264724548) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13221568645) (lf 94568939520044) (lf 13221568645) (lf 13221568645)) (node (lf 33538124898341) (lf 138554572243056) (lf 33538124898341) (lf 33538124898341)) (node (lf 6241820741) (lf 765686706262343688) (lf 6241820741) (lf 6241820741)) (node (lf 1153058410315284696) (lf 882796793409601574) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 13892722831) (lf 963862685005709336) (lf 13892722831) (lf 13892722831)) (node (lf 499763) (lf 6980100108) (lf 499763) (lf 499763)) (node (lf 53332555767837) (lf 846751503716155400) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023615) (lf 111057654333488) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 8855364982673246896156) (lf 12550627467) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 1004423674591936554) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892455) (lf 1098976173398310924) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 972886383511781432) (lf 3359023) (lf 3359023))) (node (node (lf 96218610196615) (lf 9150512896649229615148) (lf 96218610196615) (lf 96218610196615)) (node (lf 180326886834184) (lf 122610043617348) (lf 180326886834184) (lf 180326886834184)) (node (lf 17181843694) (lf 891810587452260388) (lf 17181843694) (lf 17181843694)) (node (lf 3211625) (lf 990910678565617734) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13745036271623) (lf 14631329882) (lf 13745036271623) (lf 13745036271623)) (node (lf 12617883818) (lf 1080983764853325914) (lf 12617883818) (lf 12617883818)) (node (lf 1098999269854716100) (lf 882780298319003656) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 16846315707) (lf 972878685990748202) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805715081) (lf 1080963973643681816) (lf 10805715081) (lf 10805715081)) (node (lf 31339772796967) (lf 105015977410596) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353181) (lf 8117513223126915891208) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 6936804531906789441586) (lf 3162371) (lf 3162371))) (node (node (lf 120958896808090) (lf 94569274638376) (lf 120958896808090) (lf 120958896808090)) (node (lf 103916399599773) (lf 12818677808) (lf 103916399599773) (lf 103916399599773)) (node (lf 7047258153) (lf 107759387836428) (lf 7047258153) (lf 7047258153)) (node (lf 3547567) (lf 118759604715576) (lf 3547567) (lf 3547567))) (node (node (lf 31339370061863) (lf 119858445107246) (lf 31339370061863) (lf 31339370061863)) (node (lf 1810635) (lf 108864469794886) (lf 1810635) (lf 1810635)) (node (lf 68727597867093) (lf 882808885621522468) (lf 68727597867093) (lf 68727597867093)) (node (lf 3277173) (lf 118761349546066) (lf 3277173) (lf 3277173)))) (node (node (node (lf 92368171745412) (lf 8855193839290336739344) (lf 92368171745412) (lf 92368171745412)) (node (lf 855780147877691534) (lf 909801897895477256) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798001593970114710) (lf 765686710691774472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245757) (lf 97863783039024) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 696345) (lf 1135026961187029016) (lf 696345) (lf 696345)) (node (lf 9076653868811560468630) (lf 120952655151140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 827427) (lf 101158828146700) (lf 827427) (lf 827427)) (node (lf 3260685) (lf 891810589734125618) (lf 3260685) (lf 3260685))) (node (node (lf 1269911) (lf 119858042454056) (lf 1269911) (lf 1269911)) (node (lf 1597507) (lf 1004423675128807474) (lf 1597507) (lf 1597507)) (node (lf 68727060930661) (lf 91262686642212) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359055) (lf 891816087560699964) (lf 3359055) (lf 3359055))) (node (node (lf 89464347826477860678565896) (lf 9150666024534118629430) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1974417) (lf 1098989372571549770) (lf 1974417) (lf 1974417)) (node (lf 1135041812513980628) (lf 1098987168514752548) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 3506559))))) (node (node (node (node (node (lf 155659) (lf 9664225296) (lf 155659) (lf 155659)) (node (lf 101166412513416) (lf 136351925076026) (lf 101166412513416) (lf 101166412513416)) (node (lf 63228026200147) (lf 115455969452114) (lf 63228026200147) (lf 63228026200147)) (node (lf 8121147479) (lf 118761349333028) (lf 8121147479) (lf 8121147479))) (node (node (lf 5033271307) (lf 7895990169053459496976) (lf 5033271307) (lf 5033271307)) (node (lf 26941189365801) (lf 105012488110088) (lf 26941189365801) (lf 26941189365801)) (node (lf 136354006221012) (lf 891787497708060680) (lf 136354006221012) (lf 136354006221012)) (node (lf 139104664395965) (lf 945857082320945200) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1677910023) (lf 7822176177757792567324) (lf 1677910023) (lf 1677910023)) (node (lf 31339772715033) (lf 12818677796) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925349) (lf 120952453365772) (lf 1925349) (lf 1925349)) (node (lf 3490065) (lf 9002920932959310135346) (lf 3490065) (lf 3490065))) (node (node (lf 1564823) (lf 954855486422417448) (lf 1564823) (lf 1564823)) (node (lf 1614019) (lf 882806688410271800) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314407980) (lf 118758396182564) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3539279) (lf 990895279094595644) (lf 3539279) (lf 3539279)))) (node (node (node (lf 7158066364012550996100) (lf 878297596391964716) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167022219) (lf 14362083414) (lf 129205167022219) (lf 129205167022219)) (node (lf 8929188018558074372242) (lf 122610311331932) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872528070710259515448) (lf 891803990382477350) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9887652997285959254020) (lf 774704900767711256) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 133603213631667) (lf 108858027065356) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675162) (lf 7453313342881852227592) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 990899676335603760) (lf 2105595) (lf 2105595))) (node (node (lf 3959660571) (lf 102265050841116) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 1098983323579875366) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852597349) (lf 103358119936012) (lf 7852597349) (lf 7852597349)) (node (lf 3326245) (lf 846777891995222072) (lf 3326245) (lf 3326245))) (node (node (lf 352291) (lf 9297978762848117375020) (lf 352291) (lf 352291)) (node (lf 1035945575865442498) (lf 1098983325056270396) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911023) (lf 108856349163556) (lf 16040911023) (lf 16040911023)) (node (lf 3440993) (lf 118760409989188) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4765048839) (lf 11678277678) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964941) (lf 981897974907617358) (lf 59926403964941) (lf 59926403964941)) (node (lf 134704738771155) (lf 891787497707765768) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153058410180837560) (lf 1098969576328986662) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 13892968591) (lf 1134999473395925016) (lf 13892968591) (lf 13892968591)) (node (lf 4094107685) (lf 134148203995148) (lf 4094107685) (lf 4094107685)) (node (lf 12839492374438441861148) (lf 882780300735184904) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105473) (lf 1098993765584617520) (lf 2105473) (lf 2105473))) (node (node (lf 1946378253) (lf 963856088607408156) (lf 1946378253) (lf 1946378253)) (node (lf 1548349) (lf 105015306240048) (lf 1548349) (lf 1548349)) (node (lf 16040911015) (lf 101162049536012) (lf 16040911015) (lf 16040911015)) (node (lf 3309873) (lf 972888582535069752) (lf 3309873) (lf 3309873))) (node (node (lf 127005875364007) (lf 981879283209945132) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328513094792527882) (lf 122608700686404) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577896691) (lf 1098976173398310948) (lf 16577896691) (lf 16577896691)) (node (lf 3260781) (lf 108858899759174) (lf 3260781) (lf 3260781)))) (node (node (node (lf 2751537157) (lf 16912769148) (lf 2751537157) (lf 2751537157)) (node (lf 1540269) (lf 74773166325768) (lf 1540269) (lf 1540269)) (node (lf 135804250415315) (lf 1098953083654012936) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072701) (lf 891806191687614506) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 14362001432) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 108864469516324) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 1098997065461956616) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 828760195219259442) (lf 3252619) (lf 3252619))) (node (node (lf 221207) (lf 9150359772062875484200) (lf 221207) (lf 221207)) (node (lf 138551150198956) (lf 1004403883919212594) (lf 138551150198956) (lf 138551150198956)) (node (lf 108807751488355205487820840) (lf 108858899480588) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3342661) (lf 101162318364728) (lf 3342661) (lf 3342661))) (node (node (lf 57727112241161) (lf 927837187193028654) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339913230) (lf 118760813355082) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104933028083) (lf 103361341259812) (lf 139104933028083) (lf 139104933028083)) (node (lf 3506553) (lf 1098993765584830546) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138821) (lf 107213926793240) (lf 1138821) (lf 1138821)) (node (lf 32438747504683) (lf 117661569302606) (lf 32438747504683) (lf 32438747504683)) (node (lf 102157552558725185994768402) (lf 14967046248) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 120960775323684) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624270987) (lf 113259361976336) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688745) (lf 12818087948) (lf 62125695688745) (lf 62125695688745)) (node (lf 51133398278219) (lf 990866690986606600) (lf 51133398278219) (lf 51133398278219)) (node (lf 1139548161054572732) (lf 101162317971504) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 5838921751) (lf 94568469331996) (lf 5838921751) (lf 5838921751)) (node (lf 8120639513) (lf 134155384815652) (lf 8120639513) (lf 8120639513)) (node (lf 1925351) (lf 118758396182540) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 118759202029618) (lf 3424537) (lf 3424537))) (node (node (lf 8191210140627507527822) (lf 1080956277062631464) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1613893) (lf 1004418177973239864) (lf 1613893) (lf 1613893)) (node (lf 7584211051) (lf 1098969576328445988) (lf 7584211051) (lf 7584211051)) (node (lf 3359063) (lf 972886384317087812) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483101701) (lf 11544059948) (lf 2483101701) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 14630518874) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132995625029) (lf 7248609375) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775554777) (lf 91266713255974) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1140973575) (lf 1134992876326060056) (lf 1140973575) (lf 1140973575)) (node (lf 1089973376418857106) (lf 115455096930316) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332555817045) (lf 828737105475076104) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105535) (lf 909835981346619440) (lf 2105535) (lf 2105535))) (node (node (lf 6107389979) (lf 119857237147676) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393267) (lf 860288695306485802) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315693637) (lf 14495907852) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 7453367412465659838520) (lf 3309863) (lf 3309863))) (node (node (lf 1466531) (lf 117659287601196) (lf 1466531) (lf 1466531)) (node (lf 8486466157489704943750) (lf 1004411581708681284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722695729) (lf 120952453464100) (lf 62129722695729) (lf 62129722695729)) (node (lf 3539297) (lf 9003002007648207601732) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355786375) (lf 12483584058) (lf 13355786375) (lf 13355786375)) (node (lf 33538393350157) (lf 981901273442500692) (lf 33538393350157) (lf 33538393350157)) (node (lf 134705007239381) (lf 74774038544392) (lf 134705007239381) (lf 134705007239381)) (node (lf 8255332443) (lf 891806189405732906) (lf 8255332443) (lf 8255332443))) (node (node (lf 26939175837705) (lf 927836086473162776) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852204069) (lf 105014769303588) (lf 7852204069) (lf 7852204069)) (node (lf 121510733455517) (lf 8117459179931387346952) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658034801) (lf 134154915053616) (lf 8658034801) (lf 8658034801))) (node (node (lf 51131384569869) (lf 9150566931048665137180) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064438813) (lf 108864469516336) (lf 33539064438813) (lf 33539064438813)) (node (lf 1108016365720617126) (lf 103361072824332) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506487) (lf 9002920936257845018680) (lf 3506487) (lf 3506487))) (node (node (lf 8486322021408760414342) (lf 9150666019036560490540) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893197963) (lf 1098986069003329604) (lf 13893197963) (lf 13893197963)) (node (lf 16577880275) (lf 909828284765110308) (lf 16577880275) (lf 16577880275)) (node (lf 3375473) (lf 1098997069891141706) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2751668233) (lf 774698303697911824) (lf 2751668233) (lf 2751668233)) (node (lf 91277957943850287122169870) (lf 1004403881100640264) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804250415255) (lf 972868788104249352) (lf 135804250415255) (lf 135804250415255)) (node (lf 68726792364093) (lf 828760191729549360) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161436819) (lf 16643981336) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 111057050353700) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585337444088922204) (lf 74774039298056) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3318163) (lf 846774593460338738) (lf 3318163) (lf 3318163))) (node (node (lf 778255) (lf 100066832859176) (lf 778255) (lf 778255)) (node (lf 138551150084252) (lf 882803389875388466) (lf 138551150084252) (lf 138551150084252)) (node (lf 7181262891) (lf 14496366604) (lf 7181262891) (lf 7181262891)) (node (lf 3457353) (lf 972885284268572732) (lf 3457353) (lf 3457353))) (node (node (lf 31338833158153) (lf 113261912113206) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040714439) (lf 990902975072010314) (lf 16040714439) (lf 16040714439)) (node (lf 139104933028053) (lf 118760409694244) (lf 139104933028053) (lf 139104933028053)) (node (lf 3391869) (lf 14496399464) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138823) (lf 1597464) (lf 1138823) (lf 1138823)) (node (lf 102816082665643) (lf 136353267253326) (lf 102816082665643) (lf 102816082665643)) (node (lf 133605092925651) (lf 134154915668084) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880247) (lf 120953259130916) (lf 16577880247) (lf 16577880247))) (node (node (lf 909820593553129611) (lf 9664462864) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 62125695672337) (lf 105014769303564) (lf 62125695672337) (lf 62125695672337)) (node (lf 104576584825608357357961242) (lf 7231925392399170682888) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056879) (lf 990895278289027120) (lf 1056879) (lf 1056879))) (node (node (lf 14429642887) (lf 8855211860285916020764) (lf 14429642887) (lf 14429642887)) (node (lf 16644513974) (lf 882796792805621798) (lf 16644513974) (lf 16644513974)) (node (lf 1990891) (lf 828755793682972684) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 990889781804892210) (lf 3359007) (lf 3359007))) (node (node (lf 6509830173) (lf 9298239969427482083368) (lf 6509830173) (lf 6509830173)) (node (lf 15369543813) (lf 1099000916973879352) (lf 15369543813) (lf 15369543813)) (node (lf 7449731119) (lf 891806189405683748) (lf 7449731119) (lf 7449731119)) (node (lf 3391835) (lf 972888583340376132) (lf 3391835) (lf 3391835)))) (node (node (node (lf 303109) (lf 927848737165393964) (lf 303109) (lf 303109)) (node (lf 33538393350187) (lf 16643981408) (lf 33538393350187) (lf 33538393350187)) (node (lf 5704933445) (lf 134153237332076) (lf 5704933445) (lf 5704933445)) (node (lf 141303956283577) (lf 828753597881057318) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731956875) (lf 11274616856) (lf 9731956875) (lf 9731956875)) (node (lf 466995) (lf 120952655151116) (lf 466995) (lf 466995)) (node (lf 51133398294557) (lf 7453331357280361742344) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056383) (lf 108858899480624) (lf 2056383) (lf 2056383))) (node (node (lf 14698127515) (lf 138548935098396) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109995) (lf 1004410480452206634) (lf 138001260109995) (lf 138001260109995)) (node (lf 6778560549) (lf 134148203610124) (lf 6778560549) (lf 6778560549)) (node (lf 3195179) (lf 882806689014251576) (lf 3195179) (lf 3195179))) (node (node (lf 88859811084653856798556166) (lf 136350985551916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7046995977) (lf 945863680263340100) (lf 7046995977) (lf 7046995977)) (node (lf 13577380161132323242032) (lf 828760191729549348) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3309923) (lf 972888583474593862) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13355901063) (lf 14362894422) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723173) (lf 981902372954128470) (lf 59927477723173) (lf 59927477723173)) (node (lf 1098999269854716114) (lf 801715503818375176) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16980599003) (lf 1098971775351783466) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035244966473436872712) (lf 1116987273641295896) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 958525) (lf 122607492284452) (lf 958525) (lf 958525)) (node (lf 16980353237) (lf 909801898499457032) (lf 16980353237) (lf 16980353237)) (node (lf 17249050865) (lf 7248609328) (lf 17249050865) (lf 17249050865))) (node (node (lf 103364831715482) (lf 1134992876326617116) (lf 103364831715482) (lf 103364831715482)) (node (lf 8389107757) (lf 122610311200816) (lf 8389107757) (lf 8389107757)) (node (lf 7584161893) (lf 118760409694220) (lf 7584161893) (lf 7584161893)) (node (lf 3506491) (lf 9002956965054864048184) (lf 3506491) (lf 3506491))) (node (node (lf 31338833174565) (lf 113261375242286) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314800843) (lf 122610043633734) (lf 129207314800843) (lf 129207314800843)) (node (lf 16309182643) (lf 101162049536036) (lf 16309182643) (lf 16309182643)) (node (lf 3482023) (lf 1098989367538319434) (lf 3482023) (lf 3482023)))) (node (node (node (lf 756683911430455428) (lf 6346436645261274316816) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384971431) (lf 891817738707189768) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191327264458147414166) (lf 7231889363602151653384) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672121417788) (lf 945853783786012720) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 237593) (lf 1080981565829988376) (lf 237593) (lf 237593)) (node (lf 9076653869361651925158) (lf 14496292900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585337444088922144) (lf 93461307228172) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3178765) (lf 882803390479368242) (lf 3178765) (lf 3178765))) (node (node (lf 1319055) (lf 113260972589096) (lf 1319055) (lf 1319055)) (node (lf 1564859) (lf 909832140035276850) (lf 1564859) (lf 1564859)) (node (lf 16846250155) (lf 120953527566348) (lf 16846250155) (lf 16846250155)) (node (lf 3260747) (lf 972886383780216892) (lf 3260747) (lf 3260747))) (node (node (lf 57728186064937) (lf 131953610063926) (lf 57728186064937) (lf 57728186064937)) (node (lf 1974479) (lf 122609103339594) (lf 1974479) (lf 1974479)) (node (lf 1135043461982863588) (lf 118760543928356) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3359103) (lf 1098999263142936668) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204363) (lf 11275624488) (lf 1204363) (lf 1204363)) (node (lf 129205167038635) (lf 14227865684) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410953375891) (lf 120953259155548) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150697582724241866934) (lf 134148204068900) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 80999653353768227677749252) (lf 927820694518611984) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494582086001678942224) (lf 105015708942348) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 138003407855819) (lf 9002812823478508863496) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007711) (lf 891820483057057840) (lf 1007711) (lf 1007711))) (node (node (lf 3825410057) (lf 8855220867485170778140) (lf 3825410057) (lf 3825410057)) (node (lf 1531963) (lf 1004418176765280294) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 93465468026892) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 7231970454783723536440) (lf 3195173) (lf 3195173))) (node (node (lf 10805813393) (lf 9150368781461153497132) (lf 10805813393) (lf 10805813393)) (node (lf 6912860231) (lf 1004418178241675324) (lf 6912860231) (lf 6912860231)) (node (lf 16175194287) (lf 97859890708516) (lf 16175194287) (lf 16175194287)) (node (lf 3293533) (lf 945863680867319876) (lf 3293533) (lf 3293533)))) (node (node (node (lf 13154451589) (lf 107213927219244) (lf 13154451589) (lf 13154451589)) (node (lf 24741897609229) (lf 138555109113976) (lf 24741897609229) (lf 24741897609229)) (node (lf 7852499029) (lf 74770012012552) (lf 7852499029) (lf 7852499029)) (node (lf 1153058410315284664) (lf 972888581327110182) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11745222795) (lf 981877083783626776) (lf 11745222795) (lf 11745222795)) (node (lf 7852236851) (lf 14966128652) (lf 7852236851) (lf 7852236851)) (node (lf 68725987057693) (lf 846751503984590856) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958111) (lf 1098989367538040880) (lf 1958111) (lf 1958111))) (node (node (lf 14698111115) (lf 8043735265026314502172) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 105014769811498) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274567) (lf 882806686598234124) (lf 7047274567) (lf 7047274567)) (node (lf 3506479) (lf 8117459206319666413624) (lf 3506479) (lf 3506479))) (node (node (lf 127005338443943) (lf 9298086849239174463532) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 990899676537126980) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 909824986230177828) (lf 1990771) (lf 1990771)) (node (lf 3228009) (lf 118760544206918) (lf 3228009) (lf 3228009)))) (node (node (node (lf 22541129293831) (lf 1597536) (lf 22541129293831) (lf 22541129293831)) (node (lf 12617883818) (lf 1135026961187078234) (lf 12617883818) (lf 12617883818)) (node (lf 1761367) (lf 891787497707962376) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 828755796904312874) (lf 16846250203) (lf 16846250203))) (node (node (lf 87970662170760) (lf 1135007169977434136) (lf 87970662170760) (lf 87970662170760)) (node (lf 65424767508519) (lf 122608163455012) (lf 65424767508519) (lf 65424767508519)) (node (lf 1135028616763703452) (lf 9002956938666584981512) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3187075) (lf 7231952437086679138354) (lf 3187075) (lf 3187075))) (node (node (lf 120958896832669) (lf 7600833269868454576168) (lf 120958896832669) (lf 120958896832669)) (node (lf 139100906021037) (lf 7248535600) (lf 139100906021037) (lf 139100906021037)) (node (lf 8121098345) (lf 1098986069003108364) (lf 8121098345) (lf 8121098345)) (node (lf 3178821) (lf 1098997068683182136) (lf 3178821) (lf 3178821))) (node (node (lf 26940786663433) (lf 11677728814) (lf 26940786663433) (lf 26940786663433)) (node (lf 1810629) (lf 108858899685446) (lf 1810629) (lf 1810629)) (node (lf 8389599349) (lf 891816085010481188) (lf 8389599349) (lf 8389599349)) (node (lf 3252619) (lf 1098997070428012626) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92368641532038) (lf 94567664025616) (lf 92368641532038) (lf 92368641532038)) (node (lf 1071961176664260774) (lf 122610043125768) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 136903762043093) (lf 801715503818473480) (lf 136903762043093) (lf 136903762043093)) (node (lf 139105067049149) (lf 1098976173398310960) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 696349) (lf 138546787385368) (lf 696349) (lf 696349)) (node (lf 1515577) (lf 122610311200804) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 103358119837708) (lf 876647) (lf 876647)) (node (lf 3293453) (lf 9002902918560800620594) (lf 3293453) (lf 3293453))) (node (node (lf 1269903) (lf 11275075624) (lf 1269903) (lf 1269903)) (node (lf 565315) (lf 105015306682418) (lf 565315) (lf 565315)) (node (lf 68727060930605) (lf 828753594659684388) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408207) (lf 909830485801779260) (lf 3408207) (lf 3408207))) (node (node (lf 101716168335497) (lf 116560715481146) (lf 101716168335497) (lf 101716168335497)) (node (lf 16107815056) (lf 1098989367538212938) (lf 16107815056) (lf 16107815056)) (node (lf 1135043461982748884) (lf 118760812396580) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 1597475))))) (node (node (node (node (node (lf 286739) (lf 13087408144) (lf 286739) (lf 286739)) (node (lf 101166412513416) (lf 138550948364346) (lf 101166412513416) (lf 101166412513416)) (node (lf 63228026216531) (lf 1099000918718709842) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147447) (lf 990907372917112868) (lf 8121147447) (lf 8121147447))) (node (node (lf 2885902347) (lf 8855220860888101011472) (lf 2885902347) (lf 2885902347)) (node (lf 26941189365777) (lf 74774039224328) (lf 26941189365777) (lf 26941189365777)) (node (lf 16644776150) (lf 909801896485978120) (lf 16644776150) (lf 16644776150)) (node (lf 1153060609606975708) (lf 118759604289584) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3691192343) (lf 756690505747988508) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 7248535588) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 6979616780) (lf 1990885) (lf 1990885)) (node (lf 3522833) (lf 945853785262669874) (lf 3522833) (lf 3522833))) (node (node (lf 1826967) (lf 9298113868637915480104) (lf 1826967) (lf 1826967)) (node (lf 1630403) (lf 1004410481391730744) (lf 1630403) (lf 1630403)) (node (lf 13429788191944845590572) (lf 990883183660941348) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162451) (lf 990895279363031100) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1089541) (lf 819749701120606252) (lf 1089541) (lf 1089541)) (node (lf 6862972516324592599178) (lf 131955757547606) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929206032956583854226) (lf 1098999263142862940) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872496543863466164280) (lf 118758396264486) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9887652997286160605188) (lf 10469212184) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 837769598262853778) (lf 122608834625548) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029609626) (lf 972878683709046792) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105591) (lf 107759119401008) (lf 2105591) (lf 2105591))) (node (node (lf 6107144219) (lf 113260167282716) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124557991190806554) (lf 1098969576328912934) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7047258181) (lf 107756703318028) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 846777892263657528) (lf 3162407) (lf 3162407))) (node (node (lf 417827) (lf 102266124582956) (lf 417827) (lf 417827)) (node (lf 963883583311200390) (lf 1099000917242314812) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040714415) (lf 111055640854564) (lf 16040714415) (lf 16040714415)) (node (lf 3473761) (lf 118760410021956) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9597689991) (lf 11677491246) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350181) (lf 9150666037728258162766) (lf 33538393350181) (lf 33538393350181)) (node (lf 134705007206611) (lf 118756382703624) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389615731) (lf 828755793683021866) (lf 8389615731) (lf 8389615731))) (node (node (lf 7600842263877932630150) (lf 783720896249823256) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 499769) (lf 134155384815628) (lf 499769) (lf 499769)) (node (lf 12839492372788973043740) (lf 882780301003620360) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658067577) (lf 120960775323696) (lf 8658067577) (lf 8658067577))) (node (node (lf 4093878285) (lf 8855401011470265925660) (lf 4093878285) (lf 4093878285)) (node (lf 4094124077) (lf 107764957872176) (lf 4094124077) (lf 4094124077)) (node (lf 16577781959) (lf 101162317971468) (lf 16577781959) (lf 16577781959)) (node (lf 3326257) (lf 8117477220718175928376) (lf 3326257) (lf 3326257))) (node (node (lf 6715398561535624495238) (lf 9298140892434703007788) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328519691862294538) (lf 107764958199876) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846332147) (lf 846777889042399268) (lf 16846332147) (lf 16846332147)) (node (lf 3309933) (lf 1098987168515031110) (lf 3309933) (lf 3309933)))) (node (node (node (lf 22541666230281) (lf 16913031292) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 122604673597448) (lf 1433647) (lf 1433647)) (node (lf 119311441748119) (lf 747672308155727880) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329366109) (lf 891806191956049962) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161207443) (lf 14630469656) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 108858027065380) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827035) (lf 990866691792273416) (lf 1827035) (lf 1827035)) (node (lf 3260675) (lf 9002839868166017318962) (lf 3260675) (lf 3260675))) (node (node (lf 221199) (lf 9297933724652820332584) (lf 221199) (lf 221199)) (node (lf 138551150198940) (lf 860290894866645042) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925227) (lf 111057654333452) (lf 1925227) (lf 1925227)) (node (lf 3162439) (lf 1098979471933636664) (lf 3162439) (lf 3162439))) (node (node (lf 31339370061861) (lf 9150512897748741242926) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893198023) (lf 118760812568650) (lf 13893198023) (lf 13893198023)) (node (lf 136905641320661) (lf 1098981670956531748) (lf 136905641320661) (lf 136905641320661)) (node (lf 3187075) (lf 120960775422044) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 286744) (lf 1204357) (lf 1204357)) (node (lf 25841543503883) (lf 119860592590926) (lf 25841543503883) (lf 25841543503883)) (node (lf 102158438002440724053245970) (lf 14497079404) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 14496366628) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476885643) (lf 116557896908816) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688721) (lf 6375637004) (lf 62125695688721) (lf 62125695688721)) (node (lf 67626072694859) (lf 74773770403848) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609204125884) (lf 1098979471933243440) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12282159251) (lf 7822194192156302082076) (lf 12282159251) (lf 12282159251)) (node (lf 66524279021593) (lf 860285396503117862) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990887) (lf 91266444738572) (lf 1990887) (lf 1990887)) (node (lf 3490073) (lf 118759202062386) (lf 3490073) (lf 3490073))) (node (node (lf 1318945) (lf 1116985074618466344) (lf 1318945) (lf 1318945)) (node (lf 6778691653) (lf 118760075100216) (lf 6778691653) (lf 6778691653)) (node (lf 7584211047) (lf 93461709930532) (lf 7584211047) (lf 7584211047)) (node (lf 3424599) (lf 8117459212916736180292) (lf 3424599) (lf 3424599)))) (node (node (node (lf 106501) (lf 11543273516) (lf 106501) (lf 106501)) (node (lf 8633913991695749628042) (lf 131956025983066) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 134153237332072) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554745) (lf 1098969576328527910) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3154255887) (lf 774711497837576216) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 14497079308) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 9002839845076273135624) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 118760543928368) (lf 2056439) (lf 2056439))) (node (node (lf 10537361555) (lf 10469769244) (lf 10537361555) (lf 10537361555)) (node (lf 103916399583387) (lf 1004403883382341674) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315693605) (lf 120952453464076) (lf 7315693605) (lf 7315693605)) (node (lf 3326247) (lf 7748515317645549535288) (lf 3326247) (lf 3326247))) (node (node (lf 3020234789) (lf 119858310889516) (lf 3020234789) (lf 3020234789)) (node (lf 7047012421) (lf 909834889686761540) (lf 7047012421) (lf 7047012421)) (node (lf 70926084153393) (lf 6979715108) (lf 70926084153393) (lf 70926084153393)) (node (lf 3162467) (lf 107759388131396) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208351879) (lf 13087752250) (lf 11208351879) (lf 11208351879)) (node (lf 59927477755949) (lf 9298140914424935563348) (lf 59927477755949) (lf 59927477755949)) (node (lf 134704738771141) (lf 747672307484622856) (lf 134704738771141) (lf 134704738771141)) (node (lf 8255135803) (lf 118758664699946) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035172900632860393480) (lf 954857684640038936) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 958521) (lf 122606955348004) (lf 958521) (lf 958521)) (node (lf 16980353243) (lf 891787500258377736) (lf 16980353243) (lf 16980353243)) (node (lf 8658034785) (lf 120953259130928) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280076) (lf 9298140883638609985564) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860077) (lf 111063492804656) (lf 68723570860077) (lf 68723570860077)) (node (lf 7584161895) (lf 103361341259788) (lf 7584161895) (lf 7584161895)) (node (lf 3522871) (lf 8117513249515194957880) (lf 3522871) (lf 3522871))) (node (node (lf 8486322024707295297670) (lf 9298239971626505338924) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772377291) (lf 1099000917779185732) (lf 15772377291) (lf 15772377291)) (node (lf 16577880243) (lf 945857082320945188) (lf 16577880243) (lf 16577880243)) (node (lf 3408241) (lf 990902975675990090) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79790579942186610048679940) (lf 9663873040) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 91277957943850287122137102) (lf 882810539452432392) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 135804116164807) (lf 747672311913824264) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658419804) (lf 846774590507466800) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 945853788618670227) (lf 16912449560) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 100617327796375) (lf 115455096930340) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457348640) (lf 1098953083654569992) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3326211) (lf 9002857882564526833714) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614215221262) (lf 7896026211044618059816) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516155) (lf 1004410480989077554) (lf 516155) (lf 516155)) (node (lf 16040943819) (lf 14496399372) (lf 16040943819) (lf 16040943819)) (node (lf 3539273) (lf 882808888037507132) (lf 3539273) (lf 3539273))) (node (node (lf 57728185999397) (lf 116560447045686) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893165199) (lf 1004423676739420234) (lf 13893165199) (lf 13893165199)) (node (lf 136905641205973) (lf 107759119400996) (lf 136905641205973) (lf 136905641205973)) (node (lf 3416479) (lf 134154915053672) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (node (lf 96218878664843) (lf 138552290541646) (lf 96218878664843) (lf 96218878664843)) (node (lf 118211795902611) (lf 134154915053663) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577781975) (lf 120953527566372) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944059559947) (lf 131951059927056) (lf 15944059559947) (lf 15944059559947)) (node (lf 62125695639569) (lf 12818186252) (lf 62125695639569) (lf 62125695639569)) (node (lf 104576584825608357357895706) (lf 7305712368694143107080) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056863) (lf 103361072824368) (lf 1056863) (lf 1056863))) (node (node (lf 14429905047) (lf 9150359765465805717532) (lf 14429905047) (lf 14429905047)) (node (lf 136351858475176) (lf 1004410480183771174) (lf 136351858475176) (lf 136351858475176)) (node (lf 1925315) (lf 846770192460890124) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 97863783481394) (lf 3440927) (lf 3440927))) (node (node (lf 2214797329) (lf 6715398563727063498796) (lf 2214797329) (lf 2214797329)) (node (lf 1026937276495052932) (lf 882808887433527356) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175194347) (lf 118758664650788) (lf 16175194347) (lf 16175194347)) (node (lf 3178845) (lf 909834883848290372) (lf 3178845) (lf 3178845)))) (node (node (node (lf 565253) (lf 963864889196724268) (lf 565253) (lf 565253)) (node (lf 26941055131661) (lf 16912449632) (lf 26941055131661) (lf 26941055131661)) (node (lf 7852433491) (lf 134148204101727) (lf 7852433491) (lf 7852433491)) (node (lf 136905641107641) (lf 846767996659007526) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 9731956871) (lf 927833887449874456) (lf 9731956871) (lf 9731956871)) (node (lf 7852204083) (lf 122610311200780) (lf 7852204083) (lf 7852204083)) (node (lf 68725718605853) (lf 972880882732335112) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 1098987168514752560) (lf 2023663) (lf 2023663))) (node (node (lf 12550627475) (lf 8043708243428550230044) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109979) (lf 891817740988891178) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443547845) (lf 97863514603532) (lf 16443547845) (lf 16443547845)) (node (lf 3309867) (lf 882806689282687032) (lf 3309867) (lf 3309867))) (node (node (lf 88859811120682653817520134) (lf 138550008840236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 180324605132808) (lf 1004418178778546244) (lf 180324605132808) (lf 180324605132808)) (node (lf 13577380161132323209264) (lf 846774590507466788) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3342691) (lf 909835983359918150) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13356032135) (lf 14630469667) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 9150666042126304673878) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098997070630109380) (lf 828737101985251336) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16980598971) (lf 7231952432688632627242) (lf 16980598971) (lf 16980598971))) (node (node (lf 10035244966473436856328) (lf 11677319192) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 958501) (lf 105015708942372) (lf 958501) (lf 958501)) (node (lf 14832803997) (lf 909801898767892488) (lf 14832803997) (lf 14832803997)) (node (lf 17249018097) (lf 134148204068912) (lf 17249018097) (lf 17249018097))) (node (node (lf 120957017759898) (lf 9298239962830412316700) (lf 120957017759898) (lf 120957017759898)) (node (lf 8389107741) (lf 12818645040) (lf 8389107741) (lf 8389107741)) (node (lf 62129454227497) (lf 990899676335603724) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522875) (lf 990910677626093624) (lf 3522875) (lf 3522875))) (node (node (lf 22542605918217) (lf 116559910174766) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 990900776048754758) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224480056519836713138) (lf 101162317971492) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3506545) (lf 990910679370924114) (lf 3506545) (lf 3506545)))) (node (node (node (lf 79174032212100) (lf 92368640737296) (lf 79174032212100) (lf 79174032212100)) (node (lf 131403384971407) (lf 1004411577682149384) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571222) (lf 7305676339897124077576) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792886373586534460) (lf 118759201587248) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5704491033) (lf 1135024762163740696) (lf 5704491033) (lf 5704491033)) (node (lf 9076653869361651925142) (lf 14967046180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843877) (lf 3221520396) (lf 843877) (lf 843877)) (node (lf 3195149) (lf 9002893911361545863218) (lf 3195149) (lf 3195149))) (node (node (lf 1564833) (lf 116559507521576) (lf 1564833) (lf 1564833)) (node (lf 1564855) (lf 118760075051058) (lf 1564855) (lf 1564855)) (node (lf 15772246187) (lf 7248609292) (lf 15772246187) (lf 15772246187)) (node (lf 3293515) (lf 8117459208518689669180) (lf 3293515) (lf 3293515))) (node (node (lf 57727649128457) (lf 136351656640566) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695889) (lf 111063493083210) (lf 1695889) (lf 1695889)) (node (lf 1135043461982863572) (lf 108858631045156) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3383707) (lf 1098999263142969436) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335435) (lf 11274838056) (lf 1335435) (lf 1335435)) (node (lf 129204227498123) (lf 131955623329876) (lf 129204227498123) (lf 129204227498123)) (node (lf 133605092909203) (lf 122610311299164) (lf 133605092909203) (lf 133605092909203)) (node (lf 2039929) (lf 134148204101668) (lf 2039929) (lf 2039929))) (node (node (lf 9887580933094851559428) (lf 954842292282884112) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466419) (lf 107764957872140) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 6936804508817045258248) (lf 120410684874907) (lf 120410684874907)) (node (lf 974959) (lf 909834881834975280) (lf 974959) (lf 974959))) (node (node (lf 10330428900450345598984) (lf 100066027552796) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064487979) (lf 122610043371558) (lf 33539064487979) (lf 33539064487979)) (node (lf 8929278100447367282850) (lf 93465736462348) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 7305757431078695960632) (lf 3227941) (lf 3227941))) (node (node (lf 10805805200) (lf 9297942734051098345516) (lf 10805805200) (lf 10805805200)) (node (lf 5302181895) (lf 118760075132988) (lf 5302181895) (lf 5302181895)) (node (lf 16040943823) (lf 101158828245028) (lf 16040943823) (lf 16040943823)) (node (lf 3318163) (lf 945863681135755332) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 1135001675037114412) (lf 1105927) (lf 1105927)) (node (lf 59926403964965) (lf 954876377143345230) (lf 59926403964965) (lf 59926403964965)) (node (lf 7852433477) (lf 828737101985054728) (lf 7852433477) (lf 7852433477)) (node (lf 9445854497302812229816) (lf 909818391173873702) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 13892706443) (lf 92365419511832) (lf 13892706443) (lf 13892706443)) (node (lf 417829) (lf 12818677772) (lf 417829) (lf 417829)) (node (lf 68725718556701) (lf 7748515291257270468616) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958079) (lf 118761349333040) (lf 1958079) (lf 1958079))) (node (node (lf 14698373275) (lf 954848889352650780) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 122606955855914) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274535) (lf 891813885987192844) (lf 7047274535) (lf 7047274535)) (node (lf 3178801) (lf 891813888269008952) (lf 3178801) (lf 3178801))) (node (node (lf 100616656707719) (lf 963864884700430380) (lf 100616656707719) (lf 100616656707719)) (node (lf 58829979639883) (lf 1004423676336767044) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679251) (lf 118759201587236) (lf 7852679251) (lf 7852679251)) (node (lf 3342697) (lf 118760544239686) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1140924423) (lf 16107462768) (lf 1140924423) (lf 1140924423)) (node (lf 1417386) (lf 9298239996915272777818) (lf 1417386) (lf 1417386)) (node (lf 12618104422856248672278) (lf 118756382900232) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250171) (lf 846770195682263082) (lf 16846250171) (lf 16846250171))) (node (node (lf 417811) (lf 12482723864) (lf 417811) (lf 417811)) (node (lf 93694038668630720082395158) (lf 107764957872164) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794719) (lf 990910674404868104) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 7453313365971596410930) (lf 3195139) (lf 3195139))) (node (node (lf 270359) (lf 7895981175048344272936) (lf 270359) (lf 270359)) (node (lf 139100906021021) (lf 134153237332016) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642281) (lf 118760543928332) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227973) (lf 990893080071340088) (lf 3227973) (lf 3227973))) (node (node (lf 57727649128487) (lf 131953073193006) (lf 57727649128487) (lf 57727649128487)) (node (lf 14765605060) (lf 1098987168514957382) (lf 14765605060) (lf 14765605060)) (node (lf 8121131093) (lf 118759872757796) (lf 8121131093) (lf 8121131093)) (node (lf 3375481) (lf 9003002015344788996178) (lf 3375481) (lf 3375481)))) (node (node (node (lf 92368641532036) (lf 8855211853688846254096) (lf 92368641532036) (lf 92368641532036)) (node (lf 1071961176664260750) (lf 990896930509520904) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 136354006221012) (lf 828737101985349640) (lf 136354006221012) (lf 136354006221012)) (node (lf 141304224719069) (lf 846777889042399280) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10182981046451145162756) (lf 1117024657037197336) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 3825655849) (lf 12818645028) (lf 3825655849) (lf 3825655849)) (node (lf 942187) (lf 107756703219724) (lf 942187) (lf 942187)) (node (lf 3326221) (lf 972888582132416562) (lf 3326221) (lf 3326221))) (node (node (lf 1564827) (lf 131952670539816) (lf 1564827) (lf 1564827)) (node (lf 581699) (lf 105015306715186) (lf 581699) (lf 581699)) (node (lf 13429788193594314408036) (lf 846767993437601828) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440975) (lf 990910677894529084) (lf 3440975) (lf 3440975))) (node (node (lf 101166412513416) (lf 119859250413626) (lf 101166412513416) (lf 101166412513416)) (node (lf 1728595) (lf 122610043732050) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 111057654333476) (lf 2023543) (lf 2023543)) (lf 878287698908119056))))))
set_option maxRecDepth 524288 in
private def p32479 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9e1c383a6884f0e2c213447389d211ca23ac4e908e912a627384a8894b139c25244a389ce128a253c4e7094d435e1c390d6a16b0e2c85a4d1f8356347a81ec4e92079416e0d6905aa0970ddc82550e18fde1fb433950df8f4a1c363f1870c84ff071c0e6854504fd01d613d80c1017201d286ec50f0be91cc63f187308e971f8c3a550db8b3a16ea86cc13302a909e636182790319435e02b854b0759435606080bd00493a5674a81471a5d434e1488293112d3e6621b843f1f3110961c584249f3710dc7cd50d1887e10dc7ce50cf816a0632866c12d0c9e100424a50cb8cae0cf227ac4df09e90e5e01d8396a1933e9421d8fe6a18f16642cb851ea18b1e943f0c7e30fc13f7e7ef814b028e31227efcc41029232e27d6cfad086a3f7a861c6a70d5e1a1a212c5d50849430636a8688a17f3aac21a8ec4884b03b421250bd871215dc28f433f86ea0cfa39cc7590e7142ee85990b6a17313a424150b78096073285ac4e709d21082859c5490a8a1b0a858c28f13c142be127825919ed42b632b833ea0bf1b5482f50ab871610923e6c2f9022601ea39dc5b70f9a1cea854c0af04dd42760ce835f09b642721a0c3750681429e1ba86570681427609981589a3f15dc049822c9a271b1c2ee867285030de4140409d810615ac04e909d2141090e12182351a2e08e46a742359ff608d468f42439a2634941218d32a14b09f4851c5a50b42147a850c1a50106084a7decfbd1f4a0ecc7c646dd848a1b727dec3b507623ef284fc3e907ad42763c586f4a1371abc3528642a1331b24339509786ea171c2e58342a12b00cc8485093834a022410950918a5a0e4236ec52d0ad60df40d280830066084c36e83908ec71e7c3b1508f8d0a423622685f68e131d64384508b8a1a143c33150898a0a141c33150158a964052843c59306e60a3c057826ca10b137c36884f2a10741b436986c2a1030e1c27584e9075941fe0448210a0fb0a34441507b8a6614bc7d950799be214ac6f9507781da10a2170c37105c141d61c38051018a0eb2839c4e920320094097818ca0e31fdc39d506f8f461c4e3f78712a0db194c328851ea0d715bc2d441cb8352072a80ac1a9202941a632a84d30d15419e0938496a0cb164c14685b6a0c7196420c84a48f531eac3d450618c9e04b4191505f8b2e1b0a82ec4e706ea1984361505b8baa03b4155415d8b8a147c30685f882b7056c0b8815ca08b140482285868de7023c28985110a1a08bc09b80248c8b1fa437941b183623d62320c6450d4e190282cc6d50d0d415e1ec8f30a0ab1bb438f50538caa1a1a828c78d0fee1c2a827c3b51e6141360f882bc8f87199c2c346e58dca1f0c2c150478a12140c1d450458f821f9c3d74f5d8b5a160a791c5690b0506c66e881b11eb93b862b582450b05396e1d78f308ee30cbc0c647338ebe1bb63ee87c28dbb411c39941b1a08a374429b8f3100720df40d08f5b0a42142c28485050a060ebc1da8f3b194e01341d483e107ce3d142b486ed0dba396c82681b10462095415f822d1e460ca477046dd8ad2022411f83c5057a1dc42b086dd0f82160a822c537208a3cc2826c1eb1d0d1bb639186ed0ec61c6c36e87710a6e3cc41be8f590a12140c8268f45075e0ed479d8ca7009a0ea41f083c5010a350a826c5371e62413421d83db1ead41366e885371e6200e41be85210721412e30d811705ed4116822904b1e89411682280391ba141161be85210a06020401080151eb63d646e88569075e411479d83a907c20f143b886dd0e361f0415e85610b05412e8258f3b075e3d62825c503004200541f383a8a0931dc4823c7e70eb9411612b8d429ebb0b5c7ae5043802a003403b50418ee21f9c38d503f8a6200dc21f8390a07b186c08b8476a07706540b784f10e2a1fdc3d050398ee21f9c37a50378292029a81ac1090c0a047c31490338e1e1eac3f2503182ea05cc14086b705f140be2ce8280a05b0dc4083860705c618a43a487f70fbd162632a84a480ff01fc1258249189901fe61c825118c501f603f800b00f916162c484f90b0940ae2b485868e5f0de413f468f89d6169c1f9468d8d1a1a9434746f18de21cba3b4c79f0ed1408e81187328f9b1fdc3e647bb8fce1dc23b3c6dd0ecd1e2e3f387328dd31ba43c546e18dc21eea814c7730fba1e22813c587204b1dc4811c7e70f811ca63f4872884f70de413d47778dda1dda810c7290fd21cd280fc6cd0c491c9e3f38726a03b0e141cb501b8f4e1c0e3ea8702a033044408a8024a02f044c0878024a02b015c0e645fd80e201cc01245f78bfa141c2fb5013a02627dc17f8980a0270c0c185896ca0234044186830311b140464fb830111d9403e8068d1304ae394a806c24b049208cc68f500b99ee36c41228d8ea01338446d582511a05401e70f8db304a2342a802c257049634d24ffd00513fe0d1c4d784ad136127fe50084ad13fd40164d5834713f940060b9817b02b1332e1d783b519950b261728314857b06840d842b98352143c15281ce85630ac415e90011bce0acc77742b185720b2415882c51b89400e80182c9058a36ca800c2b7059a36da773c861100e0a3c42442bda0020ae615c82bd05a636d215ccdd905723b9a801cd9f05a63a3a800cdc71db60b047944fff809e014c0c64ffd805600bc01a8c389ff7090c12782551b1d) (ReplayFast.packedGroup 6 0x42b28c1c5cb0bf1445e8c1813f222e0d028d8d01b01a5070e06081c30501442e0cd910aa35f104c23b51a5a34a04e415351ad808206da8c5c5a7231546ae034811ea34b416c8d282a8a35315d411651a78c9219d28d2c5d30949468e1f191a18f021e9a8cfc003014946761509060a33712e40cc9196a333045c23c5197a1c64656857867293cf02c405789e6a32710a422c51918bea11628adc77b0f1a456c1f250bb8d9642ea8c7d0d5050146361c583890945462e0628280a313047c8c3c16b01a9461630482e0a2df041c8b7518387a204f4253512fa25e1dfa8c0c6a70d5245f2279c4bd09e545fe10b872ea2f706e413e827b0d6e45ea8bec1b9050245ee0c182f8a2f3152c02b83aaa19b03148665177814245d637f8764a2e7084c02086eb0e6d45c62d383fca2df0c04892516d8ee61b8a8b5c093045545a628285150bf1445e11582270aee445a8b3c78f0f491e563ca87a2a2cb02c406951638f1a1e8427a5161825e04c42fe5135824a44d28afc12f0262009289ac35122694576083811ea2b71a7c23050678ac201ac83351598266429a8a4c593015e1e843d390710e061f4c843914901a5455e35386af0d1545562c391538dfe1f228a8c6130d85453e2ca83e2a29b173c361514b8b2a09b28a4c2450b69451e370871ca27304cc89c5145806602928a1c04d00ed45063d2876b077144fe2d39118a27b1e9c3e987030f4241c414b80af0b2641943ed81e501a944ee10a825ca273085488c86b1068144de09291358c960c92899c537203944c63b687a6a25f1e3c230512d80d20352895c655220704d48815129a1de16d2893c7f30f5213b2892c19b00d2437e27a90df023d448e13d82810b4208b2884c0692212035a890c0b307c9447e33084a8a23b0e6c304810d08c1446e05c9119842a1cba88bc13f094d4456096864f0649346e68d82571cd1444e117825ea223082c12f510f8096072a886c3c90945442e06a91098e061e9c27a5107826a129a882c127096e192424b51038792129a880d0550b0d43fe87c83e2879b0f3404a50fd879216e609f8661094d16ce2dc86950b6543ee05c872ea1f30ef41ef50f78be21a1a87ad06f029d439e05c90e6a1e704940a750f18b220e6c1f250efa1d213d2876c39b077143ae87190e98f521f5a873c59d0e5d43362d3872ea0cf035483385b6a177438c33a90af8f961e8a854d01b01a942960f28dae8e731ce438c509f9d1a391c74086dd1a4542463d987a0a0ff1bbc3d0507d808e01240c650678e0e1f6282fc6490f0540ee05880d4a06f1b2c25e90e2a06334c476a82451ca140b62ce827c8eaf1d5c3d647fb81da1754156427986f209e23fcc389213d1fde26f903a84ff06a413f47cd86ee1f323fac37921491fbe0d490ba813b091404e4235849a08d2278c6cf09e11fb601790368f8714ac3e147e9860e40b23f3c4e121991f8e329905e8fbb095485747db86e642a23eac29720f91eae1be90908f3f15b483f478389c2419a3adc177206109b61b9826c842706941094211834a0842171c37105c506de0d181b6836b068c0da426f86e609ba135c37304d50f161c083c485bf0dc416f427186e609c21c8c37d0721103e1c1840e87430dfc1d0440b8706102a206c3830819125e270849687c713941f1449389c2124a0b7c75b02dd1d5e3ad87568e9f1d6c3a747118eb61c42383c75b0e0d1d663d587828e0b1eac382470f8f561c3a004c75900111d1e3ac87468e4b1d6439246ff8eb21bfa375c79f0dd51e763cf879c8dfb1e7c37e47d38faa1f4a3c0c7d50f011db63ea876c8f1f1f8c3c7476b8fc61daa3e5c7ef0fd91e563f787948ea71fbc3a947b38fee1eca377c7f70ddd1e4e3fb87928f1b1fdc3c6477b8fee1dea3a8c7f70ea11d263fb87488f6f1f2c3ed479b8f961e6a3ccc7dd0f311dce3ee87728e871f743a146f98fba1be23a0c7e90e811ebe3f387ae8db71f9c36d47878fce1e1a351c7f90d451ed63fd86a28f671fd435145018f6614023d8c7b10a011ebe3d785008e331edc28047178f6a14020b7c71902dd1c5638b816e8ddf1c540b740098dde0022375c6eb00111b9e37380088dc71b8c00446df8dbe002236dc6db001113ce0ca84df09e61e8c3f781250fda192c33987a10fee1d441618322a1cb0f9c1eb432786de0c9a190c36f06410c8e1b78322864b0dbc192449589c2125222fc4e308bd1186271846087cb13941f243c387020f0a1e3c381078d0f061c083c088230e0c20850e389be13c2276c4df09d913be26f84eea1970dd48654397870a0e5a2c4c4e70b1142de0d490b6a17b06ac85e50ad86ea42b2842c19b2109424e2b69092a0ef175483b503f86fa40fa823c04d208d41861b79060a0c7139c831502f86f240ba13ec37904f90a0e1bc828287e713ac1f942278356089a115c1ab045508a60d582288943139c25043d787120f5a17ac37705e90be61bb82f885f70ddc17d4421871610821a1c37506850cf61ba833c86770dd419d41cd835207320e4c1a90391073e0d481ce845b06ac11642a7835a0a9a155c1ad055510a61c5842888470e2c21141c78352071a1d5c387075511ee274847a88f313a423c447789d211da179c37705e50bde1bb82f6855f06b415742a9835a0aa2156c1ad055908be0d5822e875b0e1c1d643a9870e0ea21d2c3870749)) (q (ReplayFast.packedGroup 6 0xa743a1872a966f074c15e4b2b8c6e423a572c0e30b8610422c3c56b0b0d2b2631b85f6957f12342084aa98e4e06d254dc56b0b052a5e1c887330b0529be53782bc952b0dd41bb921694ff00741534a79886a0e42537d21f0e451f0e12b82bc8e7715ac3e146e5959248fc3724739810a12341e346e58e721cec564922f16e21b941d78b6a8dcb29fc39c8b4514f22b9439d852914de0f6415e8b7f16ea1c7c2d685690dc929fe39c8ae500622a6a53ad0550b051ce65378b7d15ca1cec2948ac9245e29d453c82bd0e721c7c5a686ed24b215ac2b48b37246e2f4253cc73b15ca2b240e881eb03e22fc239cc73b14ea29bc5be8ae50a520af438d87230e3e1eec37e86ed14fe49642d6920d0ad615a42c2861f15520ecc332873915920ddc1bc83d907ba29e45f28beb0096199c0e78bfb0a06143c22785f294ff29d4537873916fa2b9439d8529152e0f641ee8b4f152a2d4a53cc71f0dda1c8c37e871b0f761ce41ee83d914de2df4572873b0a5229fc53c8a95a05615a48df4a75957e29bc39c8b7d15ca1cec2948b5b03d60af439186fd07b20f745fb8c21010a496a537ca6f16811ce65728ac90e7208c49278a6f152a08cc54b4a6f959208c49278ae5049208f459547398e762b24917873900b22f6c5d4473996fa2b9439d8529159248bc39c82bd03a2481453a8a6e8e732b9439d8ac9245e1ce453a83af24860acc5c447398e3e1bb439c8b4697e348145354b93875e2d325a0cac90462493c5728a95047e2d025bec03515c91ce6572873b0a522f1c7ae856b0ad21ce255cc4450c851cee564873b24862e4c57282b324a11cee39d8c2a950b02141e2473b95722b94542802d0a5e095c92f873b17e202145be871b0e461c7c3dd86fd0dda0f1c0528587096e306c1ee8bdb17812df657282570a5e2b2401682bd03a248c459ec2bf16f91cee92f8ae51572095c2978a85005a48dc59e873b249a0af239dc0830e361c8c38f878b0dfa1bb410880a10b06161c2c980cd0d921cec3ed525f8ad615a459e923717e12b96572802f1519497614389de95532a5491b8aa8a4b3148c56485ad0b0608c411c8251249e2a52572c6bf0d5a2bfc5468b0515ca2b34122825f0b762b44920c5ad13652be692c87c695cb2bfc9208ae515be2bfc564924f046248dc575856907ba2be404285230b061f1c37e925b8292029292cc6fd24751cde39b86fd16492b96564922f15c9495e14788d697b72b2491783b507622f6a5a0cb5b159208c49278233168149562e490aaa12714541174739966248dc5d7456d8ada1ce48495253860e268253ac3af076a29d2928d23f16f9493e1ba837706f248ae114922b044d2ea65d483b314dd49360f48b56a497012c0e752498dc21592923c28f13ad491628a85f495cb2bfc1d78ae4a48707f4902523186ea0ddc1bc81c70392005c91852418b5a2b4291fc37506ee0de491ec2a9054e143c00b81cea477020c05052398a1a073a91bc37506f248d62bb8093045d48ce2b683c4a463143c157522f86ee0de4916c54b00ae073a915c50d002a073a8dfc085237e0292914c61f09114876042921ca44f118c912c04d0755488e04280a4a443118c240521f8ec60e4290ec7230dfa029290dc0ed0baa0aba2c0c6ed0b012c3e90980a095932c3c56452198a463d7290bc5cb055148568a980a4964b020c0524b0f964a0afc58752138df21c7a908c6370629483638e86e10e3e1bb4294824b0b5a4832907c61f062948362c184fd0ac9103e2e180e3081d482e29b844f072d2c961ba83770552172c16b8b24a41314dc1cb520786ee0c4a902c37706f2480e02581c6a4030dbc32587b2883f143c1d4841ea3ff06ac0d4827c883f107c23d51fd8dae16ea8a6c5d3229945fe01290d522fd47ee2f485f1214547e63978281043206f428f51f78c0a188a8fac593051e16da8a7c0b3229d468e35386b70b751e4625786490d96065481b835723291e360cd80b1234613d20acc19d02b11a5605887910f1a1e043d083e50d2a47a28f9c13f0cc212928cbc6cb232d47c605a80b7004947be3258322a3db186417d51eb8d9612bc871414583261e843d386ef0e0605140675165833645928f4c19b09e944de1ac820d226d479e084860508bd3ace75983b11d4d479676a8ced03d2386a4c3c4bd130d42be0f68dae8cef42bc33b51e3a3c647946ea81e91d1547960fb81f11b3d478e63f8cab03d6315a8f0c7a50f4e1f843e986290d3e16c23a7c4f505c61d3c3d651df888a11ea8eec4b7096a294a87ac195024e12c487a90e281d70c1c07551db87ee0ea2171c307020e181c17151d9a3b2095c1288daea3b334c41258d06a3af475c691824b19f5475e12b82511b3d47566a382491bad271e70d8ed5049235da488c911138e12c448c4911895e12f44885009a012475412b824b1a59475676582491add474e08b847a915b12bc45651d18c9242ea8e7c199023d4736302862481d7041c8e040e781d6039c0c651cb8ac20ee28e4c03b00f5471e1288e16a38b104c23951c3801a005403d51c18d9e437e0cc90dea37f12dc1e351bd86ea04cc0c651bb82660d021e7c135079e129a8aec06922b946e626b8156a36f06e414143cd826202fc1e64e499b42349411e8e48a30b04348c2515986be4562895c4cf225546d626d868aa3670d8413250ad8266) (ReplayFast.packedGroup 6 0x11e25cec4b121c5131e2638b998f321e225b4cb6901fa2dbe07a88e296d3229c07d89289697167c28f4b3f851e02bc8d89084966b15f436485b4965302c42c883e48eef0f142b483e10eee160a591c6a90d621a1a58fc6d30c752c761a486cf032a12c487187a50f421f843a8862b0586418258dc59124bd2c4e0938b11832a053a565c6cf23992a8e367819922c6479a49bc2d705862b52003cacb02f206040038aa324f62acc5ff83dd02ae302c0a484e909ce13ac1ec893717d12afe0708abe9547001c9478aca94e7172421446e7809601da29dc5cb16a5001e5898bad000e2f2a0e3c5cb0be9001e5d68b1315462eb4589853b15960dfc00386e715c614a458e8b35006a2c445db8b1b057a1c6c07081a101061b6c02181c714e52c7601a8b11176e2c6c15e871b034249d45d985690f5e16f42e18b6f163a0b445cc4b1d86520aa417282cb170d2c6e1258b4a962f48bc49f46e7975a2c4c3738ae29627113c9344a9386520bda4a1c6cf21e91b063608ad505a22da2360c2bf05762b72003cacb000e1b02211c48d18421ce2003c423163a2c4c58f853b1286113c2258b29164214942df8a9307b22c6c5918569000d250e9348b1e88472c7c56584230d830ebc58b41c78d82062c16b82d105960afc0e38b29174e2e545c0804b03fa0b945ad850f1285071e15f82cb038e482c58b8b8716de07f41728637062d071e15f82cb05a21af40c58b91163e2e845bc81fd0096172c17281c705520ca43974b1388562c4c59f8bf505a20b2c5ce8b8721722eea5cec42b247e10ec21a8bff18062e745958b8c97eb2cfc5898bad179f0b5c5e74bad875e2b2a59fcb13167e2b8c21f8b0c967f2cfc589842b159648fc1d78bb6967f2c4c2158435167d2c4e5d6842b0a0e42d429b83dd16252eb62158397159610ac1d9926914f92c4e5898c29086e300a589c43d0862301a3b4c7690e452b2e58984e909d62b2a589cb1305ae3032589c2cb162630cc5b9c63717e92c661d3800b20392c46222923e94d31af435585ba92870aa4194827e8a7714ec29f853d128629a4840853f0a7a250c534853b16322eb415f82cb16224a645894b1189d213ac58849438a7a14fc6198b73076a250a5b9c53d0a7e13a45b98b13253630342278480a5370b345d64b738a764a5429e853f2536303422786370a6e17e42e58b73057e2eb294dc2d71759307e01d8c1ea53307f40258b5aa52f17b41b64b1196e6435c5884a7788561202534c4e909d629dc86b8a68a52b13a427583a4962713a42758b8b21ae2c4a949c1fd216d2eb627484eb17594a4617282a8a51f0ebc5dd4a5f94be255a946c447247d4a2e33385e28df300cc1be856b048a06943d887af208a1be43ae8b25097e425252fca5f09622982944c0310a5209240f582bca50f18844da526d872245d4052526b81920ff2930c7bb07894136294904ca25314a415e4bad8a7e14f4565cacb21ae2ba2204c6db08121eba3bbc5ab07f9108e27484e70886108a38bc0b12215001e24683810e721dd43bb86e90e2e001c208494389d213ac29f853d162e435c5d646e783d62d2a071c3811286038c3734c3389d213ac58f90d717a9307e0fe9242981b13a42758b2921ae2f825fac4e9090d2f1659090d717b12cfe9348bba96071b448944abda1d216d24a1c48d15c923e655e88f9181a2fd45e28b030a6a2af40199261085649ac1c88c1f17ea2f1455e80330eca1bfc93680a5167e02144a14c0d957a49846198149183e11346064b7d8b962df2936cabd17ea2f14019814924da2c92942c245164a45d43d54bf5a4c230cc2278c0c928749d45fa4937891a24dc1cd89428dcf1ba43735283a18a18a2940c24516491c563c78714a4ff41243d55081809a4202211c423216a49f60078507203949ee224923ea17318dc85c527989d213ac918493d82f20604273814902ae1234218893c91f323e4581527788860e5a39dc2450e7525062738941149e12c4529527589ce13ac939c0930aee0f5a938c68509b949be2e582aca4db08f4581526b981a49842268c32a4d313a4240526782f206040ab526586520d92619cc3305ae2c0a5acc4e909ce41da537c4e909ce13ac1d283a70a1a00541eb48fd86520d8a47dc03914dd23e61248b58915322a447e88f9097a23ea47ec4b1096e23f2931c63d090d452e059914aa4c313a42408c0ca4bf1b44842925ba1d216da92cc7ab22ea2f6a371c6f90dc549460af84f4a49b13a427384eb181a29f41da83b317762f5486b83a7074a2c7c01f8015002e143428781a307ae10a45f48bff07ba0e046058c13156612342b48029010a0f1c3bc80e10011490e025807aa47f172485a5077871641da918c04d074d48be4a084af1279487e2b48a978a5a2a5a8dfc1a9040113c626f84b90bb613c4456d0c50c4922a645488ad1155451e2248396a1431b5c321502981b60ff2813d0290e710ae617282b905553d7602281b498ab08f463d4c2b85860b5c62a4c2189fe104260dc32904592fee28781cc97ef451c15e4bf183ee36ca5f5c3e107892f6e04280a097a312245d486d70d852ea6244860f09012dfe29f804103692df619482ac878b02142b483c496eb15ac12290a096e30ecc7df4b5b85ca0732394c53f23591b7e39486de96a70b941554b4f8c36474a5a6c0850ad2409c1e24b41836a))) (q (q (ReplayFast.packedGroup 6 0x4cbe17082c30c4946c62d391b0a637169c35f86bd08d6474c00a80c126354cb60ce92e4a657158c6ea53298d8e177431253279c1e077c6c253258c6e14e2986c04b00920bea985c6cf013b066427a40759366029c03a809ca5f34be44da52c99b924c2c62b52879c364b246fc409da64a4c1c9438201264e4b8c2d68d070192080435486b70c7a17ac29b836506da37bc18e8143261a00cc04e82751b314a1e1049023250e386a993c31f119606e418089a0a64b4c1c991c95b0612232a990c10721bd1cce39987aaa63f015498dd1230ee209ea8d8d1d3074a005406091b122460cbc13d5021a04206d298bc07b18431afc35e801520fa4c5c96a472b85d6073203ac0a7262a0324282850325ee01d40e881fd184236248118df7008a150495b82670e5606d2610c0a725ee4c5403a85050a0616b495b90231bf207f46c5804503a203241338c210e571cac3a1829880eb4bc42d380750b5a408c06d8df7260a4c6c60f92d5183e1afc35e86b70626472408b8b4f20fa0bec19787fa80eb141435f86bd1c36408c06d8df9075e37c401d8c1f00e94bde97b9314a63b0fb402b83a8a5ff4bfc465531b8a72383c98cc63706354c5e1979122a62b45c418f53139c36273c631531198be37b41d88df4a61f10ac244530d8a0a140c2d483f7063d4c2e1d88dcaa613121c2448443169d4c1e6eb85ad1ba94c164d4839b1359257e4af895ca26344c427a47d18d9a1f42981c32f011e448a03ac07b00ea005483e9301865e08b24afc39b12bd4bfe036895aa5fb1b3c94152fb861e256a97cc30313414bde46592e5033a4bd607a890ca5e70e6c23052f192b60a344cc52ef8ac6258a972d2e525db060c06e4f9187660ed47c852eb9e6e0ed465652d38c9e424218fc999051e21f2053c31f014e4b4a941d28309e94b9e0dc82f8814f378c05382c71ba94b8e4da92e1861a232a487c0fb121d029e05392e31bc6093c97092e6a5d31bf45ed52e78d621aa434589b6a5cb141428186bf2576037405d80b90b514b8e6f1866d1c2a4b86707863725bf113424446698c6e1222053c6b10d521a243348de28147181c3144001814e00040514669849e26dc3348e1ca5bb0a444bf52598066496296dc87d052e256a96cd0c509e94b5e18788ca8fa3181c2d886290fc21f4296ac0b904f54b4e18f8e1aa4831e9c3e985b0863f0c7c1269240a5a309d410052cf94720c34475431f849a0c7a966c35513c54b2e14489e0863f0c7c6eb81f512b6082481192879bf24a1c29b92c9875e37c2943cdd70d521adc70f863d250d4b1e2ae89b4a58b09d42d452c3934e0d2c4db52bb82e205f406e504781ca0aaa6eec19d02a9220608490de90ff01341d4431f849a0c7a3cfcd5b076a3132335c5a723a50c7e18f92410cd60f746ee466b90fe342435886a90d16385c0a6879f0406220429b8e1f0cd6056c48c48819be20f7c1f49047075e37e23cfc14d0a0a140c0fe8c63019a00a405386f50f160ed46f8853707b2387c700866b0f3e220495bc3f70b5137861f691d29bbb37c46ee8203075e408c6fc4ddd83fa4ada4e7c3b31bf11e7e13382750f3e366a43fc6b10d5237942d68cfd10fe080c6ee8ddb0a6e0f743448de71bc2199c4e74ddda5760fb46ee52bba08e37761d78ddc90ff141428181fd18b2033443f83f70b5206ec1d983a91bb94ae61fb82670b510c7e18f824da572093c1268d08a57333f41288de4a0470fb48234d878a0a140c95c431f8d621aa418f902312b6077c6798d8b0b5a361c34485eb0ac627326c3c5ad139e19a43368d8d1b0e14dc1ed8d811b0600cc2b48085243e486421587c10f8e1eec37e83c7014a122c0a184dca0474aec18fc31f20454b066f892b7876a318a18fc95b03ee4904282850318c6012c8878b5b04ea4adc6e18d9b063e269a95fc19d01b9408e2818de519fa16b44b181f718b2443c13382751b2615ac8a3902324314af625e8960a57737946bf85ad03be258a95cc2750396005411552b78d620cf419f82752517023c11541a784ea08a2071c1a701c515b61c0856ca2ff47fc8bf51f9a14647e28a4c295229144260cb91088ff315bc3fc520d8a564a2a37cc52d0df129e601b8a78927b12ac49e44f18d8e13c28ecc1eb2419474625791d0938f47644e3519b8d96466a8aec19722b9445e330911689e70d2c27947efa40a1fba5fac0e917e92e760ca8b9c967f066c59f4b1389622c4a3e1c0310f852afe2188abea56b00cc1c852ad8a5a40aa8eec4b123b944e61ad9138a1ef135487b5147848a4ab285ac11321692eb630d8baca09b00b4826472983ca1ca2881c537228d0f3e26883cea06f065481b509589a2440a1bec37d21291e7e0d2879ea5670d94958c36d02660d0a957d1e303ce07d463052ad810615ac10852aba246089a954c61b23314a9626692a485c3181c17052a7a1c646841f252a588264a82951cfcb1fce12347ec52a1826a129294fc03b00ed4a7616582cf18c94a6e02a83a6a53305ec0b98156883f005c088841ea45f15bc1eb51e789ae134421351d38a860ea28d8c6bf0d6e13a408a847922c701440c650b5837e0be2857c1f303f242ba840c9dd13aa278c365878c9867067405b818c984314fc0da4c0d857e0b5c77e4c07857e0b5c78c4bf5830205fc5e5d14d055902ee27580bb03192eb68e98117088a) (ReplayFast.packedGroup 6 0x92c1198249014e4da443f8d4f25b623d46b75369840609d42818c7b1cd60ecc98e8e66814f142c03a87e90f3e029c9b48200814f1aa4285917100ea1fa4124824b048e1e7c28186b7041201c410081cf1a9e40346b780a7022e121c24085ef0c794dee199818ca6f3437c0808107021227c407d847908fa27ba920c55d24814dde0cc858b24814dd630383070c514da613a900ca5ef0a242ae89e0a4831b4492084f4a57333842d68ce28fd31fa44d9516b81d2063272ed033023d1fa697b850b0f3e1fa417e80591cba0c4446589a1020e408e4d88f498da2437a72ec7e90a1601d446589b51362157436682fd033213d43d287e126d11fa6285879f0fd21adc354863d0a6e01d4100917125ee03240e885050a063d24811916b257239728b5c5ad1e820ebc79b4f498a160b2c03a47e98a161e7c97b92e3204608040d980590d6e1fa272ec5050a423d946a287c300621c6c391878b0dfa451c5ed8e5d1e9209d48b547e9919626d44d886cd0aba1fa48e081b113420404244848708f62eb42218538a5ef4bdc4d95373a636080a9b8c4890826121a9b7c2d719914ade2828503256e45c29b6c45d090d4dae09f8137084d4da616b862aa2e30ff42d3925d22e226ca9b3c11705f14d9629e8564a6c712ac2775361876235929afc6cd0fd145c68b893148dcf00ec3734aa995521c6a9aec01700ed3efe7d383af1f7d4b6e6bb92db1ab54d6e6bb8c4d076635927e2cced1f5e0ec47e253598d621aa49abc35f0d1516062c0871ea2e345c492e5355833613d480dd01b019d3d762a08f5ca63706e418a50ff8f521d6427684f50956058487f4d87857e3c32688c0e92635258e2f7863a8f3f01d43cf81d31a2201d43cf8a93136607a40f581e725e2169c4d480b913621b4428388cb0d7e1af42c586b70332437c27a816b020204243d287a1135a1dac3bd80f507720eec1f1890d07320e341de819d08f60f7c07391e68f3f258c03a879f0496256a4b1d07525e2258a3cfca9300ea256c4bf90d3201a361c6688249048e02e43cf80590b4e25d466880b90d7e1af481180db12fa35940c686d1073604044bc8117116a25b487ac30121bd1e7e358858b01ba063c0ce890312fa1b4427a90f50f4e25ec3e985b10f3e0f641ee84a6a47700c4909923aa6a700c40009213a4260af264ec2bf1e2d30ae61582bf19390dae1b584a6a6a341041e3534f806a0af2688c24b201a09246c38d10a6730afc64d52db875e3592968c2c11a71434e123824b184309246a74a93a1a64b6c4d949fb8d9613ca443c3a9018209ea335d32d00ae19aa053c5050a061adc0258275034e2a4c0e7407580ea029c44389fb18424b440388cf50a0a140c35486b7040209d40d381cf0652412c1d593390a6e498c80452d180ea221c6108cf525a249729a6c489090e110423d534b91b60a549729349860622229a3c295111d4b9614a8898a5bb04dc2fe4c2193f6221c03a80a70d6e434c83a80b919ea4b946c392dd03b6036c610807b001a448c19482f5268536d61618db4a60f07d40ed8d8893f7221c03a820913f54b968eb8dd693f7434c972907500fe33d44e38d8703ee1d6c983897e91ff30fc6a283b51a79236e47f830d0606236a47fc9fb060223fa92ed25d052a0a2444152cba59e0a249659345861a235a983c293260e4d0e4b6830111694d064bf933f861e23aa99bc05303994b069608e1aa66726041498a38a5d74bac7b253178526366e2be898299eb33d46cd488780ea029c44393172666141428190232672402495b88f581b2036c03981fd0d7e1af466892d5266e0632478c8f5073623c299bc5370a120f741c98b23090240641108364a66b0e4c29c4dbb9bf60b0c6dd5333910e4c5c0538075204607f428293390076410c03b933504564ccc92e53358d7e1af42d38cd1205241f298bc0a7110e01d499a9009262e408c35b8489090e4cdc29c91c908864cf6024847aa6734ce44e383af250e4cee1288cfea62f402406c80db0a0a140c31b9317256d4ce668082511bf14c5e29c803b183e4c5a96ecd8b04a233ca869d2dd21a60a5443b5337975a0c5a99ac07d110d4cbe2678686a0eb4cbc144829312d1221e443807520ea141428192b70a064cd41015313827e0d0a83ad075262601d2997d32f12fd4cb602b81caa6274c4c4bf88eb00da4c4662781df18c141d64438075014e4cdc83a472b80a61caa83ac293051225a4989932d0a0614e49889075033a0c6c2f5836ca66f01d444393190a724cb6149932d12fa240c1c983dd138e25dc2d684bb1c2d221e4438074a663384411c8d96a63f383c2d68e10910f4cc4281888704064c7498f925ca66b4c7498fc2751b31221e9989171110d4c4e2818d87263a366698f9313047236641d98d94a663140c9985333938e16b46cdcd9b046e3422998c29305120a5443b888304064c7413a93130b5a08e46cc531f98c608e46284cf584a208e467a530398563192672cce519973fbc1da8fa8915b177445684f4998333846658cc099a305f4981827a92d7334467783af19910dae09f813506d5221e4b5887b050a221a4b5c287052225aa98dc32b055946c60cc91b0a4bb497444b51b18c0e041c367931ea0eb46c498d9074a65f0a144ef52dda5ba434c43d531f89ea1e943a587e1265d41d62d386bf0d7a0eb483a8015263d)) (q (ReplayFast.packedGroup 6 0x4b8498a858b0d6e26a4059912121e20e644d6847d08f24aa40c193bd26f1145e28b85a8a36b1ac435491b4a7931ac435484d9278b17a434352e1a5c226c29e1c4d702b54b860cc89b525ea4f1497093c309b206649e48b22a78726d44db85dd27854f262ec93c38d9a4f0a862d0c50c4d4f1e1ab84bd0bba344e68990e2a78b26c44da93c513554eee36885db09724eec31386990b5a19ba9e2c1990da213d43d287e125c2177c9e053c389ea1e943f093c18aba189a98ac5ab26292d2e2d18b4aa77f122481e53bd80b24afa193c3270b3a26ca828c19720a120d635b8834a7771b1c2ed8624907b045c41e8b4ea5f720d45bf851e9f7b0d5c486441988324a8241ec5d505f50c9e4d88327119520d623e8fbc864f01d49c380b9106a4bec193810701ea243495f805906023d22193c19926d2233c2d386b71062428c3d0877b0ea21e943c789a9134206e418893b725aa0be417a89ad0416040414f82a521e24bcc4d381670d320c9a41ac8cb00ea4e1c4da85a713521694064826725f607442d086b703324e4c3d2878f0fc243cc4d693b9107a20d29dcc1b924a6045c43f82fb101a2d3a9dbc1b906224d9a9c3c5a70b3a0ff2929c1b904053ef620a811588ee11cc08a83a896ff0e2c1c38472907b494c4da48358da20a644d08fbd0e7e03ac051872716fd20360d6838b0baa147a405c80b101a147a419c833106a147a41dc83b107a147a314c6050da24a0c31481610fca1d648785305a70e30aa97dc59d1366232c2d386b712b6158403689b103321b449b487a50ed61f841dc83bb07324c1497d89b50612437c080847908fa4ebe07d89aaa5f7167454988cf00ea4bec31380eb134210fc9d789aaa76b0b0c6df53b39eb207ac6e853b19bee0ec46f753af969e0e2c20a90a2a75b105424452ef8aba4bba993c1e91c1d243e2ea8456919f06ac0d492d48d271a4c99348a5921e233c07e88a48d2707ac0e98e408c5717242fc46278c561a4c31353ab8d0a17da957c4d5164507ce95781f323c54ea644a828713b94e9e2ee86cf274d4e7e26784a6a59b1b3c44193a9259a278c2ee91e90f4a344c3f084b9095e2b2c4eb939f13b54ea636792cd13c6246c2ee91e9097a344a0afc60701460a8494187df02be1d2417053a789da344e3d287a30fc21f2c31286991a2541be83784eea74b0d7c344537f88f24dfc23953a3811608aa9cec4a902f611ea998d39d26614e86059912f821a44ba6c8c5dd1b214e7e95289d8a25f0e6c304912ea01b121c8068488a73b08cc1258e68a6f31b2c9bc539b820e43da9ccc1eb03a631ba8e8c10921ef1b2c86f4291888611ea03ac29107f601d2840c563077540362098b4e99eb07dc0ee81e91b11258e8068cf489e3066427885db0d32466a417c4bd097212bc439888f254a224a148c29100ea21f42ce889510de166c35886a9111a220c059882f113643dc840482f83321ac42c583550d9613d43d0877b07ca0e6c448882f1132258c840c0fb111d258e35486b708fa258a417c39903321b2c27a87a50fc2187c18691b10bba222431292a90d3203d4244919710e64a942578892852301d42ce882f05220a1c4f0859d050e235c35886a92102278c87b939aa10301a42ce828713ba166c4ea80b1032e1ac42c5866506aa1b2c07a908123d2246c1de87a70e06033c12891d113b604d426884a6852320bc4d888cb05221ac43549399136e43dc4da939b8bd61a1c26d8b68a73301d42cd859d0a0e1aa42c586b70d96266405789a9136a01a48f4878d01ea1e841de890d0ef60f941cc839b135a4e6417e83010c7a268429b8b4f20960f7c07691e6a7331aa435b937901f60c449548b4f1356111431e482f80ea166c2ce86b10d52162c41790f727320a1c4eb80fb11ad4e6630f84891362232c0cd830d272606c43d083150ef626a405883e507324aa44d6905180d24142417c59b0b3a1ac42c5882f050e235c4ee92cd13c627540348197061a03d436780b126aa414448d80fb04a227644eb91d1254a276a417c9b7105726c446586c7133220ac41789a90f1a03d403480af26aa0214186912501f203c408286e38dc602929cbc32904514e5617e8208a7271b3c27a429180ea1674142c291272621f41428882a72721dc148d39305220a2c4cc539392b60a1c4b453918f4a4d8c343538f822e0bea33bc6cf0bba19da9c6cc07181a0ecc615538b821a117a33bc4bd206e0d5c33b490f81ea243a4b7c10912dd4e260dc820090f306640cb887893271b3c4c9538783ee07a49c34c07980e4e1e9c38e1ca0df41bc58853038da22202615cc2b2605364633886990c4934566c88cfb046634526c8c249046e36423e8c55d0fa14e1e16182d71b814e160838f48a25f44bc1f25383840206e44fa5381833a02ea828c10921e6414408f431fa4ba0c7a9bfc111084d1fa68b887e8a6ef4c844d050f382124dda1a6c195069a43ca9bec4a7094204e4855474f8d9e1d3a9bbc39b0c0a11823a7c1990e9d4da636884f49b771b442764c0d981a36ea9afc20303720c541044fbd9362232c0cc88cb136226844da86d10e9d33067de8cc0a5e315749af52dba4ba0c7c4d952b7a0ea4bc44d94de9876a0ecc6f4517185124bdc9bb89dc91eb23ac3f4c28911ad1e7e668818c814f00e41c840758a064adc2d3850b00ea1e7c8b887e9048e) (q (ReplayFast.packedGroup 6 0x13d41b9864b0c0a42429e5c48903614f262d48545040144c689883b885bf041c16f53c78a860eb29dcc2e5040520d641a88eca75f0b0c6e153878b960aaa9c1c6cf14654d067ad85ad1eb13c3698f82bf1e194cce20b8476a66306540cc88a69b0f361c707532ba02206c2786cf0d0b5a3c3a98bc571045d4c5651992f7833223aa979c54307494bb60b992eca30b140c8c252d3914e0d5c477519987f604bc12f857107ee4662966c935096228c2965cfbb1fce0ecc66f4cb79f023dd41d98cb6a507218c1868814a4a3218c2ee8866863f0c7c47651df84be09941ad822e9a3b23a40c8892e9a27172c68948398912121c35b88391a3a11ec2218539218d47560d5825ea33316a42a28202a30b14142d451718be22c8a20dc6b10d6e146c2eb841b0049145e28885168c531afc35886bd0d5218a27e0cfc107623eaa89bc7f907bd44be302839b07ca1dfc3bd878f0f424944979479f8d7e1af413a82770f3d1dc635f86bd10224e8c3b850e981d20cac153509d80a20ea2735c56312fd36662b8822a98f70a848c248ab9b3208cc1258e6b1cce0ecc63d4829811e0632413d0e91b7518a685981ce852712bc4ed412f864e04bc149882711e90c7e47792e1114d083607e88aa825f209c14992b7213a209c414831f0c5244bc51c885f10c244dc097832706be280c10683451466066436786b10b160fdc50993cd2726289c3d092a50ea244545175137904e0c7c84e912f10c2217c314812f213a44bc193829306be20442449330a25f209c18f90f381ea24c284ec827064e20a418f862905261ac42c58a3b14724b2c3638355213a43cc5198199107612bc1fb8a2f14264a949e68a26a1e728ec1aa8a39143e13c4519509d947628e449892e1146534768ef84869a27203422b4b9d861a4b82414c827063e0a4c4ef482787f618a614983270c52200e437828711ad18a64148293064e27b45ce8287112a01d419382871006497440390c711360664314887306aa209c447830d09e1209e358832700ea200c92e8807218e0d5420c88930c9212bc2ee91968c530664363828706b212f487187a10f461d443e59137104e222c449862901ee223a5cec9dd064e27b4358830d259920a6149832700ea497441488451092431c07a891b279203ec4eb4829852601d419382871006497440390c701f620a444749ed93c20a1c44c494389be4b4c5ce483f8ff60bda41dc5dd0d9e344a314c13f0c5120de25881270fed20ae26491f2904f12f4367894304a2469a3f4c6cf278d0c7e1498327051203d448d87e9063e0c9c84e881125ee45c412882391a3920462b882288fd30a4c193828913c615f43f4431f8b560c7a405c0150182448a149c80b05261674519480b864e0a4c51a855d138d1f4602481188c5313248314293901623b4405859d11d6202c03a8327052622d440a8811214618a446c83152022181c2ae86cf0b161f449418f590afa065424488ef2792229a314c55d0b4e23842d085a50d6e4e249dc82fd0c522392405c59d101628e44058075064e1b4441392e5105627dc180883690734c5423d48378da220ac4fb81070172437c02c92bf106b03d4499482b8b4e16842d286b72712494c9dc82fd00b222045144827864e1674999480b90161674413882b05fa0c1c9c1482b9016167441591b113e920ae41385a700ea16842d28835064d209e405859d064e4d0418d897f035e4caa405c075064e4e1c467880b03324e4c3d2878f0b4a169c2c586b7104e0bf41839389109627b4851855d248243cc2be825113e220ac4fc482783320c9c9c987a50fc21b3c2c588370aba490431380a30afa09442ec882713f120de03a8327270e233c40585a10b4a169c41ac6b7277220ce2439008901706649c987a50f1e0a4c2d285a70b161adc40589750aba490485190f3262e09444bc882b9056209e4138b22905717242f484890229209e26a84891ad920968eb91d48833133420c482390c2202e1498820864f20ac8cc88370b32166c2cb832700ea1aa42c586b71072202c4dc899b107602cc2f388350c7a26fc188912f1345202e03a882b233220e42cc859b0b2e0c9c354858b0d6e209c321863d08fa179c2f68825101620cc411883f25f7066436593cc904f162c19391990b32166c41b882b107201d41888827106a4f2a413c5990b36165c2c586b71066208c41393a1104a11f441692fa90734ebc4654837a79e0fec8cc4825907220dc8634823904a208c86353cf864e0a1298ec54326394f361cd93cd09e946668cc89b2a79b468489053cb933226a44d693a113414eb628785150b5104be26d8159026204bc2fe92baa6f3136c591482ba33220ac1fd89b2a5170bdc17a81130395210619e928b067d20a62f492ae904f20a441390c6907f20fc420851ea62b4eb423c482b90fa26d44659199136601d407a890d275e20b4418882b218e4f244db482b864e46644d9859b0b1620aa970c6c725c146668cc88caa5c306549e35199864e26c42d592b7262a066436892e10d521adc27a87a50f1e4ebc8cc85ed07ee18f431d831108fa26844d6911d1351466619385ab256e4ebc9bc82fd1362066436884f50f421dec98a86b70602268485a83f7064e266497086b71352474c05990f1135a11f48cc5379936e4c541fb832713324ebc4d8819925ea1b4427a87a10ef6) (ReplayFast.packedGroup 6 0x189611e923a8c07085c12f4601a06e1d5c89a44cb8d9e22b218fc6cf25b22b2a170c6bf0d7a15c41179035011606320b2c2e102ca0c8a149c4cb0d0d09c62ed84b9232d028e097831f27b604bc8ea82930b36162c051827111de23b447088150d8e177446b88e9033647a49e687a50f4223943f0877b22420e6430092a120211806312860725422362138c0a30526166c2c58197101e09c44f28a37219e2774508830d0bba0dcc27280690e3228041a5864b10260e641f2877f0efa1e143c0870d0ed61f843a987cb0e0e1a8c08f83b70ce6364406786010c06059437c8324902704bc138880f01460c34149859b14224144512885d23aa4a849f74271901e028c0cb812f0526475418f81430b3608c40e886b10b164e4c3d287a10fc241c43bd830d2362204c2ee93291596180c41780b107ca1b3c3c6838101624f741cf808501f203c405286f50e4e1b6c0db81a504e2210a417c30d032e283407d8a0b254a135c507815b095e0d1441d4813832e4e4c3d0877b0d9e166c2c586b7142e219c05883e520a244941cc8a2b020220e423c480f8146065c097829323aa166c2c58863146a28f450a89e70d9613d43d0877b07ca0e644f09283279a01a48928a2913ee040497040a3814621bc051812f27ce0a4c2cd86b10b16226444d8895033244bc41787e98bbe20ea38cc31f0d3204ba378c35d04c90c7e051831f033e4f3c051812f04be4c5c045904323310c7e097831f06ba4f3a33bc0770405191e0d5825a8adb0d5c44d44f38ff62d3a18fc31f11d24c5418fc12f01460a4c2cd9091046207442c59331106a1b3c3f488ef11c2229c46b8813101e4b4c05884bd0bba19dc2799037254e1e943d087a30fc241c43bd87cb07c619cc323831f06064f4c2b4853d0a461c642b686f104e224ae02281b68fd3162c05182930b36424441a86cf248e1fa440b88191236249c05791e9061a17748d887a50f42247c3f0877b239a0f94495839925414b8641c92a88fd320d418687e8a5074044941859b0b164bec950d2a9022e20e23f4c83526621fa4923c0f51269424644a93e710e6226c9708898852704bc9f293db052539760848e5d23990a4e05193e524ae4a840cb90b127ae0a4c9f092cf248e4fc4278883b095e287c358858b145e4a948485247825e4f9434cc35b04c90a4e36781970d620a3c9f093930f4a1e8c3f087cb061a177499493bb239a189c34c924727b216b433792a505254a8609793e525424f6e1b091b4a543028c09793e527ce42c49eb889b24ae1ac40cc8265068a13c441d888f095612bc44992a525424f6c1ff8aa2a7cb028ca00925701ea4f92a00c0a324ae03d443953dfa7be22229ffc349069624d24f2c0b1015e27929fec20905d6080a9fdd3ad230a17e24f4c28f13d14fbe18a93eea7f3491c50f53f7832221ca9fac4af12594fce4f1834b13a53b6e76d82bf1b8d4fc61a58a02a7df0824100804b0c514fb63e5866e8a2f145c012501ba036438a4fbca3d273627da9f5c5dd0c4d4fa60768426a25f2264441888d112a224405986cf225d4f9e44c830d10dd4f7618693dca7bf4f7c4fa53e592624f8e147891aa7c328ec14789e2a6934d2444c53df851e27429eec6cf00d244940b59354a7b74f6444853d7a7ae22529ecc9d9051e289a9ebd3d7146542c644c90b11471495e475925710dd4f5e14789dca7ab13242148456a78b357c1d98d6ca73b1ac435493c4a3331afc35e825f0412080c18a82eb23320632984c48719814bee1868a15146a278451492fb147947de35886b7273946661979034a19f1b1c51b4e5b9e76396c7ac40a387f6028a789c10121bd145e35f86bd01ca45aa05dce15057e3c4a051c0bb11d6466409780a3033a145c1fb90ce8a2f466405d92cf00b2040451c91c1146502ee09780a3033a47548cc80730b16145c80882fd2506458405d8183202e045c87983e92612025447488ed11ca086c26f86cf0aba237c8fb88ef27930d840aa51f78c0a177490087df23ed4c26186930881771afc05d90cea61303ec94c84d71441145e051919900e2162c1fb91d3275a461428b88e911da1b3c2ae93c90bea238447785dd0c4e3d9c7f787e5062a4c2487f451787ee466409780a3033a433c8cc80a30a2e016408091c101f6287426b92988a2f0fdc09780a3033a46640398059146a1b4486f81010a2d4f260978361279d433e039851784be099428b90cea707086c04a50cf8d7e1af498b9035219d4b7609d92dca1e7097c2b893c88a2f145c8ea86b704be15c410d8329279207f418a901705f5188e79385ad1e49028e0518321a1e623aa051c835025e1b34051938311d2229c998855d09ea1e943d087e10ea24f4c132834506ba237c0929111064a0c8434c82b70c454f4e99888a711de4b4c2ee84bd0c461a648cb538381462c7618688348bbf0d1413240a3906a1b3409780a311d24cc42ae84f50f4a1f8431385d90bbe0c7c9e78b2306ba229c46f88e3163a132c47340a3a33220d40979383279e0d7405153d185ee07f417d40a380b21afc35e80d901b6028c0c6825f206b023c98b40a38d9a04048e0892f0aba064481a811f144a1c3c08b87e5014627ca9e7c265025d4e0e8cc883500b204bc06c80db0d7e1af412f826506ce0cbc0c6810123824c5607a892ea1234e0c51989df262a280c51d8a2709be))))) (q (q (q (ReplayFast.packedGroup 6 0x13a4275804100862f125bdc3b511f11f7e612824b16a9037e07080df0fbd2aa647c81eb16a91f7e5bd8b59180513de2f68b1e882316fc208421181061f7c27c84f7204208423efc2bd0e921c6c27e878b04211d2655482bc82cb0c0c15086070c9605943ef932882cb1d243a88164a83745540628c5ca833183c23954178bde179c28f413d86f216943614139827a04e2a0ac44f0911504e602843517912a1e5e4920b150d04e609c8024895305f4254511f827e447aa08c4cf0941503e32c865d0a3d503639287c2a28700ec8a1540b878605243ba879b098550262318bd296bb4a245ae479787821e5ca0343c389ca13841e1540789c2137ca034b9989c2138c2df840a8983138427185bf085e13045cc840a8983138426f8667085e1302a03c66709810f0627284e10ad20f02109c21315890f0e04283c2a80b05242068b9909854ec60a484c2881b138427180e108194bee1e187978f761e5a109d28916c1021e3c58087042604a436d516789b64bea0dfc017037e0a9a85fc569078d2cde29a8b369fff1c9c8d64461a6d2459c230473d81661cf2731c5e50bd62d2a730c3770c221b0a62ec05718b937a6307863c9b733ffc0e74d6185ae36e263ace611cc60ecc63a4d559aaa357c1d78d6c9aaf35cc6b083b3075e312494f8d5698b7316c6f493b098bb152c1d44c5b98c2316c1d78c5c8d271a4c85f51a9866246a26dcc2c31b714fe69fc827ca807453415454018ba2173436153f9817a08b29fbc5c70b8a1b0a9f8c6570685465632484b30cdd2e4636584b90bc2192c8ca84ec971f2e445c7818ca7df1834305851ea7d3183c23e863aa7cb2f6c81c83c4a1df43bc83251ab832e46aa9edc6d123d14f66369868699f30b0c67c53d38bca2c7a9e7c60f08f14dfe2c980af20cd04562818507022a4dfc213801707513b266458ec9076a3a8a9ccd39912fd38ae9fc888e991b323471581ef03c635ea9ddc3a525e64ede2a386c2a73325a41478876a6cf45e414085a725e543568ff802521aa012c1404e3583a6079c71a428383520a0a52bc389070a0f7a523ca570736291a9a3c503203929ce22d8a7308a54cf61a589fc9fc73f4c7fa848d1fc51cf62ca914f0e7a09ba998c9ab268e287a6ddcdbb1f614b964da92e51471346e68d8ea2a5471574951532d8a1e4272807c43b1d413236745900f1b3d2e4e75283b519192d5e5a38b9316ad4c4675284351d814bee1b0868ca5c3135434646f98d9a1be296cc6b10d4a16ea3acd14b229e1cf63ac873ca5a7001c47c52c583d21f0a952c56904964862950c1491a614a0e481898306a225ca923c2751ca548ee36886cb147548ce4978a37096e28b2530ca5b14c212dc4a84acb959625f2758cecf1d620ebc75251cd8ac216ca7fdc9631ff542462b890909d6714d475950cf8d9e433a8d8c19727ed466630893b6907b186c41e51218b2a44820d3c571034d107e309841e8f8714bc3e144198cb210628cbc61b26cd45562a5932c879f19741e750ad86be42b2204c383081144d67458e81075e3a0a828c04d26791dfe3bf93689c5738ac0ea8dae8cd71514335500f83b2388a805c00f002e01ea38ccd970e313fee8059051201e08f46994d979ff6365c67e823f1a2d365e12b8d96a25f023c19980e902814406008801900f543ae02691d2a17f36ac76481d91c4d0fc62a183f110fd394e0258e528f331ac435b847b02f612923afc7990ebd39a621b8d529b7710d47f14d91887e36424fbc9f71cd12af63688abd1b75429605c80dc99eb15140e449f1821227c22dac6d121d616d2647ccf5191d42462a292c4a0df338463681d918bd4146805823f201d25664ac8961115e03ac4b24d97848a09646c94c51992207c46d84a0d98a228324fbc9f71b2e09146814c51848a095c6284e699cd235bc11e8e1087db150c1f685a8a06b3a2c74083b518fd312e036811e988b31141d78c4a9f8f0ed41d88fc6811302249194e1999ee05246d64e079c0e10dc70c4cf599ea4e649884f558a623872633c1ed18cd37ae2998ed898df14a47fc4c4f9eaa31bc6308c4f03c6315a637cdeb03de07546374deb9bd632aa7aacf5503f207840f68d889eab3d546be81e51ba93d560f881d71c693ace29685271c353a76294852f0a6a3eba729c545039537ae0ec8c6899bb337421f84351ea9337679c84371e5d3326664843f086a3372664ccc9086e32fa6c8c4351c15346e21f8ecc991f36446478d1b18a536466c890a51af536460f881d71c55358e64781ef18a5347685f8437087e3a8268dc1f103b2319a641cdeb086e37ca62aceaf19160ecc7644c3b832a41ba61cc28d11ad2b2e519828d13b928a65a78486942b28546478c85075e320a50aceb307660ed474e4a0f991636ac0f88ec8941b30ec11f8c389403313462a8c6293ef08fc68d49e78a5e148c70749e584ea3662456c11d1ba120e61f8906a906b3e9c7f884331fb5145e0d68516905f038436f481384ae4402407c5d527d11e162b5824501064554050423b847639223c0c963064d08ee7fd8e53047636c2120c2411ff6394a3bfc6d124b50a462448291090d1df67b282571ba91d5e9988d1c8ea7353412b8de28e33353c72f823d1bc91be69b4855d24b51af67578ec9075e3a8a312cd2d1d9236ac72785290c4918867438ec90c423b32351c3b11ac5) (ReplayFast.packedGroup 6 0xff2a26c34b04c20854427445f8bc219ba201c6f910c5042e085840308bd512e800885aa893066c06a94118e061e9c9ed500187120e2c32a94109fcf13448c648098b4e202265fc84f0c92447c42d469587361a5488e4809870e0e2406283f28fff214c3ff8809197e0e141c3848119b73eec7d183af1fcd32fe65f83870716336c307900108f5336e404851b0a120e141c585f309123f5c7d184331fd532fe36a868b0d6216ea404c85d231a12b442d47ff90a60fec404801b070a004c3ff807700d232fc2188435198532fe1c2838b19b610ec65f518d826a46327c7c3b31f1d1a3e062868ea88f140c28786dea837506c3974f5183d6079c7a8544587ea31727c5cde505ae3e2a9c9d39305a62e7a9c9c2bb05aa37129c1c4d508b143668c591d3050101ee03d807d16770fdc62e407b80f601348c591d3050202e403e43f986ce099203dc07b00f909061ad90d880f74e4c59d9445270601641cc807b07f222d44c086cf03320904898407b809a01ec12f91c304ca2d1c93c83a923a614342a38b5106ea0d7436183fb0db151168aa8b3b07f650f29d0c5470c3648929c9c97d27072cec8aa831b1c694c1e09d9382a343158c89850bb897a065485d4b3b96760fec1cc83f7116a2b2c0cc91a0a46f1b4c31e86430bda12026c0c5470c1e48925a3c575066208ba59dd155009a33cc91b8e351b022d1c59d8d829c6b38d49839392a46f09447214b3b87f6036406d804d24f20f9c91883a90a1a01ec8e183d707b64adc132825f16a248dc1978b3b23e53606013807a968f45546878b471b01343e02691c8968f33cc04280c901421bfc3b28d0f168e074c29a8391288a10fc7224b4799e6343c9d092b5168e511631b8692a7431a4c31b843f1c39343e0ef81eb0a4e0e443498637087e3632679ccf303a64e82679cd0f03d633caa21c367056146864bf896912ea4da46b0d1a122412dd66b08b74a8830c044b6543da87a4adaa1fc107060e473aa1eca93025e4502a1dc8b5052e21baa1cc5c90bf54dee177937aa86f1a942eb54358da6190a922c505248950ce2678588a86327d418088eaa85f37b421a8e04a85b1b4c2fd541f8222507a999c60f26653ace35b86a90c853a7674e8eb31be2148c6f7542b8bca17ac28f5429930228e414b8898a84f0a5c4bb542586ae281aa11c61b062d45de1be803322ed0dfe1bf92569c87390c0ef81eb1b15390e70d81d31c85508626a845aa83f183c23b541d93ae0a3450f53d593ae0a2c4474e3f857637026c0ce3f1b02077c6f74e3f83d6074c71d4d839b0607ac0e98e3e9b0737fc0ef8d82981f145460753a183be341a3eac7d513be0a2c44b53939c6a35f40ef8dd4a71f4f5422d4e3583d638d2994c59d01454ba60a48d06a4eb07d40f38e0ea4b71fec82551cb8b364f1a8a0c0b9050143be14b925e9cd745049b44d33a6d21e943b591ca8fbb505c9f442538ac21b44877424383364e4a120c55d1cd508d61a28243046a0902123c34504a6091c12642538fba36c41298d3290eb0c9c2dd486da4b621d4036886ca4b701ac03488ae9fb7186c9c74eef857e39f25bacbbf1be51cde39b8b7482bf15740af4c0f84321fd2604c3e725351cd639a874105392f961f38c5c973f0afc1688eee86a306e4140414f824a0d440a744f389e6412a5bbc5050a2a17ea5a8c00d22252bce579898296733f9c2d68fe895e70a5c44d4aaf955e2d446078af304ae00c45bb86e506ea0de40e987c30e361c8c3c586fd182a2ce491a922317c92dde5578b77029230225bbcb77173e0dd40a183670d0a3f6a60ac269228d2dde60a82bb152a2dda8bac14722d74ffc4924c1585aa30527edcfdb1829454621c92b4a1af0ad45c7502186ea0d9a7edc2d715e53d5696993f69c4713a48a8482b882620aa633c59d02c31b542dd40d7822e186c82582fb03720c6a068c0d102c2035a0afc6d102bd30a61b8810702dd1e5618d82f8892f438c3ca8496984b31749544c0b858636ca601cc931dae0ed47554bf58a06143c2fd416586960592414c227011620a25f7c1d503ae31fa5eccc671c450a3e14785930da2496c9ed4bc78da245249ed4bc5893210825e0c80f169d2efe6b082bf1ded2ebe8ba800096d714d42948f3496ab14b429385311ff12d1e2938f54967711c40c6428383560a0a598d2a922aa465a590c377021e45ac57ec61105ed2a7e8af81548dbf431c2dd41b58dbe06d211cca9f04be08e256fc0cd01412a7e56f8b47153e2bf41bc8375246a2ebc5e38569047208c453a85ad17812bf65a386e503a62b7a53ac52f14ea1f0a55bd2e90e4508e65a38bc704722a7c128837713420dd44d3837904521454113801d055e2c8211ccbc7168e2cc455b823915f92c861508b6a95fb0de44cc4ab78dca09a45984aa99f4e10d47ed4337866e2fd2541c59527411f7e0a4814b1a490dfe18093de81bf2bf45548b3b177e037c1ec8bee81bf2c845418b3b177e037c2998c292416302a06fcab7010a2c8454180310fbe068415e80df05ae30a206fc72324f22f641bf80df0dd601149694b3b956e00c43ef8535057a1c8c3b18391085610fc614923f086a300a590cab716aa2c845ec83b311f12c860f48bc500621f7c27484eb21ae2c846128bef24ea2cec1348210984b02141c080cd178a00c43ef81a101421bd406f86da978b)) (q (ReplayFast.packedGroup 6 0x23ea0acc6f50f761ce20a7c031042104b622b868508a5048629a82bc819f150449540979f323ea421a8fdc804318f43578688803738d4646401380420dec1c2838707161ff442483730026219c00d885d09be033c40c8195024208c42ef829b07ee400404b83fb10a2216c43084b10da24da495393cd0fee43fc3d0839d10aa04043bd847b07c617fc30783bf0f6a218c326848f248215747ce852d2089048600988671062512c010884902422144059859510ba033c40c819509be006c1b983870716049c25884ef0f421dec89086ef0736040442a83fb08f621843078289080504861fb801a819f004c2a88866812f004c433900110b6006c0908127025a206442784db06be056200dc85d0036218440380211092295c2558b3f0026219c04b84cf10b5025e403802100363b9c430819b1092164c25585b5012e1b4484291490026497c2918b4d0f4241c43ed853f210e15ac3c988670ffa0dec26d9045103219343c14097900e066c00d88610da2008442485931dce02bc255908524be4a9c3d387030766035200dc0211092201c057801310ce0dcc1c3838b0daa0a6c52b84ab09b6133c40c885b10ba064c09384e107ea21449b187a10f4e1ea43bd86ef0e060f941f1810107362154274847b0bfe1abc35b824f10c61b3c3da8943091e213c00d809b0de220c200dc3850716033c1d88d528027295c00d8013012e206426b85e110a5006e42e8097103212ac257814e8027295c42e86cb08be201c0cd90e30f4a1c343d687a104c61dec42e88070336008442480af0d96137c04b881904e20dcc00d851100260e1c1c5829b09a21ecc42d83f510a20f8c9e68855169e073c425881500ee4574614806905ba1244635426390ba1b2c138845f100e066c87187a30f9619cc1a287a120e20084424838910c215f484388310416098a22fc85d0d96137c04b881904e200844248373070a0e1c1c583fb10c2164c2ef83f710a213b487f87a10fe61ed43bd90990bfe43c41a2885508f605ec6ee438990ba1b2c04b881904e2117c8c6885b095e0e24893866e87130e24429845f070a0e2c2ec8458871310ac42e80971032117c8c6885b095e0e2443086cb04e213b43d187cb0cea0d143ff445f90ba1b2c04b881904e212ac26b885308be12ac42e86cb224d0e2642e8a5709560e2401088490b261b2c04b881904e20e141fb84d710a2214c87f87f308bd0e2601088490b2616ac4038ee7033616d204bc09710b909c61c4838b0c9632fa04bc29b012e218c3638271004221241b983890716137c0ca84bd21c61e843d487b5240232fa14dc0211092164c2ca886107ea214204bc5df10ba1b2c04b85db10b60a6c42a802110920dcc41b81091029177e0108849015e02cc40383f710a1176e42e83890716447c4fd884e8043008440c80f5102915665ba8c0d075e301a28dc481175211ea04bc0fd10a500862a8851b0d6e025c0108a5709563f9c42d88670bb6218436480b92272213c0ce90a500b20e1c1c584d710ba214c27687a50f421c343c987e710aa2d3c23d88151096040418091ce8a37025c01080b92272213c7f3885b025a219c2ed88610d92202442885910c960e1487d820b10ba43fc3aa85df0649008604b83fb012e154443385591062202442880b900420e241c588610b221b242be85f303724b548a091230d6e447c42d8a5706aa146c25591a706521fc417a87d3062204bc59a45f39062154443388610afa202442885911046295c2558abd10b9176e1fd80968ab3025c1fd809710c2212c0ce80b901ba217402c86d1102a0c049904551870a0e2426d83de8a3720c428d82471842379228dc831048e3a62284c2d7173d102617681cc873f066441d429b88fa0a6a1a6c5911605025e04b859d289d0a6e3078b7e84e30e1c1c586070c0a212c5a78854849f3984307884b10aa043483f84ee812f0e141c4809707bd053e8c6885a812f025ca2791fd09b6219c42e88070336202442884d110b647ac3d387030f461f2c32486cb09ae214c43185db04e246541a2814f289a20c20a7c259049e459204bd44f09560d3440c880710ba053c04b80cd23fa0e7c433911105350e7e28d8509070a0e2c26a85f91a3a214a14dc51b0a121994300884f042a17d49288e54812f513c42e880703362024428881926c61e9c38187a50ed612ac0a78099012e0d3411885ab0162099c06a879103a247f414d873f0e8a1d8c86d87bb10c6217440c93630f421e4c3d2876b0f5a146c284838507120e2c36a88670db615442ac839f10a613742f984890bb6122c41a90bf1f990e7e25587fd085613241c8885b076e049c324905f077e12541cf84088db713943fe837b070e0e2c1dc90ed073e215436d8b4f0246212c61488148f23513c11885ab00360e1400983870712208403c874710c6158c8408cc119aa33b4987921e8e8f1b5c86d414f869a20644048851100e513c42e819b0162053c410806b019e1c0c3d384ee829f08c44048851033616ac058826707120e2c0e891fd10c61b3c9aa90e30f461e9c389870322ca0a6c3a387c926c21614332814f109e447c42d92510f214d861c2838726c10d3640c880910a2201ca27885d033602c41c2838707120e2c418809b23fa218c367935521c61e8c3d387130e060d348b2884f223e216c589824f26c34d846ad544f9012) (q (ReplayFast.packedGroup 6 0x1c0538b8711f20ed453683af1571029e003893d0d5613a435c8ac712ad0026003893d0316061c0bc818116f62d8c004844f171d00260038b63127a10ac56188f916f64b4c0ec82bf16ca14a427384e920ee2e340708a690d72061c0d982f90b960aa41948b2f070600d45378a6d03422e1c05392790eba1d945c587270e4a01147ae82bd041e00225bdcac3000e2d8c5b9c2d717292d8e1658ac2958f113c9314ac3958629bc0038a6715b22b8c5638b59859e2c32563d20b15ed2b0e47c8a6f14ce49e41d78ae8957349e45c54aa7927a12ac2298b5916f129be003893d0d561ae45378aa715862ae431e4ac394de2a9c5ac8179030e001c0c584e90302121c86b8b78954f24f45538b7b176e113c5ff4a6f80b2001c47c893d0d561ae41ff8aa725a60794561848d158e29bc32183b5089e2e1c569c2cb15c529be47c84e9090e29bc1d98bd4958f24f45bd8bb3089e364a561c00725a606cc273820711792a9e003893d09561aac27486b90c7a121c22a44238f761e1c2114a6994d20b2c1688b8294d32b641638adc94b3099412f821d06cd292618089f292af001c0c0818b030e05e45c749418316061c0bc81811281001e0038a4915ed001e47c86b3127a001c0ec8957089e49ec5ff83d918262acc5f485690f86410439c4a4996e61aca4abc6b309d2255c31b848692af24f4255845316b22e02208d0bf000a1042359cac70d660b5c56946b394d223e42558179030229240a4815705ae12ac35986ab0d0e2c242d6866712ad292625586b303161aac274817909d60ff43438ac301ba16b4333927914b229241cd8aa6958f23e46bf84eb16c62c340f58a69158e0524124926b26a5389e2938e21806e0e4249ed269249a23e449e8de5a51e49e45ea4941971e047453e493da4d20f644a0923f17fe2fa449e8ab292831aac35984ab0d0e37947138e211281389e27384b51c4e12b425989549c4f139c25a894f09722522710ca1d09ce12bc50d4de58956499a6c9cbe9091a2ffa5c0cb79057e2bda49bc93717020afc5864d7f8a4a14a45864d5389aa17b48614d178bc212fc3394d158d964492304c6092715344e16b93ae9a17080403e46138c26044423a4cfd8caa4cba67cc6f5164933b67ed831499ab33dc69082c11a6920d67478d9f058239b200cc019106a20720afc30302bd034e0cd80d2999b1b442db4b1b87662c6a661c593160532fe268813518d5015602a91629977067426b8ca3966e055a646c0930aee08aa635c19d02ad30866f382c31b6d030e0618024956f049c0ca84968e6b0924066802d156e4b12309c4732552184c1554237846e1cd48a34c0f89e631748cb4c0b8d6e1aa431e4bef86c2056a5ecc543276d004e009942a978f004ca234bc58026463a5cfc013181d1f7600987dc96ff004ca0b4b4b8026503a36fc0130dbd04e60098138953f004c54f4b3f8026435259bc01322bd2af600993ee94af004c73145178026145a506c01325b9280600991609287004c5a5492b802647ea47dc01322fd219e00991f090cb004c8fc48638026428a430c013218d1fd600987f490bb004c841485b802641ca0aec01302b92156009906c90a7004c80b4851802640622fec0130bf9009600980248a3f004c28f484f86964672422c845200d213667c8d0a9097199c2c2478184ea097c3c048498492092c6ad48458492092c6bc48379816367241ac1d10352440464748318bc212e4339434f8a0e0d3a138c2711039208e1a2939290431b947aa481983a62fba129c19904a50a4e32a82928f3f00e459b423b8f3e08ea090c0390241205e23e93328ba317445e248098b3a0d423b8c655273d19de29891508c17182c9e946478336406a20dc51d08350d3e2878d12847715c43b842338c8e20b411981ad035608ec865884d068e206200cc0190352004433b427185060a3442f423b835609c440c81a9101209c440c81ab069e364c72f824b04750d3e1418819035609a411d427190ca206411881ad03560d641a78271102d2066323882c902b00cc59248099c4235fc11f8e36850721140d481ab25aa0a0a403c2b51b850a0e422828307fa06a40d5902c8fff4fc41b1434f905a21941a7884c850703142d38282846706ac3ff823319fa08dc6c942338466092468b47ff83563922338c6c90afa19c23fec39b22b51fde23191788fcf07940f88d848fbf11f49e747d58c5a18cc36147b5887610d47a747b38d6e1aa431d47918c1a15323c1c17502fa055a03cc03b00f112d625a84bf097629723a2c7df1d291cfe0ca819311291bc63ea93988db7045c30d934d255119d650f9427111d19bea1d88ea8c9b193465883b31edd19361d883af1975181600985e70bde47e22f9c47b0901177e3c38abe8bb73cac79a83b31941154665183af195515061d883b51e7d14d663f8e8b07663a0a1f2c60907c914461d78ef88807164c201449197de2f62247ca0d1401117e1da8e64880706cc13744018c220be21f2c40127150f8e6618ccd075e339a1dfc4d908b10e760ce90a4871334541c4438b83362f1a1c4ce471b3e08f4691438781720d421c2c59527990dee2b0906485eb0a5c83342dda7da1e8a127c6110c7d076e1278dec83ab07540f381db1b0907566d581d51c4d0a6e30882f484e304cc19d42639eea0ebc7c0424f9bea0ebc70742118a6a) (ReplayFast.packedGroup 6 0x106c58f4e8384ce0a0c126823125aa43ec0de81b925261ac403a88631816172c2f292b29ccf0afc7724e659cc208c40979141037a06e49498e63a0222092242c42b090939861018e5f04ea082405c8379049a08c49af92bf06da0d8c80486571b71397e8668c5d115521264e3807f076a212499d92c09c9b316c1258bfe9c9318bc31a818c9b97088c5f04d419b9237541d78dca852b08c49728d4126960a5271bcd550492076a387cc5f1c1e0ed46f642e396ea30ac1da8c06852b0a5497882e3020e225c3a6870f2355106e038807304ce0a0c11083290bfa106c20f84809c67007408c429591120a544fa446d88da121a6f3c32f0315379618a8db98c6218e40c6428793a20a1c4444ccf860e23a2663c28913a131e68cb848698ef05ec50688288de70e9c43f846b0de6062a433c5fd10ce025263ac6ad0d7e16ea1a0c233141a0d025ffcfc51f22331c1d78cce88bf31d45ff845f18ed2ffe1d783b118f119363268bff1ed536562a688549b27302c8fe4d7f9ac647f480844098a9210226b2c6d50b7601d409788610bca302a6b1d4311a820a5418088889a8321bc14a88ea97070c345c14d1983661b940c588530fc5341636986889967005c59f4c3388fa45e2610c6af0d4a18f260cc04d18ba4362609c11903152ffe7bc83b519652fa616b8f2897c32af41074bd9a3160ff25eac85d0a3d0936869824c97a311ac1d34bcf85ca48b25e5c2cf1bcd2e0e4f08289147120de5c18836977714dc2249438976f2edc68485231a0d2ede294852f1aed2ece0ce813302ad234616582cf1b65233628a82a89193232446388cd150623425d3cdb3200a3b625d2c2cb059e401a5d0cd05238e36b25cac85108f52e3e048818a971b04e42524b8b85960b3c7094b8784be0cbc1324b8385ae3bba5bcc82516f12e067a781491a812dee16b8dcc96f3475c7464b0d84623fec5868d1e909741544254b738062484c5b3c03117b52d9612b856914e92d8e2b4935096b342d48084b539b4a393411e8d28965f3a1c6e881d31c652c861cd8eae96330a344f14b0fa46a2c368f9927296130b4456c832b05ae3e0a57bc6b305552b3e4ef8a13070a289a11fcacf047e359411e8e66847f08fc12b8d1895e315cc1eb49c38cda16124d2c9c3137a267c54189a495d30a2c4ec4ae39b560afc73b4abf8b7e2afa208cdb31b4e36c46bd8dad1b52068c20847b184ca097c1b3833115b914063fd85b920ed10462958569070212342df87b10a021dcc37484108853219c012842915bf04e41e8809495bb0634343902095b30b5c15f8f1095ab33ec0a48dd295a70b1c6cf4acf9a0237e41228d94958f334c1d98fb4958700a456f410f821e03ba19ed2b106792ae60ce86aa8953142461043d587aa197425483f294d329a40f481eb19dd2ace19487fa8e2b13941b8810d0e2a4472027c053009e062a553c0ed0baa2d4a548c33303152a2e335941b22a929f65d282c116cd29be3679375206650fa536c08f031502c6058859105e929a66d98ed703e2324a533c275262d255e76a8ea9076a0ebc64890eb1d6922b66988d27076a0ebc61e90eb1a5101564568c5e800f001c02a494d800e2f623eac0070fa925060039402927b001c9bd4829800e20a209ec007027924de0038b209243001c5e548f9800e500242ec00727ed1fbe00393ba8fc7001c6dc46c3800e3982360c00718651ae60038bd08d67001c8a646ab800e46f2073c00701cd13ae003907c84f3001c13c44e9800e1f8a273c00721650b6e00387ee841f001c42e418d800e1b0a0c5c007031905e617e90af03e6358a06fc28b1121029e0038055075100260188b0e800f001c06f8009014e23e41d783dd15c5029e053800701be13a40bc8181889612020bcc17911f20ebc004c0a7041e002493c88f90302062c1da81788317001c06f84e909d6062a107c0a7000e037c27484eb15d249e447c8a67076a2b8c0c5d2950896140c58c400980120b5c5f0418180120b5c545417980122f3a053c00918320b5c57b40098302002400380df165623e40c581790302001c06f868500122cac05384510a6e17ec2e58b7883170604004800701be2cac0c5800701be2eec0d0c4512411062e47c81810012001c06f8b2b071a37920c0c181000e037c0c5844d17420b4457b418b8316060400482d121722e820c5c181001242e457b418183022c341688ba683030b5416b8adc8013002456c800903022dca0c3c22d0a2a0ab20c0c009014e2d9400380df030e13a435c84eb0b9623e496981b305f20aac00b8a690d0a06042818537075a2e1c1d78b8a8303172c00380df0d561ae40e385fb089a190a053c29f0d820afc00480a715b105e653e83b51775029e14f800701be24dc5958b808013002496982cb05fa1ae40c381b305f22bdc17e8a69000e037c0048685251a139c22684dd02860b2c15a8a9115e22b5401785cb0bf60aa429b8b0906522b8c5678435250900261658b58800f1acc00480a7060224f4003844f014e23e496981e3001204742158ad31c4e1d7439380cf05962ba493c8a66800f029c47c92d303c60024003893d085613a4275894102f22eec5538e2705b61d7439380cf24622f520bcc0070d72061c96981b305f249ec00386ab0d72190c00480a7095605e40c084e707b2055c5598d93029225341838920814f)))) (q (q (ReplayFast.packedGroup 6 0x16961fd828886d7236447288d715062382144c07504624b6c804807506d61694144807f00e6093411880db01b220941008963249e31dc0c5867d0c22070408b8853090248dc1b2822516fe2e9233ec67d11e9169603a836b062201fc118824d05fa23d402c85a512c608a451992f7201218dc31c89f5020e4c848e7923b0e1a4e42144c2830512217a2d2c07f00b201d414489dd270a27421b5c23100ea4b6c1b5807511ea2e0c5bc436ba012121c03f823112c606ac03a831506ee045c06d80d918ee062a114c5750451070e2bc8614826f1984989412f826e062c072834280ff01fc0e186d50b761664118812f188600642cb801316460f74424407f988601d4118807f050a070c36b85bb0b2e1ac46218019178e01d411882030b4a4c7400a822b115501fe03a8c430462070c097828504120bf42dd824d068a080c35283f518ba22ac7268c8d07ba01fc1b58f9d00d2200a2d2c203041216940e74d01802a38ca663c469090d32ce825917884530cc41144c458bba28d2621c3fb038505de0bb818901b92cee92d903c8b4332fc33141c383860ddc03a925d20ea0934118820304120c4417282ed025e2cec4558c430b420d8c32b818d0d024e32621c231049a0d941988c42967701d483a8203167649720e1c07520ea09341188203041206cc91686e51156070c915865706520c5436984e7039e00546cc8e492719070e03a925d046241d4101922d1156070c7e24c43825e306e36c818c96b71abc19682fa939f139c3f1467da8620c0466345a583661b941768311025e06322d0d2ed257e06741af818910510cf633e8f28852b4df421041c3a49e4aec95f819d274614343f14075852a070c4e7807521ce01f203ac295139e01ec0e18267050609341188a9321f64b5435486b100ea04bc2d285a100960b6c431833d1c6e004c5ad8c1f0ab1273e60d81c3052a08c454989cf25a9306e0e1902d139f070c72f480b8c2a063219ec365054a0cf2351c50d216d0c6600a8cb284a3354c27b42499b6a3762111cc43188a0ed435141c3852a070c128807c8387088c2ce83190386093411883f5049231741d483a7050214347ed80bd18350c6614a822321b61b5c18c460b865e347c1b4815107bd09264e3824900fd0c6618c9013104909461fd82228497399c6eb424984920ecc9ad824b1a01088e6e18231052a2a4c05c824d04460d7c26d8d1f257e0f7c8e4804b1015088e118824d04460d8a124c24904a2271c4e7807e844708c414a8a931b86099c141824d0652088c1988f6b07ee401435b8075025e09d42d2886305f63f6c009860b25da4a6c73085d6a00b3f9c06b88329fcf1b4c3614f6b852a09346e1833104622a4c05c83131c6e0a047b58295046238dc1bc88251092404c1ee86d320121f543434f6b85b6209436990129c6f16947b54dc384620a5454980b9049a370c68f8369257e01ec8e1900b045a4aac5338b3f0a1a145401d90b71c6e0f7c26b91e7169e12027e2c36d0499370e126832f065208c414a8a9301720de47e2819d257e062c275807b237247244e38e370ab2120498c811716f250c416582b50b5a370a7e2c24d04620db27c8c46325e5388e13982fa9aff139c0e64d519fce33fa621cd511ab20ecc6214613a0b6184a524c43f1f5903be0778024852b0a544b1441b949223a214ac29518ce106a659c00b1965185e71186170a3d2b6656c93b51c25106e126823106ca0ca47c88295083640bc10081831f8a436a20dc41b1f220a542ce81bd03724a4c6bf8824a00314541164fe79a020ebc6834de9891237a42404fc58d4e1b5c9e883149f3b226c44a8899112612bc9d34f9986620d92667d3c5188d27ce4f98ccf14693e4610181b9052a167410491fd06293e0e03488e89f0312b425c8a309ef3066443741198bae039c20a81189eeb23e422c4f6b84ce0a0c09785a11eab004c605465f8cbe147a7a7c6d319f935a621a843f1ad13cfe07390aa9e531a0c0c64eef89aa0f7a773c4d521853b960a9819e9d073a0c21d843d1e713a0e799843f1ec5399621f843d1f45398e4a683a88c2b186430a851e9ac704e4253429588360a5410088250372358a730c36d164611041cb85589b97099c14185a50b422dfc3d945178ae6063214ac41b052a07f45ec429586f2093410182090372258c3c08295201218e431b8db9108a0cc44a08d1305ae09444264295840606e40d982950837145c73080b904ce0a0c1bc8963083608040de81b904ea398c06d8e651402372c0c54e6592c6099c1418379049a08c41b683630da6195c111818d00262da4861844b0c81372e1ee9298883701c40398267050608c40fe914100ea04bc80e8cbb0835145e730824d0462399474185171b96088404983df09b60d926e5c517033a39841338283140201c403980b906f2216c80491b90901145e7308e651d06145c1008275037a093411890091b963a5611083629b97099c141837923521f5429c836d1b960d8a28bce611cca3a0c03880b904ce0a0c1bc824d046207f41888cd122821adc35880750b4a1684431841b033a062c28b801d044204641b282a700262c7c23385d68a2f099c141823103fa450403a88630d621adc05c807100e60de42fe851701ce175c31b90088837099c141823103fa450403a88630b42169435b918b1d0609341b683630026) (ReplayFast.packedGroup 6 0x467a8a8c23122a148ae19390fb256d486632b85faa4272bc491786c28ae715bc2b98db89e4b00dc792508d8c6e4232902c2d71b49480616b8da6a3ff0b546d951fb864e0c6495b51f9833a09028fbd0b704fe0b6c10a908aa3a3367c16b8e8e8e5747446d74279827a1cac13c4e919d2222d418689809aff012c92386c31afd47c610a8366a3cf41cc15651e383b20b5c71751e18aea15c472451d7a0e649ba8e8c2d71dad473e7a488b4a38f158c8918a38a37b448c4bf4ff5887e10ec7fa480b86ee202a849c1471ad50a361468930855f0ccc84982aea34f127c22c50f1843243c2351c0d901b63ef412689630d463342305cffb0c162e0a78fd0cd1a3e1a3a182c30512b500e601c8f1ea34300ec4298f9ca32b49cc4159234a31f3d647ad85ad12fd243e487938e9663013460c8b31074d46360498234860b268418288ca89371afc1ed84dd093647da8bfc18d22822d1a7f7cfa5087e3fba8b2c2971129458ea0e8976a2c308bc1ba818d06723ef224dc46709363ef28afc04d1bc1457635786a50c75456e76b82d51d2d45466468ffaa29b15dc1ef51498a524d4a8a3ce81086a3a124b7d0df264225ba4cad275276526264c48995131a4744460512790c60a02792c02f1a4d3c7e0198cf69e3b3c7c79283af1e39448e2b0855d13010a36481828d123544867d8843d1f55245e0ad8745122a245c2af890084ff48140259203017209fa3e6d2430f9943c60e2851ea1db1adc17d50e79d9a0b0c73b50d787f601f2794c42b1e513bb616882bf1dd943566d782bf1cf1434e0178d029a2f37fc15f8f00974f1a4c4ad4ab782e60552422c845174d20c62588ab686af0d5c68b46058d9620c211ec8cf0c09053e11e814e953f08cc54f4cf580ea40c2621cc4319e92f168ff8bc490eb01d443a4b9f8a0a2e7a867c03325090d3e28a834e966b01d459a500580ea4862432c8cf10c91fd646787f4853301d414c429d80ea0a7240bc5d320090f562cf83d48f3f01d43cf41118222205a467c8cf0031139e0d984e6836b068c0da50cb8d9e4682863c6cd23c1021e0d28086968301d45a0493d86ee24f239bc2450e6d29d612b8a7497230d2c5c850c1852e4dfa193c075064d0c3e18788989f53368c75482571a4d26fe4df895a9f473e8c21e8fa89ce3368c15f8e70a1734f544bb50b39d560b5c6d146dd9d963a8c72786dd1a5942be9868e98a14723a4184897ca107433c3658a3c8c2b4c9c67042f38c2a06a4179508184ca41fe5c38366a0fb097c839822e9f4310c421d8fa0a0eb079c645507384be0ca4132506f86ae24ba836c5d526d61fea622cc45146d04b61ae87fb0259401e1868a209e7b401c79e506784360d0a832c35d045d417e074818aa0ab2f6c8a98f22a08b26044b6897302ca260a11bc269046d4106153841f05513e6e5068f9aa0674c5c00a8628a0434ffca124f779eee32e280dc85108ed3eb603985fd10a2039c23d4bc78daa2f1c2dd859700261eca7cdc08f045d29267d68a491f353dde7c283b31eed304e5a3825e85bb1b2c16e90e293e3304c1b586cb21ee4c844f850198daa1a2c96f90c0a02f46fc36a8c7523462f1c6c984e90025401e1d78f5e9f7b036c06c818a8c2f185c0c64d7d8dae2f1a67acfbd136d12462488d9f18ae07746be4c6998b60b4432648198b3a33d2248c491103207a40f38c68a00b0cb41545003809e072a7e2c1f703d6317a597c32d124107560ea8b2e9573400c4688e7e8ffb0db455c83648fcf0db473f470ba0de1f9c72081d71c1d047e084811f0ffa1c2a57ccaf91dc1327e7928dc703e2327a3ffc7ff06d93efe1e9851e9f3b121c30d82909dd737447ac81f1194d26fe96b89b4937306cc0e484e78dca139a4d1d29b1dd5266e4cd89a3137e2a0c4dc4eeba2aa47b41d24bb397660d92639ce4b076a31ca6efc1390945261e77582bf1bbd24164c389049eeb05ec04a88529ed70074048890a9e53109404b4e9986ee214c012818b01d20bea609ca1713f228ac54189e2921713ac60945a1897612e4485417982f2478a1b4c5a106d13a46184830b11d9395669a8db3047a3952733c3750315253e03a8d271b4608f472544ad895a253a730c0e708ad397e31e920b0c85393636d84869c6f113c2fb4e33812204e41eb4deb987e315c12b8cac97a339fc6cf82551d19001e0038bd1031531e618d8c7888bf088c22f824517fd379e62e83a5253647b2612cc251fb52a461bb8a909b87383c0fc8c5e9523045c548904a9b6b0ed464847199d2e32041da8e90846b08d438c4d259a62349c1d78d2898ef36bc6d283af1b45310e1a9835512692e966d082d71d352e0e03a82471b42349412b8e9894bf149c2918ea893eb33b424349ed8a5e37aa30ac61505ed258e047930092974c2c3d287e127d523d6a1184869157185417d485f90ba3dd2414c61b062904ce09983648cbf0d0c32d865e900730345ba83b1185516964998303123d0a2642e88f908ad0a1e52f84bd095e252a0e1cb23041d03ae35781c280ff3cdc65683b11e8101d603f80eb00ea01f2126cde7105101d6075807507f641d2075d0090b4a0a2403f80750462258c42491fd00ea16949d489ed00fe016412682312086200c243822b044e03ac286832910be07f47ed828690bf0804825924a9093410c6cc48259f7e3fb233ec4bd27e9)) (q (ReplayFast.packedGroup 6 0x1f406c80db126e470c320847d246e0ddc3978187223607d417787fb1f7a256422c41f581b60bdc0bd91b92885061e0fa893d030d07d617b817b23720db415841e786ce07d40f38de322ea3542120c135099904fe120825b08fa18dc03e823b00f6435c189837708224adc2ac82e7027e3ef422c826509aa0caa208c411047601f412d82410c6e18e418992d522820c9c10a92af07ee470c1328367197e135c90983de882308ec12d824106260b9431b807b0ab10cae195815106cd0bae28088a28483435c12d83130c220ddc11d807b2552402c27b807d04e222cc1758acb2476470c17e80db0822097c8f0822f04821d5c86b823b07ee01645c38fbd02022b3c86f8c39239d1046487855885d718441bb84f71b9643ec208914112020bac22d8fbd12b3135c84048b384760c4c1bb90d704e2096c03e8327256e43ec8a082e5038a2404459845a920347845bf48b389ae132456c91e1247d1e1615585588d27471c8de425b8aaa121c18d807d047601ec3c2825b07ee1a4c26a826504be3bbc890927326e21e6432a845922821a0416d4693847601ec03e831b0aaa121c3c2825b1d22435c02c869324062b2c71a923b116a4c844b64693a1ae1b6411d807b00fa0c6c2aa84870f0a096c13f82150d2638d48224693a16e47dc281850f26e213248c8425b81b603641bb904b022e2d3c34985d51f7a344412d44cd899a31aa3c2ce910aaa121c805831b21ae01f406d80d9047601ec03a8059064e4adca1e90fb1a821a4c85b89590a1e07ac15585528d272a44279455584760c6c03d8e911cb504fe17387fb20ee04fc7de45539baa0afc771454fa8324f3c22392988a0322cc4fd88c4882b0c24a204411838a1e421b5c25f23e209921a7ce03058636f219bc5ad1f4d08ee8e1834f04760cdc90588d0866f0d3c01d92432392012420a823b0802343c00d807d20164f3c7598641167e4e1c1fb836b1cd908ee18984150a0218e4318807d07ee0d3c8e480db06ee4c34275823b066e120211dc07d01b60d3c8e4837709d610542808631261a18e490583d907ba0bf4024900b220200ec9218d0f01b2032486b805908561f7c221823b0462099412f865b170e45fc9ce83670286154c4c4872b0aaa153c208935305ae34d22a9c72b0aa6478c208423b84761a4c0ad890122b51a4e1958d110ffa4e74490423b9ff62e0c11d917e8a030c4c1a78d0f082a472402493cf07b20f74805803b2486184498685010f0a49bc8eb86928f0b4724308930d201600ec92187b308aa2cfc1cb85050a0e41f41568693a49e2e9a1a7c41500fa0d3c5ab900b0d2618dc2408a8b270e1e1459891348f0b01f48058b57069e1a4c20a863709022a2c316863307ee03640268de1202a11ac60c887f003614348b0825f1ff6256a349c07d07ee2d5c06c878500fa0fdc1a7869298f319ec2fd4a8b86ee045c8cb904b1f7a49bc836833315162d3a5abc8d1069e01f420a83f706260ddc4e48481022e3ef45ab9197209631745d7d06d169d2d5e1bb89c90902045c7de86110c7220dc19bc37720da41445a78de1066e398a13fc27f25a9245618988d08d270c4c3498377022e40f4612860ba0da3ef21a7c41500fa032486b842b069e11f4305844d088a17b4319862d175e0fdc1ef9231161a24543fc8af116ae063248accbf23e60d9c13289018e8a24542b089009663435473883af056a39ca1b5d44106d5196e06d80d906ee18448578b311f79182e03e83f7069e402c20a847d01b6036486b88370c160aac153850f0cb60dd485b890b06664b549d68db911a1182e20a872b00fa0d3c86b88d106ee20dc1fb863905ce3ef430583db234e484a305c3df1dde135c840860b136615844ad4b319a220ab41998260961316e43fd495fa40a3ada1a7c07d07ee1a4c03e83f7069e03644af87858d7a402c3c2495f882a183c03e83f7069e481c31a91c510fe14344af845307be104c872495f888e40f4189434f882a1904903900b085601f406d80d9106e0d3c15682ab05ce0c740c583330db91e165988c788d2748c435e4415882a1a4c1cb853709122722349c41509123c9420a807d0192402c4e485f70cca3a746968dab1d962b8c168878524de3a4c1948e4e882b01f420a900b1612343c01d91c90892482c921804908ea0fdc4198eaf15c61a4c8eb895e9613402c20a8b09270e0c5c7488e6c98f34e1c5714baf9d3a3c947538d31138e3b3c5d7839096131054584807d07ee121c5d68c5d18f12c2603e83f70d7a01f406c831b166127369c385cb122f03a40728e670551105648b84152202343c8d089c99d9a267616b8daa882b105448bc31711a11056584900b06ee435c03e80db01b21cac1fb8487022e062c41b899d08b210543fd91e71a22493c48b499d890e186c80590d70882135c2648e4d18ba41440a090d920e6493c97788d5133a25944e6825313912c2603e80db01b20ddc22b80e721ce1fec1a7938f022e062c5848daaa38b50648e2844707be145c1eb497186120c044b8524d85a24932867d0cf1c8d493e7fd83291705493615f8e6e85ff0c2417f88d8a3a31b4c31e48d191a24742890c25f04ca0d7491a4ff59fea4482925c5cb0bf5491e16582b51b392ebe0a48baea4833a44743523f96fe004c26e4e6d9b3e0afc736522f8bf615be9d6885c8a2f15bc28b519f8292) (q (ReplayFast.packedGroup 6 0x87428f477d87d6031a34ac52f10960af217fc2ff268516062c082bc8ce3139c80146098efa35120f1cc5d03c5152609f82aa83f343fc3eb41e3a32e0e9494d854705f107860f081f918d907860f181e119c107e60fc81e11c8111ce653904f1eb111867f68b7119c5105662f83b31be90f966488c5304ae30f2181c3e511860c0c45843e5861a25c20f6c1ed1dd5043608683e5137e329c775895887cb043474888b287ab40f480a847308ea152499b410d821a0f546538dd11eb221b41da802d209a0324798872307b21bf47a28bdb1a850f56459810d82f204320f6cdc303da41d2086c96f003224f4759909b2646105445f886b021a230436b90a10d86183c45888bb0d2a0fd445b410d8336426c75985d927b61e943d187a70f1e1f2c3e98671118a50d42f585ed1fce17fc3078abd117222c445d911d0c12043423083e5116e0ffc1cc83d5117919c61aa86711669105684d8eb30bb221e44be8989082a259436b86c292cb260c1aa896492df24f499188b521363acc2ec897d131225bc1aa898293133f9c20a496f87f606644b2c07512fe260c9b4857d0f462c0c3e586718d3619c249ec641127a3bac65388b312b321b44b283fb25de3d6249ec6411d210ade15b8d9c921f02e49d148b380ea3a1a451cbe91b8d208e09f82ac904301d45e847d187663f62256c4b5097212b23e6c2bf1dd11e166f682bf1de51a8e78582bf1c1912a631a885d0951196e51d84af145d182e15f8d368ba7384415f8f0e8b8736446414555a7b2153e5918d948a2335e49688d0889ef4c1c01244cd9c0a170c6df44a98cc63922200c82309510ce67768de286571b443648a52860b169c9e342eb82f62ada0a8c15302a2062a16dc3fb256e0c9c8a042b196961292075c6b701d509fe28190dc84b70ab49d6892084833a6c1618e6e847722d461c88ea827f039482f401ba1ae04fc8e4823b23f6402c03e825b2416006c1cb8481175212241ee83d90a0e414415884271bd2308465f84a70da6420200dc13f04b6482c03e90d7239208ec024900b0076490c03d8059089609fc00d82db08fa10046058c2122824f6456588b52476090216dc2911f3a3a4435386b70d762bdc349855284ff04fc12d844b088610ac905807d21ae472411d91fb04ca036c06480472386440401d924300b20bf418d83130c620ac430f847d215e16f42e982a527b20d9c1ec814304fe262445a897d260625e213fc0751b06390c67980850ad2000437a86fb0dfe1eec3db87c9078e40147f1920d05ae385212dc13f0076490c11d90d704b60e5c28385370562006c320827e8563435c8e4823b23f6012480591c3220201f401d92430636196c189425b827e01f486b91c90476012401d924300f6016412d801b04fe10049e786411d6617b48a08acb116a0fdc20a89f084ff3a448c7425b827e01f486b91c9047647ec13280db008e012480591c3220200ec921831b240e0c4c27586110cb613dc85785e70baa0cac22a4187949210f47d0413f827e061c244900b090201f411d90d7056218dc545825b22c6480c00d82ea84b704fc0c3848900fa0ac431b848120162a2c31991c3047609fc12d801b05d625da12dc25b04c909fe13f83790c660c9c42e91410faa42dc2ba8503243208b2158c13f030e120415890d7047604fc8b1807d00f6156416d83132406416c00d934319b90b6e1bb81170c162d3a158c13f030e1224805807d047601ec15883131816450485b850f0f090ac61bc813f030e120403e823b00f6045c5a78fbd20da156212dc1b3216e151441090b705b6140c63c418784b6061c2aa813f00fa08ec86b831321363acc4ca82b12282458c175c0fb11690ac685b82db0a06143ca16425b80fa04fc0c3823b00f64aa41bb80db01b2096c07d82eb20160c142e585c9056250ba182cf3f285e475c158c2bf05610bae11d827180ea232a12dc13f030e08ec86b825b201609c450f42b19b0e14447794271a3ae3c3212dc23b03cf01d44d54187830e15541898640830f435c11d807d027e155403d92a90c821ecc56c82e51e5245048b1413f84b60ac42f68187027e08ec03d90d700b2079c9018acb1c6a48ec26688b508fa090620a896e83cf0ac40c3900b270e096c2f685e70bde435c11d807d027e09c406d80d900f60de413f912710c642dc28682eb08fa11343ea890b0672198c12081e706ce154c76d928322d607ac56a42eba1ae08ec12d807d027e09c415885ef0bce218c1bc8187201617b406d80d900f60bac88d826506ce09042a7890b02a229ca175c075060a396a0f3c41503ce0bac45f42b1a016061c86b823b00f60ac495b85018ab20bde83982a68563061c12d813f2016190423e87d11816308403e80db01b20de413f9141121635fc85b86d30a1e0aac17b911b05620d9c0a8813523250bde35182b0830f096c0c3807d21ae08ec09f861101b201ec17b84cd089a140471a82f9116a4a64146c0f50519140686b823b00f6133495b86110f9a0ddc729910f0a1a1f545a882650662097a266ce5b08230b2c0ed42f78476179c2f7837721ae09c403a912710c607143978b7f21e215d43ea899512b5061e11d807d04b604fc06d8611030e38d417c88b502f646e40fac0f51205061e03e90d704760ddc03d8187256e443c2ac850f05de3ef46888264830f04fc12d8c0b0c22) (ReplayFast.packedGroup 6 0x6fc61c862925da4aec2f98c550c72273c0ba87fd27b2112c50a45f398aa18c42f94629864e36e4314864388aa0f7422b462984e20b8607d81e6837f080c164825f05c241cc1b381bf25221b4c31486b285db080c1fb8c5d27190b8612f92ed2576080c1fd819d257e0d841ce91f9016a190c1708e9b0a1a1f8c59f82ed1835269e03a890c868f0d1c4d34cc788ce3cfa642cdb9198d153e34390c30a9d187630e8eee95e3118c50a40cf819e321230eccfd15e21a1a2e6c46f0a8e173430e4e9ba3f2444a344c6a90d621a226c8c3291b21204e29788130f8539ce3428e6698271904a1a85fa97ab14dc31a91e117a9262e4a683aa875b3f6c8f683ac8c8702d46094233846614e4321490993162422737c52f1c9d39a634186d89ccf44841ef4bc1874e0e94005934692330fec91549139782412a25dc913097612e448c49cb9a263c6c15f8e1e9227272c25f89129ca73f0c1d98ff29c7f1ed479948b18d0e22c43464baf975e412a67ac08f066640044114549827e152219bc3371f49283e2f692e08f9b1f346ed43d189920f441ef45498a924eb430c43399dda38fc19c49a7934e0d24486448f9ebe05246a2423f99ea123c1d9823e8c2b283c7e286149c9f149470d852b1c39149629485250a46387a4f6c9ed1b62148c6d74e459faa38041608f028cbb47cc68f822d0cba1282466d073119a41f2721d1172349096612c8d0699df33bc16b8c609c830db41b184d50cae4f62157c18b027e0aba4e2c9111389385e70b82bf1e2938e67868ae29b8f371c0cb88949c6b4af44b34e03a2320d9a6e3caf711d136364498895095e226a33ec67d2599105e00e84172035184e954861299e701d44da4351864e0d4496d4c938372462a551cd8d192528f60c781570ead28ae51b8a3d14562a8c4774af783363de2521d24d1b4118666798af6887310e42168ec482271adc7ed82fb0226472a09ec619027926462188f2e90ab137c27184e5148516862d088551321370e14589e09b7b425c1b34b3780262af409e488589ce073a077cb3701dd037e06f88849ad73b1c66f80cd1ad536ee76084331da535f603a8fa8873f0c341cf42af811e0aba68cc8cf224d12ce35284b286f71b441bd435586aa4b0a5cfc5131af92cbe4678b9e84ef15c413b411983060462379c04d0de5219e0398866962f06a468c44b38d622cba256cb17095a12ca3d7c58d0b1e1eba4c5c98b0962263a55bc09b01a127164e589c5096e244a181c30309e90d4e0bd8183156d0d1e1a983471249281e9738183236d0d561a38355140d2f2e193827d25b50c0e0cc830281d30aac15480e9214d09de13b93a29147228c16582c71795228e45182d105aa37624c4c6a713113656858830d24ad364609f82a6826304c404a4d8d85ae314a314c311040609d43144079809601e26c1cecd087a3b1a6bfc2c9080135a616b8d7a95e72bcc51d4b559d8210dc7694a839fd610dc7eb48fb837623ea536c8fb039d098e1318f6c928f3adc1d78ed69277003c9ae492394da2d5483c491d923a248c4a38a83127506d604281b49abb3e347ae8e389a1f0b5c7b94cf386ea0a9a676c2bf1de922fe45f8d26997f080c18d4caf8fea48b2144caaf0511325e31b8cc099070ebc64b49a39fb6268a5c9d3e111351fd686687f481834d9c06080c5074d221e5c98ece8feb1fd462e8503110d319606b831497e3323c1728c7894d329a470e8bf118c931e698288368b4316844824c71832a13d2217cea11d5610bc7524c6da62210c48074be1835606f413a8be09873080c188922c97d30b9491e42bb857649346ce4bd1a2f240f49164ba785da0c525b8c46308491fd68668c5d0fea4cb413d4b5799da120a071c04301c52d460e7831103952d2e0d986e4967f080c18887e283af33bc0eb8e44966307c40ec8c70960740848b54acfa0b6114a061cacf031902fe05f80c295b714fc7ff4a7d94fa2b6a567c4e70b512ade04a8850952314fc3a44a8b90a60bea539c1471ae529b65aa907a930b4cf45114905920a2612259c95509662522524c657128127c60cd913c83cb319470e81e51b19262635786b70d76185a48bc917055525c69a289e092df43446dd496b92d63f1c7c983b31f61241e49f809b113d22f66b48e691ab9215625f89068e6732f41d88f7a8c87215434445db8e6616122a8c08b14d90c1e18389ea8a83176c2a08550892301d4971430f861e21da0f0c207117a1b5c1fd80191afa468c2dd81e10c7a165c5bf849105fe465c24044918c86081c45e83fb092201d430f92eb10ee22d40348ca11956315c8ec812092cb1204731847a8c8722f44b2829b232e1b5c308863d0b96190c1fd80190dbe17bc2404965840e0bfc81a4959802e031c09f493d8cf61f5247fc3fb0032165c2cc8f5487470e8c24048c380d2066c854809c918301a445a485f88fa217c8c948bd917a081c8099197090e078245fcd31076a30f245ec20703c212441fd8489085640d497588ff10ee0334650837d0eca503462b456d8ada21ca45dc033152d22e60c18f74916f0b5c6e948b391d20c3451a48b18cae0d8a434c2bf1db911ce4b9834b13050c0e0cd819510d107860f09445198107868d190a108e60784181919705f233041fa929a90f317a42f8851e90d70a6c17f484b85ae32ba210c8f908410c3e187886e8faf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b5c03d8269029d2d1617e8b3c829f053c0228b88967b1b940d98f6d15d71b940d98379040e07840bb86f095373c8c5754a9595362a545af82d715a12a6e5a282bf15a110e6296824508722a6a57fcaff21ae30bc54a8b3ca1af0b5c57f50d1887608420a5c14b121930d616b8c349f0f118c92a4e37a10231aa315c4490c5533a60a48ce89aeb18dc71b487b9afe21ea6a7c0751901052e6a7814b028e35d26a7cd4f02923e1a7eec5ad019a4152539ca73029605246a64a7394e63e127d1c3df07ea49ca541ca83087a10c47ee4e6593c6260c145889a98e33e8c732843b1fd526f62968f1a933f1ea4638473d937a1cf44cf50cf9cfe0b2c6d050c58622205c6dc50b78856488468e50afa4ee140c91344d98c6a1b62269c4d909a6203a56fd41f207a0aaa00fc01f15bd12de29784b681170624045424d82fa09327bfc1ab1efd419e2968f22825f0dd409744098d76102220bc00f082d186635b8618a0670c4400d4dc784ea40ca09dc13b20cd259657b8dc689671ad4259485f9752259222dc85f08b5126e8af849a8233061408c4be186f22f8261ccc3904112b7e00a8ade9f3706ac7cd42bb868a0aea854c1ab21e1124e32484af0925004e00993d8a14f17b49ec509783c64aa2849c19d2792420650092ba8c034444300507b8aa208aa83cc2651885382e96c83fb00321b5434385e90dbd381e703843d0862382a83bc3270d7941d60c78312a0db1a4c745506588d2030282fc463018126264c48abd090d41460d591f3246a377a827cb0304c541161038e90a04302e468c500f98ba3db2805c0b910c911d623b84750a8e0ea26a5cd4b10f9401e80083c49f630b5c7d8500384ca419412f4d0b9a16081a5b1c2570421204e1f3887e896f02143e18b630ad2095c79784b71025400629487790f761c943e091290ac23c8a57cc52d15f13ffe1338bd09fcf074400d4fb987b61a3a159c2b303a533662cd86b88fa33ee43e88cd896a724ec101494f929e40c41d78b529da34ba470a4ebf82b62432530c5c9198d0a1e1438a608af3105c35786b70af226224f4c9e914a110b6751842d1d7d29f649893e310e50d561ba835514f934be91c822e96972d2c7de4ba180ea2e8469782571da12d2e5a58f6c9f3f4bb417d4f1b806649b278ac4410911022e0458f149e333c8c0429214886f3e7c21b8fb2849b05ec0bf824c9e23063c18d4f05840a043273ec3fb1cfa22d277ec18f041110a60738428971f04e421344f7835204fc5c784f710452e3e0d4813f05de2e3c0124ef78cfa48ca73ec97f12fa25d40cc834c9a0334042a846198d4e0ba430c4e318366465a071c02901c5371622786689a7704140db41d39cfa3c6477e8e311b8a074c7888ef707b23c6c69d8f050b5a2d92788cefd1c6237140e980750f3e08442158f111e3648a48ec4efd9cfa3c6477e85ad1e353bf678d8e7d1dfa0f6478285691b8a3c640f58a751a753bf66e28e7d1e3207ac29480751dee048438f86ed1e460ebc7828be51df93f8e30891d09fb307f400d4fd782923cba7e3c7c314ea1c7427e9248850b0b6c1424fc58daa2a4a7e1c7fb169e41025d2cba505a247fa7d4c6370c2905760c687d522d205727d0c085255a454c8a24f9da32e45542794f93a00e238a7c6cdc9086a373a7bfc863262d120e18d84829ef743149854f798ece0e82241ce91090606c22c0c52f0b013dde32b93569eeb4b6c41b4dbb944203ec476475f8ebe0e4221cd153102910be21784391b753dce7468d23219e3a027b6c20100353d7611682270a1a15c41bc820e9eab30843434f3f83c62d3a797c031243a31f278ad1a904ee0632787c1d1003605e2785c63723053bce59291530b0d3bb65a582029dd7280400d4ee982b61f7c4864edda0b647cc8d24ec18d1a46a49ec4eb7864e47f496d4d158d9634540b5910a82131b2c0cc84f50f4a1c3408491aa9897006c6454993803604324c7c109189526361ad91128d9b1b3436889928d9b2634366898e9d4b266c0c64ea1854e0aa400e90008a33146400f83d690d721ac7484e9b94320e145054e799706493c1b24b958c1e2e52721c25f04ca086c1b34ddd86da2ae26edce810422367a482cdd304223cca2d0c5a1120936d603e810c9aff0fec43b4d61831a0ba44a04c7d80620af247bc4db02b523ce2158210818f011c06348dd9cf231f40f88d9c8e2b237447b871511e5352e03488ca8813013c20449a3a2aa268a687c4db0d1934161018cf598ba330265bc6a7286d306e95d8b3f833a46e2524cdb51d51271696389b2933715d41154911958e3f2a41cc9a7105f03d413847df8fbe052c84947df9a9605247bf474d80ea26c2344c69f25f918a63698689149234121c1c383105d17ce6878dda8a87150c41c42ed85ca245a16fcd6101390a761738cf5031508ce16b896a8377183c58f418f831e2e0c101826525763774976829d05be06ec0de823322ba341462191db196d08ce31c91db0466310c32683dd07b23ddc25d89ab0886128c4e2423384660f7434642df853a0c4461c8c6907ee0f743468c431eee12ec4d584010fbe390c488899a853b35fc10141bf8b5a0a720c7d2ed040606cc17e82ed053e0b241728817037e17cc05c90a5257e1ff40c7836327b2493c25588cb13420b7c3a687a909de26c22f9c20305da0b241728aa7102e) (ReplayFast.packedGroup 6 0xf6c5d88b4d00ea2d22590c43f037d2c1e53b8b07037e10fc5de4b0b8bc206fa53bc1bf0bc219dc0df852b160e13941ee83d915f629dc5f64b07887a06fa53bc2571699288604284e509c24bec51046778cee2f241ec8bf9185a2c1c5ae871b0f760f0a33bcc11037e14c45628bdd0cee30142318af917f229dc5054af988c60f9c42a4677837e14c42198a0b17322fe437483db0ec219dc6114ac5875e30b254cc3db17792a2612b904c950301d454c4a2189c2137c9d84a1989c2137c53d940b1501282e1e1904925691da60f58210837f06fc61b4213878a409483341bf961606fc1098bcd076a30c20f4c07503d20af2109cac5037e0f645fe873516c106fe2728ac504ae00c410980c927ca2ff40df83d9179906fe544821318622d842d6801b03a20324562803104ae14bc15e871f0e8606fc13380d901b601cc5058af917be2d0c60b83f70de5084e5448c31158a084c5e683dd07b2309c5fe84b703a2076403c8b2684272b14018825709ca084c61383db200e2ff2109cac504261c8c3b1843b06f9011629e84e509c6076402282bd0ed20e82505c3af186127f617f8afd1d2126161758afc9227135c2688913090119d68b1867504ce06ba440c069032e1e943d3870d0e0646223a2c363249e20da398c19d140205520fdc4891d0d06be14189d716d206bc0fd89ab14423e4c05c83fb143e4afc00d8745212615742fb8a230bba3d9a0fdca211f260fec50f88e300ea28740cc8688835f2da450e898513560fec50f86d100ea238c04e87a50e6222044bb856100da0c240d781fa91030fec50f88e30da201d405c89fd277a22049908a19233227ba4fec8e305fa0c044f791991926078c50c84811642282a4c2c0b907f6287c4718a1d0da202743d187cb16de24a495f819d2272016400d807100e63bac4fe90931946062c51189850956040432590f7059e42622dac0750afa16d22efcb831dd113362e985850b021f046fe84cd1c1a177c7024c359b563b2c6968ec7096e3ae2617c3270e5e4b6a424c1bd1091153e00c82032286153a60ac2090dcf1b9c100424984922fde16b82bf03a52e262978b8897ab33a46264bc5a286080a5c4c52b1bb1064e486819310f9205e172881696ab2d54218843d1d8901ee03d907496bf01ec8624a6180f629825a2c07b27012cf603d8cd8965b01ec680442980f610a258cc07b1ed52c1603d8efc89ef01ec27b4aff80f63c422a8c07b0aa1057603d815c831f01ec0c7462980f618a2575c07b1ac1262e03d898a853b01ec14e454980f6152256ec07b1b212b5e03d8cc695a301ec64241c380f6070a566c07b17a9240603d8900855f01ec15740c380f6030a49ec07b1279108603d842088b701ec22d485f80f6217a338c07b0ce112a603d84a8904701ec4114aaf80f6398209fc07b027d054603d81508ae701ec2b94a9d80f6478212dc07b04b5145e03d85168adf01ec2b74a9b80f645fa54ac07b1f592a4603d8fbc8c2f01ec30b490b80f6242a003c07b000d0cf603d833c951b01ec6f24a6b80f6398a4e7c07b139d293e03d8e48929b01ec6dc404f80f6013a379c07b0de5029e03d80a6928301ec4a647d580f61f52490c07b1281217603d892090b701ec42e47ef80f61fba3f1c07b0fc51b0603d86c08d7301ec35c46b380f61aca073c07b01cd13ae03d84ea89d301ec274420f80f6083a25ac07b10b5063603d818c831701ec0c544ad895a477425a8a4f097a293247cc07b275a23e24cbc44f2265256603d825b003a256247dc01b1429231e0cb912c90934fe468c47fd87921a3a3dfc86321f51ec658c89828f3f2fdc2b246898df2157434446e5801a0074372478b8a522a423a2c07b119e02e495f807314020c547de860310a51c762f585e520151b9647d8bc48dc311f448946bf88fa183c8d746bb8aba3dea35ac07b245d1ab65c187451d7d0de65f28a1486ef48d4130437587920fca1aac1d10036323a142c5cb0bea21848fe426980f641ea11cc47d2831077e1d98eb4831314bc2948ed482ff08241018bcf0ffd05de03d82771d49053e11888491ff501ee37281b302ee08040a7807b0d7e06241bb831523fa05fc8a183fd030b0f641f9417f9dda05da0a7c17f00f6053c557844b18d6113c35686b50d0e2a5435f86bb0f6220e20bbc379152a05dc63a86f0829f2a541bc8c75029e1bc40bbc01b02ed053e0ef807b0dca06cc10183970a0e48240c286b506ea062435683770472053c34382a90ffa0d5211cc1df00f61b940d98203072e142c90486b50d7e1ab435d826507ba38dc56e41df80f61b940d98203072e14141bc8a9518ea0dd496d90432225053e1ee807b8dca01ec0d98f6d029d01ee03d837715a20c54557863705ae2d7a0a7c07b15fe08e41da8a6a80f72cf41bc837500f648d41bb83150c3e2abc31b814f186a2c120a7caff0dca077c03a853f0472149c2d685650f7e1ef439286ed0f3e2a6a03dc6e503660de403d820304be0a1203dc6e5029e2a34566807b0f721e2c60a8b0480f71b940a78acd04d2016403d8b4515fe077c03a853f0472149c1bb8379062a187c2b285af04be231c4cb93210e99053e03d8377062a1b9457f853f04721e7c38e86e10e361c9c02c8b4503be149c30f85650b5e097c138874d1e924c8469d407b968a2bfc37281df036608045758b2d153a)) (q (ReplayFast.packedGroup 6 0x137e591827d050202f476044c18cae4e9223acb1f09b6430a027c475009e080a23ad35f27fa062c046877c87070f9c50a42f590da31fa045c47500ea234404586d30635022e26d82f5098211d403a8d0f23662c8c34384c501150bd626f84c108ea01d4818801b1a1e11d417a82d900ea0d7c7fe8837098a0b5c6b487fb19ee363c62981a30a7e36a40418041070646b226fc4c108ea01d41aa84c5906e0b9446844c188ea01d448a408b8d5e08a4045828088eb46cc205847508ff2a4c7e2887488eb46cc205886d00362a8a20ed2bb02ad104e0ce8ca2881b354c2f691d08817136c6358bef25763bac0d583c19ff620b21c7c07510590bd603a8e5485a7121c6da42378a7a38920dfc0f704e105b623a83a682d30b944dc416380ea2b0a0a6c4451f0d051e6598cae808b011416981bf09ca138426f8237029a29144a48163071e10ac1fb88a10136103423f927109ba19940a384e517462d345cd416389c2137c0a6823712920b4c0b1814909c2137c272814d148a0f9c02283db17ae0ebc60e416389c2137c11b814d12920b4c0a38149149a01141c681bf0bb21a7434b81691dde058c52e90e10f9d058e27084df046e05344a484e5148a0b4c02280330d42058c0b6869707ee0fd44508a5b01360bd42d882110b062bb20b4c04505a606fc2938a0b17ce11345f6414d808a0b4c0df85d90d3a13940b4816302da1a5c26f840b09560f6c26484cf029a447c1e08413147e294c50483f707ea051c44f8a510ce61fcc3f587f10e0a1d443e98325041643344eb89e923ea0ed406a441381fa0f060a6840b099e13241ed823705a6011401984e509c6137c4a28939127e255420e83f512a215f41e0843517c5053620584cf09920f6c11b84e509c6137c1ff8413128a24e449f8955083a0fd44a8814d0981104e0df840b099e13241ed84ab046e0b4c02280330bb21a8434e816302da1a5c26f80fd0826294c1fb83f5113e241c52882f50422051c33987f10fa62bb42c18a0b0a4e16c2205c4c507f616ac11b804505a6139427084e309be0fd449c889d013614c433685d106fa22ec3ae84ff0f0e102c0a48c008ba3139426f8237098a0fd42e8466d898a13941fa84df046e24e407e84128ba303f449c44c5898a139426f83f7142114c629882d2898b13141e483fc8a63052461144c5808a0e341ef4237846e0fd40a18045071a138427184df08fe0f6c26884db09ae295452d8a5d149a10d4260814d185a504c1d7846317b905361698045006615f41e08bf317c60534a0444c185a601140198c1117ce15f41e0447f808a0e341ef840d846e0f24206441d808a0e340df9413083a30447c38ac517b9103627084df14590f0e62e8b4e846f139426f8a10829b0ebc022c2d3008a06fc1ee83d9029a08dc904910308560f0c27084df17da50145f143c387861dd43748a21081a300211bc3dd046e2864260847f15f6288457644c1984628845fc447f89c2137c23f8a8917da1c8c0a4879d098508de0df853708564074007823717da2bec23f8c22846f10ac0df8431046e13142e490ab0a62118c26083b3150e11fc53d453197ce11fc60844c597c611fc60244c197ba11fc5e94237837e299457a8aef07661724855846315cd05365f98c2d08fe2c02022cbc31792011421584c1177a0b4c27084df029a1e6c9d8414d85a61c845708a8903de29c2022cbc909822ef416980450e4205345388ae103df3f9c3e1414d96921bec03a80cd0fd901162628bb117922ee426082d3169216b40228a71076603340fb8bab07ce2f9457c8b15008214fc11b8b411666099c58740458f362f242608bbd05a605345d58ae1169201d42918031008a2c547ec8b850a7a1394271803104ae07bc894871b0e461d9c37e919f0741131626090f8829b13045de82d3037e2f240a68b970a62204c262867b0d022502298c4c107bd13160df8bf5102513065e482d307b62b845d8847f89ca0f143dd87c10ef21c9437f86a102c605b434b852f04ae1f0c5b382f51e450f061e190392445053627084df029a19b426242d395820f04550803705a610ac0df87ab0eba1e1c2068aad088a2ac21e0c2d3085606fc2248aad081a1e243b983d915560f0456042d395760b4c552847f075e2a8223fc1bf24120ecc53142d385a6298c01583b515420f645558a8f15820f04540900085a72ac41698ab5037e138c26f9209154210ec713875d0f0e1034556846314950b4e16983dd15410b4e1698435155a2ac455d81bf076a0ebc5318aa522be118c2e887d508fd0b4e1ee8aa1006e0f6c5558583158106fe16984c1037e0f7455a41bf85a62b0426081bf087a1e5c1ec8aaa898313040df8677087e00dc0df853105a62b0455a875f280d19de1698aa08b0749fc1e044c185a606fc1ed8ac115422aac1e087bb0eba40fa169c1bf0cee29dc16980330a560e4416b87610f36501c26083db15f5130629582d714162bb2169c1bf0b060b4c1ec82d715d9104e27284df10aa104c51f42d38b062ec453b8677037e2b841698bb509822a62169c3db177a501c3cd87c505a61cec1608b9716662acc5b6458394ee06fc33b852b0d4213940b1816d0d2e15a41e287790f761bfc39287c1160e2b8412b8b670f860bd42c14b0787ba13941e287750f36501c16b8afa94ef06fc33b852b14ee2c2c5838b2109ca) (ReplayFast.packedGroup 6 0x10946368f928327028c74383fb21e64b8c4fb8329102105fe9dc820881db186c260807f255240f43fd86850b9603b40bf84270b720fc42fc853706ba0c9c764417f80fe40f43fd835d0b961a0433d92a91282186c26081ad08ea2acc68885f11256250c43f81e302fe0c6a075c487214e120203fc67b0d02064c0e686810d0a01fc1fd81930cf6172c0d680eb1286218c0ff90a70c6e12040f184f3232e1b84273906b0b7107fe2438489175a250443f81e318ba32fa0e6c6c309c1064e90b83291ff6064c22785ed0be210ac2e5921706ba0ca418e8d110d0219ec97c807f0556005c82381ad15220c543df909f110a07fc48c41938b960aac00b905b208e1a0433d807f07ee217a03fc07f01d717c42f5848880ff003c34283df0d0219ec2e581ad00fe0f3407581930d8503ae0d685cb0cf61a04342800f07be01fc1e680eb032721841fe40eb89c201fe007868507be172c340867b035a199490b82ab1dba0ca400e87f909821f5403f83cb131101fe1ef801d002e29ac1eb85670a1a0c5449d901107fa07847fe83890b560734964807f03a21602007c5cb01d60ab400789970326172c07582a90816130417886810cf62bac36186850116136c1028c4f033e3a4441183eb09a5136e2e580eb0552102c26082f10d0219ec5758f6c8327172c07582a90816130417885370d0219ec0d6880b0326022c26d8b2f06c5136e0cf89588817064c20544d39ba23d5c7ad8d43096e3d120c9c5cb0a6e1a040d686de81d703ac0078537203a03ac151835d065214dc04581ad0bb217b4227800f07b215e47fd819325f20d7a205c5cb0a6e06b426940eb8816172c29b81ad01d6134e4a183fc81d7172c15583290a6e06b4075440b8b960aac1948537035a2184075c4c107b203aa0e5c4e703950f364a183cb10150d7e4d689b1063e26d217ac3fb003221820d3c2670506218a045c1a72366006c17a810d0636022c1af865709a6293a1afc1a72366006c17a810d06361b4c1af90690816022c00c8bc7152617b431784d3031a19e41e644d3a36a0d7e0d3840b2366006c17a810d0636022c00c8bc70c5e130452b83fc85eb069c8d9808b0816006498c82f506be134c26d83fd09c6295c49e44e39d2241b226dc01b02f2319c0b0881111fe3a441c4895a89a7006426942f58116069c98c91b30816006417a84d39aca2a4a17ac08b034e4c6400d91b30816134c748882105e9134e36984d309b63dda269c1a701164c6436990690bda46cc86789ff09b636b41628e88877f0804104804b110907ee73d82bf1b61069e1df81fb034e022c2f684d320122e0c80884e1890e186c2604045808a30a20a2c0450289137e02286ee82df01140b744d3a0122e0c5bc848710521306340867b03190efe26083bf011607ec2f6840b23664b8c4b289b113661a244da44c1811607ec2f691b300ea4b8c1df840b25ca17644d889b30d76232a1dfc1a702c107ee0d3816109b6069c8d9808b081613041df84d311ee0d7c340818d0576137c0fd8aeb03fa2d5c57144dfa66203ec46544d389a6022a1dfc4db01160efc269c67b02b50efe26d86d31eee022c0d3818d149e1b0c306860f0402082402581cf2366102c91283be8983136c0d3808b081613040ad86810cf6063482182ba89833fec26081a72366022c116865322d21f5480444c1a49e42b21e6cec713fe3a4a0fdd2e303f50aee1048203149e2e9a0d3c08b034e46cc19382bb08ea0f3434281c2879b022c20580190b92250c2d391b308ea42b44088537079a44ac89b447589a64d643fd42bb8816006404581a714ae46cc15d84c10592082423a904313c913060d382bb0b3e169c8d9820308ea4e5c47b44758116172c205915912760ab215dc08b081600640d385a30b3e21e452b85a72366050c856881109820c9c7fd92e3057611d2260cc1505770c9c15d43799eda3c120d3c37923660c9c35886a90116102c00c86650286080410484e70096136c9ac81a71ff64a7c74e84c125c6179480b85eb10c641ac1ef44c19ff63a047468e471a4600e47794475a28e3dca1bcc4db0116102c1bc85f11c160ff21bcc08b09b646cc23a840b098224ec89983788983022c26d91b308ea4d6419386b724de4a64260837922be4f4418a86370d791306899808a86f3080c193837907bd11d626d935923660c9c045800f24de0aee3348ae283870aec521408ba2ce136c04581c308162c8c0b092db11a1022e26d808b25b24162045c1c32366136c045840b1a1e0d7c1fe90cd1e3e347c1ef914304110efe78f83fc841f1b4c7aa41c3841e23dc1b081c30116136c59183bf02ea4c6c14043bf82ae4c6c668420f91ee070c18a840b041e0d8496d835f106e13143fd82e905ce0efc26d8d8308aa40244d543bf8386022c2058489077e2f14148420fa6f205820e1c08b081611d4318820f09be130426d86d30032070c2a744c1a6f2022c18886d30982141c1548d0f0a42137c63391b308ea18c40e8840b067a20dc0a18c0709c2347c03a89b30b5a14446898e451e5e387a270c783185d137e9bc840b2366022c36984c1062247f44908f74841f459c23a86310da61304045840b00324c9426f8eb7064e253410786510ca6212226fc475264a18c4045840b0032138426d84df038706f40e144e18da613040458311081620dc1538be916a5))) (q (q (ReplayFast.packedGroup 6 0xf741ec84d286df0dc41b789ea885b07ac294879e83ff14bc12b8f2e83df120c19a83dd2206482421583d916f210b401a81ef1a8e3d2c7a98f6101c211d20f7c483066a00ec4cb8d4309060cd41ee9103241210ac1ec842d0a5e2de40f78e8517023d0c7a88f2e83df120c19a83dd2206482421583d9085a2de416882bf005e14bc01d899701c212b425f81ff1dbe3c840f78001164a032472c893b16f907be37e872303dd12fe7448f471e5e07ac7af44ad82923d5a216c42d1b9d120e2ec8b7907b20cd421283dd066a22dc5bd86670a5640ac3e386fd05ae33ec0a4802f244511fe0178475829207fa216c0e116f2374c67d8ad51b9a00bc0ff442585ae375a19acf6907ba3d8c5c48dd91d1e0cd40f58f66866b0f647a68d491fae01d4747422d866a08b2211c0291fb91046340885a87e30ca412442db898209fa0dfc07507e20fec4d98075136209c40cc93690f4a1c3420881bf07e20fec95b8267035e09c416d891904e6006c03a840ba57e03dc48641bf80ea256c2058271037e11f44c789ac882301d4991440b863601d4787895a837f006c086831b08160fc41fd92b704ce006c03a82db123209cc95f890d037e06bc1fb83dd04a2317430a8e352595102e1f8801b05b60fdc67a43f188fe0fc419391fd15250fc603a895b00ea26fc6798563060e232c4a589b0860f01d44db426b8c5e13042f285eb10c5072e0e582cb1095072e94e8c5682a70bf40e58209060e09ac0a981cb05fa0fec49d82010096099403b835b202200ec60784f31676412c08b846307de12248eb815108b10c1e17e81cb07e2054c243840b18aa0bf40e591a3060e42d4208440ba3460bf40e583f104d6054c1fd85ab0116102c5ac841187f6054c24382fd03960fc403b803b0821102e243823108c233041ee83d927ce22cc6678d6b019a33846698523010a15a479187c10f7642fc39c84af14550fc68bc82e8860f054c8084285860e237a135c2fd02a640440e5820104124e240d9897107f64f9c057805925c601d44b280d50e0241c4135820b1ff5054e17e91a303960a1485a8153173e364c1fd80190dae16ec2cb8b7f2142166c96c8de11226056c94c835b15fa1fec42f428585fa1b5c86d92d9077e072a0a9c6d721b60bf496c81cb077e2e7c17e8d9307f6006436b85bb0b2e2dfc8d190a10116054c142904b0901054e17e81cb173e364c1fd80190dae16ec2cb8b7f0b36436c96c808b0a0e14dc10082091276410c0a780c713ca054c959898482a716ec4f2931d036621d42cd90db25b2022c17782ad0d5646ec0a989ab07be0ef439e8eb1097203ec46941cb85fa0fec00c801b1d221b5c8d192d9173e364c86d85bb05fe165c94585cb10c214dc0f081cb002a005c8ef82ad249e4c8a1f5c6790cfe06321f2c16122e2382a1ebc0330a5a1c8c38f86fd0ec61bb440a87ab097e161a192c7a10f4e1d44381832502ce03521e6cfb907f90f2e1fb900e86f31e040514361904e33321a4c46709010cce2568cda85e3474c2dd42ed808e0fca174c3fb1a150abe70882111f4d0a8e21f8e12853b0d9c839836c84d3003c0e3414b80ea09940ad814a846b09942ef41ff88461bd491141ed87d6031a0e6cb791bb506c65f283de835b01d41f24193988e334c62f8ce3096e337a0bfcdc3130104b6481834912e503a62e580e90bd60c5418d80ed05ce06b454880d901b6283441140e981d205c40b98a91001e022c5c1826502fe03b61648cbe81d3172c00780e9139a208c173865703160ccc0768341003503b607489cd05ce4aec0c540e981d2003c13240e98362022c00785cb01da03a40bf82e50636060c0be8a91040503b60c180ed0b9604b46468269153a172c0c941b181da172c096800f046208d46468177121e2a740c9ceef0bf105de14e89cc81db172c096800f170603b2096d02101720bb2076c00f0b9604b40769047062a0abc2a886d30c5e09940bb40ed825a0b9c2a882e90116003c132890d053a05dc36980ec82ff17b4452412d8116003c12e890d0b9603a417280ed06220d544ad40ed801e172c2fc8451089e1f7a03fc01d054608ba007c00f0bd61a0433d80ed0d8605fc03f89f70d0a003c2f586810cf603b4361817f0116429c096417f8b960ca45be801d1efd04b612f88a481db003c04586850cf6429c03f921706ba0ca44fb88a4801f01fc2e580ed001e17e418a932a801f172c07682ab002e485c194835d00fe1a14340867b035a17c4567800f062a0de43df888481db01fc0bf84c105d20bc41bc85cb1a221a14076812d0be210942c4817f09820bc4174807f0d0219ec1b0835d055a005c4c58193127641140d8412d82fe130417882e901da01fc2e58d110d0a1a0433d812d001e18ac2c4837906c20d7415680171316064e1fd8f6d040a07b49658e9112123d642ae897e825b05fc2e585f909820bc4174807f025a0de20bfc0ed00fe1a0433d85cb035a05fc00781930bf2250c09687ef20ed064e007807f0b96344434285f1084a16240c985cb055a007489b419386ba0ca4193831d084a3b1c21686dc825b01fc096417f81da01fc34085cb0cf605fc0c981cd06ba0c6c1939240839b1adc156801701ca072c3ca41938b9606b40d3892b090505fe2e58d1102fe064c1738a90832703b403f86850b9606b49c480a30326250c2f885372796) (ReplayFast.packedGroup 6 0x31440fb81eb18c50b163268c5b058a1502204c3e707bd05be0b787ac87af3f6c9084279881209e212ac2550ea5091612283d683db03640f64417919e1efa00fc00d003d09f601b827c852717b414941e9805a07a2126c4450ce505c60b8824c8047008c20b44f789ee245a2aad0c30aa904660b981188d572fc40bc46a1a52e390234ec1ab1eb91a5e1228ef28ce31adc568427984f219c2346c08d163119fe17e886a83b307643c5467783562b3206fcae901bd19ce0c18a608cdb06ac48040d79192035c4d243f187e2228a0e9c1d3056a0922329c85b0bf50d663298754832b0d640ca84bd0afa16d434d90ba8c1b0d9404583628bbf14dc785459f85a23c9a15bc4e920050a6e659829a856720d415982b71b65161e6d18c53076a36ba2c0c1831c4515d68bc930889e3479c28a907c89432d1c13244278da619ec2f58b3686bf0fdc93942eb9906326a0d9c161021102f605e92da82130c1c0848270830b0d1483c41818a06143c3068c1281f300dc13e83dd004e3ff401b827d01f205040c0858307b20e5c285920b18421414281801318163db41fb80db01b2006c03883a919462ea42408d630dc22a540e786e503660db42bc4181806e09f47fe8141241603e4013847d0886308407581810942006c0c28f6d01b601c40d48ca3071e097c27882e181b2036c7b6813f225e2d2c177890a830b482c605858707ee061494f4181806e0f6413e414f8b920a5207cc0f9028300d486940f985d6009c01b827d1ffa15d4821801922862e540c0803704fa3ff42ba9043004e01dc49d86390c6e109c07c84af029e13ac5c3814120a60d9a0a7c575033e03e67fe803704fa18dc2ba8427004e01dc81985811ffa00dc13e80270aea410c8a18c1f05c240a41af918b0b3e26340a780f9119516067fe803704fa109c27590e909e115d67fe803704fa009c00d807107ba036c2ba808b1946475425f45759ffa036c06c803704fa18dc1ee8427206618e4257825f15ba13c601a802f109912be458836c884f1a340ad839f84ca0e3a175cffd00363ff41cf803704fa110c93b8507215e0b8401384af1276109c31b863919fa0f741af83d907fa43f435882ea895f3ff401b827d073e49dc28585070886009c03880db01b2039c56b8b8f03150e7e7fe903320b600dc13e910315b10e3e1b6851086bf24ec05fc019017e0ff2175c581220e0d9a170d1fd0b3a0fec7fe903305c200d4821802f05d633da17ac5370b960bd2175c8cd064d0b8601a802f1a0618dc426427d806a00bc67f4079890e01e2116c8f9084d055636581090cca08b4034916f23d2055438b80f50f4e0bf497193231352243438189a1118e184405789990b4e4b9c0dc8a0705d6499414d422d90fa03d4486866501f612fc26b89aa82ab22048f4410980ea055443e874d01ae08b41cf84af061a13c403a8b9d121a199408489ab135a26bc9e1882b06c908b603a80d70e9a2e74486834501f64f0c4d5415587f601d44d980d7061a177403a86bb1361035e67981550e9a08b406b82e1071e06fc8408b3e845b1b2c0df832700ea03248b789a1062218448be8eb682ab01d497a410799e601d44d88075020e08b40aa890c845b2e744654155837e0c5417e80bd1012041c0ba817d02aa055c1a284ab274d041e1838c67017b08b431581bf017a4b9413883110bbe041c3a682fd00ea26cc3689124845b18ac06bc07510f902f603a80bd060e022c20540bd8c3e199436c862b05fa0d7c31581bf064e0c541a881b901ae186c05e827d031a15d4116435f8c3e1d3403a85dd10fa066c1af46538f5247aa315c1b30c2b022c41c440b905e24320d9c40b04e20c9c30a914103660fec03a89b325e226d2205c0751196102c0df8327228206f487d88cf0c56194c480818e8ca718ac10481be8c5718541fd862b0e9919461e58e5a8c570164083923b21e9102e13381af017201d42058615020e0fec03a80590602408c4d94615864e06fc1c385df80ea2682191c4d7072d0a8632582a106960c8a2e8c5dd278116e692288368b6312ac0a48ebe8b47114490582348b0f47f41fe457987ba153a288c51107ba08d2288c5110896056c13285788b071b9c03e458184ca0c9c356457990721ab22a7c2650d5914c62978fc68a573acc3c8452797062292288c3dd02b62e0c13288a485db09940df42599db60b2c15a8db684ab095412c4185809a0bb205fc0bf030913fe2e5800f0bf513ce29b862a89cf310c3f344e589120752211c05907f61d34138923b26ed0dc6471830113dd07562118ca703aa006c0e8837083ab07546e88f311eb23d6c7438075132a4d041d781211e761c7c5f286ed20ce3d1203cc423194e3a1c03c89950796139a03ccdd100f23cc47ad8e8704622654090871f0dda07547ac84e7254a13920eac2010846006c65340798846329c1b881d100f20752273c3711cb5108e2118f5889cb2f947a244239eb6148c743807509ca3d142118d4289cb0ed482b44e39e720b5c6e444e19c7e1ed44c844db8ffa0ff2269c5ad1be10a4e3698292897f2ecc0ad433595aa0b5c1658334895b34b49058d3505ae33da241c2571b4d0fbe392934e801300243e1416d87de05b223ac6390db10cb60c6832d10b9109600b90aa859b10947b44205831e0812159c2cd056500ae017802b18810a161428a0486e3)) (q (ReplayFast.packedGroup 6 0x463454a401f8036002431b91bf0c5a18cc30f8137038e01c4039847d089a111420983f707be145c5bf801f0d420804586854f037a070406b401f826e071c004844d07be0fdc222801b00e201cc06c823d0e76097a004c01b01b2036c048813717ea007c0d581c700e207440648111062224dc2fe80810aa2045c92a83ab1aaa1af472d807506562aa400481da822304dc0488b7717ea007c00d81c700e207441fd80c907ee21fc6aa86bd00ea3a740ed9353028604cc0c2826306da0cc41b581cf0b52293c7b64091803e06ac00d8137038e01c4039811116fe0fdc43f8cbb012217f411281328123006c039801f035602440888b7f00e232ec1fb887f213604dc0e380d901b604fc0998a0d043a1a8419f413386ce413a088c13302220fdc00d80d901b648c41a089cd0ee9044600f81ab026e071c00d81110bfa024c157854b06ee08e2157c0911ed904ce0488137038e1942048c01f0356006c0388073197604dc0e3801b003e0bf4188809104ca08c43368e9d0c6a10ac30f81d106ce03e41988941055e1af40ed82bd042247647d2409181b2036c4e6813702661a845c184230385007e00f91d50781007e00d8137038e02445fa83f710fe1af403a801f05fa0c4412f8422803f04dc0488bf507ee21fc5bb801b00e6036406d81c700e23acc3978353126e17f4098801f08260cca1a9c13700362fd403881cf1ed904c61ed801f026248fa195c1af07f6287c09b8bf507ee0cac43f8a1d11c60dc40cc92a91d35024612f80908677349c09dcd590b5a356a048c01b027604442fe860f06a602441e98a91022e0cec9e180d901b6273409b81d101924acc7fd909b05fa108c312439f9d52368c0048d268677036406d89cd026e071c23b833b073e457c1e583d1095111de12f9296873f0984621826286a7006c09b81c700e60d4c23b8377888e0f7a09dc01b01b604ec50091b886830c440e0852a8277179c2f7801b026e01c403980d901b60ddc18889370c223acc84d85fd06820d9c94b8a0d02764c1c54884f7181215347df434181b2036c09b801b04c20d04621882304b10dde06c80db026e273412f818506da261a0a0c6790cae19ec1bb83de826f006c03981410bda44cc2f285eb01b2022c1cf81370cf6149a09bc0d9003601cc04581410bda17ac2f29133073e04dc3428526826f0fdc00d8073028217b489986d301160f7c345800f0c1a04dc0d58c8d0aee109a09bc7ff026e1464506439f90ca39cc1324141873e144c7ec801b01d20c547ed851d0d0219ec2a391d50d0a097c2f485f120420d7491a82310cca399c2439103028207445718e39014613342b3880a8a8f3f6c1fd8487201238e44d9451d89aa121c11a4513873e17c42f480d900360fec1fb84d50a262194132825f0402399c848920b03de1b842604513873e17c4215851d25c6144c1348b828a3b006c04581d103de20e40e64513a0224b8c8258832873f022c1cf826507ee022c1cf91d522d2006c039913300e2036406d868507be38cc733825f0c0649cc01280e728650e7e24490091149001e1fb801b00e2036406d83a90a8e001a1c7c3fb00ea26cc4d38cf30aba29ca0e3c513003601cc29b901d07ba0e7c0e3866d04be12fc1c741c7803601cc29b83f7203a0e7c2d18fd907b20f7403880db07f6071c2fa83150db214742e28a8b27a222e42b78ca3042e3a521cfc39f07ba006c0398071237e1d8a1cfc01b00e601c41ee80db237e328c1cf910307b2377c90586a28a27006c039910307b20f7490580710a26377c3b982650d47006c039807101b6328c1ec80d907f60d9c50693071522009407282879c720a1c351477587f638e4a18477387ba006c03980710a261d8e06d8ca3071d151e1fb92310a8e05ec3b1920b220611da3b1c54707ee48c40bd851300364204026807302721d8c2868e3307bd1d8e26e8447089a11da3afd21b283e0a9a0dac38103691d564038dd68ea7229c180891e861b229c18689328e7b23bc4658195114d083607d820c8e774144939447f81c211fa34dc097035d1a4674880788b6f1a4434d85b68e4313041b343638886118c1b1470d80e201cc20946318c6223d2382c04d13150086369802082af02d48ef413389ae055c09993c28e030ebc6fd42eb85d60ec41da8efa8bc3097c5e5434b8bc2192c1a5919a8df71644368878c8ddf393480842a58a2a0a9411746e9a4160822373d14305211b962d680751365123e70f8425091e0f6424783dd1fee35e400d8fd503a205244228f2e8dbf062c0738b8e891f3f9c7d98d791246211409087230ec61b7c7e4848f1f651b7e7f892b514f210ac9108fe4891f0ebc7fc446d908a0842212c52f18dd0a36188848684770fec146823a874f0bfc0ea432187f60c821b1c3a5074e143c212415f8dbe075201bc0370d5e11a4075403781161b7c8619157089e17c42158541090e186c23683fb00362a448df8a0d13120d8c2b38231226a00dc4978925126224cc0af891e806f123c01b8f33029234f201bc3af006e3d042d68a968dbf1b8436f84868dc33b9c1fd92cf09aa17c48ab82691c711b7e30d90108dbb121c0ea46cba30e4702124c80f277d074e12482cf03a5075e0eb81e48d874ca40b0428384ce0a0c49584c084db1f6c8b9826c8d5b259c4b08155115d19ce1a48a908c9b34d421f8d2683ef) (q (ReplayFast.packedGroup 6 0x99414e8286810300241ee801b00e606ac038801f07ee001c06c80db07f604cc0408393082602447ec80d704ca04c4088847d06220dac56e89cb181a301c2d6891d01ea23c2088c0db01b2006c03983f70266044404841318aaa0446514831481af20e400f4091801207bc00d807301b603641fb81330122121c5a79010812300241ec808107ba06ac00d807100e6104c6ef800708fa0b840e9408181b6036400d807307ee04cc00f800907ba40742838481169e122430f8075000e036406d83fb122e03e44e58c0d180e14f42d68a1f085a381a00fc00901b6036400d807307ee007c099800707ba06ac03884130a9e20dc09f84b3053a0ca47e180ea804b110c1a4401f80120f641ee801b03a230d2004c007003601c403981d101b2036c064800907b60244012801f1d3e02146be839e803f009400f83fb00ea26cc19b801f07f600940038081085604444b786e5086d020600f81e701b6036400d807300e2001c00483db003e3bbc08440258122007c06d80d9003601cc0388007124606ac064803301ae01d43158131026e0e443b286ff014200040408143004a089c4cd813f141a0cfc548885109021a8424341378262007c1fd80d7000e10ac088843f12de1b942474131803e0fec06b80751366024401980db01b2006c0398071000e248c0e880c9026204dc04080a10dfa1c8c090931e826f06ac01280e7012d04c603a8033035603241c887650dfe02840408025155e079a06bc09101ae04c400d81d11d962d8c6d5413181b6036400d807307ee04c4099cc190de504c606d80d9003601cc0388007001204c422084d7003e04cc7268b4f051a1a8455c413381b6036400d807300e2001c004813109ae0f6c777801f0266404418a84e6826706ac23e8b2d004a04fc62186a1048104c60488033000e248c06b83910ec21edc3b286ff01b6036400d807300e2002425583f703560fec06481af143e12242408ba90222099c2c9861f0de62a545a780810142027c0a18757128e04c42da8a1c8263178c2de85bf0b82245c73a40d7800e10ac06b8d1d022306ac00d80d901b6039c339808f0bf9035e0038d1a8123024406b801f07f604446b786e51ad9044600f862b012210ac06d80d9003601cc00383f7035612045d486f3152a023c33988bc81af001c3264091803e06ac003801b00e201cc0e880d901b60fec0488081004a04fc06b89b30262084419d40d780ea3352048c01f01b6036400d807307ee074404880d718321bcc80440d787f6032409989b28123006c0e8809100ea3492048c3fb01923544108839f1ab21b946ad401f81b6036400d807300e2001c004801f0122020404780d704ca044411880071246006c0e883fb0192050c26b813726a604ec50f8f1b073e134c6f7413b800e170c33981da826f001c00d81d1026e22f43398d54826f0fec0648a1f026704c4108813b073d04461ed80d9260e00740408231000e248c1fb801b03a20fec064827d1c8613542678683045a096c08880a1117a287c0988211177d04c66838d090b5a33da088c27d0dfe1bf43b28723057a170c7108b7481af09940d58091043e457c00d80070a720fdc91880db01b201cc038800907b64c1c00f86f30aa211c406b8617020201641fd868307960bf41b384d7012e287c087c8e31e92287206bc3f7246240f4003915d20220c540ea4091803e128406d80d90356006c0398071004a039c00f83f701221a9c06b86f3203648c206bc0db01b206ac00d807300e2009409f80070ab1024606d80d9003601cc03880070356009409f83f714d6156200fc01b000e14e41fb81ab00e201cc06c80db04ce086410b900b004a04fc073841f196e007c2eb86b713120a2434d401f800e006c06c86af0d620a041c38fd90c7a404403c400987ee06ac1ef80d7012649cc32c849d0cba414429c900a800f006c038807301b2036c09b81c7000e17dc13f92450012007c0d4809107ee0f7c06b809324e638cc24e91b9162e0dac32e40d787ee0f7c0499273004a039c5c64091826e071c00f8fd9000e17dc215801b03a23fec12f92e30212073200fc009026e001c2fb827f038e006c038807301b2036c1fd8f6d062a007c12f8ffb04f60fdc36c882d10fe15bc5d68429090e114a00fc009003601c403980db0356328c7b68009000e04dc06c80db030a007c1b68177071e290a00fc0d901b606ac7b68007062a04dc922801b00e201cc1328e4306d60a740128f9b01ce043a004c091026e001c2fb84d70012006c0398f6d062a0db41b38e4323aa007a048c137000e17dc26b800904fe006c03980d901b606a41b683671c860dac5068b16803f28344298a908013006c0398137000e17dc06d8071153e11340c28137000e09fc1fb887f038e098a003c1370036036406d80090c6618b431b91bf003e2fd45bb80910902001c398923f0936417442d882316060962003c0090122007c240813716ee006c03980d901b62fd431b91bf0c5a18cc03883fb07ee001c54a801d02622df482582012122073c3ea885b14da08841b44091826e071c1ef8091003601cc06d801f001218dc8df8071082604dc5fa862d1026035c1b38a0d152209348f983f724e6097a06bc01b01b2036c1308093152a1202048c01b00e6036406d801f001218dc8df8071082618b409b81c706da001c1ef8481114a) (ReplayFast.packedGroup 6 0x45401380e301ae01bc1ec83f7000e032433280e9184a2f0409cc9e7122240ac3e387c90dfa1c945ed8c471a0641346b64133805a04541ca802701c601bc1ee83d907ee001c06490091dd2036427f867b0d0230940a787ef0266333a086c9a3271900b606b800700f60f74098915d27b2063c56c802d05ca0432098c00715fd045607180d7000e44cc57f813101c6407406b800722660f741ec83f722ba141c03d8611022a0a545414115a07a309458481148263038c80e850301ae001c899818f07ee06bc133813118ba072409bc2e5271904c606b800701c644cc0c7870b12ed04be008850b2039038e00383d907ba035c097825107f600b4071818f08924aec60d8235053a128c14340e38856035c03783dd07b20fdc00380c90626043462e82e50262038c018825702674b2c48887d10ad205645ed40e39c1a37f462f8df51b7e381404280e28263112456c410d81ae0c4c16c806f13ce0f741ec800701921c2c0c98029021a37f47078d85070202140d180410a7e46b445a872d01e21baa086c2570f862dcc38d8fcb15b638f2016c06f13ce035c1ee83d907ee001c1fd8c471a0635b40f8802d0766043462e8d0d0a7e080c189897f05b246b4393871b1b360af2097c0d70636001c06b812f031e176460d800707b2035c1ee92bb147a128c18a903d05fa0fec09980f5026104ce47488e5063e23b2098c93102622524951895282631aec499412f800e112457f40d781ae0752088cfcd1fd635c425b8e1281af027c06b82fe821b357c7da8fbb096e37d206bc0070412001c08680d70c220fdc84b923707ba4bb40738265053a2bf206bc09f1d210286661834d13a901be0378007272a0f7400392bb18d6035c03782fd07ee240c05081e305fd02869ad8bd50292394a04fc007041101be1ec83f707f6032408880d712fe04bc04f8e1b1a1238040998029010a0ecc03a85af014237e437b8c5d0c8a1d046c58041026e01ba04fc12f02220fec06b897f013e0fdc06481310a4a0ecc09985af03d21c7c3a181370222035c45a413792ea25f416f829882670fdc73e41318222035c04f83d907ee03247fc8d771fa214cc5b980751cf904be06b809f07b2001c0648cf1189a318c66b8533035a2dca06bc00701ad01fe976825f204222ac03f91e6813f04bc7b28dd71a8e001c656802901920f747b0814907b23d2c042809f0dfa1c8c9448e8c825f37141ee80071c2235bc7f48ce31fda05240f8812e82230f7400381d1022208246e28d6f1fd20524097cdc51fda35bc0648e1120124522088c3f7000e063c6568f650766081462e8f40821f0e741b540e7833a107206dcf5f1d1216b47b040d9897e0db206bc1f723c9025620a8e0e812342a48a0408f8d261822040c4c715c901ce1b5836c80e30a943eb82ac804b230443b401f8a4600a403a8fdc801338743808df2800f006c00f8009000e074406c80db07f603240128fd9062209ec1fb80710c4a18e42a4883680e30204012c01f000e006c8df807100e6036c04783dd1946083c1ec8024811f006c8df807100e6025465d801f012a1034003864108fa006c8df80d901b6023c09f85fd004a1a341ed845901221fea012c01b000e30848df802506ce228a04ac01f000e190400d91bf001201c403980d901b637a436980d7012a13741ed808f027204fc43340958902002400d807100e6036406d8a01096a0f6c04a40d7803e001c3208de90da6120400d91bf00e201cc06c80db1946023c087818701ae039a087c4670baa1b7a073c1e71bb9035e13283fb003601cc03891bf01b6328c50f801f000e19046f486d300b20d9c5068091152204041b8810e8123006c8df800718420024506834315220bbc7b6408f800e074a00fc01f0012097a00fc3fb003e01d44d983f701224b1c047409180ea26a2047c3fb003e18ac3a6807513661b44138819909ea1e943b5805907760e3473583990f421dec1cd899900ea453c4da89ad077a29bc1ef86db13410096004801b01b2036c506812f10cd007e1fd8009003e00941fb8007011e26cc46d81e30122188475792a9148d02460f1848709123cfc221894e811f036c00d807300e2001c00483f7003e0fec0128ffb237e4be44d8917b03c61b444cc8593011e23544dd809d033202cc1c287a1138241c42019196811f188437c8e4d19461d5a012c389138a3a2a00fc009000e006c0e883fb01920bf412f8ffb136600944918081119626d400f855d032234c49a98dae8103002400d825f05fa3fec41683fb13660164138874d1e920404548908110710096004801b04be0bf47fd882d07f626cc1ee870d0eae20e400fc9b50d1226c2004c1ab0036036406d83fb00120f741ec801f00ea020407385fd011e154401280911366035c0458771134e04443a640d7803e0fec03a80911366002404080db003606ac06c80e70bfa154401283dd00e201cc3a68307167212f420989a6812306ac00480810036036c06c80e70bfa0f649838551004a1fec0038ad88103020400380910c82035c0044111967212c44d740d787ba2a0c3218f9303dd024606d801b00e601c40d5800907ba328c7ec801b000e0bf4040800907ba01cc0d5807101b2036c02c83fb0122430c58f83151506190c74c8a1f11c628742a886d11e25024600d808100120f741ec8073035601c46ef83fb01ae))))) (q (q (q (ReplayFast.packedGroup 6 0x27e00392ed05f207142a5809e80ff007428785f506be024c03791d5000e18d4189807f0a8a071482e822e8187143c00e85f5006e001c037900b045e198410482030a8a293a048c007160a02e41af8093013a00dc003801d001a0fec061807b15fe03640e2854b045e19840488cc081b3001c04e80b901260d7c061807b0a1e00dc03791d500fd030e0618edd03a5030e01b800725da0bcc17c81c5045e0ca411d8ab88173097c037409f801a001c11d8a14813b00dc03791d5000e4aec00e851f013a1724158835f1b7a098204ec03700de475428f800725760074006809d20c60d7c13083670cbe203422c409d806e001c976801d00de00341fd826504be0a741b58e43168e074c03d8aff031e0bec0488c710cea20da048c475129a023e1f480c2806f01bc006914d04bd00760038091001a3b2401b809d06360c5400e861b0519007600e806f013e0274047848900de00dc04e801d06360c5405c81c1035221e42b8825e811f024404740b9806e027418d80070405027606b801c812300dc00e809d0c6e00340038091198201bc1fd80b907da150c54e83df0d0a098205cc06f006e007404e800d012205045274091803a02742f285eb006e01bc38e8417034e0244189409d803a00dc0748007062a0c6c04e838703724bb4876409d803a00dc18d806f0146027404fc4c104c9027601b801d062a03a400680070c36121c66083f71bcd00de04f809d00de46cc5b480b9006e057a05cc06f2366043204fc06f01b2233c05c809f013a3a448d9801d001a001c5b485e90be20a0c4958d1904ba024480a854081c725fc096862281b3007406c84c101c5036604f806f236608ec00e809d01b2003400383fb1dde150c50a40d987f60fdc9fd40b385fe1adc94585450cfd027600e809f01b2184431683a6803b001c037809d05fa007497680b3001a135497090c308b20d7441f401d8166027400e901081c70994037409d87ee01bc00383fb01ba04541ae80e3003a2bfc03c8c0f20820272071c0e300dd045603792e101c7459c5b440dd800e2c1204ec6931ece3b8c1608dd4803b0a4c369800d07ee135430e8b23003a116a037c06f11d2038c98a406f80de02cc1fd80dd11d60fdc4708591013a01bc04587570df223b4075c6a1141d0376037808b01ba01bc075810d89aa2da2075c06f0da622c42f68b6881c7022c03740dd81ba01bc045832081bb01bc06e8199013a01bc34480f5011624ca06ec08b163903668e880d78bda02ce0458b688143022c97a409d8c2a01be084800d000e0fec06b82fd00de0364071809d083628cc1fb81e301b902761fb83fb2476038c0ce82fd000e0fec050943111d64bdc509809d214a1e844ef9071016616541c2826f1c62289a050c00d0afa0284470859103f22cd2050c199000e429405040e3833a0bf4006800707f628dc47783f7060248ec50b90a513f202744f181e30f4241c48a5820b08bd03762be8bfe80df0364621836d01ae0bf4006800707f601bc20d8a3714660fdc2be81e30e663dc2037c32100de0db406b82fd001a001c0ca873d06020fdc4fc81e3058901be1fd893100de24d206bc00725764bb400683fb07ee035c06c8a151d923174123871906da0d9423a86c1183629ac5648b5b00f5035e00380d681b3232c4db81551361035e0069034811f00340038ec880df15f43ab83f700de023c0ca834d142d023e1a689a880df0d34493402d88d61202008c59106c100360718ffb01c6035c0478011005a113c2448633132e003429b865304620fdc00383fb04ee3664848820916f20374787875b26850046016844f091218cc5d48997002200340058537046201bc1fb80070bca036434e865702ba069c6cc40d99b2e08fc8e984c0811f038c06c808f1ff5036606b88a2811f001c08680b9257e035c071823107ba036404786a5095d023e1ee8007005a0fdc1fd93d901d612242218f3f0412404c047410d81ae038c11883dd02e231ac47e81d281af038c118802d00de0f741ec80071b8a04c406b810d25762e845c181ad108a3fec635866704524f6425388a900da260a086c02d1b8a04c431c80e307ba001c05c823117064afc25740e3805a0f741fb8007025e038c08680b9119e0e74976825f04ca0dac10c813b16460454140831318ba04da09dc44f084e122208ac0b916460a0462e81148267078c08b8baf03150436097802d00de001c1fd92ed04ca043429b8dc5089e13fc78789fd0aa625fc2d68e6c821b04bc132825f000e0f74073802d07ee0fec09981310c620c4c31c810d05ca41cc14e825b1646007454d413384762342097c3fb136600b41c6812f0c5604cc06b81398dd22342099c95b1196158403683bb0eda1e9c4d8819926d104be1fd89b3025e232c4cc895b04a626c2097c02d07ba0fdc06b812f03a6228c06c820f090e12249718443066a3cfc48690e918d504be01683f707f614dc22784890c661ad404588a4822b430c107829081af00b400380d681c700b4003820901af3714582402d81c604bc06b806f07ba0f641fb8007022a002c0068027005a04cc09d8313046a18d431780c9027e0364332867b04d613045358d9913ee04e209fc62f07f6039c101825f2122293c198872082770c5406b4133805a04541ca80e301ae0fdc00383fb026604ec2fb8635021e1ad209dc231005a) (ReplayFast.packedGroup 6 0x6fc1ed81d11efa1f0c392801080fb3e246a6825504ca16c2008c52d0ef21f240084037810a03848b68738804f05441ef401d87f601f48d1801d214200646c98b9f23fa165c5bf848120860fd43a380c710fe02dc36b92d9127603641ef87f90f32119c24f818b033e032c0a98eb7226900761fd807d040251141fd8583004e00dc00e80e2804f0fec03e81d10b0608040258077004e468c49d85ab00b2027c0a9901111664e241ef915125c6097c1328e671f460a74841900d01b64f4204fce9d1cb635045bc8489057a10ac38f890504221bb479b8d3d13863b8416b8f1d1cae3ce45be8868803b027c1fd807d090e160c06486db003a404436a80dd06da3c7204fc3fb013e01f2071ce5b09221af206cc3fb00fa468c96c90430dae42841fa874723fa364c063915f089a12041df8913033e04ca01bc3fb00fa468c96c893b006e1b5c85087471b26113424080cb877e475c825403787f601f401b809fa88a0ba201bc0c907f62594255807d234624ec100858304be012c13280d921b6027c633821504e61b141b780e3269a054435e81d508f24d244f985a5050a032c1fa80370c0204940b5871481c7436c362825f042a027c25591a325b204040718e5b01970dbc1fd896502a64d244f985a5050a1af46aa90e3024a032c0b740e384be0804139821509124b7c29c8865054e046206cc3fb00fa468c100804b04ca097c2c1904300b20adc06c80e30dba1b6c69781cf065209fc0e940e38dde1af405185bb0d8a036e6aa86bd02a604041fd830d11664f9c4b8830301960dcc0a240d987f6410c8d182b704ca4d340ea8153033e0fd4063907f031503261a2826501b20fec8d180db0e8e47f475b80b70191036e06c80db01bb135c27240db8dba310c1a291a325b24064045816118ce13a48af861310820d1a06cc34507f601f496c801902a6099406c8c431aca40640b083dd22be1af206cd017188503268af9134803b436c00e40c38a6e09a205cc44f0bbd02de36b8e5e816b18dc27940a7826a1afc0b991b8813f460486d409d87c63f041da8f8e81230634234870480ff18bc31a84510a6e0fac42d8b7717ea147a03dc533084901be466825f043629fa01bd0e30f461c4c034811b006e032c0a2403d8206041437540378c8e059c588401da5b20efa008c0070eed00361518dec800f004435b86af000e003415d8b04801b004435b86af000e003400e807f006e18443ea83a6806f00340038011003a01fc78783fb12fe17642ff8e9113021b3480f87e51206267c4be400d806e004435b86af0d4e01bc0068007257e4bb48ea8265016a02dc1ad803d01de248457586110c361a4200ec00d0a72004400e806f000e0244308807b1e1e207452c8abc81231d5c00886b70bfe0074037800707f60c6c7488179012225fc4c0911b20e60acc56584cb0f6100de00e806f000e043c01b4091803a2c0c1b3800707f62bfc74880e31cfd00de008800d000e00dc2378465198100de048809d00de00dc0038aff0d21027601b800701222bfc008800d040e027430d8574813b003400385cd20221502048c037000e2c1401b80070022184403d864120b6183c04884410901024600380e7047620da03fc6b70d5e18bc15d831a806f001c00e8011006e111435786a7001a33041fb846f0fdd00de35b86af0bee18bc3ea861105760e9a008c00725764bb400886c1168a0e740ce8037003a00341fd84d709a201fc35486b1275a46148e985fb0122063c13c807b15fe0bec31d880f0a3502466f48cc080ff004401b84d109ae00741fd807f01221b6404e880f002200dc0ce800709ae4aec97686c1168a007404f8c5d014e0eb45fa807b0301027e003800d19810276008800725764bb436092bf001a05b4660409180fe0044037818d0d32004401b800709a24aec97686c1168a0074006908b0752330203fc011006e001c26884d725764bb43608b4500de0e7400e83fb0912120403f818d23f2422484586b5075218f403d8fc316a20bea03fc0370022001c26b84890c7218cc006807f18060b3c81a407f802200dc00384d709024aec9768b45091218e403791f9181e18cc1ce801d07f601fc62e8355040625f44bf89730cea2e443d8407f801a001c2a08b0505fd004601b83db002201fc037801d06d608ea047c8d701ea246a03fc07f07ee00340038d0480ff2da400e806f06d600dc226801101ba08ea008c037003a01bc118800d01923c94008807f1d3e349c75480850ad22f6c37a87bb078e122c26e844d216501fe008800d00de08c400380c9011e01fc215843509022bc4644408f806e12ac0068f2500de08c400380c9076a3aec45f8ed5010a14b49f2917720aa16441b0820c802300347928037095601bc118800701923ae46968ecb1d46322c04293e50a5a45dc82a820d076a004203fcc3d192249646434037801a0f7c01b806f000e01fc95f839d02ad01fe03f808f001a14e2047c037003a01bc00383fb04ca097c1b58e4306ce2d1c1af80910412080c26c808f20b90246037825f003a099414e80071c860dac5a383fb01220c6c1898a4f1f3e0fa48484091803a01bc132829d06d6001c976800d07f63c3c4fe897f01b6168411d842b039901fe01b801d00de027428780b901260d7c04885fb018601fc04f82ff01b20fe2071cc9f01c503668f9844503a9)) (q (ReplayFast.packedGroup 6 0x237c035829311ce12c427787a10ea2418426a82c319d5026e04c808903e203ac045875700420d1406b86d3116212ac27787a70e06026c14988cb024e239a04dc977135601ac55b409981d603f4073827111d602640ee88e681334f6c3d0875100420d741a288df22224452044c0eb01161d5c010834503e2039c086809b11d604949ed86d128921e843d38717015a02ac3a8870303ba034447380990962193c24b911501e60e0404481a522d9039e07388e283e303f4075409b81d603d408680eb004223ac9ed87a70e06034404d88cb06ba237a086c06911d600841a280d70da64f6c3d08751021a1a1c10786570caa0c4447388d9233a237a086c08b0219077606b8f4e81d7022c3ab8021068a035c33280eb121a0d740e48131124a07740f6893127b61b440f88903020a23420f8c7a70fa61c0c3d2876b00d615848e680d1077616dc29680330d2e0c920f6c08b03d9077604581dd03db039c5b441dd811604c40e487570042035c498821d021e083c0b7822d0b4e419419e41c9811624ba075c08b046203ac5b441278136049a010c1c90042035c18886290801008606b80208393035c0128ba4835703ec0c041a78a6e113c2fd41a39f0604820c1c1c912f901460c18050811b02340f6416d804a06aa051c0a300f10146028816c832301a468a417f8d5e19c20b9c1f1037d05a6a228202827f04fc03588c481a750440694127824e12c461d416583ce17740b9415382be062a08fd3e90fdd01e603c82ec81bf157c53781dd0e9d01e601281bf00f2047c045835b01be0a2c110815302360594099816900f2037c012828b02360c2c18d86dc81bf06fc08f835b011601e406f814482d30c6c7ce40df804a0c6c4b8817f0442274c12185dd0d8e0594033819713a239747ce80de823f01e408f828b123601e408f828b01ea235a08fc12f004a01e408d8309003601b42b1831b195501e606081bf1206022c1ad80251302260c748831b037e25cc0b280791f3a25b2060c0f51169009608f80250321015631b8a68804b047c0cf81a7004a022c0fa402582d2069c08f897f004a08144be93690f421d440df820b042a25cc2399115045225ea012c1a712fa047c4bf8055034640cc06080252571030608f819f037e03043fa847d042a19d44b980fd0696240c045821a834f01540d190331f521aaa0d1c31300ab09140d1824b0bce17bc0d387d50036047c0cf824d05960152126c2450346092c2f385ef034e1f540ea424787b21a3c0b74245823e089408f816f037e433410c82150346171c12286632136047c123824b823e19d407d819e848f30cc114424581ae068e00d8f0f034507ce15382a9002e2fea0d1c025039505a612f81be823f468c36b81a30c7a0bf42dd87b302d235fc2cd874712d222d44ba80af032e03ec4bb847d004a047c4bc41a3834605a445a41c5a3be2da20d1cb9f0dae16ec2cb81990e8e03ec0e24169973e1b5c3a385bb0b2e090c0b4819901f6068a0b4c74725b21b5c1aa81f302d22e7c8878c78848704bc14588d683e70d545cf8747221e07ca120ce910636006c3498025195508fe0f79386847709cc4324239980e1b944e5418983124d3a06dc2b917d1001e00380da80ff001c2c14019803201fa038c01900e100960038024817b001c05e4235800e1782117c0070dcd02fe00380be845b001c1e64229800e136a113c00705a5013e003804e844b001c5ec4221800e399210fc00710f5004e00c8012843b001c53e421b800e2bca10bc007253d083600c8a8a840f001c1bf40c7800e031a102c00712c907e60038d8c83ef001c57b41f1800e0d4206fc00701bd07be003893a83d3001c6ca41e7800e2e4a0f1c0070ad90736003830e8393001c8b241c780322f1a0e2c007217106ce0038ee4835f001c39f41ab800e50a20d4c00725b5068e00393d4833f001c337419d80321f720ccc01916fd06560038d568323001c378418f800e4f7a0c3c007236106160038e2a8303001c92b4177800e4f5a0b9c007216105c6003904282df001c1fe415f800e067a0aec00710090566003880080ef001c03b4157800e21da0aac00710f9054e003888a829f006428f4145800e220a0a0c007111904fe00388708277001c4474137800e225a099c007111104c60038872825f001c437412d800e2242090c0071129046e00388988233001c44d4117800e224a074c2bf01d100660038018822b092c1658754821f1b4417e829712064f8c03a81051266157412192fd218e1e94303876b0fc2247c2e88c93114e249c03493dd0df63e841dd41058622247c8b788a682073b3c7538daf1daa39446988245024104068bc82008057001c8a14011997a320403e85ad00ea148c0088cb118820f741ec8cb51e461f1c37e8fdf0056488a008cc591a9e040c620807d02021c94108843b19720f6c65e80111969040e03e8c5903d63202080c529209a31f462040ef8a6e113c2fc40e985d63bd477883b31929039e26a83e481c70c9c0d940dd862220cc03a80dd022e186c18893d1184a0bec24483c318ba110c50a40dd86220fec0458e7905fa042406dc965136a21f44658d4b13624c2c3d387030d9503669af83150039032e00e8208819338b471786671c5102de76a8ed70cce3b3a04fd42108c64e0a03ecd4d1f1209546f1807d1f0a14447b78e9704ca) (q (ReplayFast.packedGroup 6 0x135c511408d868a0994071408580520f7c2558053265209c4474820505fa058447687e911dd014e0188208805300c41048029008700c40b44037a5b21b5c08f402981c600c48d192d904ca097c10180290d8600dc66782910912121c233817b00a6112c94c8195094a3bda01bc0e30062099412f8029006e4ff418a403780ea038c01491a3000616ac148841508c214a4944871f0dda3c8c1ec8ac68053080c96c86d723fa0c446e3802906b6057a018c03101c600dc00e82fd042e01240b8803123464b64256804324160f7411793d923fa36647fd8155119626dc0c889b08087000c0e885ab20123b2c6d5852318fa1c7c3768f2307b23ae201bc03101c6007417e8171006e00c48d1804302c2001c5c18ffb0456039c2dc404387ea05c401b803103a216ac2cc915f12ae3664456809b18ee29d4244856b08562d8c72540378062000c0e885ab0c3e1b5c8fe88750b36457c4ab88ad0a6231da018c03123fa468c00e81fd02e207bc27880370076083418a4037806200dc0af801d03de09940b884f103fa097c8fe81d1008648d4046832f062a062c7ed8c09090e35540ed882516d210ac5b18784808700c400e81ef02e213c40fe91fd13ea0fd4018801d03de05c427891fd0082309418a4041800607442d59231104a35540ed8b651f6a0ebc7ca4037803a00c40f7817109e207f48fe91a303a216ac8ef83150ace14341068fdb261a00ec24383ab1aaa076c53a8824806300c48af91a3003a3f640b881ef062213c49948fdb261a121c10b86bc8063097c1328597006205c410b931723be0cbc0af84ea80631aa496c83bf22be166c00181d10b5600c44ab88ad18ee483c298403184ca1aa42cc825f0b2e166c99481ef02e2031c98b91df065e057c485819d16d100a66e3832f139d000e06589c7014a16ac0e88029006e01045b28ff30062000c02184f900f6052491186f5057e0b443dd8f1700fa1ce40078bbb1fc1010e05285ab03a200a401b804116ca3f5c7f94041805200dc01880a5000607442d589c707b23f3c7e886950f863f4c38f86ed0b0a19946ba8fca806f00a45db8d77000607442d589c707b2359c79183ef0f9100a66838e1b014a00a401b80030b5615a470a8c61138e3b4401792231e321bd42908e6f0f760e5c22487391c1100de00183d91bfd00a605280030b56386c70a83f507b237fc0428569006e00a47278e1d0cce15fc3e386fd02c636ba01bc043008237dc62e8d888053000c0528ed11c360f646ff8569070216ac70a8029013a08c478c84fb006e383c05a8e08814b0f74001409d81c636ba002c74707ea0db406e80d8800707442d58003000a3ebc6ac8f970ad229d46f74005800a08c400183df07ea0994052809d085603ac7f7868527562ddc3a38171038902760e88211013a341a075c17104ca2cac12f92d9085625bc35c84810b3a4c5c23380c7170e06cc0c540a5800a09942d5800307be0744101944517fe088c6608c5b14ea2cac2b48cef07623eda04ec1d10b5602741088e1a813b00cc5b1921f1bfd001600180e3000a16ac0e88ed51d7615a453a8dae800b038c698400387ea07442d583db01e603f4118810d24e615dc049848b013a07f474e827d000a35647d58def1c761f0c53a81490e4613f437e80a500061d24133907d19d900160e880eb000a38540818b62800b0744075827d03fa016417e810316c6176c45d837d1b123b4427e875d0eca1d8478d87270e121e6c0018005036e130c9cd80fe820710ac86486691fe903ae6b990d11a0d027608280f307b602740758222813b043c0e88203288a316c081809c821f08c40e88cc51ab23eac0668e9d1bde05249a9410d84be03f2082c0f307b63a9c7678d3103a236bc081c43b16c503f64e380f307b607440718d311d4e3b3c07e81fd020636bc6468b6318ce40bc3c184ba81fb0f6c0718ecf1d4e03cc2d58ec9142a03f472892730126323482f865c81fb34c4950843881e73b5403a83db1fe63ebc0e890d11c3503ae5f2820281cf4e5c274926481371af443f8ec8813301d43b44087871a075474184e10876053479e4035810e016c7408f351e6e16b46e481eb00ea2dac01a934f0e361c8c38f87670dfa1bb480292a523b213f4796861f07b634f47998149014a000c00e897f04022f94795816f07c20e8422e86dc810f01fc02dc05b1959020e8138abe80b7315c0bc8c3f00b632840438ca5096e020a043c05b07b23282041c3dd195101860a4802f2501016e656838d00b60e3461f8c5703c2313c3e1871b0a821eec0b783e107ce0f14652405b987e315c6f58ca1006632ac0bc91290e361eec2a08be518ba2fac65240458052016c371403d8b2602bc1b9819b26d251241c58cc3051e034c3d087ad00b6018483890870fb615ac041803d010e026467c403d808a137c394803d0e5902660578125024609b204bc7070e22231c0b591aa81132c6c59440698132022403480d70da633f404d80d70da606ec3d98421012e238a04dc0d701122c7c1ee90c281330224128406981ea072404c80f5011201a462580890116035c369809b038e24c204dd3db0da22204082824f0ea50266045818701ae1b4c07a80eb038e24c4368810f22de18fc308891e8113022407a80ea811323a4075808b0eae008404c81f10112026c1ae8021068a035c00d88b511c6) (ReplayFast.packedGroup 6 0x17dc049842b088a1eac3ae8787057e36a49b6840e823b3fec5c1808104624992059c11d01ae402431b823117063fec5bc8f9924ca1f540598209040205c44f240b38cfe09d4059411d81023fec5c180750462499441b409380ea367412b8d20810701d4002809307b204742b4900907ba2e840408d75108a199c09e844305ae33dc0418da8827b024c80483dd174202046e28845087a288a08ec075090634aa049c07f00ea00145bc81ad023a02041048f0f023e15f409f408180ea0204045823101261d142884093810201d40214081970601d400781fb0102095c15f8d208103003c03a86851b5a055473680d7011608c47fd8e19027a45a44b180810bf214dc6be843b125102063428e191b5a003c6ce86810cca216c2e48da90b1210c4040848d1b4e024c3fc413d8cf61a0434280d70be217a409e83df089e402209ecffb22a242f409e831482ab0ad416382cb1b42003c6ce404f809e0f7a0a6d123023d000e00182388293000c0d5413780060592093c0030481049600182468247000c50f411f800625fa089c0030469043e00186e4821b000c4d940bf800602fa083c0030459041600182288207000c11240ff8006081a07ec0031cd103ee001817281e7000c34940eb800607a2073c00303cd038e001865a81bb000ca1840d980064cfa067c00302d9033600181a88197000c0cf40c9800648ea063c003031d02f600181848173000c0c040b7800605da05ac00311b5029600189de813f000c509409d800604da04dc003126102360018a38810b000c5014073800628ba036c00311d5018e0018a3a80c3000c519405f85ae010202ac265174a228c029c0030179013e1e480368087010441b8ba521661cac46883b5075e2a8c4af899d0006457c00d8b5f03de186419686d9090e027c24440418082010c00d8c02808736cc76b80411d5607441d78ecd12be42dc2364041800a36cc1ee8d351da605240218a690081010e69a83dd1da605240028db31fce01060ff83d91d7900de001816e803b000c967400b86f21042002ced500160014524400b9d9636c400582d703f602e476c400b9d1a0b2c6d840059d96006c0e88db1000a1d94392818905ae07ec00e8ed8800b00146d8920b001500762e581ef249e0ab2005c2d71db100160018ea91daa0ed47138c91085610d41d78ec31d6a489c1d1816e8007010c002801d0006006c020800b0b3a058401b8e9100e6016c2728b7907ea135c3c192ff2272303a002c00b000600148aa807900a6006c02088d1009e030c35e4053803a002c001904b006d0076001801b000a002c18b9013202a016c02980030b563c3c736821f019a0072029c00b00060c5c00d901300b6001402081f306520e2412f92fe809f014c50a402985960b3c70f4005800600a403c8043000a078402a805311a100a6021800503c20f7402780290f0640ba02ac043000a07841ec83dd0006313c02782310b56064c10f8c3500f20334133806300be35b468181d91a19014e0059414809f010c00580030036089c4c981e1232e12241c69013089e00d497f838903a60fc475040438016000c18d40418082002c00185ab170609941aa83f5037e260410f896112ba1b3c97f87168083000c13283f5037e31742bc8003037e23ea01bce910db9002e36b800b0b7500c664b896a804f0ed403e401583ca2cc40eb400b8006006c00185ab0062087c2ce83f5004a1b5c034800b0b0e28544ab88bf04ae317435681e1002a0c4a005c0310b2e166435883f50006009436b83dd004e29ac1d2800b033a44cc3d9836316aa25da013c0030b5600c410f80690b3a009462a80271b2614d417a80b2804f0f740188003004a187c2d58d75130627b405b80370192009c2b287b90e4e010416c8312808346b4067403780060094262881880630fd4001802506aa05e462e881905ca237462a82c300a90056001866b05e2044c00a801709e100b60ab806d025d007669f83b31a89004e05680d4800b006c001c003000a08243a39372800b004c00187472346001400e81fd205a40bc8c5817d02ea46e424480d90f0616041ed84d104920102002c0030e8e319c00e82fd005a041c0038005170500b6001802998ce0daa009c013003a0824009c0030e8e4dcc001859d0632085a001c003006200a40098c9102d2077a009c02d0006004c014803103a216ac021803707663ab45b28da4806f321c5b28c52805b00a40188003187a0ecc0b48d28804f14fc11b401387b2014c014803125b2000c2d58a5f004e0ef41c183db110e22fc50a8ec9149200b40308b9f0ae618dc0098037180610bc4eb8667009e1d6452040618912121c027919518e5013e77087c70dfa0182016cf9108c647f42434027805200c476483df0052000c0188a49117e07442d58027085600b41da8b6318a500b60e88e9f16ca161a013c04f005200c402981ed211a300c96c8b3d091200b45cf909d16d2009c16a8718809f00a40188a14805300a4001804f0c3e00c40e885ab010a2ffc111853118b5021602780311871013e071803100a60214132825f246a0d6c197831502be013a042c08d146a02140298315040a00a41ef82fd265216ec3628161006231140d18e5d144a05a436d408d810a081401483df0956014c17e932902c2023407a809b107624cc26b8dba81370f7c07a893501f6)))) (q (q (ReplayFast.packedGroup 6 0xa61658fe70072016401a82d721a23d8c0ea82110052337430f8f148053248c01c8fe705964d3c16b802911a247647b3406180b200d47f3908f010e084202dc2cb0aa501168af826504be2d1c048403d85a21f32019c9dd0066277401e805b00c201141ad808e80c301a40a2405b84ca00f2022c039008900ce02d8032808b278c02289d313f6246a022c145014a01144eb84b9210a1e8c3e589d30c964fcc3024045833600cc4e9800127b61e943d0874b0ea2135c9f9804500ce018403289db00c64182032c3cf083208040e08199266a053a030c9d300c2274407f806480cf274c00082fd062201844e88065814e31ec4ec404593a6211c42193db0f421d440a1800100ca0c444e888d7008a0a82032c4d713a6211c42193db0f421d440a188d7008a0a848f789d100c70a7c94c8afc80c327444e989db06b2213a02dc08b011d00ce4f1814513c20294019819b12e21a2201ec039133100ce05293db0f4a1f842ae8665026e25c4313403184ce48d2016cb8b03a9009603d82bc8037051c02b854b053608ec0e74013819a0012000c0010116004c09880f5025d004e03c80690003016c0098001125a03d447340018002004c04d80f500d90006016842b003600c406480130eae016c33e90e30f4e1f4c38187a10f261e943b58079004a00f401980b100c647342b0806b07760df4000875d24c24412019c01b0062004c3ab803d006600f40188061002624d4064875700b619f487187a700f2009400d87d301620e640648a170d1e0ef441885610b6d00b6009802d126a288c07b88ee805b004c02d803101921d5c33e90e30f4e00f403c80250fa61e8c3e5802d00e624b450d85610b6e0d5a019c06b1a6500b600d80310192004c02d867d00f2009401e8039005a1d5c871809b0f4e1c0c0428062805b2dbc01880c900261d5c02d867d21c61e843c99105077a006c3bd8079004a00f407b806d227a00cc47088d70d1e0e640168d328067022438b401b802604c401880c90eae016c33e90e30f421e4c08b8119220a0ef404e87a70fa61e8c3898079004a00f401c803707c20dec8e681450d1e0e64699806527ca078c58940138286016c0188079004a00f401c801301c607e47c093db0ac201ac3d287a728921dac38187d301560eec03189bd2399004e0a1805b0062032403c8025007a00e427687a50f4e1dac3c787030fa6006c0398a31022e215c42c856100ce066c03580b10026018c3bf94491a660eec34f858f015600cc78d91450dc61bd40858f78803700c40fb8031019213b43d387d30e06050c03c8025007a0004031809d06f60514016803d013a00c46998399020e006c624406380d60342000c031019213b43d387030f421e4c3d2876b00f2009401e803900020274031806b0c9240ec06a809f0152059c05780ab092e125405283bd0b4e0fcc1cc83b9076e156c1098f1b08660b72000c031019213b43d387d30f421e4c03c8025007a00e42b0837b239a1dfc2c8808502ba056408c8001028a050403386f50f761ebc1e2849307fe101c202812d0276462c23e83d4810b15843bf858d0b2213b43d387d30b6e1e943b5806b28920eec0b380ab092e451481c8a8480cf155c2bd85b280b700b402d40618192018c08c89e313e24f6a02dc0670062032403c8025010a1c5c0cd8061007a13d43d3870301aa02a404b809b124e34cc2d3805a812f01e40128067026a040c01b84d1020a44343fb8c4a80cf00c4042819b00c2032403c8025007a025c01b84f5212a1e9c358870301aa02a4057837500ce029204bc09b123602bca2440858062032401e809d010a0514129812e810b00c401e809d0ac2081489883990209018601880c9007a06bc030809d023240dc3d387d30ac244c41bd8399020a0512030c031019201e40128717035e00f427a87a70e060354057806100c6285c4f183c90d1e019e1cc8561226101860d78079004a00c406484f50f4e1c0c06a80af01521c5c030803d0ac200c401c810d13f6027c052913f0109018601884bd00f2009406481af09ea1e9c38180d5015e02a401e871700c244c402dc39900b501862c590ef013e169c052405b86ea00da027c4c9009d00c600d8079024201a451b8031028641bc01e81af00c21b240588a11218227742d380c500d600e44d88e03002100c60308039136201e449791b3146e1b2409088e9032e00f486089dd2146158400d8067004a016c04b876f0fb20ee41dd91cd07320e340838ce70cce00c2046c2bf193101e600d803d00f2027404680d900d602b203cc205003603cc01e80c1019e01e40c1829701960d5401690cb039a3dec06f805b0732176409982e5024a200a060c205018228d408d88ed26d23a4444040c1803600f4185831b00b600b601e806b005902b618d805a807b00f430f8126807b25f401e8143023e03044c186c9116a033c40d881f02ae00e44619109005e02b405580f10dc501160b381290256034c0229448807b00f44b980c11306240c4fd897c818326040348156807b25f408f8157116a033c40d881f007a25a401c895b042a0304481835b04c104460888ff08103187c04040b3881200da049c3b50f0901760f7802924de0452014c0290599004e02e80128107052405e40818ac6053201cc0750072047441b4039a01202040598075010635f401c8005023a) (ReplayFast.packedGroup 6 0x5c40268d8104ca097c0128635153a035c022807d002a00cc04190eb14d61e0c0288499095101160428de1031900960318ad88037004418892110036007e1328203006a20dc9c68c07139602246158be5003e024200dc01b00220c4490881d10c3e08c40f781710056085c04e825f008e01240128015054e301c41b8c0d139616b49b287bd07b21bb47918090804b097c1328085129a15c403480a5170e054a00dc0110622484429c86390036080c171807b195e4c74359808b0175006e0088311242207bc2808171004900460088045005202f4104805b00fe16b40ea808d22f2118c61980a30245004613280bd041207bc12f801b0022005406e82a700ba017c923401b8412097c05e804b02e201fc0f78081009e097c042820900960d6c0528a67014e1434282851500e2006c0e987d5011d02061ae80d71fc6029a027c15f04be021405e836714b20a745c381d3009e2fd4040829b20961204047404f809e0664060854b011d03063ea844d226d017e2d682b500bd02e615380b9002902f610080008007000c569409580060252019c36b006502ee11d80328173099c06d40b7824a00ca006c00300190026001800880e3099c03840b1800631da057cc65006502b600185868157099c27840a980063862053c2671a5d029613391de8147000c7c6409fa71200ca04ec0031c9d026e13380ea8133099c073409784ce30e2049c0030e1d0246001834e811f000c0ed408d80063502045c267179d0226001884c810f08f4019408584ce2d1a041d0d90065020613387e280fb462c019407b8006316a03cc267018d01ce13380a280df099c05e406d84ce02e2035c267016d01a6133931680cf000c9434065a30200ca030c0031b5d017e0018dc080b7000c6ea405584ea00ca029c0031b5501160018dd6807b000c6d040298006367a010c0031b1d00660018cf6802f000c6bd4015842a00ca008c1b90065003e6d480038002000c1048011002a003c19c40158052004401e800f0006080c00b8019002a1cd40108be51a2d00f600790d4805300440078c0721aa000c101800b1b0d00660078c9c802b003c305400b8c6e35d400580288023005400c800f007a0ed40084019802a000c132800f03861424066810f064e052c00c935e802b014c0228015001e024a029c053008a0afc01c810d001e3c340078e7680a7011402980030406097c02a9253037a09d433b831480ab011402982bf002a000c0098203001e0ecc5e88ef880a7003c56c40458006080c0228053165606c40104053801e000c17140459b8a003c5fb4021801e000c0744017801e000c99c4015801e000c046401180060b44008400f8002003c00a803904ca005c29b802108a2153c0ad840a802f0154007c015000608241018045102e0b942e585370052003c061853b0bf618d452780171b962212022c00304120114029805e808b0114001820904060b94037825f20e608641399291054e141c07282c917c20d9c0a8801503a20b5c1ec8110808b000c1048203006a017c1938b5f059100d6172881700de097c13a8a8c8053069c06b80ee804f0ca4750401d854e49f41544015800200740138029002a000c92992172276014c01a4027802a009a014c029000100d600182d10e3100868c18021249500a600e80150006080c5e78c68804f000c16885f3004e004200ac001002a007401480030406205c0768003040614ec00b82e5154e172c31a8a4f15be22141828cc08053005400e8637000603b200ec0030412000200ac01500060b5c6724015807200a400e8043006a00545e7881705ca1e045464015806a000c02283b5002a10ac5b8896e808b000c022801584220b5c00a404588562dc46644029808a00a416b8cca808b00748598fb1006a000c0228203102e0b9498e8a8c808b02040674035800608ca014c00326dd007600181cb05960b5c27183b51ecd000e00e800304ca00a401a805300060b44749403584ca18dc96f80530a9d00a600182650596167c1688e7f021e01f200ec00305a23e2c5d2807d04ca043a009c4f301ae2eea001c003003a004c0148035007644cc21581a12206482c01c8fe7057e0f64022852f269e016c69b8f07017611fc780405b8e3e1bb49528efe808b34e47848e1708fe3c0a01ad20b15c500a60619033047d00765fb8003003a27240f78217008e00a428385d5072e115419184d505390076001801303de085c02f80490c323f6400e822e80530aac8f380fa803b40cc15383290225004e03f8003800600747ec8013062a3f6c7f380390052121c3c288f30206020a014c0391fce39c457184850421000e00e800300263a7431b80391fce09f415e8ae30c3e174c8ec8d86803b004c0148115000607bc01c803500b616b400e806103a900d630f8039022a14bc7f3827d057a00a48ec805a80530b2c7364003802605c441b81d316ea2b642ac8c07000600947ec8b5708560262012cfd90c72040c022401383de0004012938700260bf47ec831116fa00e48eb8113000d004e0f78025270e2df4937831d001e09f48eb800122f60db4066801302860b2c72387371a4500967f38029007209f4012871b0e4e01940f786191fb205c418a803505ce0ca455982ad0a1e0a948c5826710fe11ec2438f2904223572032c0291fb207bc031d033054e0ca401ac1130085)) (q (ReplayFast.packedGroup 4 0x457c00681fd04ca00440f791d7062a3f6c9d082db2449003600780150126023c026800903fa097c132800d15b22acc22b805100de020a00ac26500120054101807b17ca0f7c595801e802b002400881fd03de005424391d707ad005600481ef03fa004400a855920e6479c153883d090d005612f8265016601340b88011006e05fc07e804500f90026104807f0402003c008826504be00240ea808f02022f941ef802d2756111c7ff903d002a485c00b81148013099412f8201001e0044004908f07be2f9404680670036026c00a401b8022097c0078031013e485c00bc05f01690026100800f00220de412f82090a72074c8398017011a0b3c004401782e2152c0f7885d054e01c4032400f801e004400b80ad282a014a00bc00f002e482c02940178036003c05880530cd21134059400f906e2e9400d800f040600d4029400f803607440fe8061002e14fc021803b174a20dc12f8ab3001e038400c802f008205c40f78077015600fc0da83d92401006e46880290412491c0f791d68023000400d8033012a00cc012801b00220c441018097195e45e42a5801500aa1d7c33b8ad88067009400d801106220bf402c81ef0076085c023803301ae44cc043805300da01e404c939b00d500ce17b8ad8804b006c047801b0126006c00881fd03de) (q (ReplayFast.packedGroup 3 0x9c403a80a10211000e029800900060bf401c80070012000c00283110c6e2e9441b860d004e0c74010804307ba006407c80a90e6d000e02980090072000c97180288007080401488d1041204e400192470c5a18cc02581ef007a02c46f0832c801300040048011001a002c0078203012a015c8bc801515b2004c7ff80ae802b097c172907301720aa400e85cf0045003e006800f007600440f7802b017e01cc05b400b801a0994004800f002a080c005801e802b003400782312416027400a89cb180e02242d683d901223c8c3e087bb078a0f8401b4015801a002410b804903de004430c822e801b002400a8093011e) (ReplayFast.packedGroup 0 0x80090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32479 : (runProg 6 (evenMask 217) (s32479,get4 s32479 0) p32479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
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
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h26 h32 h36 h44 h70 h76 h82 h88 h90 h96 h100 h102 h104 h112 h116 h118
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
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
  have u74 := (R u10 Z459 10)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32479 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4005 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z5659 u32 32) u96 96) u112 112),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2084,Z6659,Z2084,Z2084⟩,⟨(R u63 Z3019 63),(R (R Z7270 u82 82) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z194,Z4798,Z194,Z194⟩,⟨(R Z1180 u88 88),Z6015,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6795 u88 88),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3216,(R Z7502 u88 88),Z3216,Z3216⟩⟩,⟨⟨Z512,Z5057,Z512,Z512⟩,⟨(R u26 Z1397 26),(R (R Z6223 u82 82) u116 116),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2524 49),(R (R Z6908 u70 70) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,(R Z7609 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5266 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6448,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2775,(R Z7178 u82 82),Z2775,Z2775⟩,⟨Z3684,(R (R Z7724 u44 44) u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4212 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1063,(R (R Z5736 u32 32) u96 96),Z1063,Z1063⟩,⟨Z2130,(R Z6694 u118 118),Z2130,Z2130⟩,⟨Z3086,Z7296,Z3086,Z3086⟩⟩,⟨⟨(R Z270 u38 38),(R Z4894 u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u26 Z1236 26),(R Z6063 u70 70),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2342,Z6819,Z2342,Z2342⟩,⟨(R u63 Z3244 63),(R Z7525 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z618,Z5122,Z618,Z618⟩,⟨Z1468,Z6280,Z1468,Z1468⟩,⟨Z2541,(R (R Z6946 u70 70) u88 88),Z2541,Z2541⟩,⟨Z3493,Z7635,Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5341 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1791,(R Z6516 u44 44),Z1791,Z1791⟩,⟨(R u127 Z2847 127),(R (R Z7204 u82 82) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3758,Z7758,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4312,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1084,Z5822,Z1084,Z1084⟩,⟨Z2163,(R Z6720 u70 70),Z2163,Z2163⟩,⟨(R Z3121 u116 116),(R (R Z7389 u44 44) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4934 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1297 26),(R (R Z6095 u70 70) u118 118),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2369 u38 38),(R Z6843 u44 44),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3262 127),(R Z7553 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z669,Z5177,Z669,Z669⟩,⟨Z1497,(R Z6342 u118 118),Z1497,Z1497⟩,⟨(R u49 Z2610 49),(R Z6976 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3546,(R Z7658 u118 118),Z3546,Z3546⟩⟩,⟨⟨Z952,Z5406,Z952,Z952⟩,⟨(R Z1892 u38 38),(R Z6558 u116 116),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2921 49),(R (R Z7224 u82 82) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3810,(R Z7791 u116 116),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4544 u32 32) u96 96),Z152,Z152⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R Z5870 u112 112),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨(R Z2214 u44 44),(R (R Z6761 u82 82) u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3166 127),Z7444,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1364,(R Z6195 u82 82),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6875 u44 44) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R Z7573 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z728 15),(R Z5204 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1546,(R Z6399 u88 88),Z1546,Z1546⟩,⟨(R u36 Z2666 36),(R Z7005 u70 70),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3637,(R Z7683 u118 118),Z3637,Z3637⟩⟩,⟨⟨Z978,(R (R Z5462 u32 32) u96 96),Z978,Z978⟩,⟨Z1977,Z6600,Z1977,Z1977⟩,⟨(R u26 Z2984 26),(R Z7244 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3860,(R (R Z7840 u116 116) u118 118),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4052 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z5689 u112 112),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2102,(R Z6674 u44 44),Z2102,Z2102⟩,⟨(R u63 Z3037 63),(R (R Z7280 u82 82) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4827 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1186,Z6027,Z1186,Z1186⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6800 u88 88),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R Z3225 u118 118),(R Z7508 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z519 15),Z5071,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1408 26),(R (R Z6228 u82 82) u118 118),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2528 113),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3420,(R Z7621 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z754 79),Z5300,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6458,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2779 u38 38),(R (R Z7185 u82 82) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3701,(R (R Z7730 u116 116) u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4264,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1071,(R (R Z5741 u32 32) u96 96),Z1071,Z1071⟩,⟨Z2135,Z6700,Z2135,Z2135⟩,⟨(R Z3096 u44 44),(R Z7316 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z300,(R Z4916 u76 76),Z300,Z300⟩,⟨(R Z1283 u90 90),(R Z6070 u70 70),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2347,Z6825,Z2347,Z2347⟩,⟨(R u127 Z3250 127),(R (R Z7529 u88 88) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5141 u32 32) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1478,Z6292,Z1478,Z1478⟩,⟨(R u49 Z2545 49),(R (R Z6950 u70 70) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3500,Z7642,Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5365 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1814 u100 100),Z6534,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2855,(R (R Z7209 u82 82) u88 88),Z2855,Z2855⟩,⟨Z3762,(R Z7762 u44 44),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4328 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1088,Z5836,Z1088,Z1088⟩,⟨Z2170,(R Z6727 u70 70),Z2170,Z2170⟩,⟨(R u63 Z3127 63),(R Z7400 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z353,(R Z4939 u76 76),Z353,Z353⟩,⟨(R u26 Z1301 26),(R Z6170 u82 82),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u102 Z2379 102),Z6847,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3266 63),(R (R (R Z7558 u44 44) u88 88) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u10 Z689 10),(R Z5183 u112 112),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u26 Z1506 26),(R Z6363 u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2635 113),(R Z6981 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3572,(R Z7664 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z965,(R Z5413 u112 112),Z965,Z965⟩,⟨(R u102 Z1899 102),(R Z6563 u118 118),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2946 113),(R Z7228 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3817,(R Z7796 u118 118),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4733 u76 76),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1130,Z5968,Z1130,Z1130⟩,⟨Z2223,Z6767,Z2223,Z2223⟩,⟨Z3195,(R (R Z7481 u44 44) u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z5008 u32 32) u76 76) u96 96) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,(R Z6200 u82 82),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6879 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,Z7578,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5211 u32 32) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1550 u96 96),Z6408,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2706 49),(R Z7026 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3649,(R Z7687 u118 118),Z3649,Z3649⟩⟩,⟨⟨Z982,(R Z5490 u112 112),Z982,Z982⟩,⟨(R u104 Z2006 104),(R Z6612 u44 44),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2997,(R Z7248 u82 82),Z2997,Z2997⟩,⟨Z3868,(R (R Z7844 u44 44) u118 118),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4078 u32 32) u76 76) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,(R (R (R Z5728 u32 32) u96 96) u112 112),Z1046,Z1046⟩,⟨Z2108,(R (R Z6683 u44 44) u118 118),Z2108,Z2108⟩,⟨(R u127 Z3051 127),(R (R (R Z7285 u44 44) u82 82) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4853 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1194,(R (R Z6036 u70 70) u82 82),Z1194,Z1194⟩,⟨Z2313,(R (R Z6804 u88 88) u118 118),Z2313,Z2313⟩,⟨(R u63 Z3232 63),(R Z7512 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z551 79),Z5083,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1429,Z6244,Z1429,Z1429⟩,⟨(R u113 Z2532 113),(R (R Z6930 u70 70) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3439,(R Z7626 u44 44),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z759 15),(R Z5309 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1737 u38 38),(R Z6476 u44 44),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z2814 63),(R Z7190 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3721,(R Z7739 u118 118),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4272 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R (R Z5746 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u10 Z2143 10),(R Z6707 u116 116),(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨Z3107,Z7331,Z3107,Z3107⟩⟩,⟨⟨(R u15 Z309 15),(R Z4924 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1289 26),(R (R Z6083 u44 44) u70 70),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2352,Z6829,Z2352,Z2352⟩,⟨(R u127 Z3254 127),(R Z7535 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5145 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1482,Z6310,Z1482,Z1482⟩,⟨(R u49 Z2549 49),(R (R (R Z6956 u70 70) u88 88) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3510,(R Z7647 u44 44),Z3510,Z3510⟩⟩,⟨⟨Z887,(R (R (R Z5369 u32 32) u96 96) u112 112),Z887,Z887⟩,⟨(R u36 Z1822 36),Z6539,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2880 u40 40),(R (R (R Z7213 u82 82) u88 88) u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3769,(R Z7767 u116 116),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4524 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1092,(R Z5847 u112 112),Z1092,Z1092⟩,⟨Z2179,(R Z6749 u82 82),Z2179,Z2179⟩,⟨(R u127 Z3151 127),(R (R Z7408 u88 88) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4946 u76 76),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u26 (R u10 Z1305 10) 26),(R (R Z6178 u82 82) u88 88),(R u26 (R u10 Z1305 10) 26),(R u26 (R u10 Z1305 10) 26)⟩,⟨(R u102 Z2383 102),Z6855,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3272 63),(R (R Z7562 u88 88) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z707,(R Z5187 u112 112),Z707,Z707⟩,⟨Z1510,(R (R Z6382 u44 44) u88 88),Z1510,Z1510⟩,⟨(R u36 Z2655 36),(R Z6992 u70 70),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3589,(R Z7675 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z970,(R (R Z5432 u32 32) u96 96),Z970,Z970⟩,⟨(R u102 Z1906 102),Z6570,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2955 113),(R (R Z7233 u44 44) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3828,(R (R Z7815 u116 116) u118 118),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z173,(R Z4750 u76 76),Z173,Z173⟩,⟨Z1155,Z5991,Z1155,Z1155⟩,⟨Z2230,Z6778,Z2230,Z2230⟩,⟨Z3199,(R Z7491 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u26 (R u10 Z462 10) 26),(R Z5033 u76 76),(R u26 (R u10 Z462 10) 26),(R u26 (R u10 Z462 10) 26)⟩,⟨Z1382,(R Z6212 u82 82),Z1382,Z1382⟩,⟨(R Z2477 u44 44),(R Z6883 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3328,Z7588,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z742 79),Z5245,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6414,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2739 113),(R (R Z7030 u44 44) u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3661,(R Z7695 u118 118),Z3661,Z3661⟩⟩,⟨⟨Z986,(R (R Z5602 u32 32) u96 96),Z986,Z986⟩,⟨Z2015,(R Z6618 u116 116),Z2015,Z2015⟩,⟨Z3008,(R (R Z7255 u82 82) u118 118),Z3008,Z3008⟩,⟨Z3877,(R (R Z7848 u44 44) u118 118),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4148 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1053,(R (R Z5732 u32 32) u96 96),Z1053,Z1053⟩,⟨Z2115,(R Z6688 u44 44),Z2115,Z2115⟩,⟨(R u127 Z3062 127),(R Z7289 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z258,(R (R Z4857 u32 32) u96 96),Z258,Z258⟩,⟨(R Z1203 u32 32),(R (R Z6047 u70 70) u88 88),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2327,(R Z6813 u44 44),Z2327,Z2327⟩,⟨(R u63 Z3237 63),(R (R Z7520 u88 88) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z562 u76 76),Z5087,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6260,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2536 113),(R Z6937 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3467,(R Z7631 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5316 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1765,Z6496,Z1765,Z1765⟩,⟨(R u127 Z2837 127),(R (R Z7199 u82 82) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3745,(R Z7754 u44 44),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4292,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1080,(R (R Z5750 u32 32) u96 96),Z1080,Z1080⟩,⟨Z2153,(R (R Z6714 u70 70) u82 82),Z2153,Z2153⟩,⟨Z3116,(R Z7357 u44 44),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z334 79),(R Z4930 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1293 26),(R (R Z6090 u70 70) u116 116),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2360,Z6835,Z2360,Z2360⟩,⟨(R u127 Z3258 127),(R (R Z7541 u44 44) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5168 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1493,(R Z6330 u44 44),Z1493,Z1493⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R Z6969 u70 70) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3525,Z7651,Z3525,Z3525⟩⟩,⟨⟨Z948,(R Z5393 u112 112),Z948,Z948⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z6551 u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R Z2885 u40 40),(R Z7217 u82 82),(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3793,(R Z7782 u44 44),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4535 u32 32) u96 96),Z141,Z141⟩,⟨Z1096,Z5861,Z1096,Z1096⟩,⟨(R Z2187 u74 74),(R Z6753 u82 82),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u127 Z3162 127),Z7426,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u104 Z386 104),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1341,(R Z6188 u82 82),Z1341,Z1341⟩,⟨Z2393,(R Z6869 u44 44),Z2393,Z2393⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7566 u88 88) u118 118),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R Z721 u70 70),Z5195,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1520,(R (R Z6392 u88 88) u116 116),Z1520,Z1520⟩,⟨(R u36 Z2661 36),(R (R Z6998 u70 70) u116 116),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3613,(R (R Z7679 u44 44) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z974,(R (R Z5458 u32 32) u96 96),Z974,Z974⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6588,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2965,(R Z7237 u82 82),Z2965,Z2965⟩,⟨Z3832,(R (R Z7834 u44 44) u116 116),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4780 u112 112),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1174,Z5998,Z1174,Z1174⟩,⟨Z2240,(R Z6790 u116 116),Z2240,Z2240⟩,⟨Z3209,(R (R Z7498 u88 88) u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u26 (R u10 Z473 10) 26),(R (R Z5047 u76 76) u112 112),(R u26 (R u10 Z473 10) 26),(R u26 (R u10 Z473 10) 26)⟩,⟨Z1392,(R Z6218 u82 82),Z1392,Z1392⟩,⟨(R u49 Z2510 49),(R (R Z6904 u70 70) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3375,(R Z7600 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5262 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6432 u44 44),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2750 u118 118),(R (R Z7036 u70 70) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3670,(R Z7702 u116 116),Z3670,Z3670⟩⟩,⟨⟨Z990,(R (R Z5607 u32 32) u96 96),Z990,Z990⟩,⟨(R u104 Z2066 104),(R Z6623 u118 118),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z3015 u90 90),(R (R Z7263 u82 82) u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨Z3884,(R (R Z7852 u116 116) u118 118),Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4006 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z5660 u32 32) u96 96),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2087,Z6660,Z2087,Z2087⟩,⟨(R u63 Z3023 63),(R Z7271 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4802 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1181,Z6016,Z1181,Z1181⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6796 u88 88),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3219,(R Z7503 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z5062 u32 32) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u26 Z1398 26),(R (R Z6224 u82 82) u116 116),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2525 113),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3395,(R Z7610 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5267 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6452,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2776 u38 38),(R Z7180 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3686,(R Z7726 u44 44),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4254,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1064,(R (R Z5737 u32 32) u96 96),Z1064,Z1064⟩,⟨Z2131,(R Z6695 u118 118),Z2131,Z2131⟩,⟨(R Z3092 u44 44),(R Z7308 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4904 u76 76),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1273,(R Z6064 u70 70),Z1273,Z1273⟩,⟨Z2343,Z6820,Z2343,Z2343⟩,⟨(R u63 Z3247 63),(R (R Z7526 u44 44) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z619 15),Z5124,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1470,(R Z6288 u118 118),Z1470,Z1470⟩,⟨(R u49 Z2542 49),(R (R Z6947 u70 70) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3495,(R Z7638 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5348 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,(R Z6527 u118 118),Z1808,Z1808⟩,⟨(R u127 Z2849 127),(R (R Z7205 u82 82) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3759,(R Z7759 u44 44),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4325 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1085,(R Z5824 u112 112),Z1085,Z1085⟩,⟨Z2164,(R Z6721 u70 70),Z2164,Z2164⟩,⟨(R Z3122 u116 116),(R (R Z7395 u116 116) u118 118),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4935 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 (R u10 Z1298 10) 26),(R (R Z6096 u70 70) u118 118),(R u26 (R u10 Z1298 10) 26),(R u26 (R u10 Z1298 10) 26)⟩,⟨(R Z2370 u38 38),Z6844,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3263 127),(R (R Z7555 u88 88) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z671,Z5178,Z671,Z671⟩,⟨Z1499,Z6347,Z1499,Z1499⟩,⟨(R u113 Z2632 113),(R (R Z6977 u44 44) u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3547,Z7661,Z3547,Z3547⟩⟩,⟨⟨Z960,Z5407,Z960,Z960⟩,⟨(R Z1893 u38 38),(R Z6559 u116 116),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2932 49),(R (R Z7225 u82 82) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3813,(R Z7792 u118 118),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),(R (R Z4548 u32 32) u96 96),(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R (R (R Z1127 u70 70) u82 82) u118 118),(R Z5955 u70 70),(R (R (R Z1127 u70 70) u82 82) u118 118),(R (R (R Z1127 u70 70) u82 82) u118 118)⟩,⟨Z2217,(R (R Z6762 u82 82) u118 118),Z2217,Z2217⟩,⟨Z3175,(R Z7450 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,(R Z6196 u82 82),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6876 u44 44) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,(R Z7575 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z730 15),Z5205,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6400 u88 88),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u36 Z2667 36),(R (R Z7006 u70 70) u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3639,Z7684,Z3639,Z3639⟩⟩,⟨⟨Z979,(R (R Z5463 u32 32) u96 96),Z979,Z979⟩,⟨(R Z2001 u40 40),Z6607,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2986,(R (R Z7245 u82 82) u116 116),Z2986,Z2986⟩,⟨Z3861,(R Z7841 u116 116),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4058 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R Z5725 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2104,(R Z6676 u44 44),Z2104,Z2104⟩,⟨(R u127 Z3045 127),(R Z7282 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4838 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1188,Z6028,Z1188,Z1188⟩,⟨Z2295,(R (R Z6801 u44 44) u88 88),Z2295,Z2295⟩,⟨(R Z3227 u118 118),(R (R Z7509 u88 88) u116 116),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z525 15),Z5072,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u26 Z1409 26),(R Z6231 u82 82),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2529 113),(R (R Z6916 u70 70) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3432,(R Z7623 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z755 79),Z5305,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6460,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2806,(R (R Z7186 u82 82) u118 118),Z2806,Z2806⟩,⟨Z3703,(R Z7732 u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z4269 u32 32) u96 96),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1072,(R (R Z5742 u32 32) u96 96),Z1072,Z1072⟩,⟨Z2136,(R (R Z6702 u116 116) u118 118),Z2136,Z2136⟩,⟨(R Z3097 u44 44),(R (R Z7317 u88 88) u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4917 u76 76) u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1285 u90 90),(R Z6071 u70 70),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2348,(R Z6826 u116 116),Z2348,Z2348⟩,⟨(R u127 Z3251 127),(R Z7530 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z5142 u32 32) u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1479,(R Z6294 u88 88),Z1479,Z1479⟩,⟨(R u49 Z2546 49),(R (R Z6951 u70 70) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3501,Z7643,Z3501,Z3501⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5366 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1815 u100 100),Z6535,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2859,(R (R (R Z7210 u44 44) u82 82) u88 88),Z2859,Z2859⟩,⟨Z3763,(R Z7763 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4428 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1089,(R Z5839 u112 112),Z1089,Z1089⟩,⟨Z2173,(R (R Z6728 u70 70) u116 116),Z2173,Z2173⟩,⟨(R u63 Z3128 63),(R Z7401 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z356,(R (R (R Z4941 u32 32) u76 76) u96 96),Z356,Z356⟩,⟨(R u26 (R u10 Z1302 10) 26),(R Z6172 u82 82),(R u26 (R u10 Z1302 10) 26),(R u26 (R u10 Z1302 10) 26)⟩,⟨Z2380,(R Z6851 u44 44),Z2380,Z2380⟩,⟨(R u63 Z3267 63),(R (R (R Z7559 u44 44) u88 88) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u10 Z690 10),Z5184,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u26 Z1507 26),(R Z6364 u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2636 113),(R (R Z6987 u44 44) u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,(R Z7665 u118 118),Z3575,Z3575⟩⟩,⟨⟨Z966,(R Z5414 u112 112),Z966,Z966⟩,⟨(R u102 Z1900 102),(R Z6564 u118 118),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2947 113),(R Z7229 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3823,(R (R Z7809 u44 44) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4734 u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1150,(R Z5974 u88 88),Z1150,Z1150⟩,⟨Z2224,Z6773,Z2224,Z2224⟩,⟨Z3196,(R (R Z7486 u116 116) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1375,(R Z6202 u82 82),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6880,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,(R Z7583 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z735 15),Z5219,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1551 u90 90),Z6410,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2707 49),(R (R Z7027 u44 44) u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3654,Z7688,Z3654,Z3654⟩⟩,⟨⟨Z983,(R (R Z5587 u32 32) u96 96),Z983,Z983⟩,⟨(R u104 Z2007 104),Z6614,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3002,(R Z7251 u82 82),Z3002,Z3002⟩,⟨Z3873,(R Z7845 u44 44),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4079 u32 32) u76 76) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1048,(R (R Z5729 u32 32) u96 96),Z1048,Z1048⟩,⟨Z2110,(R (R Z6684 u44 44) u118 118),Z2110,Z2110⟩,⟨(R u127 Z3056 127),(R (R Z7286 u44 44) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4854 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1195,(R Z6040 u70 70),Z1195,Z1195⟩,⟨Z2316,(R Z6805 u88 88),Z2316,Z2316⟩,⟨(R u63 Z3233 63),(R (R Z7517 u44 44) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5084 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6248,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2533 113),(R (R Z6932 u70 70) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3452,(R Z7627 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z760 15),Z5310,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1755 102),(R Z6482 u116 116),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u63 Z2815 63),(R Z7191 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3733,Z7740,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4282,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R (R (R Z5747 u32 32) u96 96) u112 112),Z1077,Z1077⟩,⟨Z2144,(R Z6708 u116 116),Z2144,Z2144⟩,⟨Z3109,(R Z7338 u44 44),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z320 15),(R Z4925 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1290 26),(R (R Z6084 u44 44) u70 70),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2354,Z6830,Z2354,Z2354⟩,⟨(R u127 Z3255 127),(R (R Z7536 u88 88) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5146 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1490,Z6311,Z1490,Z1490⟩,⟨(R u49 Z2550 49),(R (R (R Z6957 u70 70) u88 88) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3517,Z7648,Z3517,Z3517⟩⟩,⟨⟨Z917,(R (R Z5370 u32 32) u96 96),Z917,Z917⟩,⟨(R u36 Z1828 36),Z6540,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2882 u40 40),(R (R Z7214 u82 82) u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3771,(R Z7768 u118 118),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4528 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1093,(R Z5849 u112 112),Z1093,Z1093⟩,⟨(R Z2184 u74 74),(R (R Z6750 u82 82) u88 88),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u127 Z3152 127),(R (R Z7409 u88 88) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4948 u76 76) u112 112),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u26 Z1306 26),(R (R Z6180 u82 82) u88 88),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2384,(R Z6858 u44 44),Z2384,Z2384⟩,⟨(R u127 Z3291 127),(R Z7563 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z713,(R Z5188 u112 112),Z713,Z713⟩,⟨(R u26 Z1517 26),(R Z6386 u88 88),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u36 Z2657 36),(R Z6995 u70 70),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3591,(R Z7676 u118 118),Z3591,Z3591⟩⟩,⟨⟨Z971,(R (R Z5443 u32 32) u96 96),Z971,Z971⟩,⟨(R u102 Z1907 102),Z6571,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2956 113),(R Z7234 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3829,(R Z7816 u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4757 u32 32) u96 96),Z179,Z179⟩,⟨Z1167,Z5992,Z1167,Z1167⟩,⟨Z2236,(R Z6779 u88 88),Z2236,Z2236⟩,⟨Z3200,(R Z7492 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u26 (R u10 Z465 10) 26),(R Z5035 u76 76),(R u26 (R u10 Z465 10) 26),(R u26 (R u10 Z465 10) 26)⟩,⟨Z1388,(R (R Z6214 u44 44) u82 82),Z1388,Z1388⟩,⟨(R Z2478 u40 40),(R (R Z6901 u70 70) u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3352,(R Z7592 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5247 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6416,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2743 113),(R (R Z7031 u70 70) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3665,Z7696,Z3665,Z3665⟩⟩,⟨⟨Z987,(R (R (R Z5604 u32 32) u96 96) u112 112),Z987,Z987⟩,⟨Z2029,(R Z6619 u116 116),Z2029,Z2029⟩,⟨Z3012,(R Z7256 u82 82),Z3012,Z3012⟩,⟨Z3878,(R (R Z7849 u116 116) u118 118),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4209 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1057,(R (R Z5733 u32 32) u96 96),Z1057,Z1057⟩,⟨Z2119,(R Z6690 u116 116),Z2119,Z2119⟩,⟨(R u127 Z3063 127),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z261,(R (R Z4858 u32 32) u96 96),Z261,Z261⟩,⟨(R Z1204 u32 32),(R Z6050 u70 70),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2328,(R Z6815 u116 116),Z2328,Z2328⟩,⟨(R u63 Z3238 63),(R Z7521 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u10 Z568 10),(R (R Z5091 u32 32) u96 96),(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6264,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2537 113),(R (R Z6941 u44 44) u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,(R Z7632 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z767 15),(R Z5323 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1770 36),Z6503,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z2840 127),(R (R Z7200 u82 82) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3746,Z7755,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4298 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1081,(R (R Z5751 u32 32) u96 96),Z1081,Z1081⟩,⟨(R u10 Z2154 10),(R Z6716 u70 70),(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨(R Z3118 u116 116),(R Z7359 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4931 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 (R u10 Z1294 10) 26),(R (R Z6091 u70 70) u116 116),(R u26 (R u10 Z1294 10) 26),(R u26 (R u10 Z1294 10) 26)⟩,⟨Z2361,(R Z6836 u116 116),Z2361,Z2361⟩,⟨(R u127 Z3259 127),(R (R Z7543 u88 88) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),Z5169,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1494,Z6336,Z1494,Z1494⟩,⟨Z2594,(R Z6970 u70 70),Z2594,Z2594⟩,⟨Z3536,(R Z7655 u44 44),Z3536,Z3536⟩⟩,⟨⟨Z949,Z5395,Z949,Z949⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z6552 u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z7218 u82 82),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,⟨Z3794,(R Z7787 u44 44),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4536 u32 32) u96 96),Z146,Z146⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z5863 u112 112),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R Z2188 u74 74),(R Z6754 u82 82),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u127 Z3163 127),(R Z7429 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4988 u76 76),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1343,(R Z6190 u82 82),Z1343,Z1343⟩,⟨(R u102 Z2394 102),Z6870,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3317,Z7567,Z3317,Z3317⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R (R Z5197 u32 32) u96 96),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1534,(R (R Z6394 u88 88) u118 118),Z1534,Z1534⟩,⟨(R u36 Z2663 36),(R (R Z6999 u70 70) u118 118),(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3620,(R (R Z7680 u44 44) u118 118),Z3620,Z3620⟩⟩,⟨⟨Z975,(R (R Z5459 u32 32) u96 96),Z975,Z975⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6590 u116 116),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2977,(R Z7238 u82 82),Z2977,Z2977⟩,⟨Z3847,(R (R Z7835 u44 44) u118 118),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4781,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1176 u88 88),Z5999,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2241,(R Z6791 u118 118),Z2241,Z2241⟩,⟨Z3210,(R (R Z7499 u88 88) u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u26 (R u10 Z475 10) 26),(R Z5050 u76 76),(R u26 (R u10 Z475 10) 26),(R u26 (R u10 Z475 10) 26)⟩,⟨Z1393,(R Z6219 u82 82),Z1393,Z1393⟩,⟨(R u49 Z2513 49),(R (R Z6905 u70 70) u82 82),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3376,(R Z7602 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5263 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1659,Z6436,Z1659,Z1659⟩,⟨Z2764,(R (R Z7174 u82 82) u88 88),Z2764,Z2764⟩,⟨Z3680,(R Z7703 u118 118),Z3680,Z3680⟩⟩,⟨⟨Z996,Z5650,Z996,Z996⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6626,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z3016 u90 90),(R Z7264 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4007 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1020 u82 82) u116 116),(R (R Z5661 u32 32) u96 96),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2089,(R Z6667 u118 118),Z2089,Z2089⟩,⟨(R u63 Z3024 63),(R (R Z7278 u44 44) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4807,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1183,(R Z6018 u116 116),Z1183,Z1183⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6797 u88 88),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3222,(R Z7506 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z517 15),Z5066,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1402,(R (R Z6226 u82 82) u118 118),Z1402,Z1402⟩,⟨(R u113 Z2526 113),(R (R Z6913 u70 70) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3397,Z7611,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z752 79),(R Z5294 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6455,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2777 u38 38),(R (R Z7183 u44 44) u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3688,(R Z7727 u116 116),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4256,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1069,(R (R (R Z5739 u32 32) u96 96) u112 112),Z1069,Z1069⟩,⟨Z2133,(R Z6696 u118 118),Z2133,Z2133⟩,⟨(R Z3094 u44 44),(R Z7311 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4905 u76 76),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1274,(R Z6067 u70 70),Z1274,Z1274⟩,⟨Z2344,Z6821,Z2344,Z2344⟩,⟨(R u127 Z3248 127),(R Z7527 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5127 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1471,Z6290,Z1471,Z1471⟩,⟨(R u49 Z2543 49),(R (R Z6948 u70 70) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3496,(R Z7640 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5351,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1812 u100 100),Z6530,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2850 127),(R (R Z7206 u82 82) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3760,(R (R Z7760 u44 44) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4326 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1086,(R Z5828 u112 112),Z1086,Z1086⟩,⟨Z2165,(R Z6722 u70 70),Z2165,Z2165⟩,⟨(R Z3123 u116 116),(R Z7396 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4936 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1299 26),(R Z6099 u70 70),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2372 u38 38),(R Z6845 u116 116),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3264,(R Z7556 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u10 Z676 10),(R Z5179 u112 112),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1500,(R Z6350 u88 88),Z1500,Z1500⟩,⟨(R u113 Z2633 113),(R (R Z6979 u70 70) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3550,(R Z7662 u44 44),Z3550,Z3550⟩⟩,⟨⟨Z961,(R Z5408 u112 112),Z961,Z961⟩,⟨(R Z1894 u38 38),(R Z6560 u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2940 113),(R Z7226 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3814,(R (R Z7794 u116 116) u118 118),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z4550 u32 32) u96 96),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R Z5963 u82 82),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2218,(R Z6763 u82 82),Z2218,Z2218⟩,⟨Z3177,(R Z7458 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R Z6198 u82 82),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6877 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3322,(R Z7576 u118 118),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z731 15),Z5206,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6404,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2669,(R (R Z7007 u70 70) u118 118),Z2669,Z2669⟩,⟨Z3641,(R (R Z7685 u116 116) u118 118),Z3641,Z3641⟩⟩,⟨⟨Z980,(R Z5484 u112 112),Z980,Z980⟩,⟨(R Z2002 u40 40),(R Z6610 u44 44),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2992,(R (R Z7246 u82 82) u118 118),Z2992,Z2992⟩,⟨Z3863,(R Z7842 u118 118),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4060 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,(R (R Z5726 u32 32) u96 96),Z1025,Z1025⟩,⟨Z2105,(R (R Z6680 u44 44) u116 116),Z2105,Z2105⟩,⟨(R u127 Z3049 127),(R (R Z7283 u44 44) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4851 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1189,(R (R Z6034 u70 70) u82 82),Z1189,Z1189⟩,⟨Z2300,(R Z6802 u88 88),Z2300,Z2300⟩,⟨(R Z3228 u118 118),(R (R Z7510 u88 88) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5077 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1410 26),(R Z6232 u82 82),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2530 113),(R (R Z6927 u44 44) u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3434,(R (R Z7624 u44 44) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z757 79),(R Z5307 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1712,Z6472,Z1712,Z1712⟩,⟨(R u63 Z2808 63),(R Z7187 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3716,(R Z7736 u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4270 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1074,(R (R (R Z5743 u32 32) u96 96) u112 112),Z1074,Z1074⟩,⟨Z2141,(R (R Z6703 u116 116) u118 118),Z2141,Z2141⟩,⟨Z3100,(R (R Z7318 u88 88) u118 118),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z305 15),(R Z4920 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1286 u90 90),(R Z6079 u70 70),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2349,(R Z6827 u118 118),Z2349,Z2349⟩,⟨(R u127 Z3252 127),(R Z7531 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5143 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1480,Z6302,Z1480,Z1480⟩,⟨(R u49 Z2547 49),(R (R (R Z6954 u44 44) u70 70) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3505,Z7644,Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5367 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1817,Z6536,Z1817,Z1817⟩,⟨Z2872,(R (R Z7211 u82 82) u88 88),Z2872,Z2872⟩,⟨Z3764,Z7765,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4470 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1090,(R Z5843 u112 112),Z1090,Z1090⟩,⟨Z2174,(R (R Z6729 u70 70) u118 118),Z2174,Z2174⟩,⟨(R u63 Z3136 63),(R Z7402 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z365,(R Z4944 u76 76),Z365,Z365⟩,⟨(R u26 Z1303 26),(R Z6174 u82 82),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2381,Z6852,Z2381,Z2381⟩,⟨(R u63 Z3269 63),(R (R Z7560 u44 44) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z691,Z5185,Z691,Z691⟩,⟨Z1508,(R Z6366 u88 88),Z1508,Z1508⟩,⟨(R Z2645 u116 116),(R (R Z6989 u70 70) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3578,Z7666,Z3578,Z3578⟩⟩,⟨⟨Z967,Z5415,Z967,Z967⟩,⟨(R u102 Z1901 102),Z6567,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2952 113),(R Z7230 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3826,(R Z7811 u44 44),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4735 u76 76),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1153,Z5984,Z1153,Z1153⟩,⟨Z2225,(R Z6774 u44 44),Z2225,Z2225⟩,⟨Z3197,(R Z7489 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1376,(R Z6203 u82 82),Z1376,Z1376⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6881 u116 116) u118 118),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3326,(R Z7585 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5236 u32 32) u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6411,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2719 49),(R (R (R Z7028 u44 44) u70 70) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3656,(R Z7692 u44 44),Z3656,Z3656⟩⟩,⟨⟨Z984,(R (R Z5600 u32 32) u96 96),Z984,Z984⟩,⟨(R u104 Z2009 104),Z6615,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3003,(R (R Z7252 u44 44) u82 82),Z3003,Z3003⟩,⟨Z3874,(R (R (R Z7846 u44 44) u116 116) u118 118),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4080 u32 32) u76 76) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1051,(R (R Z5730 u32 32) u96 96),Z1051,Z1051⟩,⟨Z2112,(R Z6686 u44 44),Z2112,Z2112⟩,⟨(R u127 Z3057 127),(R (R Z7287 u82 82) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z244 u70 70),(R (R (R Z4855 u32 32) u96 96) u112 112),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1198,(R Z6042 u70 70),Z1198,Z1198⟩,⟨Z2318,Z6808,Z2318,Z2318⟩,⟨(R u63 Z3234 63),(R Z7518 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z556 79),Z5085,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6255,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2534 113),(R Z6934 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,(R Z7628 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z762 15),Z5311,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1757 102),Z6492,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u63 Z2826 63),(R Z7193 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3735,(R Z7743 u44 44),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4284,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1078,(R (R (R Z5748 u32 32) u96 96) u112 112),Z1078,Z1078⟩,⟨(R u10 Z2145 10),(R Z6710 u118 118),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3110,(R Z7340 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 (R u10 Z1291 10) 26),(R Z6087 u70 70),(R u26 (R u10 Z1291 10) 26),(R u26 (R u10 Z1291 10) 26)⟩,⟨Z2355,Z6831,Z2355,Z2355⟩,⟨(R u127 Z3256 127),(R (R Z7537 u88 88) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5147 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1491,Z6312,Z1491,Z1491⟩,⟨(R u49 Z2551 49),(R (R Z6958 u70 70) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3519,(R Z7649 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z940,(R (R Z5371 u32 32) u96 96),Z940,Z940⟩,⟨(R u36 Z1834 36),Z6547,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2883 u40 40),(R Z7215 u82 82),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3773,(R Z7771 u44 44),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4532 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1094,(R Z5853 u112 112),Z1094,Z1094⟩,⟨(R Z2185 u74 74),(R Z6751 u82 82),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u127 Z3153 127),(R Z7410 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4950 u76 76),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u26 (R u10 Z1307 10) 26),(R Z6184 u82 82),(R u26 (R u10 Z1307 10) 26),(R u26 (R u10 Z1307 10) 26)⟩,⟨(R u102 Z2391 102),(R Z6860 u116 116),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3292 127),(R (R (R Z7564 u88 88) u116 116) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),(R Z5189 u112 112),(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R u26 Z1518 26),(R Z6388 u88 88),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u36 Z2659 36),(R (R Z6996 u44 44) u70 70),(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3595,Z7677,Z3595,Z3595⟩⟩,⟨⟨Z972,(R (R Z5456 u32 32) u96 96),Z972,Z972⟩,⟨Z1911,(R Z6584 u44 44),Z1911,Z1911⟩,⟨(R u113 Z2958 113),(R (R Z7235 u82 82) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3830,(R Z7817 u118 118),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4768,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1168,Z5994,Z1168,Z1168⟩,⟨Z2237,Z6783,Z2237,Z2237⟩,⟨Z3201,(R Z7495 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u26 (R u10 Z471 10) 26),(R Z5044 u76 76),(R u26 (R u10 Z471 10) 26),(R u26 (R u10 Z471 10) 26)⟩,⟨Z1389,(R (R Z6215 u44 44) u82 82),Z1389,Z1389⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6902 u70 70) u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3372,(R Z7594 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5260 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6418,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2744 113),(R (R Z7032 u70 70) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3666,(R Z7700 u44 44),Z3666,Z3666⟩⟩,⟨⟨Z988,(R (R Z5605 u32 32) u96 96),Z988,Z988⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6620 u116 116),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z3013 u90 90),(R (R Z7260 u44 44) u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3880,(R Z7850 u116 116),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4210 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1058,(R (R (R Z5734 u32 32) u96 96) u112 112),Z1058,Z1058⟩,⟨Z2122,(R Z6691 u116 116),Z2122,Z2122⟩,⟨Z3068,(R (R Z7291 u82 82) u116 116),Z3068,Z3068⟩⟩,⟨⟨Z268,(R Z4879 u112 112),Z268,Z268⟩,⟨Z1205,(R Z6054 u70 70),Z1205,Z1205⟩,⟨Z2338,Z6817,Z2338,Z2338⟩,⟨(R u63 Z3239 63),(R Z7522 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u10 Z579 10),Z5099,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1447,Z6272,Z1447,Z1447⟩,⟨(R u113 Z2538 113),(R (R Z6943 u70 70) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3489,Z7633,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z786 79),Z5325,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1771 36),Z6512,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u127 Z2841 127),(R (R Z7202 u82 82) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3747,(R Z7756 u116 116),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u82 82),(R Z4300 u112 112),(R (R (R Z87 u70 70) u74 74) u82 82),(R (R (R Z87 u70 70) u74 74) u82 82)⟩,⟨Z1082,(R (R Z5752 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u10 Z2155 10),(R (R Z6717 u70 70) u88 88),(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨(R Z3119 u116 116),(R Z7372 u44 44),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4932 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1295 26),(R (R Z6092 u70 70) u116 116),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2364,(R Z6837 u118 118),Z2364,Z2364⟩,⟨(R u127 Z3260 127),(R Z7545 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z659 79),Z5173,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1495,(R Z6338 u116 116),Z1495,Z1495⟩,⟨(R u49 Z2597 49),(R Z6972 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3542,Z7656,Z3542,Z3542⟩⟩,⟨⟨Z950,Z5396,Z950,Z950⟩,⟨Z1871,Z6555,Z1871,Z1871⟩,⟨Z2912,(R Z7219 u82 82),Z2912,Z2912⟩,⟨Z3795,(R (R Z7788 u44 44) u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z147,(R (R (R Z4540 u32 32) u96 96) u112 112),Z147,Z147⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z5865 u112 112),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2189,(R Z6755 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3164 127),(R Z7431 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4990 u76 76),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1350,(R Z6192 u82 82),Z1350,Z1350⟩,⟨(R Z2397 u112 112),Z6873,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3318,Z7568,Z3318,Z3318⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5200,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1535,(R (R Z6395 u88 88) u118 118),Z1535,Z1535⟩,⟨(R u36 Z2664 36),(R Z7000 u70 70),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3632,(R Z7681 u44 44),Z3632,Z3632⟩⟩,⟨⟨Z976,(R (R (R Z5460 u32 32) u96 96) u112 112),Z976,Z976⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6595 u118 118),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u26 Z2978 26),(R Z7239 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3854,(R Z7836 u44 44),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4788 u32 32) u96 96),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1177 u88 88),(R Z6012 u44 44),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2271,(R Z6793 u88 88),Z2271,Z2271⟩,⟨Z3213,(R Z7500 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u26 (R u10 Z478 10) 26),(R (R Z5053 u76 76) u112 112),(R u26 (R u10 Z478 10) 26),(R u26 (R u10 Z478 10) 26)⟩,⟨Z1394,(R Z6220 u82 82),Z1394,Z1394⟩,⟨(R u49 Z2514 49),(R (R Z6906 u70 70) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3378,Z7604,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5264 u32 32) u96 96) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6438 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2768,(R Z7176 u82 82),Z2768,Z2768⟩,⟨Z3682,(R Z7709 u116 116),Z3682,Z3682⟩⟩,⟨⟨Z1004,(R (R Z5656 u32 32) u96 96),Z1004,Z1004⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z6627,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R Z3017 u90 90),(R (R Z7267 u44 44) u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R (R Z3930 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4008 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5662 u32 32) u96 96),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2095,Z6672,Z2095,Z2095⟩,⟨(R u63 Z3025 63),(R Z7279 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z211 1),Z4810,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1185,(R Z6023 u118 118),Z1185,Z1185⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6798 u88 88),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R Z3224 u118 118),(R (R Z7507 u44 44) u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5069 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1404,(R (R Z6227 u82 82) u118 118),Z1404,Z1404⟩,⟨(R u113 Z2527 113),(R (R (R Z6914 u70 70) u82 82) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3399,(R Z7620 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z753 79),Z5297,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6456,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2778 u38 38),(R Z7184 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3697,(R Z7728 u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z35,Z4262,Z35,Z35⟩,⟨Z1070,(R (R Z5740 u32 32) u96 96),Z1070,Z1070⟩,⟨Z2134,Z6699,Z2134,Z2134⟩,⟨(R Z3095 u44 44),(R (R Z7315 u44 44) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z273 u38 38),(R (R (R Z4910 u32 32) u76 76) u96 96),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1282 u90 90),(R Z6068 u70 70),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2345,(R Z6824 u44 44),Z2345,Z2345⟩,⟨(R u127 Z3249 127),(R (R Z7528 u88 88) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5140 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1473,Z6291,Z1473,Z1473⟩,⟨(R u49 Z2544 49),(R (R Z6949 u70 70) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3498,(R Z7641 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5352 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1813 u100 100),Z6532,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2852 127),(R (R Z7207 u82 82) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3761,(R (R Z7761 u44 44) u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4327 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1087,Z5835,Z1087,Z1087⟩,⟨Z2168,(R (R Z6726 u44 44) u70 70),Z2168,Z2168⟩,⟨(R u63 Z3125 63),(R Z7399 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z349,(R Z4937 u76 76),Z349,Z349⟩,⟨(R u26 (R u10 Z1300 10) 26),(R Z6100 u70 70),(R u26 (R u10 Z1300 10) 26),(R u26 (R u10 Z1300 10) 26)⟩,⟨(R Z2373 u38 38),(R Z6846 u118 118),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3265 63),(R (R Z7557 u44 44) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u10 Z688 10),Z5180,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u26 Z1505 26),(R Z6362 u88 88),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2634 113),(R (R Z6980 u70 70) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3551,Z7663,Z3551,Z3551⟩⟩,⟨⟨Z964,Z5411,Z964,Z964⟩,⟨(R Z1896 u38 38),(R Z6562 u118 118),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2943 113),(R Z7227 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3816,(R Z7795 u116 116),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4552 u32 32) u96 96),Z158,Z158⟩,⟨Z1129,(R Z5964 u82 82),Z1129,Z1129⟩,⟨Z2219,(R Z6765 u88 88),Z2219,Z2219⟩,⟨Z3194,(R Z7459 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,(R Z6199 u82 82),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6878 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3323,Z7577,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z732 15),Z5207,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6406,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2700,(R (R Z7013 u70 70) u116 116),Z2700,Z2700⟩,⟨Z3642,(R Z7686 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z981,Z5486,Z981,Z981⟩,⟨(R u104 Z2004 104),(R Z6611 u44 44),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2994,(R Z7247 u82 82),Z2994,Z2994⟩,⟨Z3866,(R (R Z7843 u44 44) u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4077 u32 32) u76 76) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1026,(R (R Z5727 u32 32) u96 96),Z1026,Z1026⟩,⟨Z2107,(R (R Z6682 u44 44) u118 118),Z2107,Z2107⟩,⟨(R u127 Z3050 127),(R (R (R Z7284 u44 44) u82 82) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4852 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1192,(R (R Z6035 u70 70) u82 82),Z1192,Z1192⟩,⟨Z2312,(R (R Z6803 u88 88) u116 116),Z2312,Z2312⟩,⟨(R Z3229 u118 118),(R Z7511 u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z550 79),Z5081,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1414,Z6242,Z1414,Z1414⟩,⟨(R u113 Z2531 113),(R (R Z6929 u70 70) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3437,(R (R Z7625 u44 44) u118 118),Z3437,Z3437⟩⟩,⟨⟨Z758,(R Z5308 u112 112),Z758,Z758⟩,⟨(R u36 Z1726 36),(R Z6474 u44 44),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u63 Z2811 63),(R (R Z7188 u82 82) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3719,Z7737,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4271 u32 32) u96 96),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1075,(R (R Z5744 u32 32) u96 96),Z1075,Z1075⟩,⟨Z2142,(R Z6706 u116 116),Z2142,Z2142⟩,⟨Z3101,(R Z7319 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z308 15),(R Z4921 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1287,(R (R Z6082 u44 44) u70 70),Z1287,Z1287⟩,⟨Z2351,Z6828,Z2351,Z2351⟩,⟨(R u127 Z3253 127),(R (R Z7534 u44 44) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5144 u32 32) u96 96) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1481,Z6304,Z1481,Z1481⟩,⟨(R u49 Z2548 49),(R (R Z6955 u70 70) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3506,Z7646,Z3506,Z3506⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z5368 u32 32) u96 96),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u36 Z1821 36),Z6538,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2877,(R (R (R Z7212 u82 82) u88 88) u116 116),Z2877,Z2877⟩,⟨Z3765,(R (R Z7766 u116 116) u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4472 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1091,Z5846,Z1091,Z1091⟩,⟨Z2176,(R Z6748 u82 82),Z2176,Z2176⟩,⟨(R u63 Z3140 63),(R (R Z7406 u44 44) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4945 u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u26 (R u10 Z1304 10) 26),(R Z6176 u82 82),(R u26 (R u10 Z1304 10) 26),(R u26 (R u10 Z1304 10) 26)⟩,⟨(R u102 Z2382 102),(R Z6854 u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3270 63),(R (R Z7561 u88 88) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z695,Z5186,Z695,Z695⟩,⟨Z1509,(R Z6370 u88 88),Z1509,Z1509⟩,⟨(R u36 Z2653 36),(R (R Z6990 u70 70) u118 118),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3579,Z7674,Z3579,Z3579⟩⟩,⟨⟨Z969,Z5416,Z969,Z969⟩,⟨(R u102 Z1905 102),Z6568,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2953 113),(R Z7232 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3827,(R Z7812 u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z162,(R (R (R Z4740 u32 32) u76 76) u96 96),Z162,Z162⟩,⟨Z1154,Z5990,Z1154,Z1154⟩,⟨Z2229,(R Z6776 u116 116),Z2229,Z2229⟩,⟨Z3198,(R Z7490 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R Z455 u74 74),(R (R (R Z5011 u32 32) u76 76) u96 96),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1381,(R Z6211 u82 82),Z1381,Z1381⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6882 u116 116),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3327,Z7587,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z741 15),Z5241,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6412,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2738 113),(R (R (R Z7029 u44 44) u70 70) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3660,(R Z7694 u116 116),Z3660,Z3660⟩⟩,⟨⟨Z985,(R (R Z5601 u32 32) u96 96),Z985,Z985⟩,⟨(R u104 Z2010 104),Z6616,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3005,(R (R Z7254 u82 82) u116 116),Z3005,Z3005⟩,⟨Z3875,(R (R Z7847 u44 44) u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4146 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1052,(R (R Z5731 u32 32) u96 96),Z1052,Z1052⟩,⟨Z2113,(R Z6687 u44 44),Z2113,Z2113⟩,⟨(R u127 Z3061 127),(R (R Z7288 u82 82) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z249,(R (R Z4856 u32 32) u96 96),Z249,Z249⟩,⟨Z1201,(R (R Z6046 u70 70) u88 88),Z1201,Z1201⟩,⟨Z2319,Z6809,Z2319,Z2319⟩,⟨(R u63 Z3235 63),(R (R Z7519 u88 88) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z557 79),Z5086,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6256,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2535 113),(R Z6935 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3463,(R (R Z7630 u116 116) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z763 15),Z5314,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1762 u100 100),Z6495,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 Z2834 127),(R (R Z7197 u44 44) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3742,(R Z7745 u116 116),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4290,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1079,(R (R (R Z5749 u32 32) u96 96) u112 112),Z1079,Z1079⟩,⟨(R u10 Z2146 10),(R Z6711 u118 118),(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3113,(R Z7351 u118 118),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z331 79),(R Z4929 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1292 26),(R Z6088 u70 70),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2358,(R Z6834 u44 44),Z2358,Z2358⟩,⟨(R u127 Z3257 127),(R Z7538 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z656 79),Z5167,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1492,Z6314,Z1492,Z1492⟩,⟨(R u113 Z2575 113),(R (R Z6968 u70 70) u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3524,(R Z7650 u118 118),Z3524,Z3524⟩⟩,⟨⟨Z941,(R (R Z5372 u32 32) u96 96),Z941,Z941⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),Z6548,(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R Z2884 u40 40),(R Z7216 u82 82),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3774,(R Z7773 u116 116),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4533 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,Z5860,Z1095,Z1095⟩,⟨(R Z2186 u74 74),(R Z6752 u82 82),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u127 Z3154 127),Z7424,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z379 u40 40),(R (R (R Z4955 u32 32) u76 76) u96 96),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u26 (R u10 Z1308 10) 26),(R Z6186 u82 82),(R u26 (R u10 Z1308 10) 26),(R u26 (R u10 Z1308 10) 26)⟩,⟨(R u102 Z2392 102),(R Z6861 u118 118),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3295 127),(R (R Z7565 u88 88) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z5191,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u26 Z1519 26),(R (R Z6390 u88 88) u116 116),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2660,(R Z6997 u70 70),Z2660,Z2660⟩,⟨Z3596,(R Z7678 u44 44),Z3596,Z3596⟩⟩,⟨⟨Z973,(R (R Z5457 u32 32) u96 96),Z973,Z973⟩,⟨Z1923,Z6587,Z1923,Z1923⟩,⟨Z2961,(R (R Z7236 u82 82) u118 118),Z2961,Z2961⟩,⟨Z3831,(R Z7833 u44 44),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4773 u32 32) u96 96),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1171,Z5996,Z1171,Z1171⟩,⟨Z2238,Z6784,Z2238,Z2238⟩,⟨Z3203,(R (R Z7496 u44 44) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u10 Z472 10),(R Z5046 u76 76),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1390,(R (R Z6216 u44 44) u82 82),Z1390,Z1390⟩,⟨(R u49 Z2509 49),(R (R (R Z6903 u70 70) u82 82) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3373,Z7596,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5261 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6430 u44 44),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2745 113),(R (R (R Z7034 u70 70) u116 116) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3668,Z7701,Z3668,Z3668⟩⟩,⟨⟨Z989,(R (R Z5606 u32 32) u96 96),Z989,Z989⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6622 u118 118),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z3014 u90 90),(R (R Z7262 u82 82) u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩,⟨Z3881,(R Z7851 u118 118),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4211 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1059,(R (R Z5735 u32 32) u96 96),Z1059,Z1059⟩,⟨Z2125,(R Z6692 u116 116),Z2125,Z2125⟩,⟨Z3071,(R (R Z7292 u82 82) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z269 u38 38),(R Z4885 u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1235,(R Z6062 u70 70),Z1235,Z1235⟩,⟨Z2339,Z6818,Z2339,Z2339⟩,⟨(R u63 Z3241 63),(R Z7523 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5116 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1452,(R Z6276 u44 44),Z1452,Z1452⟩,⟨(R u113 Z2540 113),(R (R Z6944 u70 70) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,Z7634,Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5326,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u36 Z1772 36),(R Z6514 u44 44),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u127 Z2846 127),(R (R Z7203 u82 82) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3756,(R Z7757 u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z88,Z4310,Z88,Z88⟩,⟨Z1083,(R Z5819 u112 112),Z1083,Z1083⟩,⟨(R u10 Z2156 10),(R Z6719 u70 70),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3120,(R Z7374 u116 116),Z3120,Z3120⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4933 u76 76) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 (R u10 Z1296 10) 26),(R (R Z6094 u70 70) u118 118),(R u26 (R u10 Z1296 10) 26),(R u26 (R u10 Z1296 10) 26)⟩,⟨Z2367,Z6842,Z2367,Z2367⟩,⟨(R u127 Z3261 127),(R (R Z7552 u44 44) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5174 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1496,(R Z6340 u116 116),Z1496,Z1496⟩,⟨(R u49 Z2598 49),(R Z6973 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3545,(R Z7657 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z951,(R Z5404 u112 112),Z951,Z951⟩,⟨Z1885,Z6556,Z1885,Z1885⟩,⟨(R u49 Z2920 49),(R (R Z7222 u44 44) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3800,(R (R Z7789 u44 44) u118 118),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),(R (R Z4542 u32 32) u96 96),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),Z5867,(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨(R Z2212 u44 44),(R (R Z6759 u44 44) u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3165 127),(R Z7442 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,⟨Z1362,(R Z6194 u82 82),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6874 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3319,Z7570,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z727 15),Z5202,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1536,(R Z6398 u88 88),Z1536,Z1536⟩,⟨Z2665,(R (R Z7004 u44 44) u70 70),Z2665,Z2665⟩,⟨Z3635,(R Z7682 u116 116),Z3635,Z3635⟩⟩,⟨⟨Z977,(R (R Z5461 u32 32) u96 96),Z977,Z977⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z6599,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u26 Z2981 26),(R (R Z7243 u44 44) u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3858,Z7839,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4796,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1179 u88 88),Z6014,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6794 u88 88),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3215,(R Z7501 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u10 Z481 10),(R Z5054 u76 76),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u26 Z1396 26),(R (R Z6222 u82 82) u116 116),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2518 49),(R (R Z6907 u70 70) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3380,(R Z7607 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5265 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6442 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2774 u38 38),(R Z7177 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3683,(R Z7723 u44 44),Z3683,Z3683⟩⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R (R Z5658 u32 32) u96 96),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2083,(R Z6656 u44 44),Z2083,Z2083⟩,⟨Z3018,(R (R Z7269 u82 82) u116 116),Z3018,Z3018⟩,Z3980⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32479 ok32479)
