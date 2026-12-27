import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s20370 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135020364117164056) (lf 90117) (lf 90117)) (node (lf 10994736881380117200906) (lf 945863686705791044) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6241820693) (lf 972886382572257322) (lf 6241820693) (lf 6241820693)) (lf 3162407)) (node (node (lf 2885787659) (lf 954855488033030184) (lf 2885787659) (lf 2885787659)) (node (lf 499769) (lf 74774038839304) (lf 499769) (lf 499769)) (node (lf 16980353181) (lf 972886384317087812) (lf 16980353181) (lf 16980353181)) (lf 3449251)) (node (node (lf 12282159251) (lf 1080959575597514798) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 828743699055018004) (lf 68723839311931) (lf 68723839311931)) (lf 16846250187) (lf 113254932348944)) (node (node (lf 1319063) (lf 105012755988492) (lf 1319063) (lf 1319063)) (node (lf 4765294601) (lf 97859890708516) (lf 4765294601) (lf 4765294601)) (lf 140754468946140) (lf 1135012667535654928))) (node (node (node (lf 1335443) (lf 1135001674567352348) (lf 1335443) (lf 1335443)) (node (lf 103365704237196) (lf 5460866824533992112136) (lf 103365704237196) (lf 103365704237196)) (node (lf 990910679573102740) (lf 103361341259824) (lf 990910679573102740) (lf 990910679573102740)) (lf 3440955)) (node (node (lf 1206980094371930116) (lf 100067101638710) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 100617327796375) (lf 7748479262460251439112) (lf 100617327796375) (lf 100617327796375)) (lf 1925349) (lf 113260637044752)) (node (node (lf 10537361547) (lf 927847082797678656) (lf 10537361547) (lf 10537361547)) (node (lf 139100905906333) (lf 828743699055116308) (lf 139100905906333) (lf 139100905906333)) (lf 16040911055) (lf 85769960259600)) (node (node (lf 4362346521) (lf 945860935041040404) (lf 4362346521) (lf 4362346521)) (node (lf 13557596300) (lf 882806686598234148) (lf 13557596300) (lf 13557596300)) (lf 2056431) (lf 119854821228560))) (node (node (node (lf 13221568645) (lf 8043735265026314502172) (lf 13221568645) (lf 13221568645)) (node (lf 62125695688745) (lf 7453151213295266594824) (lf 62125695688745) (lf 62125695688745)) (node (lf 1777876) (lf 972878686527619122) (lf 1777876) (lf 1777876)) (lf 3490127)) (node (node (lf 1140957193) (lf 116559776055380) (lf 1140957193) (lf 1140957193)) (node (lf 4362543129) (lf 6789068428839538032652) (lf 4362543129) (lf 4362543129)) (lf 827429) (lf 94569275613224)) (node (node (lf 85837127537679366701088780) (lf 9298239990318203011150) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 96718788228421268288176160) (lf 7453313349478921994260) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 8389599317) (lf 116559775957008)) (node (node (lf 30239724216359) (lf 115455096930340) (lf 30239724216359) (lf 30239724216359)) (node (lf 647185) (lf 118760543928356) (lf 647185) (lf 647185)) (lf 8657838145) (lf 819747494782369816))) (node (node (node (lf 7305658333200028598407) (lf 1080958479844114472) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133602945163411) (lf 990866690986508296) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398294557) (lf 8117450199120411656248) (lf 51133398294557) (lf 51133398294557)) (lf 3440993)) (node (node (lf 1220629) (lf 8855256906177794457646) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 990868890009862156) (lf 33539064487979) (lf 33539064487979)) (lf 16175128745) (lf 1135020368882270286)) (node (node (lf 121508719730837) (lf 138546787582048) (lf 121508719730837) (lf 121508719730837)) (node (lf 1613893) (lf 882786898073387028) (lf 1613893) (lf 1613893)) (lf 8255135803) (lf 100062001020944)) (node (node (lf 31338833174565) (lf 12818677808) (lf 31338833174565) (lf 31338833174565)) (node (lf 118211795902611) (lf 972885282792177702) (lf 118211795902611) (lf 118211795902611)) (lf 3424537) (lf 1080959575597105176)))) (node (node (node (node (lf 155659) (lf 1135026961187029016) (lf 155659) (lf 155659)) (node (lf 102815948431499) (lf 107764958199876) (lf 102815948431499) (lf 102815948431499)) (node (lf 119311307530389) (lf 846774590507466800) (lf 119311307530389) (lf 119311307530389)) (lf 3211569)) (node (node (lf 10403029131) (lf 1080956277599633448) (lf 10403029131) (lf 10403029131)) (node (lf 499749) (lf 972875385174114312) (lf 499749) (lf 499749)) (node (lf 778331) (lf 972892981386952772) (lf 778331) (lf 778331)) (lf 3416479)) (node (node (lf 14429905047) (lf 9298239972726016966702) (lf 14429905047) (lf 14429905047)) (node (lf 8389140541) (lf 909808493555646484) (lf 8389140541) (lf 8389140541)) (lf 13429788193594314408036) (lf 8053260304)) (node (node (lf 1269903) (lf 882810539720867852) (lf 1269903) (lf 1269903)) (node (lf 12175328513094792527882) (lf 108856349163556) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 139104999932092) (lf 113257751363600))) (node (node (node (lf 872488965) (lf 783712103512260636) (lf 872488965) (lf 872488965)) (node (lf 26941189349391) (lf 6789032397843495747592) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311441748119) (lf 990899676335603760) (lf 119311441748119) (lf 119311441748119)) (lf 3440961)) (node (node (lf 11611119757) (lf 1080966176693944378) (lf 11611119757) (lf 11611119757)) (node (lf 9076653869361651925142) (lf 7748515291257270468616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1925351) (lf 13087211536)) (node (node (lf 14698111123) (lf 8855401031261475225664) (lf 14698111123) (lf 14698111123)) (node (lf 1135012671898615964) (lf 945837291111579668) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 1974385) (lf 819747494782369808)) (node (node (lf 6510092321) (lf 105014500835364) (lf 6510092321) (lf 6510092321)) (node (lf 1695823) (lf 118759604289572) (lf 1695823) (lf 1695823)) (lf 1958111) (lf 138546787385360))) (node (node (node (lf 882786900221427845) (lf 981870487116922908) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 35737416572945) (lf 666607518889443336) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510733439179) (lf 972885283597484082) (lf 121510733439179) (lf 121510733439179)) (lf 3227987)) (node (node (lf 5570207763) (lf 117659287683158) (lf 5570207763) (lf 5570207763)) (node (lf 8120639513) (lf 828739301008506892) (lf 8120639513) (lf 8120639513)) (lf 7449927719) (lf 11544060000)) (node (node (lf 85837127663781805736230924) (lf 1080980466318442580) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1153027620231151800) (lf 828743702544842772) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 13724936103172049240148) (lf 11543707664)) (node (node (lf 100617059377319) (lf 12818677796) (lf 100617059377319) (lf 100617059377319)) (node (lf 925793) (lf 118761349333028) (lf 925793) (lf 925793)) (lf 141304157569216) (lf 105564659515416))) (node (node (node (lf 1677860873) (lf 7084333443002902364200) (lf 1677860873) (lf 1677860873)) (node (lf 1089971177395601554) (lf 7231871349203642138632) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725987057693) (lf 891813888537444408) (lf 68725987057693) (lf 68725987057693)) (lf 3162467)) (node (node (lf 5704491029) (lf 8855274920576303972398) (lf 5704491029) (lf 5704491029)) (node (lf 94905178124558541550600218) (lf 7305739392490930634764) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 131956832239784) (lf 119859854639194)) (node (node (lf 8117414157133615939732) (lf 666607518017028104) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14295801989) (lf 8117513229723985657876) (lf 14295801989) (lf 14295801989)) (lf 16980598971) (lf 864793387331960848)) (node (node (lf 31338833174537) (lf 945860937054306354) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410953375891) (lf 801734195516145706) (lf 120410953375891) (lf 120410953375891)) (lf 3440925) (lf 1080963973643681816)))) (node (node (node (node (lf 1335429) (lf 131949449314328) (lf 1335429) (lf 1335429)) (node (lf 8633913991695816810658) (lf 108858899685446) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 121510599237829) (lf 846777889042399280) (lf 121510599237829) (lf 121510599237829)) (lf 3162419)) (node (node (lf 13624270987) (lf 864786797510000686) (lf 13624270987) (lf 13624270987)) (node (lf 31339772796967) (lf 7453313342881852227592) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827031) (lf 118760410021956) (lf 1827031) (lf 1827031)) (lf 3441023)) (node (node (lf 10330428900450345598996) (lf 1080963973644025910) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106115557187741) (lf 81371108507668) (lf 106115557187741) (lf 106115557187741)) (lf 1639378441600868452) (lf 819740897712504848)) (node (node (lf 1564815) (lf 105013292859412) (lf 1564815) (lf 1564815)) (node (lf 13893197963) (lf 7248150564) (lf 13893197963) (lf 13893197963)) (lf 974943) (lf 116554675683344))) (node (node (node (lf 1409392645) (lf 8855256896282189807644) (lf 1409392645) (lf 1409392645)) (node (lf 131403384971431) (lf 8117197971152999383048) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191327264458147414166) (lf 108858899480624) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195205)) (node (node (lf 13892706443) (lf 1080969475228827712) (lf 13892706443) (lf 13892706443)) (node (lf 4362543159) (lf 972886380290555912) (lf 4362543159) (lf 4362543159)) (lf 1990891) (lf 107215269134360)) (node (node (lf 8043618171440365453450) (lf 1080969471739166784) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516143) (lf 6789203541226405904404) (lf 516143) (lf 516143)) (lf 942163) (lf 1080956277062172688)) (node (node (lf 319523) (lf 101159298072612) (lf 319523) (lf 319523)) (node (lf 131405532684431) (lf 118759872757796) (lf 131405532684431) (lf 131405532684431)) (lf 8658067577) (lf 783712100156669976))) (node (node (node (lf 10134560903) (lf 1134992876326617116) (lf 10134560903) (lf 10134560903)) (node (lf 11216124835161333678120) (lf 801715503818375176) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 9224371956933029675162) (lf 990910677223440434) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3359063)) (node (node (lf 12013707411) (lf 131952938975328) (lf 12013707411) (lf 12013707411)) (node (lf 66524279021593) (lf 118756651335692) (lf 66524279021593) (lf 66524279021593)) (lf 2023655) (lf 138550009159804)) (node (node (lf 103914386186381) (lf 1135024762163822678) (lf 103914386186381) (lf 103914386186381)) (node (lf 565315) (lf 7748479269057321205780) (lf 565315) (lf 565315)) (lf 16577880279) (lf 954858784151683088)) (node (node (lf 100617059360903) (lf 882796792805621798) (lf 100617059360903) (lf 100617059360903)) (node (lf 1513271053890732048) (lf 120953527566372) (lf 1513271053890732048) (lf 1513271053890732048)) (lf 3318163) (lf 131952938975256))) (node (node (node (lf 92368171745412) (lf 9297942731852075089960) (lf 92368171745412) (lf 92368171745412)) (node (lf 3825623077) (lf 972870987127537672) (lf 3825623077) (lf 3825623077)) (node (lf 14832853205) (lf 118759604715576) (lf 14832853205) (lf 14832853205)) (lf 3244397)) (node (node (lf 954848892909928580) (lf 7896071250339426730030) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816351084699) (lf 882782500026875916) (lf 102816351084699) (lf 102816351084699)) (lf 1925227) (lf 131954482544752)) (node (node (lf 270363) (lf 860288693024784392) (lf 270363) (lf 270363)) (node (lf 127008023109831) (lf 91262686642212) (lf 127008023109831) (lf 127008023109831)) (lf 16846250171) (lf 1135009369000722448)) (node (node (lf 31339370061833) (lf 118760075100216) (lf 31339370061833) (lf 31339370061833)) (node (lf 8929206032956583854226) (lf 990885382684278826) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3440927) (lf 927847081589604376)))) (node (node (node (node (lf 1335431) (lf 927836091707932700) (lf 1335431) (lf 1335431)) (node (lf 103915460059277) (lf 990907379560972370) (lf 103915460059277) (lf 103915460059277)) (node (lf 990910679573217476) (lf 990893079265738800) (lf 990910679573217476) (lf 990910679573217476)) (lf 3506487)) (node (node (lf 1155085) (lf 1080959579624177710) (lf 1155085) (lf 1155085)) (node (lf 101717107957911) (lf 828737105475076104) (lf 101717107957911) (lf 101717107957911)) (node (lf 876647) (lf 990910678834053194) (lf 876647) (lf 876647)) (lf 13087637520)) (node (node (lf 3959660571) (lf 8855301948771138011194) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021021) (lf 7231871355800711905300) (lf 139100906021021) (lf 139100906021021)) (lf 16175194319) (lf 954848888546885648)) (node (node (lf 2214830097) (lf 860288693830090772) (lf 2214830097) (lf 2214830097)) (node (lf 13624713357) (lf 891810587452260388) (lf 13624713357) (lf 13624713357)) (lf 2105583) (lf 117654187327504))) (node (node (node (lf 4630683653) (lf 8043645193033766928412) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260750) (lf 6567707497755597504520) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14564376788) (lf 14496399408) (lf 14564376788) (lf 14564376788)) (lf 3342661)) (node (node (lf 927837190347636870) (lf 1080977171810222158) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 35737953558553) (lf 990910674404868104) (lf 35737953558553) (lf 35737953558553)) (lf 893029) (lf 10939727896)) (node (node (lf 51129237020685) (lf 981897974907617358) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564847) (lf 972875385979420692) (lf 1564847) (lf 1564847)) (lf 16846315699) (lf 100067101294608)) (node (node (lf 1400995) (lf 107758515421220) (lf 1400995) (lf 1400995)) (node (lf 1071978770998018190) (lf 945863679390810148) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8658034785) (lf 1080949679992307736))) (node (node (node (lf 13355835527) (lf 864785697729937448) (lf 13355835527) (lf 13355835527)) (node (lf 3959873587) (lf 891787497707962376) (lf 3959873587) (lf 3959873587)) (node (lf 53332555817045) (lf 846777892263657528) (lf 53332555817045) (lf 53332555817045)) (lf 3293533)) (node (node (lf 12013756563) (lf 1135039059036438640) (lf 12013756563) (lf 12013756563)) (node (lf 12886417590) (lf 828739301008605196) (lf 12886417590) (lf 12886417590)) (lf 16040911015) (lf 107215269396544)) (node (node (lf 103914654638221) (lf 1135026961187078234) (lf 103914654638221) (lf 103914654638221)) (node (lf 1614019) (lf 7305793440084505690132) (lf 1614019) (lf 1614019)) (lf 16577650871) (lf 95665565057040)) (node (node (lf 8486322021408760414342) (lf 107764957872176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438020455122562727954) (lf 6936777503711955402790) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3293453) (lf 837765192095219736))) (node (node (node (lf 11275411590) (lf 8855301938875533361192) (lf 11275411590) (lf 11275411590)) (node (lf 499763) (lf 882780298319101960) (lf 499763) (lf 499763)) (node (lf 14832853149) (lf 8117450201319434911804) (lf 14832853149) (lf 14832853149)) (lf 3277173)) (node (node (lf 116558702747780) (lf 9298023799943902789678) (lf 116558702747780) (lf 116558702747780)) (node (lf 9224227824150619963546) (lf 747678904554389524) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7315742763) (lf 95660598820880)) (node (node (lf 778267) (lf 945830694914506760) (lf 778267) (lf 778267)) (node (lf 1035941177349128326) (lf 118758396182564) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8389500989) (lf 981890277923356688)) (node (node (lf 101166412513416) (lf 891820491177246788) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132995624981) (lf 972878685990748202) (lf 51132995624981) (lf 51132995624981)) (lf 3227941) (lf 1080969471201902616))))) (node (node (node (node (node (lf 155653) (lf 116554675683352) (lf 155653) (lf 155653)) (node (lf 102816082665643) (lf 945863680263340100) (lf 102816082665643) (lf 102816082665643)) (node (lf 5704818709) (lf 990910676686569514) (lf 5704818709) (lf 5704818709)) (lf 3227943)) (node (node (lf 5033271307) (lf 1080956277062631464) (lf 5033271307) (lf 5033271307)) (node (lf 3825508373) (lf 6789203534629336137736) (lf 3825508373) (lf 3825508373)) (node (lf 1135028616763703452) (lf 8117459212916736180292) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3506553)) (node (node (lf 14429642899) (lf 95665565466670) (lf 14429642899) (lf 14429642899)) (node (lf 4094124061) (lf 846758097832935444) (lf 4094124061) (lf 4094124061)) (lf 16846250155) (lf 116553869885456)) (node (node (lf 1319055) (lf 105012756086796) (lf 1319055) (lf 1319055)) (node (lf 581641) (lf 101158828245028) (lf 581641) (lf 581641)) (lf 140754468946108) (lf 981897974504865808))) (node (node (node (lf 1597587) (lf 6715398554930970476572) (lf 1597587) (lf 1597587)) (node (lf 12617883788) (lf 630578717038575624) (lf 12617883788) (lf 12617883788)) (node (lf 1761367) (lf 891820483057057840) (lf 1761367) (lf 1761367)) (lf 3506491)) (node (node (lf 10537246859) (lf 1080963977670688822) (lf 10537246859) (lf 10537246859)) (node (lf 135801968418983) (lf 972880882732335112) (lf 135801968418983) (lf 135801968418983)) (lf 1990885) (lf 117658683621392)) (node (node (lf 12550643867) (lf 927847084408291392) (lf 12550643867) (lf 12550643867)) (node (lf 864795044787617948) (lf 846758097833033748) (lf 864795044787617948) (lf 864795044787617948)) (lf 16040911023) (lf 1134992876326060048)) (node (node (lf 6509830169) (lf 945837291984273428) (lf 6509830169) (lf 6509830169)) (node (lf 14765605004) (lf 891813885987192868) (lf 14765605004) (lf 14765605004)) (lf 2056383) (lf 1135026961187029008))) (node (node (node (lf 10000375941) (lf 954848889352650780) (lf 10000375941) (lf 10000375941)) (node (lf 35737416622097) (lf 7748299118475156291592) (lf 35737416622097) (lf 35737416622097)) (node (lf 1794139) (lf 8117396152626348228658) (lf 1794139) (lf 1794139)) (lf 3211601)) (node (node (lf 3288473613) (lf 1080980470345105492) (lf 3288473613) (lf 3288473613)) (node (lf 8120705081) (lf 6936642381429482881036) (lf 8120705081) (lf 8120705081)) (lf 6778560549) (lf 100067102187574)) (node (node (lf 85837127663781805736280084) (lf 963886874932985940) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115557171361) (lf 7748461254658811691028) (lf 106115557171361) (lf 106115557171361)) (lf 1024121) (lf 119858310889488)) (node (node (lf 88858040197222780681601030) (lf 14497079332) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7584096335) (lf 990900775847247908) (lf 7584096335) (lf 7584096335)) (lf 17249050865) (lf 864783491727163416))) (node (node (node (lf 1122313) (lf 94569275260968) (lf 1122313) (lf 1122313)) (node (lf 133603213598867) (lf 74774038741000) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718605853) (lf 882806689282687032) (lf 68725718605853) (lf 68725718605853)) (lf 3490145)) (node (node (lf 1946361877) (lf 819750797746552878) (lf 1946361877) (lf 1946361877)) (node (lf 67623924949035) (lf 76973062094860) (lf 67623924949035) (lf 67623924949035)) (lf 16175112361) (lf 116559172075604)) (node (node (lf 121508719730829) (lf 1135039055815180400) (lf 121508719730829) (lf 121508719730829)) (node (lf 5704818693) (lf 972886381095862292) (lf 5704818693) (lf 5704818693)) (lf 16980599027) (lf 1080963973643681808)) (node (node (lf 22542605918217) (lf 860288695843356722) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605361361107) (lf 8117450189224807006246) (lf 133605361361107) (lf 133605361361107)) (lf 3490073) (lf 95665565057048)))) (node (node (node (node (lf 1106053) (lf 131948912312344) (lf 1106053) (lf 1106053)) (node (lf 129205167038635) (lf 107759388057668) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510330785989) (lf 882803388063301680) (lf 121510330785989) (lf 121510330785989)) (lf 3244337)) (node (node (lf 11476770955) (lf 9298239969427482083368) (lf 11476770955) (lf 11476770955)) (node (lf 499733) (lf 6936804508817045258248) (lf 499733) (lf 499733)) (node (lf 778327) (lf 8117513256112264724548) (lf 778327) (lf 778327)) (lf 3359103)) (node (node (lf 963870385950048390) (lf 1135002771931463726) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311901) (lf 945837291111481364) (lf 68723839311901) (lf 68723839311901)) (lf 1639371844329750628) (lf 138546786795536)) (node (node (lf 1564827) (lf 882782499154460684) (lf 1564827) (lf 1564827)) (node (lf 12175328519691862294538) (lf 115454224236580) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 140754468700348) (lf 1135020364117164048))) (node (node (node (lf 1409359877) (lf 8855220867485170778140) (lf 1409359877) (lf 1409359877)) (node (lf 25841409253391) (lf 6936606350433440595976) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441649815) (lf 107759387836464) (lf 119311441649815) (lf 119311441649815)) (lf 3506497)) (node (node (lf 774704907278172292) (lf 927847087897952320) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076653869361651826838) (lf 972885280778911752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1990887) (lf 138549404860432)) (node (node (lf 12550627467) (lf 1080969471202164800) (lf 12550627467) (lf 12550627467)) (node (lf 532543) (lf 118757188304916) (lf 532543) (lf 532543)) (lf 7584194609) (lf 864783491727163408)) (node (node (lf 12953329821) (lf 105014769303588) (lf 12953329821) (lf 12953329821)) (node (lf 100949364644899552838074382) (lf 990893079265738788) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1958079) (lf 131949449314320))) (node (node (node (lf 2617319431) (lf 8855419025868775440412) (lf 2617319431) (lf 2617319431)) (node (lf 62126769446953) (lf 747672307484622856) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510733439131) (lf 8117450195821876772914) (lf 121510733439131) (lf 121510733439131)) (lf 3277139)) (node (node (lf 5570453523) (lf 119858310938714) (lf 5570453523) (lf 5570453523)) (node (lf 35737953443865) (lf 882782497342259212) (lf 35737953443865) (lf 35737953443865)) (lf 7986798631) (lf 13087637600)) (node (node (lf 86322065875085) (lf 1135023662652194900) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595545760) (lf 7231970434992514236436) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 2023543) (lf 138550008840208)) (node (node (lf 96218610196615) (lf 7248535588) (lf 96218610196615) (lf 96218610196615)) (node (lf 794641) (lf 990907372917112868) (lf 794641) (lf 794641)) (lf 3187075) (lf 113261241024536))) (node (node (node (lf 2751602697) (lf 783718700582027304) (lf 2751602697) (lf 2751602697)) (node (lf 1089973376418857106) (lf 972868788104249352) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725718556701) (lf 972888582535069752) (lf 68725718556701) (lf 68725718556701)) (lf 3228003)) (node (node (lf 117108525670547) (lf 837765196256067630) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916399648939) (lf 972878683977482252) (lf 103916399648939) (lf 103916399648939)) (lf 15436906664) (lf 13087211616)) (node (node (lf 8117414157133615939724) (lf 105012487553032) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1026937276495052932) (lf 990910675210174484) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16846315739) (lf 102261024309264)) (node (node (lf 31339370061861) (lf 118760075051058) (lf 31339370061861) (lf 31339370061861)) (node (lf 133605092909203) (lf 828755793683021866) (lf 133605092909203) (lf 133605092909203)) (lf 3490077) (lf 100063611633688)))) (node (node (node (node (lf 1597573) (lf 1135039055815114776) (lf 1597573) (lf 1597573)) (node (lf 8633859947400709554314) (lf 118760812568650) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510599237781) (lf 882806686598234160) (lf 121510599237781) (lf 121510599237781)) (lf 3359031)) (node (node (lf 11476885643) (lf 927837192293302318) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407855638) (lf 7748461248061741924360) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 972888583474593862) (lf 1827023) (lf 1827023)) (lf 3539327)) (node (node (lf 10330428896601853558792) (lf 1135007169977778230) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139101174472891) (lf 747678905225494548) (lf 139101174472891) (lf 139101174472891)) (lf 1957999) (lf 837755296490422288)) (node (node (lf 8191210140627507527822) (lf 860278798225293332) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15772377291) (lf 828760191729549348) (lf 15772377291) (lf 15772377291)) (lf 115457138689183988937637950) (lf 1080980466318344208))) (node (node (node (lf 2483134469) (lf 7084387479601361141788) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971407) (lf 666607514057605128) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571222) (lf 990907372917112880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227973)) (node (node (lf 11745222791) (lf 105564659974208) (lf 11745222791) (lf 11745222791)) (node (lf 3825655849) (lf 8117459179931387346952) (lf 3825655849) (lf 3825655849)) (lf 1990851) (lf 113260637044760)) (node (node (lf 1286173) (lf 9298239982621621616704) (lf 1286173) (lf 1286173)) (node (lf 1581247) (lf 6936777493816350752788) (lf 1581247) (lf 1581247)) (lf 942131) (lf 92367030124560)) (node (node (lf 352291) (lf 105015708942372) (lf 352291) (lf 352291)) (node (lf 1071978770998051014) (lf 990895278289027108) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8658067553) (lf 864776894657298456))) (node (node (node (lf 11208302727) (lf 1080949680529866780) (lf 11208302727) (lf 11208302727)) (node (lf 11216124826914795094032) (lf 828737101985251336) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9224371956933029609626) (lf 7231970454783723536440) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490139)) (node (node (lf 14161191059) (lf 11543707744) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719529) (lf 747674507178983436) (lf 106115288719529) (lf 106115288719529)) (lf 1892551) (lf 95668451147822)) (node (node (lf 88521223348365) (lf 9298239994716249522262) (lf 88521223348365) (lf 88521223348365)) (node (lf 581699) (lf 972880883537641492) (lf 581699) (lf 581699)) (lf 16577880247) (lf 963865983540641808)) (node (node (lf 6715398561535624495238) (lf 105014769352746) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728595) (lf 828753594659766310) (lf 1728595) (lf 1728595)) (lf 3293449) (lf 11543707672))) (node (node (node (lf 9195012228) (lf 7084369471799921393704) (lf 9195012228) (lf 9195012228)) (node (lf 3825623061) (lf 801715503818473480) (lf 3825623061) (lf 3825623061)) (node (lf 139103053766869) (lf 990893080339775544) (lf 139103053766869) (lf 139103053766869)) (lf 3309933)) (node (node (lf 116558702747794) (lf 864786792409727022) (lf 116558702747794) (lf 116558702747794)) (node (lf 7010609527555859234970) (lf 972886380558991372) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7449976939) (lf 1135039060579942512)) (node (node (lf 270359) (lf 882810539452432392) (lf 270359) (lf 270359)) (node (lf 118211393151111) (lf 828753594659684388) (lf 118211393151111) (lf 118211393151111)) (lf 16846119099) (lf 927847081589604368)) (node (node (lf 12416524455) (lf 882810542942093372) (lf 12416524455) (lf 12416524455)) (node (lf 8929206034056095482002) (lf 6936777505910978658346) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3490079) (lf 954868679756480536)))) (node (node (node (node (lf 1597575) (lf 954857689472204828) (lf 1597575) (lf 1597575)) (node (lf 103365704237196) (lf 115455969452114) (lf 103365704237196) (lf 103365704237196)) (node (lf 990910679573217428) (lf 101162317971504) (lf 990910679573217428) (lf 990910679573217428)) (lf 3522871)) (node (node (lf 1206973497100812292) (lf 95669055324206) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 135802102669491) (lf 7231970428395444469768) (lf 135802102669491) (lf 135802102669491)) (node (lf 942187) (lf 118760812675146) (lf 942187) (lf 942187)) (lf 95668450738192)) (node (node (lf 6107144219) (lf 1135009369001033786) (lf 6107144219) (lf 6107144219)) (node (lf 106115557073053) (lf 765693303735009300) (lf 106115557073053) (lf 106115557073053)) (lf 16175194287) (lf 981870486713761808)) (node (node (lf 4362346525) (lf 882810540257738772) (lf 4362346525) (lf 4362346525)) (node (lf 14832722061) (lf 118759201587236) (lf 14832722061) (lf 14832722061)) (lf 2105567) (lf 1080981565829988368))) (node (node (node (lf 4630814725) (lf 864776896805077020) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664227982) (lf 6789068426640514777096) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564376788) (lf 6936804531906789441586) (lf 14564376788) (lf 14564376788)) (lf 3162443)) (node (node (lf 26939175854093) (lf 113261241368654) (lf 26939175854093) (lf 26939175854093)) (node (lf 66524816023607) (lf 118756383490056) (lf 66524816023607) (lf 66524816023607)) (lf 7315693637) (lf 13087211544)) (node (node (lf 51131384569877) (lf 1080977167783559246) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581121) (lf 6936804515414115024916) (lf 1581121) (lf 1581121)) (lf 16309182643) (lf 102266124582928)) (node (node (lf 1466531) (lf 108864469516324) (lf 1466531) (lf 1466531)) (node (lf 8781650092016033906830) (lf 118760409694244) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8658034753) (lf 1134992876326060056))) (node (node (node (lf 11208417415) (lf 927836092513239080) (lf 11208417415) (lf 11208417415)) (node (lf 92487031319406406267060242) (lf 909801896485879816) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 68725987057755) (lf 7305793459875714990136) (lf 68725987057755) (lf 68725987057755)) (lf 3318163)) (node (node (lf 14161240211) (lf 138550008840312) (lf 14161240211) (lf 14161240211)) (node (lf 12416630952) (lf 846753699786522636) (lf 12416630952) (lf 12416630952)) (lf 16577781959) (lf 107215269593152)) (node (node (lf 121508719763613) (lf 9298239996915272777818) (lf 121508719763613) (lf 121508719763613)) (node (lf 1630403) (lf 7748515297854340235284) (lf 1630403) (lf 1630403)) (lf 1693423836756623416) (lf 1135002771930857488)) (node (node (lf 8486322024707295297670) (lf 107758515421232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222074355730) (lf 6936804525309719674918) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 3326221) (lf 864786790262095896))) (node (node (node (lf 11275411588) (lf 864783495485456424) (lf 11275411588) (lf 11275411588)) (node (lf 3422855189) (lf 891787497708060680) (lf 3422855189) (lf 3422855189)) (node (lf 16980353237) (lf 882808888305942588) (lf 16980353237) (lf 16980353237)) (lf 3252619)) (node (node (lf 1237015) (lf 927837188803641390) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 765693303332306964) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7181262891) (lf 100059182202896)) (node (node (lf 778263) (lf 118756383383560) (lf 778263) (lf 778263)) (node (lf 1035945575395639430) (lf 990883183660941348) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8389369917) (lf 105559559241744)) (node (node (lf 1400875) (lf 891820484734795844) (lf 1400875) (lf 1400875)) (node (lf 5704933445) (lf 972885283060613162) (lf 5704933445) (lf 5704933445)) (lf 3260709) (lf 105561169854488))))) (node (node (node (node (node (lf 286725) (lf 1135023662652096536) (lf 286725) (lf 286725)) (node (lf 96218878664843) (lf 118760409915460) (lf 96218878664843) (lf 96218878664843)) (node (lf 121510599237843) (lf 118758665191466) (lf 121510599237843) (lf 121510599237843)) (lf 3162411)) (node (node (lf 5033517067) (lf 92367030583336) (lf 5033517067) (lf 5033517067)) (node (lf 466981) (lf 6936777487219280986120) (lf 466981) (lf 466981)) (node (lf 1826911) (lf 891820485607211076) (lf 1826911) (lf 1826911)) (lf 3187075)) (node (node (lf 12282159239) (lf 1135002771931267118) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 882786895388770324) (lf 68723570860061) (lf 68723570860061)) (lf 15772246187) (lf 6442647568)) (node (node (lf 1564833) (lf 860285394758287372) (lf 1564833) (lf 1564833)) (node (lf 565257) (lf 103358119936036) (lf 565257) (lf 565257)) (lf 1153060609606779068) (lf 113256140750864))) (node (node (node (lf 7158066364012550996100) (lf 7084333436405832597532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 630578717843881992) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 909834881834975280) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3350935)) (node (node (lf 11610988683) (lf 864793394579767354) (lf 11610988683) (lf 11610988683)) (node (lf 7010591510958326464662) (lf 8117414143935113560072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1876163) (lf 10939531280)) (node (node (lf 14698127515) (lf 9298086860234290741312) (lf 14698127515) (lf 14698127515)) (node (lf 1135012671898730668) (lf 882786895388868628) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 16040714415) (lf 94569274605584)) (node (node (lf 4362346513) (lf 118760074805268) (lf 4362346513) (lf 4362346513)) (node (lf 120959836651660) (lf 909828284765110308) (lf 120959836651660) (lf 120959836651660)) (lf 2023663) (lf 131948912312336))) (node (node (node (lf 13221601413) (lf 9298113862040845713436) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446959) (lf 972858892499451912) (lf 62126769446959) (lf 62126769446959)) (node (lf 51133398278219) (lf 972880885550907442) (lf 51133398278219) (lf 51133398278219)) (lf 3293521)) (node (node (lf 3288473609) (lf 116559776251988) (lf 3288473609) (lf 3288473609)) (node (lf 3825541145) (lf 972858892767887372) (lf 3825541145) (lf 3825541145)) (lf 1876165) (lf 102266125443130)) (node (node (lf 85837127663781805736280076) (lf 981901273442500692) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 141300197728441) (lf 972878684514353172) (lf 141300197728441) (lf 141300197728441)) (lf 991317) (lf 11543511056)) (node (node (lf 88859811084653856798556166) (lf 14496292900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510206993) (lf 118760812396580) (lf 6510206993) (lf 6510206993)) (lf 17249050817) (lf 92367030124568))) (node (node (node (lf 1677795333) (lf 6715398561528040243240) (lf 1677795333) (lf 1677795333)) (node (lf 837769598262853778) (lf 747672308155727880) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725987057749) (lf 972886383511781432) (lf 68725987057749) (lf 68725987057749)) (lf 3514795)) (node (node (lf 46731190542357) (lf 9297978763947629002798) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665770) (lf 972875385442549772) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16108011748) (lf 117658683703382)) (node (node (lf 6936696433977169445004) (lf 107764958093380) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11953940565910645915652) (lf 8117477200926966628372) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16980599019) (lf 100063611633680)) (node (node (lf 31339370061863) (lf 882810542271004722) (lf 31339370061863) (lf 31339370061863)) (node (lf 120410819158163) (lf 972886382303821862) (lf 120410819158163) (lf 120410819158163)) (lf 3375389) (lf 1135002771930857496)))) (node (node (node (node (lf 1138821) (lf 8053850136) (lf 1138821) (lf 1138821)) (node (lf 102816082649227) (lf 945864779774967878) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510330785941) (lf 118759201587248) (lf 121510330785941) (lf 121510330785941)) (lf 3309873)) (node (node (lf 13624254603) (lf 819750801236213806) (lf 13624254603) (lf 13624254603)) (node (lf 303125) (lf 7231952413996934955016) (lf 303125) (lf 303125)) (node (lf 778319) (lf 945863681135755332) (lf 778319) (lf 778319)) (lf 3383707)) (node (node (lf 31337759285257) (lf 8855301946572114755638) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107741) (lf 118757188206612) (lf 8389107741) (lf 8389107741)) (lf 1639378441600868458) (lf 94568469200912)) (node (node (lf 1237135) (lf 945832893937762316) (lf 1237135) (lf 1237135)) (node (lf 14698537163) (lf 14495907876) (lf 14698537163) (lf 14698537163)) (lf 1056863) (lf 963886874261880848))) (node (node (node (lf 2483101701) (lf 783712105122873372) (lf 2483101701) (lf 2483101701)) (node (lf 61026049810471) (lf 7231754255613330292744) (lf 61026049810471) (lf 61026049810471)) (node (lf 118211661586583) (lf 118760543928368) (lf 118211661586583) (lf 118211661586583)) (lf 3547567)) (node (node (lf 3154255887) (lf 954868685662224448) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 8117450172732132589576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892547) (lf 11544059928)) (node (node (lf 14698111115) (lf 105561170116672) (lf 14698111115) (lf 14698111115)) (node (lf 516155) (lf 990873288056373268) (lf 516155) (lf 516155)) (lf 17181843694) (lf 927833887449874448)) (node (node (lf 12886220956) (lf 12818186276) (lf 12886220956) (lf 12886220956)) (node (lf 131405532717255) (lf 101162317971492) (lf 131405532717255) (lf 131405532717255)) (lf 9445859000902036996286) (lf 1135039055815114768))) (node (node (node (lf 4765048839) (lf 9298140883638609985564) (lf 4765048839) (lf 4765048839)) (node (lf 62125695639569) (lf 765686706262540296) (lf 62125695639569) (lf 62125695639569)) (node (lf 9224371956933029675210) (lf 882803390747803698) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293523)) (node (node (lf 10134659219) (lf 1080983768879988826) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023593) (lf 891789696731217932) (lf 66524816023593) (lf 66524816023593)) (lf 6912794663) (lf 11544060024)) (node (node (lf 103914386186389) (lf 981902372954128470) (lf 103914386186389) (lf 103914386186389)) (node (lf 1153027620231151776) (lf 7305757411287486660628) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 8121147479) (lf 819750793317302288)) (node (node (lf 127005338443943) (lf 860285396503117862) (lf 127005338443943) (lf 127005338443943)) (node (lf 925713) (lf 120960775323684) (lf 925713) (lf 925713)) (lf 3252619) (lf 116559775957016))) (node (node (node (lf 2751668233) (lf 8855220874082240544808) (lf 2751668233) (lf 2751668233)) (node (lf 8929061901273685835922) (lf 6789167505832317108232) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839492374438441861204) (lf 972892980581646392) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3260771)) (node (node (lf 117108525670533) (lf 9297996778346138517550) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916399648923) (lf 972880883000770572) (lf 103916399648923) (lf 103916399648923)) (lf 16108011688) (lf 138549404860512)) (node (node (lf 8117414155484147122316) (lf 74773166325768) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5839118407) (lf 118757188796436) (lf 5839118407) (lf 5839118407)) (lf 16846315707) (lf 1080966172666970128)) (node (node (lf 26940786647049) (lf 882810542673657912) (lf 26940786647049) (lf 26940786647049)) (node (lf 8043744303020015894674) (lf 846770192460939306) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3522845) (lf 864793387331960856)))) (node (node (node (node (lf 1138823) (lf 8855193845887406506012) (lf 1138823) (lf 1138823)) (node (lf 8633913990596238000266) (lf 990902981514461258) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311307415701) (lf 909828284765110320) (lf 119311307415701) (lf 119311307415701)) (lf 3408183)) (node (node (lf 13624500363) (lf 954858790057574446) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407757334) (lf 972878683709046792) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12987084341976450695200) (lf 990910678565617734) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 10938941456)) (node (node (lf 10330428900450345598984) (lf 1080963974181027894) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916399599773) (lf 6789149498030877360148) (lf 103916399599773) (lf 103916399599773)) (lf 16175194347) (lf 864776894657298448)) (node (node (lf 1318945) (lf 105013292957716) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 846774590507466788) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2105595) (lf 116556286296080))) (node (node (node (lf 4630618117) (lf 8855274910680699322396) (lf 4630618117) (lf 4630618117)) (node (lf 855780147877691534) (lf 6124985639985762959368) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061472918) (lf 115455969345584) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260741)) (node (node (lf 13892706439) (lf 1135012670757371968) (lf 13892706439) (lf 13892706439)) (node (lf 3825655833) (lf 972888579313844232) (lf 3825655833) (lf 3825655833)) (lf 8929278100447367282850) (lf 117658683621400)) (node (node (lf 51129505521677) (lf 954876377143345230) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564859) (lf 7231925398996240449556) (lf 1564859) (lf 1564859)) (lf 7718199347) (lf 1134999473395925008)) (node (node (lf 417827) (lf 105015977410596) (lf 417827) (lf 417827)) (node (lf 999912930287337614) (lf 891820483057057828) (lf 999912930287337614) (lf 999912930287337614)) (lf 8658067521) (lf 981870486713761816))) (node (node (node (lf 13355786375) (lf 9298239962830412316700) (lf 13355786375) (lf 13355786375)) (node (lf 11216124835161333628944) (lf 846751500763168776) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 9224371956382669815962) (lf 972880885953560632) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244381)) (node (node (lf 12013723795) (lf 138550008840288) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897448) (lf 765688905688498188) (lf 105565532897448) (lf 105565532897448)) (lf 1892519) (lf 107214866939962)) (node (node (lf 103914654638229) (lf 1080983764853325914) (lf 103914654638229) (lf 103914654638229)) (node (lf 614467) (lf 8117414150532183326740) (lf 614467) (lf 614467)) (lf 16577781975) (lf 95663954444304)) (node (node (lf 8486322024707362447522) (lf 882810541734133802) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438020456222141603906) (lf 846767993437683750) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3178765) (lf 138550008840216))) (node (node (node (lf 92368171745412) (lf 819747499211669544) (lf 92368171745412) (lf 92368171745412)) (node (lf 466995) (lf 828737101985349640) (lf 466995) (lf 466995)) (node (lf 121510733455517) (lf 7305793462074738245692) (lf 121510733455517) (lf 121510733455517)) (lf 3342701)) (node (node (lf 116558232961156) (lf 8855301942174068244526) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227824150620029098) (lf 990910674673303564) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8255283307) (lf 85763786211344)) (node (node (lf 778273) (lf 882780300131205128) (lf 778273) (lf 778273)) (node (lf 1035945575865442498) (lf 846767993437601828) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 2072701) (lf 954868679756480528)) (node (node (lf 11342766217) (lf 882808887433527356) (lf 11342766217) (lf 11342766217)) (node (lf 1744981) (lf 7231952432688632627242) (lf 1744981) (lf 1744981)) (lf 3178789) (lf 981890277923356696)))) (node (node (node (node (lf 1204363) (lf 94568469757980) (lf 1204363) (lf 1204363)) (node (lf 12617883818) (lf 120960775348316) (lf 12617883818) (lf 12617883818)) (node (lf 972894631594852500) (lf 882808885621522480) (lf 972894631594852500) (lf 972894631594852500)) (lf 3359035)) (node (node (lf 1206980094371930122) (lf 1135002775152721966) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 101717107859607) (lf 7305757404690416893960) (lf 101717107859607) (lf 101717107859607)) (node (lf 106994141370981130044981282) (lf 990910679370924114) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 105564055535632)) (node (node (lf 6107389979) (lf 1080966173204283450) (lf 6107389979) (lf 6107389979)) (node (lf 139101174472877) (lf 6936741465019331723284) (lf 139101174472877) (lf 139101174472877)) (lf 16040943823) (lf 85768349646864)) (node (node (lf 6509830173) (lf 882786897200971796) (lf 6509830173) (lf 6509830173)) (node (lf 14832672909) (lf 990889780730806308) (lf 14832672909) (lf 14832672909)) (lf 2105535) (lf 119853210615824))) (node (node (node (lf 9463472261) (lf 8855301932278463594524) (lf 9463472261) (lf 9463472261)) (node (lf 35737416622121) (lf 6936642379230459625480) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564376788) (lf 7231952437086679138354) (lf 14564376788) (lf 14564376788)) (lf 3244363)) (node (node (lf 26939175854089) (lf 1135020367338766414) (lf 26939175854089) (lf 26939175854089)) (node (lf 66524279136281) (lf 666609713080860684) (lf 66524279136281) (lf 66524279136281)) (lf 7315693605) (lf 94568940011548)) (node (node (lf 51131384569869) (lf 113257751511118) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222010417) (lf 7231952420594004721684) (lf 35738222010417) (lf 35738222010417)) (lf 1126035163082014898) (lf 105564659515408)) (node (node (lf 10773348921001831055364) (lf 108858027065380) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 794703) (lf 990899676335603748) (lf 794703) (lf 794703)) (lf 8657969249) (lf 94569274605592))) (node (node (node (lf 13355901063) (lf 954857690277511208) (lf 13355901063) (lf 13355901063)) (node (lf 102816619585683) (lf 945830694041714696) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555816989) (lf 7748515317645549535288) (lf 53332555816989) (lf 53332555816989)) (lf 3375457)) (node (node (lf 14161436819) (lf 7084369475098456277038) (lf 14161436819) (lf 14161436819)) (node (lf 12886417576) (lf 882782497342357516) (lf 12886417576) (lf 12886417576)) (lf 16577781927) (lf 113260637192270)) (node (node (lf 103914386137229) (lf 131949449314400) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663171) (lf 972885281584218132) (lf 1663171) (lf 1663171)) (lf 8389615707) (lf 864791188308672528)) (node (node (lf 1384489) (lf 111063492804656) (lf 1384489) (lf 1384489)) (node (lf 120410953392339) (lf 7231952430489609371686) (lf 120410953392339) (lf 120410953392339)) (lf 3375385) (lf 927837185984806936))) (node (node (node (lf 1138699) (lf 9298023796645367906344) (lf 1138699) (lf 1138699)) (node (lf 417829) (lf 118756382998536) (lf 417829) (lf 417829)) (node (lf 14832803997) (lf 990910677894529084) (lf 14832803997) (lf 14832803997)) (lf 3375481)) (node (node (lf 3691192343) (lf 8855392014166615818286) (lf 3691192343) (lf 3691192343)) (node (lf 1548349) (lf 81367081975828) (lf 1548349) (lf 1548349)) (lf 16040943819) (lf 102258473893904)) (node (node (lf 86441664369572614215221262) (lf 990866691188293640) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 882798990016725028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 139105067049149) (lf 1080969471201902608)) (node (node (lf 10994736881380318601250) (lf 909834889686761540) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 5704933397) (lf 8117450191423830261802) (lf 5704933397) (lf 5704933397)) (lf 3309861) (lf 1135012667535654936))))) (node (node (node (node (node (lf 90119) (lf 119853210615832) (lf 90119) (lf 90119)) (node (lf 129204361732267) (lf 990899676537126980) (lf 129204361732267) (lf 129204361732267)) (node (lf 119311307530437) (lf 828760191729549360) (lf 119311307530437) (lf 119311307530437)) (lf 3178801)) (node (node (lf 9597722763) (lf 1134999473396383784) (lf 9597722763) (lf 9597722763)) (node (lf 466965) (lf 7231925392399170682888) (lf 466965) (lf 466965)) (node (lf 794719) (lf 972888583340376132) (lf 794719) (lf 794719)) (lf 3219847)) (node (node (lf 14429642887) (lf 1080959576134516782) (lf 14429642887) (lf 14429642887)) (node (lf 4362575901) (lf 891794094777729044) (lf 4362575901) (lf 4362575901)) (lf 1126030764498567338) (lf 131948911722512)) (node (node (lf 1269911) (lf 860290892316508172) (lf 1269911) (lf 1269911)) (node (lf 12175328519692063694914) (lf 107756703318052) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1153060609606779068) (lf 1080977167783411728))) (node (node (node (lf 1089541) (lf 7600842270470639566876) (lf 1089541) (lf 1089541)) (node (lf 26941189349415) (lf 6567671468958578475016) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311441748167) (lf 118760409694256) (lf 119311441748167) (lf 119311441748167)) (lf 3375425)) (node (node (lf 11610988677) (lf 102266124894266) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651925158) (lf 846751503984590856) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1876131) (lf 10939727888)) (node (node (lf 12550627475) (lf 8855392024062220468288) (lf 12550627475) (lf 12550627475)) (node (lf 1135012671898730652) (lf 909808493555744788) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 8855513644349823500462) (lf 783718697226534928)) (node (node (lf 6509830161) (lf 118757188689940) (lf 6509830161) (lf 6509830161)) (node (lf 14765555852) (lf 945857082320945188) (lf 14765555852) (lf 14765555852)) (lf 2023615) (lf 8053850128))) (node (node (node (lf 13221666949) (lf 8855401011470265925660) (lf 13221666949) (lf 13221666949)) (node (lf 62125695688721) (lf 8117233999950018412552) (lf 62125695688721) (lf 62125695688721)) (node (lf 104576584825608357357895706) (lf 8117414167024857743410) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162451)) (node (node (lf 1204243) (lf 1135023665873649748) (lf 1204243) (lf 1204243)) (node (lf 8120639529) (lf 76969035464716) (lf 8120639529) (lf 8120639529)) (lf 1892455) (lf 105564660326464)) (node (node (lf 85837127663780156267462668) (lf 9298140914424935563348) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 869299194305118368) (lf 8117396136133673811988) (lf 869299194305118368) (lf 869299194305118368)) (lf 1024085) (lf 131952938975248)) (node (node (lf 88859811120682653817520134) (lf 120959097602084) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7583948817) (lf 990902974870536228) (lf 7583948817) (lf 7583948817)) (lf 17248952513) (lf 1134999473395925016))) (node (node (node (lf 22541666230281) (lf 6862972514117985091624) (lf 22541666230281) (lf 22541666230281)) (node (lf 1089973376620322978) (lf 6789149491433807593480) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332555767837) (lf 8117459206319666413624) (lf 53332555767837) (lf 53332555767837)) (lf 3539297)) (node (node (lf 5704458261) (lf 7084387489496965791790) (lf 5704458261) (lf 5704458261)) (node (lf 94905178124558541550665754) (lf 7231952416195958210572) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 131956832239784) (lf 117660831187030)) (node (node (lf 8117288054694580748428) (lf 14497079391) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15369674949) (lf 972892978165727252) (lf 15369674949) (lf 15369674949)) (lf 16980599003) (lf 1135007169977434128)) (node (node (lf 26940786663433) (lf 882803389875388466) (lf 26940786663433) (lf 26940786663433)) (node (lf 133605361377491) (lf 118758396756006) (lf 133605361377491) (lf 133605361377491)) (lf 3391773) (lf 864791188308672536)))) (node (node (node (node (lf 1204357) (lf 138546787385368) (lf 1204357) (lf 1204357)) (node (lf 6862972516324592599178) (lf 118760544133190) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 117112149942421) (lf 990889780730806320) (lf 117112149942421) (lf 117112149942421)) (lf 3326257)) (node (node (lf 11476787339) (lf 837765199745728558) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 7305739390291907379208) (lf 1499191) (lf 1499191)) (node (lf 1827035) (lf 990910678431400004) (lf 1827035) (lf 1827035)) (lf 3408255)) (node (node (lf 84626873552489231146975240) (lf 864791192066850870) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106115557187757) (lf 990873288056274964) (lf 106115557187757) (lf 106115557187757)) (lf 1639378441399517284) (lf 783712100156669968)) (node (node (lf 1564823) (lf 118756651819020) (lf 1564823) (lf 1564823)) (node (lf 15772278987) (lf 120952453464100) (lf 15772278987) (lf 15772278987)) (lf 1007711) (lf 981901273039798288))) (node (node (node (lf 4630585349) (lf 9297942725255005323292) (lf 4630585349) (lf 4630585349)) (node (lf 96218744414351) (lf 972854494452875272) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061571270) (lf 990900775847247920) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178821)) (node (node (lf 11745222795) (lf 105564659777600) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 882780301003620360) (lf 1515577) (lf 1515577)) (lf 1892515) (lf 105564055535640)) (node (node (lf 14698373275) (lf 1135012667535917120) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 81371108605972) (lf 516151) (lf 516151)) (lf 1990771) (lf 92365419511824)) (node (node (lf 303139) (lf 105015306240036) (lf 303139) (lf 303139)) (node (lf 113813078204559) (lf 882808885621522468) (lf 113813078204559) (lf 113813078204559)) (lf 2105473) (lf 138546787581968))) (node (node (node (lf 9597689991) (lf 1080949679992864796) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446929) (lf 74770012209160) (lf 62126769446929) (lf 62126769446929)) (node (lf 8191345281055680184474) (lf 972886383109128242) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3342675)) (node (node (lf 10403094675) (lf 1135026964408533082) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023577) (lf 945832893064970252) (lf 66524816023577) (lf 66524816023577)) (lf 1958119) (lf 13087637624)) (node (node (lf 121506572230805) (lf 1080981565830070358) (lf 121506572230805) (lf 121506572230805)) (node (lf 1153027620231119008) (lf 7453331363877431509012) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 8121147447) (lf 864786790262095888)) (node (node (lf 100616656707719) (lf 860288695038050342) (lf 100616656707719) (lf 100616656707719)) (node (lf 7584096273) (lf 14496399396) (lf 7584096273) (lf 7584096273)) (lf 3285391) (lf 11543511064))) (node (node (node (lf 79790579942186610048679940) (lf 783718702192640040) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4094107699) (lf 7231889363602151653384) (lf 4094107699) (lf 4094107699)) (node (lf 12839492372788973043740) (lf 990910677626093624) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3178861)) (node (node (lf 85771907383428) (lf 7822284274044454305838) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001394393259) (lf 972885281047347212) (lf 138001394393259) (lf 138001394393259)) (lf 16107995304) (lf 138551552344160)) (node (node (lf 8117414157133615890572) (lf 105012487651336) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 6912860231) (lf 990873289130475540) (lf 6912860231) (lf 6912860231)) (lf 16846250203) (lf 102262634922000)) (node (node (lf 31338833158153) (lf 882806688410271800) (lf 31338833158153) (lf 31338833158153)) (node (lf 8929188018558074372242) (lf 882798990016774186) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3359007) (lf 1080966172666970136)))) (node (node (node (node (lf 1204359) (lf 864785696924631068) (lf 1204359) (lf 1204359)) (node (lf 8633913991695749628042) (lf 118761349439570) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330671253) (lf 118759604289584) (lf 121510330671253) (lf 121510330671253)) (lf 3424567)) (node (node (lf 7453250302387237781643) (lf 95669055127598) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107957927) (lf 8117396129536604045320) (lf 101717107957927) (lf 101717107957927)) (node (lf 876645) (lf 118760544239686) (lf 876645) (lf 876645)) (lf 11544059920)) (node (node (lf 10330428900450345582600) (lf 9298239977124063477814) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 139100906021037) (lf 6936723450620822208532) (lf 139100906021037) (lf 139100906021037)) (lf 16175194343) (lf 927827290380009488)) (node (node (lf 2214830105) (lf 860285395295158292) (lf 2214830105) (lf 2214830105)) (node (lf 14832722117) (lf 882803388063301668) (lf 14832722117) (lf 14832722117)) (lf 2105591) (lf 1135023662652096528))) (node (node (node (lf 2483200005) (lf 7600923335263932383260) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664260774) (lf 666607514862911496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798001593970114710) (lf 120960775323696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293509)) (node (node (lf 13892968591) (lf 113261241172046) (lf 13892968591) (lf 13892968591)) (node (lf 8120639543) (lf 972892977360420872) (lf 8120639543) (lf 8120639543)) (lf 1876069) (lf 10939531288)) (node (node (lf 33537050976269) (lf 963883576398102606) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 7305712375291212873748) (lf 1564855) (lf 1564855)) (lf 16577880243) (lf 95669054717968)) (node (node (lf 1368227) (lf 107764957872164) (lf 1368227) (lf 1368227)) (node (lf 1071978770998050958) (lf 909834881834975268) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8658034801) (lf 85768349646872))) (node (node (node (lf 11208351879) (lf 783720904437121064) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 882780298319003656) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 8117414170323392626744) (lf 1810525) (lf 1810525)) (lf 3277149)) (node (node (lf 14161207443) (lf 131952939040880) (lf 14161207443) (lf 14161207443)) (node (lf 105565532897448) (lf 801717702841729036) (lf 105565532897448) (lf 105565532897448)) (lf 16040911047) (lf 105564055797824)) (node (node (lf 121506840682645) (lf 119854821277786) (lf 121506840682645) (lf 121506840682645)) (node (lf 680003) (lf 846758101054357524) (lf 680003) (lf 680003)) (lf 16577781943) (lf 1080959575597105168)) (node (node (lf 8486285992611741450374) (lf 105015977410608) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102158438002440724053245970) (lf 118758396264486) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3244301) (lf 819750793317302296))) (node (node (node (lf 92368171745412) (lf 864783493874843688) (lf 92368171745412) (lf 92368171745412)) (node (lf 4094058533) (lf 846751500763267080) (lf 4094058533) (lf 4094058533)) (node (lf 16980353243) (lf 7748515319844572790844) (lf 16980353243) (lf 16980353243)) (lf 3285391)) (node (node (lf 954848892909928580) (lf 864786794020339758) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150620029082) (lf 118756651925516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7315742795) (lf 11542921232)) (node (node (lf 221207) (lf 891787499385962504) (lf 221207) (lf 221207)) (node (lf 963883583311200390) (lf 882796790993436708) (lf 963883583311200390) (lf 963883583311200390)) (lf 8389501021) (lf 963875879145439248)) (node (node (lf 12416524425) (lf 105015977803836) (lf 12416524425) (lf 12416524425)) (node (lf 6241820755) (lf 7453313361573549899818) (lf 6241820755) (lf 6241820755)) (lf 3195173) (lf 105559559241752)))) (node (node (node (node (lf 1335435) (lf 1080958479038808092) (lf 1335435) (lf 1335435)) (node (lf 11611226252) (lf 14496399455) (lf 11611226252) (lf 11611226252)) (node (lf 990909030104334484) (lf 118759872757808) (lf 990909030104334484) (lf 990909030104334484)) (lf 3391803)) (node (node (lf 1206980094170578948) (lf 864791195556511798) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 135802102669479) (lf 7453331357280361742344) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892581) (lf 120960775454812) (lf 1892581) (lf 1892581)) (lf 107215269134352)) (node (node (lf 10537361555) (lf 9298239979323086733370) (lf 10537361555) (lf 10537361555)) (node (lf 139101174472861) (lf 801722100888240148) (lf 139101174472861) (lf 139101174472861)) (lf 16040943791) (lf 1080949679992307728)) (node (node (lf 2214797329) (lf 891794096455729172) (lf 2214797329) (lf 2214797329)) (node (lf 14765605060) (lf 846777889042399268) (lf 14765605060) (lf 14765605060)) (lf 2056439) (lf 1080983764853276688))) (node (node (node (lf 10000343173) (lf 864776898415689756) (lf 10000343173) (lf 10000343173)) (node (lf 26941189333009) (lf 7231790284410349322248) (lf 26941189333009) (lf 26941189333009)) (node (lf 1777878) (lf 7305739413381651562546) (lf 1777878) (lf 1777878)) (lf 3342667)) (node (node (lf 26939175837705) (lf 981901278542774356) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362543145) (lf 666609713886167052) (lf 4362543145) (lf 4362543145)) (lf 827461) (lf 107212853674012)) (node (node (lf 85835946946058649289785356) (lf 1135020364117311566) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96718788228421268288241696) (lf 7305739396888977145876) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1024115) (lf 113261241024528)) (node (node (lf 1368103) (lf 111063492804644) (lf 1368103) (lf 1368103)) (node (lf 925775) (lf 107759387836452) (lf 925775) (lf 925775)) (lf 8657969217) (lf 783718697226534936))) (node (node (node (lf 13356032135) (lf 94569275064360) (lf 13356032135) (lf 13356032135)) (node (lf 133603213631667) (lf 118756382900232) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605909) (lf 972885284000137272) (lf 68725718605909) (lf 68725718605909)) (lf 3408225)) (node (node (lf 7748434236364146507923) (lf 819750796135940142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 118756651433996) (lf 1531963) (lf 1531963)) (lf 15503777959) (lf 113262784675918)) (node (node (lf 121506572181645) (lf 1135039055815114848) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 8117450179329202356244) (lf 1728707) (lf 1728707)) (lf 8389615675) (lf 927841584031383568)) (node (node (lf 26940786663461) (lf 14496292912) (lf 26940786663461) (lf 26940786663461)) (node (lf 133605092925651) (lf 972878685722312742) (lf 133605092925651) (lf 133605092925651)) (lf 3408153) (lf 95663954444312))) (node (node (node (lf 1006739467) (lf 927833888658145320) (lf 1006739467) (lf 1006739467)) (node (lf 417813) (lf 990866690986606600) (lf 417813) (lf 417813)) (node (lf 139103053717661) (lf 7748524331441874059332) (lf 139103053717661) (lf 139103053717661)) (lf 3424633)) (node (node (lf 5838675991) (lf 8855401021365870575662) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026781) (lf 801722100888141844) (lf 35738222026781) (lf 35738222026781)) (lf 16040943787) (lf 105557411430416)) (node (node (lf 1319067) (lf 74774039224328) (lf 1319067) (lf 1319067)) (node (lf 581701) (lf 118758664650788) (lf 581701) (lf 581701)) (lf 141304224522429) (lf 105561169854480)) (node (node (lf 10994736874783047434250) (lf 909834883244310596) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6241820741) (lf 882798992701292586) (lf 6241820741) (lf 6241820741)) (lf 3326245) (lf 113257751363608))))))
set_option maxRecDepth 524288 in
private def p20370 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19b634885928cd71a2c2c9449d8cda12722f9c66b093905f62f9817c8be317c40be45ef8bde05f2173c32d05cd0ba619682e8884b122c21243ab891a0eaa1c5c35507150e1e1aa838687b30d5c1ec4d3f890e1252247c1a91a7d0bd619a82f486d70d641b540f3891e03ca693c1b71a4d34ae0dc8d2a9a530d7c6944cf389be33ca1f9c53b07e533661a88cd899af06ec66b4605865a181266ec48f19b9144619c8510997b131465e4237867208da1ddc4930775083e0dc820e842706e4109421183720842226c48f08990e561ae839490e706ec43943b589260ed21d9c49307650ee624983b8854f0cdc15342ab866e0aaa156c33705590bee19a82fa85e70cd417941d9836e07620edc1b703b508560dc821484cb06ec1324269837609a21f6c35f07d90dee1ad837a886f124421b4435892210d2219c49108650a9619b82a485530cdc154490f866a243a136c1bb04d9099e0dd826684d706ec13542178372085a1bcc35b06f10dd61ad837486ef0d6c1bb43f186be0fc2217c491085d10c6248843086930ccc1a4434b86660d2a1a3c333068d1156247845488a3123c228444f891e113a229c48f08a5346e0dc8d1a9a1b06ac6864cd5892233520b7c1bb02dd337e19b8cde853b06dc14e4d4780ae075a340c1110bc3198411cc6810bc1074e0e981d909b208e26a2c0d301ed185e34086169a8706ac1a64d41816602bc0124d3f890e170424a4b6796ce0ff41fd8b5c96cf2d9c2018c8887df0d7c1f74d3d83360bfc69dc1190285199e1fe8c8a8bdb16e42338d33033a199c0a1862d0bd90bd62b482f486d701041b54d3989aa13aa69bc5170a2a12d269ac6610cff1a0433f4d33890e067423384949a63014c68f4d2f8b2e167c2c043ef8a760fba696c5c30b050fbe06e83ee9a570d7428284b485ef0cd417b4d2981a60fc2693c05303b1137626e84d90b59349612388f69a470d7c06983ee9a430d7c1f745d38cb6174a68fc03f00ed34761ad84d306f107560db84d503a90be619a82f89a37141404a821484770ce411d4d19866606ac1a34d17846e147e291851f0969345668a8a7501822b6268ac0c3018a28a2689c0351a2312ec1b246378cb618da659c4df1965343e2e285869a1b0c7c2e2834c9a1716d419f4d09810233e2042c08503fd184634286109a0f0904125874e9a0b34140f781e916ed34165ee81e31741340e26084b9177d0fce06e83f285270cbc149437d86b6016405b837c99e70a5c6594cf1804a32d413082a899c7124465b8025023e064a2f3c65f0acb1a242f345638aca158c25a44fd89fa149a0ebc1b703ad32ce0db8cb2869f0ccc1a743b7892602dc1db4cdd8ad60f8c22846638c5619943314671863a160a334c043198e0092302c561023a0b9a0b7c53b01ba09a20b6c16d02fe05ba2e8c49d0cd2143a2e6c51b0a59172e25184a7096e2ea463881af0ba2340c1448c5519e609f46828c410c5e18cc13585cb0b9a0b7c17586050ce22fe427c81fd0a16090460b45d18bfa174431b8cdd19c6315266ec5fd0ba218dc2fc85cd0ce2131462f8351175200ec63884b70af20d942878cdd09ee31aa671c4c518be31c46718aeb06a22ea401d84b719b20d945a283f50086057467880f69a0b131462f8c7119c62bac1a88ba9007612dc146828904fa2d1462a8c4101a2010c0ae80f707ea0d92681c4c518be2ea401d84b703793406021815d01dd33fe2e1858099fb339c2fc4cdd88060ffc1fd8b4518de31b40698cdc99f715dc2874cf98052030404d4cdd894a128c1fa83fb19b933de24e86698cde1a143344cf589ee142a679c28d04fa2d140688c4099e30d4466c8365168a0fec0698c6c99df13e42854ced8af21432675c0ab0296054c0c94ce98c66339e33d867099cb04cc0784ce3975200cc0d784b7094e128c1a88ce1051a31045a2828901a209ac62a82df05d62fe404084f9040218142e5862f0cde0d942a3850e99c309f45d44cdf8ab204241544cdd98da11241f84cdb802a00340394cd9897e00e4201836499af14e42b9826a99ab156408484328c7718ec34285d499a704e40504115822a33462ad85e30cca1a0a667c5190a5933360c181810476169415545118a3608ea07cc32f01fa153c14a855b0c261a3433e40f38ace114203dc0f9001e03ca03cc07b001601e214ec4d503e60a7402d81d88a1b144424b850c9997331c0774cc989ee143a663c0cf019a064a1dbc525076d162e19c82388b1316242ca858a998b124c1db4cc38d0a18ea660c6850c090016002800109f207fa325c0ab003a03ba2e7c5cf0c9532fe287863b0d0a19ba11ac339046932f620a8cba8c031a143004cbb86b20daa65cc0d3081203da65bc103020e009265ac105020200921a6c333069932ce02f81d8921f0c440d5834c86830cac1a0487381a209a2158c87305860ac415f887490e721cc48782b310f521ce15b82c710e51f9e6598cb505920adc3f34cb59966243c15a87fa99670b0c15882c10fd506f60d781bc987732bc6598c3a995f0a046574cad850232b2659c275050a2e52658cb8504fa302261dcc3b195f09e41448b92995b0a245c14c3b973e09f461d4cab85820b0c35d4ca980ae016c0c94ca7848a093c3ac4ca5808603da651cca3194a00a40168abc994b328c51980331441328e0158031006e288a650c1a9067d) (ReplayFast.packedGroup 6 0x9be4d0826f1b9626ca139c44507b109be4d7898104e626444b88291066a0cdc19c833304de26d40ae8323043226ac4d6822711ba0b0c47149f189a63772139c273135d26864d089f1130226dc19a833706720ccc1328d9504ce00744c884b1042e26ac6fa8df7064e058c6f789c70aee27226fbc9b7132215d46f7c9c909f237bc339850e9beb264414589b493e3268425f89b6934313044f88de3051a26826e9c36519d2142a4d0cdd313420fec4ca803b12e2077c65e4def8c6e336265eccbd0379378e19a83371b29375e15d82cf0fad32f66eb85fc93e30cd419b8d95051a266a4c9ccfd0a1517562ea8cc305c91f6e123824f0fb525c64c98337067207540f9897113e226cc6fa899093e325c44c98337067207540f98def13e2266413d89e293e30a0c6fc4971866e264c19c81d503e607d46fb89f1050a25c24f8cdf709820cdc4c9833903aa077401681bd1bee00b44f884c113260cdc19c84d503b6005c00585fd0c6e32f46fd8364997b264c6f1838313f127c66fb833713260ce40ea81f309aa076c0058cbd050a27c26fbc993066e0ce426a81db001607540fa8de3137637dc4db8cbd138537f615c87389bf70fd407a4df984e237bc4cb4df7870225aa6fac2731bde26ba6efc335066e0ce41088ddf041d17c630b85f09be7215c121885891df093c12388ee9be3002c00b80f49bdf0cd419b833904ce0994255801703b537b604582169bd7020404d4de98952076a6f3c505012a085a6f2c53106ad378e19b83391bc3137c02f81da9bbf12a400a81da878f17d42fe85f91986176467382e501360f1c2854dd5810637526eec4271bb701541bd4dd98106027a21dc4270875375e31b83649bab17f42ec809e9ba70cd419b8dd181ba14ec1364dcf808e32f26e2c931057a24324d4c335067237124c9c993135137366b3809e939f020404f49cd803a03d22ebc5d70bf1264e4c989cd04e2273c6e5c33706660b626e4c4c51975371e01f8dbc9b8b022c1074d23884e348a6e1c4271b83134c1bd4dbf8a6a032c1ab4dbd81a603d24c9c335066e365414689929b7715d409983269b73011c65d4db7898a0daa6dac6130c4d0fae255837907d536ce0dc81b7046d0fae1f584368a6f14e429b4625804a350431241cd8b1608ec10381cd096936c60c384548123024404383a08ae704bc2b984509b5f04642af82e69b5b0c6c1a640d781ae0092334c08b037219a24a5c46308c2252a0a2c19d023611740a28d3e852b0af407e854f052904ee09d813d15891eee084843681b7116c3dd40d781b6035c0c94dab808201da6d4c3dd085d369e09182f89b4b171c66741218a4a02dc1dc4097824202c404b4da382aa331a6d0cd9518750d060d483408bd313bc3d385e5878224f2277c3cb077a1e22276c3211b190cb6276849f09dd043e05981d1047502f61ee8432817704641968199017a04fc05d80bf0be208e408740bd8bd2179411c85ef017a043a6cfc04b038d363e2928d8e9b3b140c10a4d9b81c6065c0a14d99848e20b230cc5e30c31360e6c1814299af09ac66b853b08a1365e01f80729b2b0344132461b821210d22c9c2930c36164a618ca81070230c26c9cd41047536461af835d089d363e05b823a9b1b02a41114d8b876e346c67d4d89802e03ba6c3c4531b0b06246624d7b85a60d3c2cb85991af5360e2f586229b03010c0554625840a162a223c2e90c4a111a6bfc2570551189631286229afb038c07e81109aef11c42cc8595016e0e3411d83bb089a07340e58d769af7072411d818d055535e626f805f06f535de1ee837a99f702dc67d4d758bb618e26b9c38518a535c601f8ca10049352e2b38d4a9adf034407a4d69841235a26b6c5eb0c5535ae2e185cc9ad3097401241698812110208fc11f01d605a26b3c5db0ce935962a885ac8a6f14dc2d64d63835635862e3834c9abf01540394d5d840608726adc5a105f135662e18cce9aaf32d41554d558ae611526a9c56d024e098c17d4d51842e087a6a7c4d503ad353626983b29a970e342294d4999fa143a04bc391012d345e1c683b69a2304bc2b98452868317041a041458bce0512685c5e30c55341e28d858a99f714942c54cf1898a134c2754ceb8132087a669c5cf0c693336209807a9943013c02881928d2712fc5c346918b6611a469f468f8a3608da346c0dd0a7609aa344c00b002e03da343c04319d51a1619b8cf083a706dc0e9467b8672345a24ac5b9092919e60188cd28ccb12e467d40f9857a03e232dc24d1a0d194e1958d0a89f70d44688408589f60212316c5c70a590e260c28ccc83fb06cc0fe4201836608020ffc1b303fd0a561978294838f06c40e341c5836207120e1c1b103850b961aa838884b70cb417241b5836a096a1ebc32b19410cfe195833e86cb0d441b2435786ae0f5a1eac35707a90f6e1ab83da888f1224223461b8c5a186a0bec66502f917ae33285ea8c83199432046258cca194a2f1c6650bc5183e312860e8bff18942ff45db8c4a176a32cc65b0cb1191632d86448bb3196c2ec464d8cb6193230fc6890c3d19ae346866a8bdf1a342f746518d1a194230ec68d0c39184e34686128cef19dc33c46578cee195a32ac67b0ca918f633d863c8c1719ec30545d78cf6175a321c6870c85182634386088c8f1a1432345938d26164a345c68f0b25)) (q (ReplayFast.packedGroup 6 0x1d12761c0b903253ac6758885e9d830ef439f4ebf811e084a75ec455030e10da12dc55f04b53aee23e83a69d73185c14947c985861f2275bc2f7114d22ae2038436912722ac12188929d6b22bc12188969be7393c271885a8b270b2446a85b1116e229c450848d0abe096407e85928e6f37cc75a873d047a1cda75ac7251be737cc124823f11213ace08482ac90b7393c28d851910b63acc39f83bd1d613ace727851b0a3208fc1e0889290b7393c28c87250782216a758c745047e225a073c0e301cd397e72f87469153235c451881f01fa22a40cb8eaf81c60442756c54311a93aae3a28247112d3aa62f1868301413a9e16782b912292e66234830b07ad0db607f836c884b03f4720436d86da15342124b37966e2e62752ce690e8e395672a88b09d4716ac2d485a5055a3a8617881929d3f03640c94e9d88820f7421f4e9b860e0f5a74cc28d147d3a5e211843e810b089c0424e9582120aaa749c2cf0fa13a462098e1a9c8b3914747c01700e5393e727874707962342727c3c9079a1d126f5c02d007629ba002c4f90a1619bc33a8cc10bfe00140de48b991720f043a341c5899a071244cc3cd077e1cfa430c6090bee06f22f6c307067d175e01981711bd505ce019809d02e3175c0de4149957632441c08c96828f051c0b88148822f00dc0de4113822e05cc08940e981d217b20a1c1770285215e42b88610e8e08fc44c424b8496218472787469d1b0de405982349c3f39e402f8e1e9d17110421f8405086d3a260b183289d0f2e4c13f8b009d0b3a1416482b70df53a163b282b50e113a0e74182c9056e1fa2741c915056a2042740c05b03b1292e0f881e514952e66583827f173139fe02884369cfb11dc2c04e7b94be0e145dd4e7980be075a73bca5f03ce2de214ac5bb03420a52422c845067d10ae02e842b06f539d6176826a9ce708e430b8e4104fe0442738ce49088122a62a785dd0c260a4c12c88a90626150c46c4e6f81862b42736c4570b01123e5d0848f14a5215e42b8241049a1cda42bc725048e215a6daca5f17760e045e0466380be347214ac2951b6a0cfa247c381174500ae0158a5687af123c33183d69cd700740554e699cd2091c122873c9cd3224412787369ccf23642a188d68f930b243e440e781ce206a732c5d9197d398e1fa84408143153c2ad409d8142000404e4e6180aa347272fc3c51171092e72f873d04961c9272fc24d049e216272ec24f0e95396e16887c88cff19fc2ad4e59870a298a72bc30911b1395612188989ca722cc16087d29ca301541bc4e1f8a4a38d2516c2971c3e28b2727c249116118966d98624839b147c0e6468589661a122a4c4b90a91372e0148dca9c8f391c34b43f9806606f2139c3f904e5393601a83649c9712ec664494b88ba252a724c47b0b011256243849481f316e407c4e2f8b8e0d3a6d7c1051c5d266601d89989a970c146d74d238812348a689c4771a9506ce1a88d12810b06cc04243d78b820f5a723c23f0d81020604081ff89f207fa722c03f01e9186e2ac861a9c87133c26885ac9b5b06ac6d64e418a9e0a4a71fc08b010e162a71ec12508a11e0e3c183cb078224e23c1c79d077a1e0a5b1ca4507062d8a71dcab90706325271cc04100e532062d285a10a7a34da558c4ad094a139249dc93b070a0e0c640493b95620dfc55543eb802e040c1f547878f0e38e41e083cd127538e63c38785077e1e923c3c3cb07920ef43c34e3783ee01e271ac4d706f138ce2d585a50922041c21a8e3180b2064a717c1cf055524861e0892095bf38bc06080c515bd38be51780c314f92cde13e828d166d25be4b881e303be25ba29bc53704d538b60cd81a503421bd232ac6550c9138ae28e84b49c53022c10a4e278b3216842c04e25833a050a139c0c904e5210e0ae808b04323602420c8411085388e2dc81449c4305746c04e1f802e09a270ec15d194936ae0298daa9c37058403d4e1981523292685c1111a160cfa709ce1310a915262bb85489c2f089c3014e15803a03da709c95b08ba257a708c0d101dd239e48c824711cd383e068826a9c1b273c6ba84fa8cff19fc3364e0b834616e469acd3f1a6a156a704c1630b05381e27b8445070d3816203836a9c07025428283949c030bac1924cbd807632f26ffc2ad05b137ee023841501e9202640785431019036e06d8dfb100e11a44044dfb88ba118c40743f386be0fca422c6290cfe156a420c84508b621026e9c4f70f6b12ec6e940db8f6a036c3db41c5809a07126fcc4d51459164e2a785929bef187c1734a39947209f413f8a32947328e41468a50878f020c27b83c69beb0bac68d463f851a298a274c63f198617fc33781bd0a16077429484e89bdf0bac14b82649bbb159c2264dcb8182028265fc08301350b9604184f705c928b614b81d893c715a42c149b3852e09a23ddc5590f7526ae04184f7197e0b924ccc033005a28b2301c1c504a6182c301499783be06f24c8c4491a5114d601d84c306c90b5e13789a105ae279413d899a85af09bc4d082d70a6a100c4cb453584f6372c13889988a1f08644d442d7898600ec29a899706ca18e42ff82d68197032c28742d7898600ec19b8333037a09c40ee82d7133114d613d84c300760cdc19983650c7217fc0de828303ba0b5c4f1450f8a6a0f6213bc9a104ee2792148c4f90a1d) (q (ReplayFast.packedGroup 6 0x379c48c8015011e3ada751c83f01ce3a8c775831d099e086421f893b06f635e400580171dce03bc7728ee29dd7149c40b8ea3099e10fc774c1ad1276128c1bd8d79076201740fc8e7505b13b9e1e483cd0a562f9c3aa4ee5879601a442780e314893b8e77187aa9d4710fc07385ab0b4216a42cc8e43102e149c10e893b01162464251859906f635e41d8801700ba07e4751834d05a605fc1348eaa9d4706b475182d89dc7150c3d64ee192ba258c23488529dbf1e9c3d784690e413b7616482c112460ef44964ebd8b42169475e47ff901a0ef43ff4ec980663b22149ccb705253a7e62f837f18c939d62d585a90b4a0ab40c98e9f1ce93b6e2a189409d3f16ac2d480d51d3d3b662a1895e9da3024c48c4ec78882172a762c03b006e2d7275bc37b076935464628d509baf09146eb47f58fea24c2758c5b90b7624aa422c5bb10893ab612281a103361ec2755c5a104320bdc48c4ea7844e0712304ce5f129e18244274dc59d4e371245dc05b09b91fd645d87f51732258a602c1a9033a068c3d94be797ce089c6024e9b84fa31226ffc1f31bfd35b62d585a919953546499830d1079246627f8216907f131440b4839801a35422dec5bd1b05135e26b83748cbb19744084833926620f418289188feb35b441f465d8ff609143f146058b7234fc32e865f0c3a15943fa88330c0a20e2739c05f1c69397e40587f7048a1f7a655c5a51d9a10d46bd8e3500be37fc0fc46859b5e1a1236dcecb1d891ac665586db05921ac272ac43f0527169421b829306be34da711c0e319b920ee10f8223062a085a306c7f7032e20ea304c0ff1a1517de30686090bb217dc0de8ad1197e2f123fac5b9028e051407187f49c3b06e410f4df38b42166423985869adb20b412288528a4f16ac2d085a90b32390c40b84a10a4d343e1eb84571c4d243e0cd83070bda35b409f48c5918a0914464c307061220ba462c3070612215226ec5ab0b4216a42cc84dc917725744968245120522a62d08d2c8113022404381928e5b1cbc1de872c914f03641768264913701641bc489781a6387226ec4dd03b5224e2a189328ffb150c3fe48379af61072413c837077a20ea40fc3df087d206e238844c903316cc6c147cf877a209a3e6c0fb055914762a680ff0a390a4e14984368f9703f4739473f8b4a36bc66f81091c6a35ec21b46418c8218aa365ca3907062cda2f6c19b0bd91a060db81f88ca307b4535462985863a6a1b6c5bb06d9050e0718307032e0cfc314862b047217ac0a145ef8902389a2c9c5a10b323922291c5b301c611a46c144fd8b42169412f8ed905590f0e2d083dd0f76113426b838d09f90a4e763843481cf0f0c29180e71d6a0a4c3a385191d810a4e29180e71d6a0f0c72a8519078a224a0a0c89b1165039e1e180e7103502ee18180ba81cf148c07387450f9e3ac40a08599069e06ac40e834905fa06041e188d10a3222dc24682c901c6164c45080fd0525164e1e188d10a3222dc2468df30d921b2c69b85170a2a16946d782a91af6097c45380bb01fe3b6c46441418a46225c19883c311a214643e785990a260b4c0a08d0d121e164a0a0c2d31142153c3e780fd055e0f0c4688519116e12342918897015a0cc40cf881d01c6050417e82938176229c1898eac82831f3c07e85a10b320d340bf81410bba04420a0c6130bde0a4c08c82571d6d039e07381410ca21a0234cc3df086519462cc834905fa0d3c0d5817f0b720f0c6f982c90e7e145428b83cb0e1a1a6407186511b051cfe3a3881f0a86030c72f88d91c46344c466465188ae117439f4141828234342a1865082830504340c3c30fa21bdc28c83c50f9505061e18141103e1c3428c83c51031050615785b90786038c2a186510d020b4c0a087cd1152146442bc3cb1d8105060d18d3f0cc2197c11c8565022604440bb80fd028202fc39c468181c60abc29185a10b32215c16d868105fa216e7368d828d03145c28a80e3034637cc2d08d6102fe1f346c18d3f0606198432f82390aca044c0888177028202fc39d86810d311f362d084571a1d19461e1874b11b214641e288bc81cf039c68688c501ce343476840e78786206c32887cd00f6039c1648441168919461e186511037235c3a488d30a320f1445d465190b60b4c755807b0ca2151440d46518ca21f362a287cc8ca30abc2dc83c301c6194428c81f708823b040628a448ca3230c45180fd0ca13b6e1bc87ba8bc3178469f4ed9830e0bea76bc0e304b2186608886191c813b561f18ed3871a1132754c1a301fa16dc0718ea9022134d60d1854f0b6e11a469a48db808603ba462c8c50a8e236a768c5430a8a231a755c545118138ae0db81bb054d360e0cb8d3f0cc2197c11c85650287050c0884d33899e139a66ecd4b060a04646c14cd19c6a1eea40bc4cf09c91cfe66e87428a3b334408843c3878612ac2948d328787148c6f98eab07860f3c28e873e8a431484715451d8a42147434c455b861a205a1b6c55b06d9342e0d080e3060e342a767c25f05593b36219842f020e0de2765c35f06b610ba6bdc1bb06be14ec25a45238a36148c699cdf309c90e261698d7b03920e22340c25f05ed19f613f8b9a8ca3068c07286811a65156e2a686510cfa156a764c4bd03793b1e1ef84409d8b32dc21a46998d321a5c25a489b8e92090c44d4eb59d6a) (ReplayFast.packedGroup 6 0x24c417e879a89fb226c21b428384be14643f380e709fa16fc141877787962482141c24301520a0a2dfc25f0a321fd227ec25f0a321f9c073892d015213f43ff425f8fce0284267825f0b7e11023afc83d048e20923a6c933048e23e215dc54f0576211239fc03d00e51a0e26784e30a2a146439f45bf87620f2c2df4293887e133c27185190d0607e466d803d1ca201cc00d801905251a0e28c81b71ce622ec72a45bf81ce18242df83b08bc71d743a687628b7f16842cc80a91c921dda12fc60906da13942e58dc51bae0af43ae80d7848e2372050c0d70b7e097c16980a101ce146434185e307960f042a1893e8e2f150c4074683863a22a22f1c51907961792050c2af01ce14642208a7101421d7c1de8760814316646d68519156216e405083bd0d061c5c38085e3032e35f2558c593119129c628c892c84bf039c054825e90532114687854f11bd0a0e14187cf8f9e20a2141c2830a9e237c5cc88e48f3724b427e8d0f0ec21e6c38e49318a3224b449887738ee60ef43bd49318a32168469684fd89fa197449889538e3a0ef438b493183362e64422854f0ec119763c583bd0f5113f632e83bd09f924b627787a689fb1c5c185878a84bf16fc06b80e7035a110421f825f0432146428a84e303e6133c2d282d9125a042444d84fd1ce9097e2df80d701ce087412f835b1261097e271825e9263145421f84e3099e1694496c2d902121eec6bd8dfe8ffb16ec2db877c8eef0db43bb87fd0efa1c543ae8d350f01238612188e08e9b09143a645bf81ce02a42df490f86e601822dfc0d70132039c2df88f10ce2243c1e5892b9db2091c494c5431209243e1e588ff9206091c4ae48f187960ec22dfc0e70b7e224c33888c5918a23262a187a88ce316842cc8670918b0f2477148938f56211e1e487a6902309143fe871f060e343a2dfc3b10c120abc2d0859906da110472485bf0ffa1ffe2a187808ffb1fe41228b990e3d035e07380a901ad1fe63ad82450f591fd63fa82430782248a3fac3c111f50a0e0cd82828f37066c2a782828b7f1d3c3ab870f0b7e038c6858177121d1dde3a787570e1e1d343ad8ead0a9e0c2c42246f98df21d4e3bb875287630ec43cd46f98fea091c121892887631be412783b08feb23c412788fe8f371fd43d247778eee09143cd47e99206090c49647db8ff6090c3f146f99256090c48046098c121be44988243120d1be66538d248c1318243d546b38fd2091c3eb460590221f8c123870886db0db43ed86ff048a1be22f6c77d0bda1c7a1d8c24711e50db63fc870704861f8206bc36d03ee133c07380d705a6181427180a5076224ec07380a7197614643ff8593101214642c983cb0d0b150c293c3bd0f150ec628c85a506ea0de476683b10a4e0c3c3424605907217de3ef880b048e1c1206bc1f7099e035c27185150a3217dc07384cf03ee035c2718519014e0db41ba893b06b2181465d465d8cba090c464465d860e1c72302c51909c607cc073825f043a13f469b86b7077a1aca141c3071089035e07380a5014e0a0c0d680d68507039c05380a5099e13942538ab106da0abc04c85a10b32169416c8cb50cba397c6ff8c0504ae0a0c2c1858108ee0bf418b84571a1e1812141ce5f0cba1ff446283c9050520e61e483cb0e0d1fd63aa82450ef51826653877e8763166410e834d0116149a1b6c5a506da07dc26780e70b320ec427185150a323b346bd80a5014e18241698527069a0c3c3428379017235b436546858b4a3b2c00c80171c6634dc1f381308c13133c0fb84e30a2a14642fb460794be0e0c5e045f785b2042465543b186da039c1d882d3014a029c06b85278b4a05fc0c08343086608740b78eaa89bb08741a6808b02fe3aaa1d8c36d01ce06b405280a701af169476584cf0b5616a429384e5094e32dc36d843306e60ec406b436d83ee0212141c7f511263ac471688450c1215341eb895308d2211a12fc2d90b3216ac2d485a11c8616940dc84ff0116246425a825f1d56061c6ff410d869e060415540859d46146426b843f12760d6477484e30a2a14a40ee80e706da0cec18780851c3a087c41c8de7123232ec1d1801d0816105c6408ca304ca0b4c56f8ee516c6095408685f7157612f452f408586da3a8c28c84d7087e24ec1ac8ee909c614a407385a5043201140528399010a07e40db8d370d0a137400b80ef1dca2d8c086828314bd021619d843f03ba07cc04286070cde094412a8be707960f0428686a18a8624f2042ccc10c0202141c18a711d4e29aa042cbe519260214600436d9d46146426b843f1dd2039c1b686a11dba3b92350c21f1c3a146426b843f12761454350804710720bac36546a189c60d6469b85a51976164c19382091d6d0db6751851909ae10fc49d835909c6039c10c8045014a32ec1b681f9036e34dc2c98ee7064d0db649d835909c6146415781f309fa34dc1b683cb07821b721b6c6a70d461a741b686a089fb164c27e4ee99d463ba40734eeb818a2a52774c51909ae10fc49d835909c616842cc8223043a01140dc808b1a6e24647738d61069205fc0c0818303e60bdc030826300493b9e26b843f12760d642d28edd1d6e3b9654a8ecf8706319275bc1f305b232d476744fd864e13f416c4ea39d4610fc07385ab0b4216a42cc8e43102e149c41f8223043e3adc1878ee89d6f)))) (q (q (ReplayFast.packedGroup 6 0x21121e2cb6907f62d7a08dc11b08ba3892197c41308810b9e60281a103361eda0bcc44107c210fa0a2c203062e087207fc0d70f0103a62d585a909fe085c768808f032502ee38b824f0e9902862398580810b039c04281450142039c04285991b5a0b9a050c0a10a32166407380851b5a03fc46485870141021604280e7017603a40a1c31d044503a628980bb014214640a187db065e0f14277817902320c0c2c787f701d2164c3f9458f84860ef43ef41438b1e0b2405085130a32050c41382430f9d050e05085130b1e14640a187768b1f028428c80fe8a27028428c85130e0a0ef43804513814214644a980a10a3202ec3ff80ff0b42166407185e305fa050c3bd85b910b5050e05d85a10b3216ec736814289df039c05d83170bc503fe3fc83bd01fd0f163d982430f610cbe3ee82430fe105e63f682430fb103fe3c488fb0486248a05dc179101202842898179065e02ec2a185190bc902ee073851912c2214449f82c9091a03fc07182c9033e16842cc891301fa02ec48d830f069a05fc17b82570c3103fe49f848d10a2166407185a505a636bc1a4834f061e060448d82a901761a3407f8cd112a10cbe1e1817982f20cbc2a184ee865f0cbc0508519078a20020bcc3cb02f113be27780a082f302840bc85878a861464293455f8d1a1eea0bcc1a30b32039c28985a50e421ebc76f830d01c620641578e8506920d3c18781811afe05e2289c0a10a32144c173c55f0fd2150c17341c7809a071a2afc0a10a320f2c289c685078723243d3432f865e1c221d8c5430efd0b9e4978243120904466f3821e8143039c05081450b32039c0508dad0222182417385430e2d0b9e2cc8dad049e150c3a6411181ce02840888145864216842cc84810b0d04462cc80e7014236b430485991b5a203a050c0e70b4216642d280a102220b4c1a4834f05fa0c3c18e819502fe060415482570d1a0b9c0a28605105217da0a2c14507621b5c123854310a90ec66cc8852828b0ec41e18ed901860f140a243c3848e0f3c49443b191fe038c1e7891d0c42258a173c2e70c0a0cbe2a1870a85cf0ec40bc832f0f5a0b9c3d243b18c261c82197c1790b6e0b24071832f08ae1144464852308ba1e8a197cd830f5233743b541798ede1ebc76f8e22822323c430480a10ffa05e43ff81110bda1c7c31585eb065e15143c9432f8c120db43ff877d01c6039c197876d1a7a0ec422b877d0ffa1174685879f01fe0f0c3a9432f8efa0c5c6f9879f07621174314411182f21ffc1b6811101c60cbc2d08599076239b42de432f82220c1c17e8609065e15143ba432f8b42166423d858682f30db4304825f065e1c7c6a88178865f0444186817985ce0ec2088c70f0e29035e3898715060a1da2050c0e70a26178c17e80a1061e0c7406b811102f21acc197854f056e163c3dc87ef102609642af85b10bb9163e1e785f682f305e42c78831122e0b9c488458f848e208c47288df05cf0b2429141798a260cbc15e854f0d16163c42a88350b6209642af84250c2a185c30f866d02f20b9a2c7c58f0a86247a2c7c0e301fa0af42c7468b848e1a2c36bc543105d1a2e123854301fa0af447680e30b1f096408c80bb084a163c6fb8614822318140888825122904460cf8111048e214c48e896301c60964310cee119b9044607e82b511d620b4485825901c6352c05d86210b223ae206bc5131d0a044406b87070df61bd437e870b0b6e0cbc2a782590abe17766a586210c3e185c345817b1c81035e0888e850bba1d8c38880d70ec117760888e850bba184e2a187228bbb150c0cb80fd1dae1dc2088c6050eca1c843b787af032e038c12c8edf19b902862f182fd01ce18241b680a10ea2204418b819f01fa0af436b875f01c604442ee8613084a096447348118ea20db430480a10bc60bf40cf85430dae1d323a8c36d014218242f182fd01ce203c18b875101fa0af436b87151dae1da2407c54304bd1b5e2a782bd1089178e07380850445028605085e28d4b1a9436b82430da51fe63f487a68e270c0418587128d0723bc34189268ea306840cb87148e2f1d3412189088d07090c47e42938eea1e4c122875084bf1fe43c04145859216e407181450a863b6c6c1895b08ae3b4a06bc5431d521d9a050c0d7049e2382042c0e70b32028412f8349063a203c41c85191022179438b859901ce097c0508349101e20e428c88110bca0c7410c8085059224a41498bf91dd6089c0fa8bde89df146427740859072028412f859901ce36b42d28daf0d061cfc0424839901e1664050825f01ce0d2418e8811125623fa414c3cf0a86204a412c24711c520461e5880f8b32028412f80e706920c744078519125a23242cc80e704be02841a4831d101e1464342c6851259203e2cc80a104be039c1a4831d118a224a3fac8390e091e6e06888da8e1f091438744cf8152236a141c0dd07e1097e05085a504be36bc14185190d06133c39f843f0fea3bac16182c907821fc2267c4cf0142169412f8daf050614641bc86830e7e1e6c3ffc7ff0efe0b2437f47ff85820b0c384479b887e3b92141c3b107960a0a2dfc32704390a0e1d8860901ce0db414183c90ef90a0e16483c90eae02a440840d781ae243212fc28304be14643f3879b0b7e1ddc2d08599034a090c41482fd0b051e6e12f85190fce039c05487730a32) (q (ReplayFast.packedGroup 6 0x15ae2c6856b031a15ba2b5c0f308e61634219859f0ad615be1c68cc48ad706241d7845488e710c4217818d0b4a0ee2079c489090e03cc239854512ad12160c6843681e7164407980770916121c3dc848506be15ac2b789510dda164a2b5c48b090e33141d98189084e344c4a844858f7216440798077090e1b8c242835b0d4233142b581890dda159c22a46e38dc6122c243847712a11ee62a384728f330ecc28c8799079a253a371c44d089e16846c24591891a121c239856f0f7104be0978d548adf03cc23b85671d3a1132239c0f3091a122c24385910b1a15bc49b8935127e0f742398ddc8adf122c243856f00ee03cc371858c8d43110407985a11035164624484870b22150c4ab4591891a121c350807701e61644371c4870f9e33141d9818906b6109c2b5844f08e21b8a3e7c0f30b2216843e783dd10351f3e28c848712920f343c8459387ce14822c8c48b090e15be4a1848b090e03cc246893700ee0f8c66283b3016a37021f1c48b090e1b9424689370912253437385a10a420f8c40d456b8766331421383710312061c22a44859d7a0eca0c3c56b0ade12d208ac519198903ce246848b090e16341c6893701e616341c6848d090e24f2079c07706ba16341c98487091a0e3436e87b3022a12142a1893f01e6151449a40f38ace0f740798187031610dc26984e50b26170c2d6458d8912121c2c684870912255c2c8854312b116462438489091a356449c458d92aa0f343ce417b8bfe3b2208ac115072e0e6c3e78489090e262c4ed80c30f3905d640b84e509a60ee208ac4870f9e12241c2880712ae0b242c8817502f6163408a47d98a32205a3e7c48d090e11dc1c68471126a1ee62a3893e8f6f003470a47b389a2154425a479f8b8614b23cdc0411abd1e4e023840f19751dfe0228cba80ef131403b4657826605ca32ac3751ca225ec2138978885b0ebc44d442982ba1e6a04fc40d132101de2168a0b00ee27ec1c18a0512ea027c2fa85fd0bf2330c3228ce70efe27fc214898b0caa0f3428685770f6d195624684870ca910a62468487085219563cf83d08853030c4ed409f941626e404f898b1d920f560ee8078813f282c4dc8965094e12942518485007a0a344ce846d140e027c501840901a635146908153029610a40448d70813f1224245853107ee027c32a83d488db057c666409f8912121c2bb83f708d901de21689b90cae10b43c98a03141626e403b89750f66027c4c547b78736281a3d9c02d0a62122424580c10f6617d42fe86470bb20f6c004809a8f673b24142827d03ba078c4f789e719e6274204fc28913ea057446d80d104fa279a03bca0b1372015403b873f131501de01f85310912122c01980770bea17f432385d907aa0f6c1fa8009018e339404f4793885a26e43c98a0480ef00fc03b8ec88f63022c012479f8a56276a3c9c4a31a46195e146899c8c6b1964236442d894e129425184b7093e12141c2837f0f3e18d44bd8a0f12ce2714730805500761e4c50b842d0cae0d9466c83f507fe269c6948a1d007e034c22580250162064c0ab8d448caf015425384a50c5e330c3bf8a13051a269c01f80d30722009231ac4a3093e122424387b112da25dc01d879312f2348c213896906f6100c66c80170c6a348432b84050f6625f23c9c48909161e4a3d8c48909161ec44de803b0f6e28343c9c3fb0a621e4c27d47b7851a267c2048dc68f6715dc23647b1893e376c21387b11382398c01d849f1bb6109c02a84fb0c7217fc39f898d1d920a340ee8d1f13451ec602a84b70912122c1fd853107aa173c31a8365004e01ca3cfc4b7093e12242458a11139625fc50f8ddb0076109c50d83fb0a620d943c9ccd307a91e26043808d19891dfe246848909ee0e1a03bc1dd00ed1db62e28348871713dc1c5476b8986265a3b4cca903b51d8e3b1828d04fa2cd23b2c2ef1b391d8e582827f172d085610a82368ec312a425084ea842b02bc10a45119a3a134c44d805f0a21094643082508ebf13540ec475383e634e23a8c56b1da918ee65f863b05c91d366708c40885b10b402e837a8e2f24ec341c0451b910fc625484b107e2005c1bc4245848a21b4398824310f10a4e34182928e2b390c27247138e260cb2088c1110749091638a824f048a1c9a38ac869048e1caa26bcd790476149426b471383f21c4626a84e48e1f12ac27247078956226a30fc61f1852100c596407580ea013c02a83b88e030dd41bd805919891bf62d085950a59158e27084e30ac51bee0f9832c8daf07b476446b38602215234cc95512be118c42745eb82be17aa212c5510d310af615e842487d715441f546938ab23a52345c4df1cf113a625e84e88d0b015473f466d8072374a26cc4d91c3d0bc604982f101b204c20ebc05303ad18a60c384508c430fec2018b0a8c3f10041ff8b248c3313dc27c8bf6859f21643de82cf10c5185e1ff83648c2b06e410e460d967a0fec5a141ef83de29920ebc4d903ad181626086928bef100c1fe8c5c8bdb17b451f83fb148517b620183fd155117ae021840d1a8917965dc83fd1609178e2f285e314f117962f1837f14f5178e1c18385184517766168c27070229f22dec7bb087d16ee53e8385184d0a0e29d82828b1f00dc51f454d986230aa173c2e70a99161e22088ab087d1536602860c8a27068416784ef8a9a) (ReplayFast.packedGroup 6 0x4e01184410025008e4018022823711fc20f402380461bbc1ad83c90de5008e3fc86cf0236008c34f85430d7e06ac18d8d610de21bac1e786a88047046c36780230612150c09286be82371b3c011830d0a461b62011c35d06be0abc35885430d761d7437586bf0b66068c186846901c634fc32f85650236071c0114125824a1ba4375845b07ad0d6e1de88010dc1049623a8124838f0c1469d412f8446087c187821680471b5409786e8803718040e340138046006c009807286b3130c65e402386b20d740118c87095a324427b84a509ca14a43f881dd15562eec0a4c02d097a264c0de402380460d6c1ac88091b6a203c259865102920e0453581c70c0217d43b5414989660d6c5f2835d19260d646da84c3101e202425284ad09ca14a40a484f713261daa259c4a50ea60d641ad8db509660e041428c6489670d641ad8db5050a2a52011c35b06b212cc147802304d236d4408827d151120461ad838109660a3c011826904fa313a407c02f0076297a404c35906b61772328ce7703be1942403c4c30379071e26681c68b07167c2c1480386b20d7423d839e90030d6c1ae87e88ffb15946cd46cf8a861b3a3fcc5430d751fce2e385cc8fe3129425684ea8fdf303c13e8b8e81fb096407e46d98a861baa34fc6d907961a7a3f6cc9d07f6323a3f4c519076504960928d908fbf0a245cd47dd9966363a3edc5c705b91f66144828b04f22bfa3e7c47b083d1ee66c78e350475140e28182ef042d1ec60448ec28f332c3413e8b388f0b0f5c397477d85423a82359c5950a7919064198641106a0c2c48f464185fe1aca1d5c64107551d7618d8d188e770ad4471470f90de091c39947058b8a278a376c0c315cd01560dc805506b600f43d846e7818604dc04e46a589621a9232dc65b0dce08fc11e877c8dcf1d5c12488f48dcb146c04246e38446022c10e46df8dbe1c9403686f68dbf01ac03487bc8dbb1564759428388920a0a352c2070cf517c613e8289051a2cca15ec1c9047503f607e85f105791a8628c83730771157e2af8cde800b12f40ef82270a560012040c227010119561ff8e4c8c3f270c19a8337051a09f44d28d9513d51836579837f15dd12462488d648b3712ac25184ea890b0fd403d861e889f06ac24243e582520f942274593998e03d22c8c97112d6079c4d6458d8b8e0d222b5c80307961c0a13bc31d0ed907860f081e314e907be0f78bd284e317dc306420f9aea02720fec4a9094213920e0c9d912e209c44b981e70096083c4d089e5141207044ea84f90ad626dc25e802d037a17d4660860103fa09640e142718b1a27640e0856b066a0ce413881f704ee219a138c9b7041e26844f2827113d909de0e0820f134227944ec856b066e0ce412c8864841f0704675820e84db02fc04d41c1936e2764136898904ee02fc4b9858d03820ce419a8de713fa28244b88ec90bea180466181c505ca27e41d48e6084ef09dc2c6c9d912e2077c4db41c193b225c419b83330b1a08fc11e81c10eb9163619c83351bce27f4504826d131213dc4ec8277048e26dc287c4bd13263b2213bc26d13120ce419a8de713fa28244db8ec9006639942fe426d936e143c13b89f2841f0cd44ec858d0b22164c1218339042212c419b820f003a09b44f2873b04b21ce22c9c3330b1a0cdc44f8335114a0ce410884b1041e007413685928b230ce42c68337111a0cd410884b1041e007413689e504b2223a2c6c9d9066a0cdc19c856b111e22342c68d950b2516362c689f3066e0ce44468335111e266c2c8859384b227922c8c5a3066a167419b833906663744500832506460ff42c0847f1129163619c8335111e0ccc44885a30b3a0bf41808583113915be00e800d01dd09de04c82768ad725c411389d48a8f06840d287048927151c24987868a8f16a42cd852c89d307d46d5448d8182175a245c0c907fa122629883d8869f06041a7412d944e09f451140f3825a03ca242c31b1ac111ce42783cd0e391156251870e87c712141dc43ad871a361a1c3c4d31bb503ce094802480ef16340798077091a122c2438387126e1b7436f83ad08aa0f8c239836b08e20f742aa818707a612d41c9844c88e7283c1c1897a87c703cc243848d070e0eb422a848b126e163403b8da919760dac022898f12f603043c243d387ce0f8a1d6c487091a0e1c245893701e6134c1d683d307c7154476643d3890e12341c386df0dba122c49b858d01e601dc1bc8187096a002c1d683d30726206a1e9c487091a24d465d8a1707f628121d6c37900161634079807707a60f7465d8655070a28121c3c3ad0b1a0f8c1f383dd06be03cc03b838708aa32ec1c680110a420eca22aca0506fe283a1c3c58d071a0f8c1b883ad0b1a0f9c1ee835f01e601dc246848908aa32ec0088027096a13c450989c5143e13a41c34455876e0f8c1b98371075a16341f4835f01e601dc2438a05070a25ec3ec8cc5030602c427284eb03ee38bc4ef86a5004a00f41d043e38b1a03cc1c6847307c6134c6ed845487c716341c6847300ee134c1f144738916121c3cc43e386f6002c02c8cbb07c633121d6c58d071a0eb222aca05070a25ea1d6c48b090e0eb42c680770dc611cc22a8189198a0f8c2a3894288e716342458487075a1b9437380770b4235340c343ad8b1a03cc239856b0b4a16841d68db10865))) (q (ReplayFast.packedGroup 6 0x2cfc266838b16910d4e03c804d03ea07dc6db83f51cc206bc6328bdf092e31c2026c2851cc236dc1a98415178236dc03c8353082a1754375852703ea07745bc8bc5009a13347378bcf0a56180c70b828104ea08945bf8bb10dc22e6a375c399178917566db8353081e105c20a807903ea0fd47308bcd17822f245e78b790362125e266838a86a736dc374840706a60a1458543539cc236dc1fa807903ba07d429386e90822101c1a98285161e2c1c57c8b09036213341c58b1087b305c424b85d486a70e641a98285160d0d4e1a98285161e2be45858b11157a06c402684cd0a6214ac25c857701860cc42e88e170cde19cc57d86470bb2025435383d88be714ac764849b99fa0cc21ecc49b09e20f64221839482e3030c01981710be5175606180830baa17ca374c28516191b861758de68c7b14ac19845f3806632fa293c07903ee36dc29384150b9f305c1428b8c8a4f2bf41428b208a030a1457e43bd877a257a24ec501072911ae23583cb0a4d114e0c3845286ab13dc1aa84b90a6233dc67a43f38d1a34441f9438b897213dc1aa84450a6217cc24e863d0b9e0e2a36cc5ad0b020cd419346d5851a1e62369cac9175604e4580412b8256049c0124075898a1b4402080748da3146469945f18e5a0f041e5887e84db00a4136427f8be209fc58142b986ea0ae4701465f8ffa197a367cd2b07410836106812b1ab6162a366c2eb0d191b2602d805703251b1e06e853b136516160a58192878b0f141fb83ff16b515a62b483130b091b1604981928cab08c448c449389261952335c4930cd5059e249816686b7124c1ad46c389261ec2360c4930ef9164e24985928a6f124c29b40898926022235fc4930ed11af62498e428d77124c6d145238926148a25ac49309691ae62498ca08d0f124c34346b78926332a35ac493198d16b624985ac8327124c0c946b18926052c66546af892619ac1bc46ad8a561a52353c0090006026a029c05303ea353a351ccfd19e9139e25584a309cd1a860f98df88d3b002c6c446978446087c10583268d2b07b40a44489852e36521c5c38b00121222340c7230e36116c38e4551918e116c45f44ef88ca1164467446b927e0f043d444678f1e11943d141a183420aea18fc243049221aa096c68b0c35040e2a8810308610046235812d0032004423382d900e613bc18f86810d2a0f2c35b468180d21a5a18fc1bb0042004418f44ef8022006403981bb00421ae435886a6825b1a040db81bb0dba1ab400c801100e6007c17e812d0d3a1a9c34a85130d4504b600f82fd025a01a435786b90d6a0694277412d803e06ec010801114721a84077815d018604b2340c01900220b4c34046b180d20c7e51c831f01dd1ab600c8011055e1a02355c28d16611aa62b38e7c8d2f007c2a186970d550d2e36e82d8863f007c18f831b06951a96563827d15ad1a860dd869a8d3f2e0c13e8c068d0301cc340469b949e09f45394697863a1a5a33dcb1f04fa2bf21a5c34b0da119ae02e8e3082cf12d40b34213812a1414109427f84fe2e52334c0b50049195617d8193045e351a2a8c42f0c361544134465195760e14648462b8c9a19ca312cbbb14be00bc5e78dd3178918562af86630d25004e0098d928b83004c35241878026061a2d9c0130f6503ce00980f28ac7004c2b145918026355a2a5c0131ad1148600985208a8f004c31241cd80260732291c0130cd1147e009851e896b004c6b844b3802634da256c0130cf5121e0098ce288ff004c65a4479802632da012c01300490f4e00984b4868314ac6e943318aee143217ac231043e039a171c27f170103c607883a08373128c0dc41e183be078215cc4ab07a502862b380a0854f00ec3b542a58076201a14ac96f0b21096605a86a0845b12fc32a41a98352151a115c4710ea108a6009822508fe35020dcc4ab106d065615b87ca827b0c3429140fd85720a52078c3a708f20e52056c12516e22e0c0f48a4e803f0a9c00f80718902162200fc615003e06ec0dc82a705ea11fc0db80ad0d8a1af43648119033a03f42d98bd505c608b411582590d8603c436382a500e21b0207ec1bb03720a9c17a84b281e3121c23f8331037606dc2e083410c56189c0be854b0cd502b623f801f045206ec0dc82a705ea1b1435e86c9023206742438697037606e415382f50d8a11fc19882431c8e1b1c15286c301fa1ab200fc1bb03720a9c17a847f0662007c00884ad0b8a0d3430a86970156065435686c50d7a1b240568119090e03c472382a50d8603f607e86cc81e31af41538021037200445f68ad5027a04dc5f88b1b08f603c2256c1bb03720a9c17a847f0c2a1b1c34b84ad04862fb22d9c47f037606dc0dc8bf31812089c5ec4467836e119c0fc454b8a961f32153c2a70c2a0d2e2a186cc854f185436842a5837606dc16982a7054a165c0c0834a80e300640db8011170a2f5403885a983c629da259c6c506061af223fc47f094f36cc0dc81b70b4216a42cc868f0672129c38a44af836e06e434744ad8d7a0bfc36244a581c6019c089447f8da60f2c34d4475976609f4623446b894e12bc275434f854e0a942cb834e88cf004400c807286bf13540fa8d2686bb109c6bc435b9b2e336c028804f0d0d0916230846b08ce25620f7c65b0489071e08485591d16186a092c1e103dd008e2b483171a59) (q (ReplayFast.packedGroup 6 0x7c40f44893814e0122446c0eb0a8d22262628db890eb12f424dc49b03791f661c684828f7b21d43de4465995a1f6423247d38ebe02b20f4cc1714fa07a45eb47c5877202d46a740ad815a07ac0928a4a8f8320641d043ad801a32ea15bc47107590ad615a87c5056e1f0215ac2c90569118e231879c85870b0c36f8a9485870b0c16282c70fa521fe13a8b8090eb0a141408bb08ddf1bbc5cf47d9850a2e123decba905123152232ccad18210ace16282c705651166122846508b109ee5ae8bbb04f63122310c5730f79179623d83a688ef18842f242fb9d362eea13fc7d904fd056623b83a0824f049c17d415182b205440c945538b4a154a422c28b15f9035606a88448aab31ec2bb8c78878b155420083c4876b087c1da822290c7213c19347eb851a2e32159c2b30fd50ad616282b510e91b063608bea8f7b38f419342c390c60b243de42c185860b0241ac21f04460c5c6f345e184260c3c6f345018b32350a224c44907d90b0e14385008227044c0d185e0858320d45c142bf857e0b0c16082c910f50ed6101832681d30ed41d9812103060634074467b909e09aa1e7c3cf0e810b8e171867a8fbb1f74090487995ea04dc5b546cf8952128436743cf91820f3c461486d984e0ffc61b470f90da1c3a120c879048209343ad48798f5a08fc484486d90da0904126875890db241c11f87aa8e1f1c3c444451f8a3e08ea434c10f0a8d006e5c48b71003618ba3fdc3f50ff50ae625582b88a47377c291485d897a0a42009cdb30025170625085c0895f12bc2b146c1806a38320dcc4b10371073625381cc895b129c2564691833a1a42106c0af041915a62e28568866f0cdc360454b8376152a167c8ad10ba09243a042cb85960b3a105c1270415219e647840116b921964328c908a0f0044283486597762f840028bfa8d9f12c43674861970e0a34592485b87420e5442cc471074d215e1448279173921561548e2b08fd214e10f8217109f087c175822282f310fc0bc87ba8b2338ac2c8484d98c2319c1c08a9690971f9c74f42f9973e30440f68a8a8417007c10582f8908b03640c943eb997e359c67a426384ca0fac133420b8416098c17b466788f210ca283c4b30a0d024e04982168aab155433383c4907b11e421380609073158c2d647c98f92394a410c66309a61a4c1ba45a98706316a248c4910b59156e410855b116907ae0928b8314a6079c5b941e1970a16a45ea4125824a07840f681eb14cd136626c85e2906f039c2964835851a2c82182c305114920861848307104120ce20183fd18ed20c61c18bb49053341454642cb905222cc16587d290530b3472d412d825a1b72413c45f11951fee1f78b668217042c0c942bf858a0afc16387fa83af146c0eb4825970e09f4605445988b221320e3c1c7087d208e36e843e90372abc1c18c8480eb01d40264819808e32ec20b83a2902f32441bf8c9685871f0c16187c49027293c1c28b86902329dc1c28c1c901f293c5c48381170d20265c2828d1645201e26682a88f6f1edc71045ed8bda0e142f6838316b20ff463f4801880a0e9a3e5c53514a506ae0d58e2e8e771f2c164873a8f971f2c3f145078a0e0f4a2f3c80103f115ae20e8b670ad5051e2f3814690072cdc3b183811471200626a86be8ffb384c234845b10951cb63968a988ff3325c1c18aba8fe3317c1c28a948aa7167c2a947d798c62a641c08c688f9b2eec1bf8bc08f970adc3eb45538a0e154a085c01502151ece66f8d788f630e4466241f183e20794535477d8afa1df23ccc05703b10a7e14f85ac820705bc08146d5880610045de455588060f12248c4910aaa0f4a33ec7990daa19f237fc7970a861e52233c46708b2116c3cb457183461bfa17dcd5305f615c41e9478f9a360e9223bce0308ee0e9a3bec57f0b591dae23d83a482b7056c0d645578806100464745538aae154c1e9410b803a042a3b4c7af0f4e04f4390475d8eba2a741bf8a9a8ebb0e0c1c28c748ea3337c21f472d870a318a38ecd7315151c6e536838517e902e604780b88e2b1a4c21f46f388220e8a1f4c3e90905148e04585231b011bc60268d8f0d0f07d403c452381161a1c0a9805b0a451bbe1468b3a84c7098c1e946eb8b1a13922eac0d100490b8e14682e289d3175427440f381e61142370c0a50746025410f42ab830e1132039c01108fe0aac03984cd8b2e1694296404d899a0a1c02640738dc2014403946e18556134427246d3971a09f460646038eaa08f43bd44cd9c6e13322eac857078222da274cec10e89133602680e1099a0e641cb828d09d22eac5c18ac90da62eb404e852b0a4f176c33a833089d30a345c180c31591133629384e9009a36dc73085d5099a0a345d244cd899a0a345b944cd899a06c414683f5175a2eac5d4838b080e2e9a293c04d1b6e104429345d5851a2e8a293c28d1751125e25e8172835f0f1c764404d809a149c03c81f703ba36dc0d784970baa105c1cb8b408bab2d1c20a8c6e892f125c5a08b0107322b042f98b48892f10545d48c6b07322bac2f98c70835f013403c81f71b6e06bc5808415175106be026852700f207dc0ee8db7098205c40d78497082a105c637449795820e745a341af809a01e40fb8db7035e0d4c5a2840f18d90d4e6e78407168506be03c81af009a07d40fb8db707ea39841a98dcf162a) (ReplayFast.packedGroup 6 0x13be6de8a1885630ac462b857718b1111e6f48216823b0474223447f882a01ea119c4ef104e2352047c08f04650bce0418dcc8247048c23f82f291d70ddc09048e7959228a40f68ad8913f033c44f48e584fa2a0a471c3971799124604c8222885f124421748e181ce004a46fc4d50159237602384151add233e2698d2309461392465c3a91c0d1a8e25e86a3054d211607382368d731a74027800b0a3e054c35c47bb8b8a170c12542638d1a1eec131480990120a2442248c98d921d7a2c1c5970b05231e37e8d2c8de70a2437948c580f20192360cc1b15b21b0460945ad8f9222b21fcc0331baa0fe2119c765046616b2148c9cf1ace0a4240ec03f1c89127e251849f145904ee0b6813b09f11c366c785108bbb039c71a85dc89f320741e5870c840313e410048bf843e1b8c1048326917707041ac826e91730cbc1d348b7859222ca45acc1306b22e0a459cc5f06b22ea2456cc131706306443cc3ff06b11ebe71b85ba8ecf12040b6473d87ea0d620d0c73d0e721d240d086f681fb1d9c3c087af01fa1c2a14fcd8f0a4a0a7a359c5970d65205609782d886370c6c111413b902a04ec43c481596a62bb409c8c7c8de720545d746a98de60e821aec42106ba107a24ec6a9093a16020b5c48102d522ae25e8d491d9116a638d82850b5209f41bf8c3e8897112c1cf48a9897e340a426c1b700be00923fbcdc112751dee2bb884c8b5316a454641a998a209f45e641a78352069a0cfc1a90fee067c3bd40df831a037c0ab46698cd21e9a452c26107a5153e39c87490a9e229437b47f78352069c3fb47798ef21dec22d8780914b1d14705874887c300741f086668207186c08142bd81ce0af475248818392363a36ac881146d15c636a8b04834f069c2b8489f829a03ba424cd070f3208da420c7430e8a116c3a5483d84fa30f2382cae504fa2b422e0c23f11ed169602180f48417007410582168217169461b4093842e024c047810a8b4b2ae405f8af48b3f1694424451f8316167a253cda10ddd049e253851e8043008409340978146025a189c3130e0913fe25385c0846713fc11945d583761752358c00b1079124e19a849287170fdc1c5459f82fe1ac222cc84108b2167a44cc28518a5225645a8e5d11b122363778e111875125644c88b88347068c24a488b913a1d2c12388d8884f1024213477194c20ffc52b45018a0220a2076c0ed01d600922d2c0c5018628c22c8c73b1d06091c74242b581ce08dc75241a383460ad2119c2331d7d09e613c8b80821f043c0e885a50b211bbe3778281850a0a041438b028ddf1bbc144828b16011c8e546864187f62a4a07fc88b05120a2c58640d78c820f3407f80d70ee20bfc39143f387e6106a445cb53051a2ec2440c28d149d215e29d80dd0a43055c2908cc490a32c4c1468b70909329fc0608ae087fb30cc1fe8b2c8463072c11844678396151a22fc46708bd16f620485bc906305540a686b89057003c747482982ae0ee240ac28d16951fc65c7835918511ec601281570f611fae3f58b2a8b930d142e447ed887a37823efc24110e2222c123873489af18242a180ba84bf150c39a40bb8176097a21eccfb08790dde26b80b3016e0dda1b9c373088110f621e8663093e3a323c8c27d150d1bd60a986f481d3379c074423587f62ada114c229046908c611885468ed31da4384445f88be1e423cec24d0fbd117e3d4845f0f391f7e415823f10290df6126823f120108ee1be823a8fb300bc01c8a328e0f03b444644ad829e1a22213c42707dd10f667d8663095a1c1c11a4437869610f21b9c43f08120dcc21b47bf8a761062334c4690f5d055e0588668829f055c0a781928e3300344e645398eea1e5c185871888ff365443985391b4d0ab623f82ac8f6b11e40988025086e01640c947858fda1ca61ff87288923165c248459f90a2117c42444918b3e1694248447590ae11d2396c72d04f21f7a396cc4504fa2ec2394c3f7191119ae33581930d5e02c401246c5811e1b12392c00f1cd51c6e38d883114ad1c6e1bf838514b114de1d387d907410aee0688536834b069415d468f870a28e22bdc56319fd07a60f486f6856315e42bd8c7283d337f439e4107820e20a2086c4f70d2901960fc810d00ca0ac4349843f03d1043638d80650b1a171c18781f90d1e043238dc1f90e351c76534822714dd1c6e03282c30d1f10fc34982b283d7030455f40658e3a0bf444080651a2a0e9c22b81eb03f21e12032c7f1087e1a4c22083f50e3a0bf439288810a52086405481eb03f21a3c43d82e70e5a1c6c27c87290f7e225403287b48e531cac39982bb0e5122560628a8c8f0b1e143954829816a243a38ec1f90dfa34b443d872d0e3a20a442fc28914a520a60628385105215e439a472583f207ac42f83cb0e49019601d806514a522062e38ccf03f207ac2f8487b98260e1453a486f89f21ed21f1c3a710b610141f147fb968e0a345d546f581d6052c3358024856b069c0ce86f485670acc15a47c3805e00ec529456b851a28ea20ec28504ea29421a7cc3d04fa2e820f4c2c30f860afc2c685c7061e043469c84c50fe61a2c49d410d8b360afc08681e909a213ac26282b50d260d3c707868d0ff615ac20e82c911011f0e2e58a9509d6134c76747bf8f86090c3df410d857e04340f482b483e321ec121886e83d3))))) (q (q (q (ReplayFast.packedGroup 6 0x4960288d96815f1b7c34d408f88b201c41fc83f709da34342ba81330632023c3dd82cb1706306c56c8033098204dc5f58d1b182a0bcc664408f89da34341658d0d09da0fe41fb831902c234bc71382a70b02023c0a681550266389c6978079058611840c682a91b9e049439b83a519f602bc24e412580f22e0c45682ff0249118603c82c30382162c6fd87370d8230641ff8c12811f05840aa8d1b011e1d940e080151a3e0b0c6fd83a488b3343416e442f85c60a5c16043fd965a0a345c743f989da0fe43dd8d0d106e092a1fccd0d05ba0b021fbc15d09dd0f765d5827d18850f6e433855707fe2daa1e3c74b00d21f5214ac7b30fd9017602e80170086052c0a98294870f00b40f181bc863f0c7c43b823f11e50dbe0f681bc86731b942964307860e13e20e9c3fd03a60fdc59443359d0e09f435541d388020ff2041c08303a50cce0418830860b020c3624301810610ba17fc08311910a7e041829e85cb020c2f340938106024a170c0830d610b5e04184ac829f020c0a742bb81061ed2153c08305750a56041866a81ab020c06a415181060542140c0830ef909be04186c8848b020c35741678106059a110c0830d85086e04185928113020c044421581061afa108c0830d79082e04186ba83cb020c24341c581061ada0e0c0830d69064e0418192817b02f41ee8628831f1ddc3b9418b88b2252c122894708d225120c2ce290f1d05ae0c684fc824f0854093408181020c9a0a3c467002504460718469061a1a4406181468103020c2e1883880df146409087c4800f2d5c581806f000e2d3c27b8687147a1ab45914007830a2d2c1cc800680df2c5c59181851696001c5ab8b03097a077c295806f147a00b40de85f919ce0e6467a8b4e80df06145a5811105022cea003cb03030a2d2c5ab8ac3000e28f4026807507522c8c11181dd03ea1bc47648b170bea3304661808105ca05aa003cb0316ae001c36b8b22800f17f42ec8b571a122c745818cf9000e12f401983c7169e03043538dcb0bf2339c2fd86770ba617d43238185169613140c5806f16a60e0c0cb8b4d09a634ac297818f001632ec1cb83f5080e2d545a8854906620d5c2db82850a39063e0c28b4b1b82370c2118b5106ae0f6c230839716a9062e58181ed164506160c283850d0e28f20c2c385147a38dc0c2837f169906161c28a3d162e2c8c59d81e516060a9c2fa8601030a2d5c1c3807909a61a4c0c78227163a0704375818b1cd2084c3518b4e8383138c2c8418f8e762cea0c5cb2316060e1451e8b57043a088c3718055031614145a7852b0d45062e00f83d3042e15b41054185962e08946c781c51cc22d320b5cb1d04262d3a0b2c5190c961fa209bc033097a0a42041c5ab0b3a14b430f8083031e169c26284e509a6161a088c1f700e9020e0418111026e168a088c1110106070419a833913ae274c6f389dd026e26a410889e1130613c425d833506660a544d683f911560c2c1824137826e09bc111413789220b5a088c16b022207ec0418971066a06140c5833906660b5c04c8165043613e409b8227111e224417f89f682d704440fd808304de086c4f0826f12e20cd40c2818b06720ccc113888f112227dc17f830109f205ac44e4111810607ec2eb826f044207044b8833506720a5436c8227111e04444d0898705c22612088c335067225c4113888f0666224425d803502220dbc4da830105211b660e089ad0222260a2ebc1fb010607040c2818b043a0b5c04c816509f20dbc09bc13713290dbe4b8833506720ccc11380811122223c66082ff0bea0a9c4da408381060dbc2d182d701320cd419c821f1bce0b5c2e8c0990741168e19c83331d4a16ac2ce852c86df020c4ca828d1359020e04189e10382020c4d684c3052a09bc4c18035037a17e4673833506720ccc08889d31bce27741fc8dbb1c9504462618035037a17e467387030bad020e13785a3066a167419c83330106115c2c0811106490d461fa881c810709bc6f18083130a09f44c0408383820a546f1826f06a225c40d8833506720ccc45486d902c20c8c193821f0aea379c3ba89af139226fc29984f71c9626ac04185d10ce60ea41b785d9137609b4730896a8eeb0d641fa8e1a8db3168c19a85ab0b3a169c19c83330db216044e38133064a0fe410f8de714291c0e1e68cee8deb02a475d456181822b8a29cc31d05b9144e3ca85390f1a1dd4289870287d723e443e823f0f0104de09b89d6832312e41f54019802a006208ec5610239023e0c8808e8d7309bc35c43e1897633d21adc00f07c1069e137835a833f069c0cf4585808602ac0a9826f0b091ac602186f480330064358470183ba1e72252c2c5094906ee0dd88568c97134c380425f84be1cca26dc109087d10c6219843109b60de22dec56f0ba9137e6c784df024112d60768440820f010c325826f02a6052c00880a301da1b2402186f50826057408f84b5082a16f4209826f02a6052c00880a301da1b240ae811f096a10fc08387868d331ff434c41d39a0e074c27081da8b7b01942de8d6305b1118e23484628a3f062428f44ef82be1622137c4ef0bd6209c0e0809904de0a5445d83fb06b122ee413809904de268413e89e889df235404c8827052a070402188bb07ea0fec27748d5904e070414a809907fe22ea14ac1dd00f20a52413cdcf0c3d) (ReplayFast.packedGroup 6 0x3140f5413988ae373c02784e3002215ec09c877f0732101c0bd818714860a3452e41878a6215dc29483310cde330c3238187051a09cc52d41879482232c23541399b9e013c09c817b8c7e292209cc529009e061c6e781dd066204e433a817b146504e6294804f030e04e46e78ca3080215dc25c8331052219cc2ec86591bb211bc1468a5b088629341098e02830f373c0ee8a2109720cc433a85ff022e288a0b6c4e109c605b400884570af608142a18186840b004422b857b02da138c27082050746084c235422183fa1a020c3c457002219a43d3872108b61e840c38e3c842b0e8c109c3910111081e028821f09d1081622b801107320aac0fe8681015221020fec4630f4611743d441d381521d2c3a1845b1d69073e2118de4839b2cbc1468b90835704e42608172834b2e2c05f8ace833f03242988e9706ad0226044816d880e1102044cccf0b86171c02784e309c2022410f80fd02da07cc16c80111046110421f86a906d209641c788a5004905b63e48d1481fb1d242a1874a8113333c2e185c70b5e1bf42668dcf009e138c27080891b1e220405b81211a2e0edc0df8753085634ac1cb853d04ae07ec3f38d15034a05b417e82eb033e03f43fd8779067e189c30e825b0a861dba0d2c2f1035a064a044c4e309c21bf426680510d521102028c2131a561414429853c809f13340fa81f709c6004466d804f007a01cc220843f03fa10241ef84b30c5a1f9c0b78334809f336c26684e3088210fc028808910020e842cc804f043e13340fa84e309c234ac28286b310a61c341f140899c0a1a1471c4051999e14b4026851510b5013e0fa81f70e2a07dc66d8089034a1cfc028804f0b0a1bba0d2c1f701121bbc0d0cdcf1171053e01f8d97066603ba044c2fd0112046e6d284e88113068404480ed034a0f2c45740ed8796234a044c3cb1141021e111821f028e22fc28186211c05008600e802101da020e0838440804300746e784e30ea613840088087065e110421f857b010603b41fa81dd015206b404480a5116a1b9401080f98d3a076a010c0a90086072c2a385d5023600842df4087803a138c3a984e100220cbc21f857b0106021c05481ad0fce022602181cf0212337c04485d4810f10fc0088223043e08143f3886319bd020e0d5858d1c5e0c3c0c1856f0d3a020c043821e810710a44218cdf010503b600e8441003a373c20983a6819f041c040c725194900760a7801d09c61d4c0fa8081019e2b7c3a486f707ea077445b40cf8102138c0fa8753003a206402381bf099a2b7c37b87490e8a03e439c81cf03a60e44760408189c61d4c00e8223043e02040d5830f0ade021e32a862c8103138c0fa8753003a02046bc8ee515be1ffa040c21f0446021c06780810fce3b92067c087035638bc1878181030615bc34e8425039a111a040c0111af2198c02f8519010e37843838207040616cc040408799aa1b3466f401d81da1a740438d7901da138c3a981f509c2007406781bb873224ea067cd810086004401281dd0a52033c0ed811b0106060c71787e718e22a545d486190291046e117821902360702067c0430022009406780cd1b0207240e985970aa6333c10c8221023716340d640d3956a0f84555401d803a03b446d40878086138c3a980870302060c10a80d301160234041861b19aa337c0dd882081a7010c008802501a610c4333811b022908560218011002a017c26686da810f010c271875309c2147c021801104de0854043808b01120424041421584de11e42ea80250326337c0698215016e10c2076c153029609bc00880a301da053e0fa88890b761b9400884cd127635e4331805f029e1e24021866701a600920a7c88903ea16ec49d83a10672198c2e385c3071a0ebc1d384570906053c0b0810904461f9c56f854e840b05340aa825d04de0c1410284db03b509760a6815504de12d20fec6850e7d07c625f861682fb07c412485c082f307b40f38af882cf34740bc415199d22172093c01d04ba085a092c29b054607e208dc5b3071e10c2058c011096501de03b867e812f01dc0be408f85b20b92038c4ed0902025c038811b011e004468685891a5e389c0938ea50581025e04b81510929025e2c48155029a0fdc047811b1c4e34bc0388185024a0b940fc84d502ce02c404b830507220eec084837a82cf023c08d80710b1234bc0c28d0d02a23a940ee81d3008e16b2092c011024a20ac0b34125812e049418241d38baa21520c2c155029a0ccc6d782e482a3023c008857a80e312040478071095e33fa038c4ed090201c418c81fd0f0e33ec6c78185098a1c4208dc11b02a20c847274163903e107a0a8c2a70236023c00885ef024f0a042bd411b8236049c3b3411b9a1a0aa4038832102a20af4038831905861a340a881631c4e0c8415481271a1a0bcc08d868d03a60f3a179c68d002201141cc8787016a1ec41d9868308360d9c16c843f04c20dc40fe83d28587049c171815100e20c841548d0d057b3a9405b849482a301c419082a9024e023c686815105b20a6415e82e28553170c04780110af6158c70442a7890234ba093c2a700e20c6424084ed07ee023c6868127074a346c713801103e615ec11b8ea50f5d049e2408d0d054e13b40388319011e389c00881f30af613140fe84551c1e049c75286d2854f373c24083f7074d)) (q (ReplayFast.packedGroup 6 0x11241ba85290f9a183440b80c30a1e13c40788b670a2501ce04483390b8e138c001877f0e2e336c71b81f5007a01cc42540d981120ce42e384cd09c61384001801103ba3b3406c877f01b60f4c27480a9014a029c0d686db07e209141c9844a81b3133476680d901b714ec33e40d9802214a41e984f109d2087c3678d2b009a32ec6518adf011e002c1c183791926061c3fc40c78022031a064c80d07961c22063cecd0cce0e44055cecd0866063408a409b835a02460988192811f28bc52f850f1575022600187ea810f0d645e28bcf0cda2c3203bc62506b2321c648810d155501460b2864b009a324c1c18ab4809f00443d8402f864e213c194401980320086001801d03f207742948c39171a29f43d7802d1112105c43a8c368033000c0fb85ce802b000c004c2230275000e027800900423964294800900a200bc294804f003200240108051115200543b883310cde19cc323863706ca33640018a3302d210fc0e78a5c805f00bc1988ce903e101460108009009e00541c28a6080430144004c019004200245b0828d177d002600c8021177e013c557802d18560774220843f07ea102421188a9191a06f429885f50bfa191c2ec8dbf06ae0a24626800918f610a41368af08043005400c804f03ba004403b857b1152021c0108441087e0fd42048423011214a4144808f155a31e46458be3070e17f43268dbf189610a41d3408f90ea00b44cc879108522a6a044c529177a295c5dc8577066214c41e3866f0ce6191c2ec83570012031c13684cf1595021e04480191152005402781dd0a520e7c1d3808f010e17e467380910432346c1758762812314342bb8ced18f1023e04484e309c2006400a839f1a5600442bd8077009e2ef452b85710aee03140b18796811300644548077002a013c0ee8529011219d42ff860f010e295c5be80c5011e094c1138b76811f006400a81dd009e22a429480890cea17fc0438b0509c61d4c1438ba0811333bc286857717f9021e0de8117005a28fa03bc019170e013c53c802d097a005461481dd0a52126a028c44107ea01160ee8358802b006422088a9080a104c1fa852900a201dc5828bb9177e14c4064801508460d5c3248ce7008a33d45db4045808a14a400c8051009e01dc52b80c503ba11042098b05080a2ee406483f50a62005421183570c9e183c12982250c92339c5df84e10dfa133445484e319de0e6c0478b7c802b011400c8051009e01dc52b80c509c2021c19c85c30dca1bf42668441080a138c1ba81651b8235e411d8015011203f203bc0510882104c00c804f00ee01f6016858e80ef013c00c844107ea104c2028045067201440ee88a9037a17d432380770bf2182c2e184570a52031412a8289050a0f5c1e14077947e067c554405188820fd40ee8359008a1bf42668441080a104c1fa804f09c613842948077070a28cc531803919b2374c31c8a5b0bb60e6c0284077888211f427080870856011419c85c70dca10142098019009e138c008851106ee02dc12c81ad00ed01461c28a63144621bc061809b149a01f4028408f812a0142043c0190882104c1fa804f03ba1c6c1ac8087051a2d62043c3831d31011600c804f0bc6110423d84e10032110402784e3008a021c21f40898736014410f408788fa10142158519199e171c12c8413002206b403b83af0d52021c4498e890ab62042043c0b70122062466785c7035a146437e80110f62037c05580870a0e0864404408784c2023a03bccc503260e6c1c7804907a61ec406c86b2808b138400c8441099a1014209804f1a3a198c032847d08e2005c00a800b002201dc274804505c501de0d68343101101161ba824505760bc4176821c8033138c00c8045073a10441d68088808b01dc022801900220e6408a8157018e059421184e30efe101c1fa80db1b9e013c043813916dd021e294808707fa04a45e38bcb09ee14c41ab84b90c56142a03bc215003305ec0b680db1b9e013c27184e1002200643bf83990af6101c15583990a52021c1fe80770252198c1c18bc280ef021c1fe80c50672171c0fc82af08d61e0c0c7855d07fa16d4195852902522f1c5e58b7b036215e41aa83d70996132403b87a682531a5427b828d16c9021e530828d148d006637e817b02da036c6e7804f09c613840ee83a30b3e06945308a7f146212f4372833902e613a42e385c3026604a468e83751136198c00580170032021a0d2c04f01b605ec1d186fd099a373c27184e1034a34741ba889b0a22198c00a8019040d069637e81a50dca04a61d184e90dc2087c6958e030a0a0814094840703d504a6220845106d204a40a3420589d2214c36541a5870630ba0c3c4f70d2a0644566416d81b6373c0b68b6f02f71044220416d81b611042088139851a2f4206dcdcf02da04e406d80c50399036e0b6813900d215dc271817b0efe101c22b83990dfa1134008857b01b602a43ea417b82f6100400884570af604e40b681a50aee061c2038069100907ae1f38438830f05b409c81a50aee115c1d1821302f600442bd8529030e143433786470916110c701821f078222f20d2c0c50ac1061e09c817b02da0a340d2417b827205b46e78187080e1a0c0bd4187827205b46e7852908820fd40c38399018a2ca45978b270aee12e427b84450a1219cc1e58634830f04e40b68dcf02f7) (q (ReplayFast.packedGroup 6 0x33ec05b83b711d6017c043804f05960b74763404f873611f40448cd506b6027c024804e8113042420981ad00920cdc0958492810f1cdc27480b719f6363c090807709d613141d38523010e0d74167408787ea0f1421d83da80ef137c2744073851209e202ec05d050a15aa02eca53050e28ca028c1791466077c51a4035800613144624031832e0b247574021863e180c397401d87de1a4c0b7401981a237ba00ac9250f16093c4a0400980f2000e01880150006002400e801900421f2401a81f700ba1794028405d8006002401880150032008400e87c9006a07dc03d807100a32b7c07e403583ba07e41a888b28043005400c8009004201c42e1807b0ade333c3b5847b09390086004801504460064010802f82c20e9a010c009002a088c00c80310006007434e802f1b2e07e416c86dd0fed00660188015001200444448417008e15ec00c86e50042088c10f8035028e080c0758326806b0054010821f0022002444484170af6138c023840f0062138401a81ad0d2e1a7470881c507a602e43598cce806b005401082230012087c27183151bce1f02010c0090006222400884170af6011c00a80fd0042165c56f882b1c6e365c37887bd030a03ba00ac0150063171c010c0090672006200ac01501520024010882b11b5008600a80a9014a00240218003003a00440fc84cd05b2384415640158012138c2708003002214a40ee81a700421b9400a8889006201dc04080710296057c2298233191e327c5e68ab906c602aa018c043002202340dd8d8100ba10b40a981e506f50056008852907ea005403b808d03760b846c0401580860e64266808709d100260448015006a0da419c85c70b861b9427184e1000600440ee8031011601440048adf10561e6c41440098062023c25e80030112077427084e30dca005419c85c30b8e00d404584cd06d20144043839700120bf41d4852900e62dac08b85fd0bf2191430583d101a60952039c031011e12f427184e10112077400186e5002a0ce42e180350b8e022c02886fd056e14a40fe817300e62b12047c4e309c202240ee80030dca005419c85c3006a00c42e3808b00a213341b48087072e2bdc5b68c9f018606aa028c4cd009a328c02884e9043e023c69582b90ff1023e1d187f908163b341ba4051809a2b7c1b484cd002214a425e81bd0bfa17e42ec8ce719ea142c27883d3011e02d41d180510816031a05ac529097a06f42fc8ce719de0e5c43a8c0307060ae464a408f956a291451783970cf22ae2045c369099a14a41cc8087009a022c1ba87f9097a014467a84f70cea05242ff81171489022e026839d07320da426686fd002214a406380bd07be0f4c28384f101161b6c28880b5011e03240628aba8193052451c86cd01fd02d664f81491571023e0e98220810f004404740318112005401a8369099a1b94001801100620e64043808f998a05941ad8156810f000c01a8031073a2f345e780890672170c2bb846a8063000c58680350112138c27085291cde2b44018808709d2013410f808f1a560ae4303408f95a22f3c0c88bc4810f000c5868ad1006202247378bcf006a0d8429483a90c762f1404785270cf100d604483390b8e00541fa84e309c2000c29481dd010e21641d083a708ae02d40648e6f15a22eec58681b3006a18e4318886f0bb6183c3218b7f0dce095470183a907a2034e3ff83d681930fd4008852906b22bbc28784f107a606e413d40878112005400181dd07ea14a4043839b084102d65e78359192102ae0a484f710ea3262043c077010e38dc5dd828518bd01ce01b8874802b022437284e3000614a40ee801500e61dfc0558cc5016a1cfc4548e7b0ca23b140de85f919ce034c67a8385190d02ae0ee800309c2022437284cd0672170c00a807309c61dfc06480d901561d02064c4e300e61dfc00a80890672170c26686e509c2000c0ee80c901560f2c46040ab8152029c055839b071a062c64783591799032627180730efe005404483390b86133437284e10006036c06480a7015603661cd80d881570044662839f02ca02ac1f48156819301cc00a80890672171c06440db80e6005404483390b8e02a4064c0d907360edc06440d989c601cc3bf800307b501ce00a80890672171c2e184e3000601cc56f836b19b607d41d083a71b1e0e341c78483107603261e58eb480e7022419c85c30dfe005404483390b8e170c37284e3000603241d08cc506d601ca064c1dd07220e341c7845f019203641b581f5074e363c241883b028215043a540c980c6032206cca2f14be2aec55c84bd0cae120a064c45f070a023c06c8c9f15ea2dac25e817301ca03242a0870a81b30e5c241865115de04cc24b408f91c62eea039c00301121b94266801500e6036465183a909c6138429481dd031a10b421980db09e2023c06f8ad1179e18ec5e240df82922bdc1ec8c9a81b735ec33e40d98772063421a4073802a022419c85c309c613840018165071a117c039893b072e38ea039c37b0016005c65d83ed16cd005606c801507de000c33e401581b602240ee80030dca138406c8375009a181c3fc84bd0a5201cc65181bd0bf2339c67a8051072e138c65d800d0a1613c41ca83390b8e170c37e86210029036e27080d906ea000c49d84e101b20dd40398089074e0e8419c85c70b86000c0ee8cdb1056) (ReplayFast.packedGroup 6 0x20e0548082823b08d45554025843a057410f4013804a072c009410f86661a22039c0731961002e005810e823700b41b7407d807601f208ac1dd009d043628d8848821309d41438afe820308841e6869881f700443c3838d01f60d9c1cf40fb871a0f94115852106d20e7a078c88507961cca04dce9114fd01be34e800d0b79009e19280710645006e143828516210036023802f008601bc0788605004e003c005809b03ba07cc00184550cf6003416c8437051e1b741fa8dc1104a0d941ac801a801b010c007806f0446026c00184550cf607cc0ee80c5008e00bc0788e91007e0034005831b025e12146c78d1d104a0d64407409b80de03140218223001a026c16e40f180de00bc02387ae80df03ec01f80f103f2010c007800d109e099433d81c900dd03ee017809081a7034c03240f1808600bc007859b0cf60242050c043001e003433d884f10a6139c4408d9481231a7c142887e80df12c4429402f807e010c037802f01f6011c006800b0446087c1d386cf1d22058404882d301370d1409785cd0659024610f82230122213c101809b0fee07cc36e409b825a1fda048c6cf074e0c9c10b81590afa15fc14f406f812203ec021800f00de166c33d406f81220cb40178cdf008e00fc0328d790122010c006876100de216c0784091807e00bc0fc81c901f6011c021800d018a214c66f8d7901fa10fc080402f8086011c01780fb013607cc050800d05b20c6c048807a8143031407d802f0086003440a409189fe363c42d402f801600fc04d81f909aa076c07d8043043e080c001802f04460244193833b008e22a411281dd004e0e9c3c38537082639ec328852b04a1024604d80fb0086050c048409b81f600fc021800b01360b6c3e982770566345412f409b85aa002c023803f065a1d7c032402f808e010c01780fb0086088a048c09100e201ea048c071001600fc0fc84d503b603ec0238043001e00343f38029028a087c11781590122028404d409180e206b46bb809082030a146da40ed81da222a078c07b0e3203c204cc101013228a454c81090432217c545410994da040404c8a29151a12ec2948cef0ce618dc3e58a8d0e460ffc2018a970bd6021a080c003009e29d204ccceb0132088c04c85d10202171c2e685e082030254282810110a601fa080c51b04061e7c19340fd887e0132076c54301d903ee02780ef8006393a076c0ed0e9103ae003828d14aa2dd40f381e081d3166426e40e58a3e384417b40df885e214206dc4171b7101662028d23095610ac6e1805905ad01d60998d44809b036c54a80df18be01d402681dd0006305c5d480a507320e5c6388aeb0be631ba06fc3610b96036474f40db8b960e0c63280d989a60232069c08f1a9d03261468086812f025c00b875f03ba13541af80c90197131404640c9810e03245298359151903261c2809d851a2e8204bc3f51d8e0fd4043800f197617dc06e83348117135404640298052022c15084d50302063406a82690946025a045c02903ea0a7426a808b0e9a0cd40668dfb0856123a045c29d005207d403f84d504fa022c61f842b0e99022e19a8381107a373c3a6407f91ca294a014c29d0052135402d81d905420cd2014c4d500f20364064805b03b20a84080828f1a9e0a740c680fb01a62e0c5298c3b1a022b2417a858b10d207ec0238bad017e00a45c98533195e26c41fa8ba1036618bc31c86330c22191c2ed8ce7013a32fc353826d036a01fc04583dd023a10340658ba6811704d433284f50115036606484d500b607641508101053a06340c0807901b2086c03d85a51706294c013804702662b241a78c3b017e386c1ee820f03e1036626a805b03b20a8414e83348193135406c805b03b20a8414e818d030230ec19a8e1b04360f74023834f07fe032206cc4d500b6076415081011a9e0a741fa869f066a013c06c883d082a1314023808f1a6621a206cc4c300761354698805b03b20a840808109053a30ec34f8d0111ca0dbc2fe83810c6e35e47268ae881a7013c34f40c989aa016c0ec8101053a169403d8d31026614d41ac863911ce176c68a809c818f05340aa8192807300ec3ec402b807200dc01540c58952128404640c18422023205ec2930a8a1822044c089169102e61bb8dec816b08cc2a888c0812f000c272404180220104415809681570484074409f87321314678809e814b131441f8d4d09c9027e36883b2812f131403a804d0006055c0ba408f800601e42e685c7057e2a54047838518bd023e2e680030b8e0afc03c8cf11dc9022e08c80970c460ba2044c28d1759021e0438b3d098a022c560877f010e2cf40448353168902260438b3d098a2d24044808d89ca000c275408981162b040438b3d098e135404481b11629022e0458a3b169202640438b3d00ea01345808b2103ba000c1d484bd01861bc42958ec902e61d1c1ec85fd02662d043228397071a20d41e887fd168d022e580808b097a2d22045cb2103da0304014836f070605c42fe85f90bb219143058ce7169214ac67c8dcb0a16143412a807f09e6066c1858b990ca60eac1e84087810e0e1451d408786c20f540434089873a0e645a3838b1681021e59e837f168a2cfc4f88b0104e20d6203bc27f199a11d2027c32d02361cdc12580770dfa133400880e709d613a42cd8079098a04843ee8d8b1b1e)))) (q (q (ReplayFast.packedGroup 6 0x28a4529805914ea00840278223043e08bc5298029051a021c06380990659016654681dd1d920d642fe86370e4633641168087152e013402c837f151d03760418ca4810b0214010407f883a01fa066c5e90a8611aa035c70b00d61f1a036c473079201b2061c3cd077e1e2a053c2870dd101f60878d9680db0f2c38f4067850a0a1c5824061801a03d2029c6e30161002e37784a7005e002c2ea402180420184028832c804301840298067047e091c053858d07960082033c04f00da03c403e833b0a86019a03ec06d01e207bc011807c80db014c11e806d0cb6030c0118780818701b4029823d076101b6030858d0659019e39a82770e55014e030806d00ce030c3ac80cd0b1a1d3c166858d0e9e008c3ad830905f22e7c02981df17b5030e03680c300ce018402880090159030e033806d00c2014c061817d019a01ac08a82c710bd0336030805100cd030e028858c80cf01b4033837d0ea9019e0308079018601b412687e100ce045438782d10b7207bc066824100e21c040718303022604ac47440c387921d5a036c86b07961c9a030c04f00c20374036844f00e2030c11e823f07620faa061c04f00da01c406e844f00c203cc124812102f901b606e802300c201b411f80c3105e150c41640c380c201b411f80c312161f8c0888902818701b40cc8061047e0bf4027814b061e150c3f288ed01c6046425285df0aca030c09f414b80c201b412481218a860faa079c75901e6150c3ad40f380460372036c0dd024201b4011870a80db0374030812101e60b14071807900da052c043804d08fe02620a5c2dd00460d14667865c824301842a18709058a15d43b440f381ba1c84011861281bb013c0f7831d024103362a1870e80fb150c43e887104861cd2030c07d0046018439a83cb110d01f602781ef063a01843ef407b8d8e03741144043810601ba015c3970fd1007e6e788b90056000c00f807b008600ac001801f1972033c0628dcf082601f431685a10a321b841cf83950d3a03ca03ec129005500e61c285548057373c2208413074e110400180791b9e019426a8043020e02a446d8e110d3a033440381d8802700e403e802a80230044009414980220ab20a3c011060103ce00880f2828b00444144135802211e2048c09108c900ee01d857707fe04d208aca55028a2a6c01d8aa7022a2a940f8863319ce18f453b4115828e045413e8a84822b2a9c51581490c7217fc7648a77044604520a4c14515362a9c1468007145606cc3ae8aa307f6109c5504147828a2a6c553839b153e00ec14680070086057c0a3834114ed051e1fd8aa319722a820a2c28d000e373c5514081810602020a1c2690145017e631805f182505061fa853482770a0c1d0413981a2213209ac15109f504c62cc85a1018102960528786825f20cc003412d9b9e30e2093c1270cf5048e6e7804c82030c44091408b898a022a07dc3b5065102c600685d48143020c46d409781f60402048c2c10852024204ac00d038900ae0158b04806700cc0d7405f8a5600c202dc37f0e46013402c8a8e806b1354065803500b6198c1db843d00be08641cd858880bf02c402d81c9006a10f433183b7012a14940f9827703ea06dc02f8049012e004a02fc0b103e600d402d8663076e149421e8095016e09dc0db84ed001a004c0d681c080b700d46bc80b103e6008c6f0805b062e337c346855904ee008c22a8e0f0582021414083c5083e0a4a02dc1f31af2378466f805f0cc6088c10e80c51bda152c05086ee806b02c40fa871b006a0c5c02d80b103e6157c0fa843f1275016e09680b103ea07cc26a81db002e016c097831704ca16a2097c93b0b063a2c2c440978fce025a096c0b1028a07240fa871b03e616a41428d95012e0992058c023065900d6144875c80471e7c01a8003016235ac2cd81d51a9e041400b80230ce209ac16e88068163000c02780350b8634e4262852d0006075c26c40358f3e00d42d085c31ce100d6001859b0f3e02c426288c7006a01e42dd8539009d00d63cf80030b3600d4058412b88ae15a206cc4c501b103ae0ae87b681d3087c15a40e587320eca053c88307961cc2030c54301e10146096821d044604ac0628ded0dfa0144041800d01c90146001812b00c21a2c03c880905ba171c66785f100a20a2c0754061800601843a9849f04fd018609682230256000c03087db05ba03a42964061825a0874111812b018a37b400180a70252171c1a6807905b606040c180610a9504b60978003009e04b44048dcf019e22e2096c003025904be71b8003009e1b7c53e412d9ac60b72095c7f30253000c16e411f8fea0f2c1e6880a821320ac0a740ef818e1a72018c8d1006213e40388e6680631f44084803108ba233423488d9023e159c2e28e48806300c407788b1033a04cc02788d70346198409482d3032a228a094c2fd0eda0c3446c40ef867a03ba018c03102ee04cc46b865f034500c609988d70346198411c803082130424458411f9186151446b410991ae3a4c077c33b01de047c27c845d119a042419d8ea4823f01c446c845b119a3a94084cd17092903be1eb8e5707ae01c418340a3866a0a140844083803e02a4077401f85ba0574041801f023e028c170411f82ba054c0af8083023e007c021850102ba358c3c341218e1e150c3ef40838106010c6b7815d0e59) (q (ReplayFast.packedGroup 6 0x30ea002c01d007e35bc1fa83d500c60d641428e370009007600d8e370ddd006e02081091c6e00cc45483d5050a021c08b85fd0c6e00dc0fa83d500c60a1400d873d0009006e03180a3050a006c00e800504e213ea018c03100b20f343aa403180620f2c01a405987960f2401a405583ba00ca026c7bd00021bba023c27f02de01f2021c04d0002021a00ac019001b003400f400f814e0132006c0c500ae010c00a800d098a011c33e826b04ce1a340078cbb08360e7423d847d044603ec036404781b20054006867d002a0034081884f0d060e741cc83f28087005400680730066015c169867d04ce0c3c07f40158082016400f8065001a1314020821f04460364021805b01820bbc00a404381b2007c0328223043e00340208317002b1b2c0558263087d0036045801f00e6015c01d8dcf098a1e4c06c80c5028e032c268813101b6011c02a8223043e010c44f800d0dc20522006c2d906860054006809280ab039400a40438446087c187820900a900ee7078043109d000600f80011b2e042435c822280130144004402d80d600b41e5803a8037006c044407f8a8614fc2a4407d88ee0a2409740799c6e17b2006c00d0a4a02dc6c781c104de151a03bc317061e000a032c39900c901ce0208059898a0162036c127043d00e667d8014805700e41e583cd005500e601c83c90f5101ae1e688468007000c26b4069800603b2032c0030149017e00180e880b7000c2e4405980061c4a02bc00308a901460018ea4809f000c37d404980060a4a022c0030c1100ee00187aa8073000c3d6403580061d5a018c003120100b6001895c8057000c4af402985a6099a008c20d0021008e00182231c9d007e0018e4e8033006443083850da9006671b82c0802b000c3c3400b800602f2000cdcf0002002c0118812801700046e78019102500066e780310002007c1d340019b9e00cc0ee80310016086400a800109a60574017839f0dc210b40148095068606b2014c1f902720a52000c71b005621e440d852b0c7a21d433780011bd600b41428cc1040207fc3c8802905be122438e402b80560e141bf8ab2802b3a44005c46d006208743718dcf002a031401a8203001600c42208589007100d622085890dc608740178ded006a00e604180430006025c03b4035888210242b9843f026a0d1c1a4839f02fe165c2ca839506e6175417b4015802a00ce001832c802b00c405480030b12005405d8031005e0b9c01986fb111900ce001836d01c207e415780430c1216c428e834b0df100560018589006208746e78203006607e46c78083006a005400180c3077900d6001858901ae00e408a4033843a00bc118822f038202a40d640318006013c01881a1020e03ac04080cf03f201c40af8d19112a3a9415881c9079a07a2015caad0706320a011c0911c6e002400c808308fe020c66680cf008620943f78073108609f401d8be8803300241428289004628943528ad915b623747488add15c20ffc01d835915aa078c00c8ad28047373c1448009097a008c76480330bfa1764015848d1b960e145f78133104a3074612806f1be900ae76485fd0c6e29e408a822d0135008e6e78289050a21ec6e783a708263a446f880730d42078200fce91044500265c881cd00122a041448109184100260e68009025a30aa004c00300c607341b0854d1872233c61a83fb1722000c022832c8007000c00480510b36135400f82db03b23a043cc801701de050a00fc02b00060024045807903a2008c027842f003e0a5c057401f8006007c0694023801200ac0e8851b0006022c2cd807900a2016410f8035040608bc024800d1c1e21a410581c100460d0c3a880d2809300ac004800300b2087c117820303a2146c045807900a20124434805701a6028c21f80d50c2a0e9c6d2815a80af000c004808b00f20a5c16e88030b8e016a015c003001206fc02880211a9e0754082805701de037a011c05901f5002601180090006019401580cb0a2e18b415f402b80ca03641b08059000614a400280ad009a373c65185f1070600ac6348ba310ea319a011c05f0b8e333c01180cc80bf000c16d82dd0d260afc07e405180b2000c1118051009e119202dcccf0cc500ae06c802a80b3000c03c8059004604a42e38ccf01990166048805900ca13540018021009e146c71f805f00b6043202fc0030042017c00187f3057d017e014805900ca000c010851b1c7e023c11280230a5234e425b805f091e1f5c0f6811b0bf2182c129806900d6071c3bd405f809e008421e805b8432080c005405980b2000c1b3808d013e237c2f840598d06016422085ba80b3000c0108441011d002e0058c3a80ab052416c40058052016402f8c6300b62e84004882b0f0e047c60986871b1e2f740028bf500da00f402a8085028901b66098c630dea01b429585e50dda1e9409e87ac80bf016c02f882b1c320274043405f9742016c111807d0191016e609804f0006017a02cc041005100ce25e8032805300a4546812300b900a654c836100fe016c54b8a530052016203fca5300fe0a2408a407f80ba294c02d8a97108600ec536405b80ba016c5298289022a10a403f405b80b60d8404c405b8c820d8402d805d081a04ec03f405b87362a44071836100b60172071c7c3068229d202cc3ff00b102665468a530052016605683588053) (ReplayFast.packedGroup 5 0xa201ac035014500de18b8002806b015c415826a8063028c415867a805f3574018402d844a01da005c2250015000e1128002805710f40184029845200c2012c7b90061008e6c7803080430894024401b844a37b200cc225008900160028e7a8027001438d4009800a2e82003c02d0a8600aa002c033000a0a141468042800b001c002827f00021cb2002c1dd001a004c00080090032001c002879106b20fd444b811c80330e140048013001a07cc0038001104a210c4324009802607740068001001200bc003800500321e441ac83f51b7a047200cc1dd001a004c00080190eea001c17d4019802607740068001001200bc45480071d361c140d48359017e1ca41fa807502e5004e0068007000a0046347876280131b4c003c00d00660044009800903e6001c068801b003200bc470401b81a20284111400785120a34003401180660024009800503f2072c0e486ef08ca129c0688053005e039c0084013802600840048019901200041448c1e8027006c1fa80130012006406880dd004500661fa8019008e0b4c005401b8026006c06880090142008a00dc1dd00120d6437940138026002468c8d8d00a21192009c03300120774377801308ca0344152802f0bfa03dc31b814080270a2444c40098036004c0048d9505d600e200dc0130012365417580250036040416c4025802600244538873000a166c17281550026002443984ab000a03e40fc40098066004c0008005003601c40b08009071222040e481f9053200a40638e010166177411b4009800a004c00d815d13320584038813303ba000401282d3115206f42fd8677005200240288e0110da1fc41ac807f17de04dc56e40298002034401d87bf00c10096009801b02aa05840ae814d00e20014092800101a207e46d782a1004a00a4188868d19ae10643c280b502161d02014c01302c2057403881330002380402887c910da1b02012c0b1060a009200dc01300de007a009c01f00aa006c009830f003b00cc02b80288027006c00c8005006e224c10c801306b20fd4005807b087a01e2009c0050026006c45481bd0bea180400c801d009e00d402582d9051e070c6cf822709321ab45ff4037807e00dc00d803303ba0164169816f0081016601b801b007e006401981dd03e6017c366804196ce0d6201fc01b004f0064019804f00ae00fc02b80c5009e00cc02f82eb004e099c135806d1102005c0b3403780362184454801d023617d430081ed0066013c0628057006a012c01b803f85a6099c175830f06262114034403780be0bac0138267051e01b411281c2806b0a3458c401d800a3a6200dc28501910016002801b1c6e))) (q (ReplayFast.packedGroup 2 0x1a001c019000615142c4847b0041005e26980c500ae1a341358267003602e400b829b004605ac012400b801a00440138013043200ac016801d0d1a002c3e78002804f0034013822280130034014805d070a019c00440298dde00a418e800680531a1c37780570062086401e8029058200dc01a40299056) (q (ReplayFast.packedGroup 1 0x402b804d00761cb2002c0030002042400680048007000c007800d03ee0012001c00d001207dc0f9801500260044013800b043a005c01780030626) (ReplayFast.packedGroup 0 0x7c01980050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20370 : (runProg 6 (evenMask 217) (s20370,get4 s20370 0) p20370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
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
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h22 h26 h36 h40 h44 h58 h72 h76 h82 h88 h90 h100 h102 h112 h116 h118 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u104 := (R u40 Z2030 40)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20370 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5035 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1048 u22 22),Z6546,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u58 Z2155 58),(R Z7456 u44 44),(R u58 Z2155 58),(R u58 Z2155 58)⟩,Z3498⟩,⟨⟨(R u1 Z200 1),(R Z5296 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u58 (R u26 Z1301 26) 58),(R (R Z6804 u88 88) u118 118),(R u58 (R u26 Z1301 26) 58),(R u58 (R u26 Z1301 26) 58)⟩,⟨(R u102 Z2394 102),(R Z7736 u44 44),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3861⟩,⟨⟨(R u79 Z550 79),(R Z5503 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1504,(R Z7041 u82 82),Z1504,Z1504⟩,(R u113 Z2743 113),(R (R Z4743 u72 72) u76 76)⟩,⟨⟨(R u79 Z743 79),(R Z6034 u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1822 36),(R (R Z7202 u82 82) u88 88),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z3224 u118 118) u122 122),(R Z4858 u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5087 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1126 u88 88) u118 118),Z6713,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R Z2188 u122 122),(R (R Z7520 u88 88) u118 118),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3593⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5348 u22 22) u112 112),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1381,Z6833,Z1381,Z1381⟩,(R u113 Z2526 113),(R Z4018 u72 72)⟩,⟨⟨(R u79 Z646 79),(R Z5728 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1546,(R Z7083 u88 88),Z1546,Z1546⟩,(R u127 Z2849 127),(R (R Z4766 u72 72) u124 124)⟩,⟨⟨(R u15 Z764 15),Z6146,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z7228 u82 82),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R u127 Z3254 127),(R (R Z4896 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5173,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1189,Z6740,Z1189,Z1189⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R Z7573 u44 44),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124)⟩,Z3686⟩,⟨⟨(R u40 Z366 40),(R (R Z5399 u22 22) u112 112),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u26 Z1406 26),Z6889,(R u26 Z1406 26),(R u26 Z1406 26)⟩,(R u58 (R u49 Z2550 49) 58),(R Z4190 u22 22)⟩,⟨⟨Z693,Z5836,Z693,Z693⟩,⟨Z1630,Z7110,Z1630,Z1630⟩,(R u58 Z2977 58),(R (R Z4792 u22 22) u72 72)⟩,⟨⟨Z922,(R Z6211 u82 82),Z922,Z922⟩,⟨(R u40 (R u36 Z2037 36) 40),(R (R Z7260 u44 44) u82 82),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,(R u63 Z3274 63),(R Z4924 u76 76)⟩⟩,⟨⟨⟨Z139,(R Z5205 u22 22),Z139,Z139⟩,⟨Z1277,(R Z6760 u82 82),Z1277,Z1277⟩,⟨Z2355,Z7648,Z2355,Z2355⟩,Z3760⟩,⟨⟨Z459,Z5440,Z459,Z459⟩,⟨Z1452,(R Z6955 u88 88),Z1452,Z1452⟩,(R u116 Z2680 116),Z4648⟩,⟨⟨Z716,(R (R Z5871 u112 112) u124 124),Z716,Z716⟩,⟨Z1712,(R Z7135 u118 118),Z1712,Z1712⟩,(R u63 Z3140 63),(R (R Z4834 u72 72) u112 112)⟩,⟨⟨Z972,(R (R Z6394 u88 88) u118 118),Z972,Z972⟩,⟨Z2113,(R Z7357 u44 44),Z2113,Z2113⟩,Z3434,(R Z4963 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5050 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1057,(R Z6562 u118 118),Z1057,Z1057⟩,⟨Z2166,(R Z7490 u88 88),Z2166,Z2166⟩,Z3546⟩,⟨⟨(R u65 Z225 65),(R Z5310 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u58 (R u26 Z1306 26) 58),(R Z6813 u44 44),(R u58 (R u26 Z1306 26) 58),(R u58 (R u26 Z1306 26) 58)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7754 u44 44),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3875⟩,⟨⟨(R u79 Z557 79),Z5507,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1513 26),(R Z7045 u82 82),(R u26 Z1513 26),(R u26 Z1513 26)⟩,(R Z2774 u38 38),(R (R (R Z4749 u72 72) u76 76) u124 124)⟩,⟨⟨(R u79 Z748 79),Z6062,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1894 u38 38),(R (R Z7206 u82 82) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R Z3228 u118 118) u122 122),(R (R Z4881 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5098 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1132,Z6719,Z1132,Z1132⟩,⟨Z2219,(R Z7527 u88 88),Z2219,Z2219⟩,Z3616⟩,⟨⟨(R u102 Z293 102),(R Z5360 u22 22),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1390,Z6842,Z1390,Z1390⟩,(R u113 Z2530 113),(R (R Z4044 u72 72) u124 124)⟩,⟨⟨(R u79 Z657 79),Z5740,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1552 u90 90),(R Z7089 u88 88),(R Z1552 u90 90),(R Z1552 u90 90)⟩,Z2859,(R Z4771 u72 72)⟩,⟨⟨(R u15 Z768 15),(R Z6170 u82 82),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1977,(R (R Z7233 u44 44) u82 82),Z1977,Z1977⟩,(R u127 Z3260 127),(R (R Z4900 u72 72) u112 112)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z5183 u112 112),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1199,(R Z6746 u118 118),Z1199,Z1199⟩,⟨Z2326,(R Z7592 u44 44),Z2326,Z2326⟩,Z3701⟩,⟨⟨(R u1 Z415 1),(R (R Z5404 u22 22) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1410 26),(R Z6905 u82 82),(R u26 Z1410 26),(R u26 Z1410 26)⟩,(R u49 Z2607 49),(R (R Z4298 u22 22) u112 112)⟩,⟨⟨Z697,(R Z5847 u112 112),Z697,Z697⟩,⟨(R Z1654 u88 88),(R Z7116 u118 118),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u58 Z2986 58),(R (R (R Z4797 u22 22) u72 72) u124 124)⟩,⟨⟨Z948,(R (R Z6226 u82 82) u118 118),Z948,Z948⟩,⟨(R u40 (R u36 Z2047 36) 40),(R (R Z7278 u44 44) u82 82),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,(R (R Z3316 u112 112) u124 124),(R (R Z4941 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z5211,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1285 u90 90),Z6769,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2364,(R Z7658 u118 118),Z2364,Z2364⟩,Z3765⟩,⟨⟨(R u26 Z478 26),Z5451,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1471,Z6973,Z1471,Z1471⟩,(R u116 (R Z2696 u100 100) 116),(R Z4704 u124 124)⟩,⟨⟨Z720,Z5959,Z720,Z720⟩,⟨(R u102 Z1756 102),Z7159,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u127 Z3154 127),(R Z4838 u72 72)⟩,⟨⟨Z978,Z6426,Z978,Z978⟩,⟨Z2122,(R Z7398 u88 88),Z2122,Z2122⟩,Z3454,(R Z4988 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5054 u76 76) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1071,(R Z6595 u118 118),Z1071,Z1071⟩,⟨Z2173,(R Z7501 u88 88),Z2173,Z2173⟩,Z3553⟩,⟨⟨(R u65 Z233 65),(R Z5316 u22 22),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1343,Z6821,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7761 u44 44) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3883⟩,⟨⟨(R Z588 u44 44),(R Z5647 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1529,(R (R Z7051 u82 82) u118 118),Z1529,Z1529⟩,(R (R Z2779 u22 22) u38 38),(R Z4755 u72 72)⟩,⟨⟨(R u79 Z754 79),(R Z6102 u82 82),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1901 102),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u63 Z3242 63),(R (R Z4885 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5124,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1168,Z6727,Z1168,Z1168⟩,⟨Z2237,(R (R Z7537 u88 88) u118 118),Z2237,Z2237⟩,Z3633⟩,⟨⟨(R u79 Z341 79),(R Z5370 u22 22),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1395 26),(R Z6851 u44 44),(R u26 Z1395 26),(R u26 Z1395 26)⟩,(R u113 Z2534 113),(R Z4080 u76 76)⟩,⟨⟨Z669,(R Z5750 u124 124),Z669,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7095,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u58 (R u49 Z2920 49) 58),(R Z4781 u72 72)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6185 u82 82),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2022,(R (R Z7243 u44 44) u82 82),Z2022,Z2022⟩,(R u63 Z3265 63),(R Z4906 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5189 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1204 u22 22),(R Z6751 u82 82),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2344,(R Z7623 u44 44),Z2344,Z2344⟩,Z3716⟩,⟨⟨(R u65 Z440 65),(R (R Z5412 u22 22) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,(R (R Z6912 u44 44) u82 82),Z1414,Z1414⟩,(R u116 (R u113 Z2622 113) 116),(R Z4310 u22 22)⟩,⟨⟨Z705,(R Z5859 u112 112),Z705,Z705⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7122,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3056 127),(R Z4806 u72 72)⟩,⟨⟨Z960,Z6255,Z960,Z960⟩,⟨(R u40 (R Z2054 u38 38) 40),(R (R Z7288 u82 82) u118 118),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,Z3326,(R (R Z4949 u22 22) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z5221,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u26 Z1290 26),(R Z6788 u44 44),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u102 Z2379 102),(R (R Z7680 u44 44) u118 118),(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3813⟩,⟨⟨(R Z507 u76 76),Z5458,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1490,(R Z6999 u118 118),Z1490,Z1490⟩,Z2700,(R Z4724 u124 124)⟩,⟨⟨(R u15 Z726 15),Z5982,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1808,(R (R Z7174 u82 82) u88 88),Z1808,Z1808⟩,(R u127 Z3165 127),(R Z4848 u72 72)⟩,⟨⟨Z987,(R Z6474 u44 44),Z987,Z987⟩,⟨Z2134,(R Z7407 u88 88),Z2134,Z2134⟩,Z3463,(R Z5004 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5080 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1110,Z6658,Z1110,Z1110⟩,⟨(R Z2183 u122 122),(R Z7508 u88 88),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3578⟩,⟨⟨Z247,(R Z5324 u22 22),Z247,Z247⟩,⟨Z1370,(R Z6827 u118 118),Z1370,Z1370⟩,⟨(R u49 Z2514 49),(R Z7808 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R (R Z3988 u22 22) u72 72)⟩,⟨⟨(R u15 Z621 15),Z5660,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1536,Z7058,Z1536,Z1536⟩,(R u127 Z2840 127),(R Z4761 u72 72)⟩,⟨⟨(R u15 Z760 15),Z6122,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1957 102),(R Z7218 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z3250 127),(R (R Z4890 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5143,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1179 u88 88),Z6735,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z7559 u44 44) u88 88) u118 118),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3641⟩,⟨⟨(R Z349 u72 72),(R Z5394 u22 22),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1400,(R Z6874 u44 44),Z1400,Z1400⟩,(R u58 (R u49 Z2546 49) 58),(R (R Z4114 u76 76) u124 124)⟩,⟨⟨Z689,(R Z5828 u112 112),Z689,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7102 u44 44),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2956 113),(R (R Z4786 u22 22) u72 72)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6195 u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2028 u104 104),(R Z7251 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3270 63),(R Z4918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5197 u22 22),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1236 26),(R Z6755 u82 82),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2349,(R Z7641 u118 118),Z2349,Z2349⟩,Z3747⟩,⟨⟨(R u65 Z449 65),(R Z5416 u22 22),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z6947 u88 88),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,(R u113 Z2633 113),(R Z4540 u112 112)⟩,⟨⟨Z711,(R Z5865 u112 112),Z711,Z711⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7128,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z3063 127),(R (R Z4811 u72 72) u124 124)⟩,⟨⟨Z967,(R Z6362 u88 88),Z967,Z967⟩,⟨Z2108,Z7321,Z2108,Z2108⟩,Z3378,(R Z4954 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z5265,(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u58 (R u26 Z1295 26) 58),(R Z6796 u88 88),(R u58 (R u26 Z1295 26) 58),(R u58 (R u26 Z1295 26) 58)⟩,⟨(R u102 Z2383 102),Z7693,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3847⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5463,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1497,(R Z7037 u82 82),Z1497,Z1497⟩,(R u49 Z2707 49),(R (R Z4736 u72 72) u76 76)⟩,⟨⟨(R u15 Z734 15),Z6007,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1814 u100 100),(R (R Z7183 u44 44) u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u58 Z3195 58),(R Z4854 u72 72)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),Z6534,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2143,(R Z7429 u44 44),Z2143,Z2143⟩,Z3491,(R Z5009 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5038 u76 76) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1051,Z6547,Z1051,Z1051⟩,⟨(R u58 Z2156 58),(R Z7479 u44 44),(R u58 Z2156 58),(R u58 Z2156 58)⟩,Z3501⟩,⟨⟨(R u1 Z201 1),(R Z5307 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1302 26),Z6806,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2397 u112 112),Z7737,(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3863⟩,⟨⟨(R u79 Z551 79),(R (R Z5504 u112 112) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1506 26),(R Z7042 u82 82),(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u113 Z2744 113),(R (R Z4744 u72 72) u76 76)⟩,⟨⟨(R u79 Z744 79),(R Z6046 u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R (R Z7203 u82 82) u88 88),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,(R (R Z3225 u118 118) u122 122),(R Z4878 u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5089,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R Z6714 u82 82),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2189,(R Z7522 u88 88),Z2189,Z2189⟩,Z3595⟩,⟨⟨(R u102 Z282 102),(R Z5349 u22 22),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1382,(R Z6834 u44 44),Z1382,Z1382⟩,(R u113 Z2527 113),(R Z4026 u72 72)⟩,⟨⟨(R u79 Z647 79),(R Z5730 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1547 u90 90),(R Z7084 u88 88),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u127 Z2850 127),(R Z4767 u72 72)⟩,⟨⟨(R u15 Z765 15),Z6147,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z7229 u82 82),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,(R u127 Z3256 127),(R Z4897 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5174 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1190,Z6742,Z1190,Z1190⟩,⟨Z2295,Z7574,Z2295,Z2295⟩,Z3690⟩,⟨⟨(R u40 Z369 40),(R Z5400 u22 22),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R u26 Z1407 26),Z6890,(R u26 Z1407 26),(R u26 Z1407 26)⟩,(R u49 Z2551 49),(R Z4262 u22 22)⟩,⟨⟨Z694,(R Z5839 u112 112),Z694,Z694⟩,⟨Z1644,Z7112,Z1644,Z1644⟩,(R u58 (R u26 Z2978 26) 58),(R (R Z4794 u22 22) u72 72)⟩,⟨⟨Z938,(R (R Z6214 u44 44) u82 82),Z938,Z938⟩,⟨(R u40 Z2038 40),(R Z7261 u82 82),(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R u127 Z3292 127),(R Z4926 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z5206 u22 22) u124 124),Z141,Z141⟩,⟨Z1280,(R (R Z6762 u82 82) u118 118),Z1280,Z1280⟩,⟨Z2358,(R Z7650 u118 118),Z2358,Z2358⟩,Z3762⟩,⟨⟨(R u26 Z471 26),(R Z5441 u124 124),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1465,(R (R Z6957 u88 88) u118 118),Z1465,Z1465⟩,(R u116 Z2686 116),(R Z4658 u112 112)⟩,⟨⟨Z717,(R Z5872 u124 124),Z717,Z717⟩,⟨(R u36 Z1727 36),(R Z7140 u44 44),(R u36 Z1727 36),(R u36 Z1727 36)⟩,(R u127 Z3151 127),(R Z4835 u72 72)⟩,⟨⟨Z973,Z6402,Z973,Z973⟩,⟨Z2115,Z7358,Z2115,Z2115⟩,Z3437,(R (R Z4964 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5051 u76 76) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1058,(R Z6563 u118 118),Z1058,Z1058⟩,⟨Z2167,(R Z7491 u88 88),Z2167,Z2167⟩,Z3547⟩,⟨⟨(R u65 Z226 65),Z5311,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u58 (R u26 Z1307 26) 58),Z6818,(R u58 (R u26 Z1307 26) 58),(R u58 (R u26 Z1307 26) 58)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7755,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3880⟩,⟨⟨(R Z562 u76 76),(R Z5508 u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1516,(R Z7047 u82 82),Z1516,Z1516⟩,(R (R Z2776 u22 22) u38 38),(R (R Z4750 u72 72) u76 76)⟩,⟨⟨(R u79 Z749 79),Z6063,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1896 u38 38),(R (R Z7209 u82 82) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R (R Z3229 u118 118) u122 122),(R Z4882 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5099,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1141,Z6720,Z1141,Z1141⟩,⟨Z2224,(R (R Z7529 u88 88) u118 118),Z2224,Z2224⟩,Z3618⟩,⟨⟨(R Z294 u72 72),(R Z5365 u22 22),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1392,(R Z6843 u44 44),Z1392,Z1392⟩,(R u113 Z2531 113),(R Z4046 u72 72)⟩,⟨⟨(R u79 Z658 79),(R Z5747 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7090 u44 44) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u40 Z2875 40),(R Z4773 u72 72)⟩,⟨⟨(R u79 Z787 79),(R Z6174 u82 82),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2003,(R Z7234 u82 82),Z2003,Z2003⟩,(R u127 Z3261 127),(R (R Z4901 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5184,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1200,(R Z6748 u82 82),Z1200,Z1200⟩,⟨Z2328,Z7593,Z2328,Z2328⟩,Z3703⟩,⟨⟨(R u1 Z426 1),(R (R Z5408 u22 22) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1411,(R Z6907 u82 82),Z1411,Z1411⟩,(R u49 Z2609 49),(R (R Z4300 u22 22) u112 112)⟩,⟨⟨Z702,(R Z5849 u112 112),Z702,Z702⟩,⟨Z1655,Z7118,Z1655,Z1655⟩,Z3018,(R (R Z4798 u22 22) u72 72)⟩,⟨⟨Z949,(R (R Z6227 u82 82) u118 118),Z949,Z949⟩,⟨(R u40 (R u36 Z2048 36) 40),(R Z7279 u82 82),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,Z3318,(R (R Z4944 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5218 u112 112),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1286 u90 90),(R Z6774 u44 44),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2367,(R Z7662 u44 44),Z2367,Z2367⟩,Z3769⟩,⟨⟨Z492,(R Z5452 u124 124),Z492,Z492⟩,⟨Z1478,(R Z6977 u44 44),Z1478,Z1478⟩,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R Z4716 u112 112) u124 124)⟩,⟨⟨Z721,(R Z5962 u82 82),Z721,Z721⟩,⟨(R Z1762 u100 100),(R Z7163 u44 44),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u127 Z3162 127),(R (R Z4845 u72 72) u112 112)⟩,⟨⟨Z981,(R Z6430 u44 44),Z981,Z981⟩,⟨Z2125,(R Z7399 u88 88),Z2125,Z2125⟩,Z3456,(R (R Z4989 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5055 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1072,(R Z6611 u44 44),Z1072,Z1072⟩,⟨Z2175,(R Z7502 u88 88),Z2175,Z2175⟩,Z3572⟩,⟨⟨(R u65 Z237 65),(R Z5319 u22 22),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1364,Z6823,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7771 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3886⟩,⟨⟨(R Z589 u44 44),(R Z5649 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1530,(R Z7054 u88 88),Z1530,Z1530⟩,Z2806,(R Z4756 u72 72)⟩,⟨⟨(R u79 Z757 79),Z6106,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1905 102),(R Z7215 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u63 Z3247 63),(R Z4886 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5127,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1171,(R Z6731 u82 82),Z1171,Z1171⟩,⟨Z2238,(R Z7553 u88 88),Z2238,Z2238⟩,Z3635⟩,⟨⟨(R u79 Z343 79),(R (R Z5371 u22 22) u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1396 26),Z6852,(R u26 Z1396 26),(R u26 Z1396 26)⟩,(R u113 Z2537 113),(R Z4090 u76 76)⟩,⟨⟨Z671,Z5751,Z671,Z671⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7096,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u58 (R u49 Z2921 49) 58),(R (R Z4782 u72 72) u124 124)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6186 u82 82),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2024 u104 104),(R Z7244 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3267 63),(R Z4910 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5190 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1205 u22 22),(R Z6752 u82 82),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2345,Z7633,Z2345,Z2345⟩,Z3739⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5413 u22 22) u112 112) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1425,(R Z6918 u88 88),Z1425,Z1425⟩,(R u116 (R u113 Z2623 113) 116),(R Z4354 u112 112)⟩,⟨⟨Z708,Z5861,Z708,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7123 u44 44),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3057 127),(R Z4807 u72 72)⟩,⟨⟨Z964,(R Z6294 u88 88),Z964,Z964⟩,⟨Z2083,(R Z7308 u88 88),Z2083,Z2083⟩,Z3357,(R (R (R Z4950 u22 22) u76 76) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z5236,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u26 Z1291 26),(R Z6793 u88 88),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2380,(R Z7683 u118 118),Z2380,Z2380⟩,Z3816⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5460 u112 112),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1494,(R Z7004 u44 44),Z1494,Z1494⟩,(R u49 Z2701 49),Z4728⟩,⟨⟨(R u15 Z727 15),Z5990,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1809,(R Z7176 u82 82),Z1809,Z1809⟩,(R u127 Z3166 127),(R Z4851 u72 72)⟩,⟨⟨(R u116 Z1005 116),Z6494,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2135,Z7412,Z2135,Z2135⟩,Z3465,(R Z5005 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5081 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z6667 u118 118),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z2185 u122 122),(R (R Z7510 u88 88) u118 118),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3579⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5325 u22 22) u124 124),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1371,Z6829,Z1371,Z1371⟩,⟨(R u49 Z2518 49),(R (R Z7810 u44 44) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R Z3990 u72 72)⟩,⟨⟨(R u15 Z622 15),(R Z5704 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1540,(R Z7068 u88 88),Z1540,Z1540⟩,(R u127 Z2841 127),(R Z4763 u72 72)⟩,⟨⟨(R u15 Z761 15),Z6130,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1959 102),(R (R Z7222 u44 44) u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u127 Z3251 127),(R Z4891 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5144 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1180 u88 88),Z6736,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z7567,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3661⟩,⟨⟨Z356,(R (R Z5395 u22 22) u124 124),Z356,Z356⟩,⟨Z1401,(R (R Z6876 u44 44) u118 118),Z1401,Z1401⟩,(R u49 Z2547 49),(R (R Z4116 u76 76) u124 124)⟩,⟨⟨Z690,(R Z5832 u112 112),Z690,Z690⟩,⟨Z1606,Z7107,Z1606,Z1606⟩,(R u113 Z2958 113),(R (R Z4787 u22 22) u72 72)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6198 u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2029,(R (R Z7252 u44 44) u82 82),Z2029,Z2029⟩,(R u63 Z3271 63),(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5200 u22 22),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1261,(R Z6756 u82 82),Z1261,Z1261⟩,⟨Z2351,Z7643,Z2351,Z2351⟩,Z3756⟩,⟨⟨(R u65 Z450 65),(R (R Z5417 u22 22) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z6948 u88 88),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,(R u113 Z2634 113),(R Z4548 u124 124)⟩,⟨⟨Z713,Z5867,Z713,Z713⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7131,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z3096 u44 44) u52 52),(R Z4812 u72 72)⟩,⟨⟨Z969,(R Z6363 u88 88),Z969,Z969⟩,⟨Z2109,Z7332,Z2109,Z2109⟩,Z3380,(R Z4955 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R Z5266 u124 124),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u26 Z1296 26),(R Z6797 u88 88),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u102 Z2391 102),(R Z7695 u118 118),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3854⟩,⟨⟨Z512,(R Z5486 u124 124),Z512,Z512⟩,⟨Z1499,(R Z7038 u82 82),Z1499,Z1499⟩,(R u49 Z2719 49),(R (R Z4738 u72 72) u76 76)⟩,⟨⟨(R u15 Z737 15),(R Z6011 u44 44),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1815 u100 100),(R Z7184 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u58 Z3196 58),(R (R Z4855 u72 72) u112 112)⟩,⟨⟨Z1023,Z6535,Z1023,Z1023⟩,⟨(R u58 Z2144 58),(R Z7448 u44 44),(R u58 Z2144 58),(R u58 Z2144 58)⟩,Z3493,(R (R Z5010 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5041 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1052,(R Z6551 u44 44),Z1052,Z1052⟩,⟨Z2163,(R (R Z7481 u44 44) u118 118),Z2163,Z2163⟩,Z3517⟩,⟨⟨(R u1 Z213 1),(R (R Z5308 u112 112) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u58 (R u26 Z1303 26) 58),Z6807,(R u58 (R u26 Z1303 26) 58),(R u58 (R u26 Z1303 26) 58)⟩,⟨Z2401,(R Z7739 u118 118),Z2401,Z2401⟩,Z3866⟩,⟨⟨(R u79 Z555 79),(R Z5505 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,(R Z7043 u82 82),Z1510,Z1510⟩,(R u113 Z2745 113),(R (R (R Z4747 u72 72) u76 76) u112 112)⟩,⟨⟨(R u79 Z745 79),Z6050,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R (R Z7204 u82 82) u88 88),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,(R Z3226 u122 122),(R (R Z4879 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5091,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,(R Z6717 u88 88),Z1129,Z1129⟩,⟨(R Z2214 u44 44),(R Z7523 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3613⟩,⟨⟨(R u102 Z283 102),(R Z5352 u22 22),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1388,Z6835,Z1388,Z1388⟩,(R u113 Z2528 113),(R (R Z4034 u72 72) u112 112)⟩,⟨⟨(R u79 Z648 79),Z5731,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1548 u90 90),(R Z7085 u88 88),(R Z1548 u90 90),(R Z1548 u90 90)⟩,(R u127 Z2852 127),(R (R Z4768 u22 22) u72 72)⟩,⟨⟨(R u15 Z766 15),(R Z6150 u44 44),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z7230 u82 82),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R u127 Z3257 127),(R (R Z4898 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5177,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1191,(R Z6743 u44 44),Z1191,Z1191⟩,⟨Z2300,(R Z7583 u44 44),Z2300,Z2300⟩,Z3694⟩,⟨⟨(R u40 Z372 40),(R (R Z5401 u22 22) u124 124),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u26 Z1408 26),(R Z6896 u44 44),(R u26 Z1408 26),(R u26 Z1408 26)⟩,(R u116 (R u113 Z2570 113) 116),(R Z4266 u22 22)⟩,⟨⟨Z695,(R Z5843 u112 112),Z695,Z695⟩,⟨Z1645,(R Z7113 u44 44),Z1645,Z1645⟩,(R u58 (R u26 Z2981 26) 58),(R (R (R Z4795 u22 22) u72 72) u112 112)⟩,⟨⟨Z940,(R (R Z6215 u44 44) u82 82),Z940,Z940⟩,⟨(R u40 Z2039 40),(R (R Z7267 u44 44) u82 82),(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R u127 Z3294 127),(R (R Z4935 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z5209,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R Z1282 u90 90),(R Z6765 u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2360,(R Z7655 u44 44),Z2360,Z2360⟩,Z3763⟩,⟨⟨Z472,Z5442,Z472,Z472⟩,⟨Z1469,(R Z6966 u44 44),Z1469,Z1469⟩,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R Z4678 u112 112)⟩,⟨⟨Z718,Z5915,Z718,Z718⟩,⟨(R Z1737 u38 38),Z7148,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u127 Z3152 127),(R (R Z4836 u72 72) u124 124)⟩,⟨⟨Z975,Z6410,Z975,Z975⟩,⟨Z2116,(R Z7365 u44 44),Z2116,Z2116⟩,Z3451,(R Z4965 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1063,Z6579,Z1063,Z1063⟩,⟨Z2169,(R (R Z7496 u44 44) u88 88),Z2169,Z2169⟩,Z3550⟩,⟨⟨(R u65 Z227 65),(R Z5314 u22 22),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u58 (R u26 Z1308 26) 58),Z6819,(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7757 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3881⟩,⟨⟨Z579,Z5605,Z579,Z579⟩,⟨(R u26 Z1519 26),(R (R Z7048 u44 44) u82 82),(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R (R Z2777 u22 22) u38 38),(R (R Z4752 u22 22) u72 72)⟩,⟨⟨(R u79 Z751 79),Z6079,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1899 102),(R (R (R Z7210 u44 44) u82 82) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u63 Z3235 63),(R Z4883 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5100 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1142,Z6721,Z1142,Z1142⟩,⟨Z2230,(R (R Z7534 u44 44) u88 88),Z2230,Z2230⟩,Z3620⟩,⟨⟨(R u15 Z308 15),(R Z5366 u22 22),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1393,Z6844,Z1393,Z1393⟩,(R u113 Z2532 113),(R (R Z4058 u22 22) u76 76)⟩,⟨⟨(R u79 Z659 79),(R (R Z5748 u112 112) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7091 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R (R (R Z2909 u88 88) u104 104) u118 118),(R Z4776 u72 72)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R (R Z6178 u82 82) u88 88),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨Z2015,(R (R Z7236 u82 82) u118 118),Z2015,Z2015⟩,(R u127 Z3263 127),(R Z4902 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5186,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1201,(R Z6749 u82 82),Z1201,Z1201⟩,⟨Z2342,(R Z7595 u118 118),Z2342,Z2342⟩,Z3704⟩,⟨⟨(R u65 Z434 65),(R Z5409 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,(R Z6908 u82 82),Z1412,Z1412⟩,(R u49 Z2610 49),(R (R Z4306 u22 22) u124 124)⟩,⟨⟨Z703,(R Z5853 u112 112),Z703,Z703⟩,⟨(R Z1656 u88 88),Z7119,(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u63 Z3024 63),(R Z4800 u72 72)⟩,⟨⟨Z950,Z6242,Z950,Z950⟩,⟨(R u40 (R u36 Z2049 36) 40),(R (R Z7283 u44 44) u82 82),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,Z3322,(R (R Z4945 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5219,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1287,Z6781,Z1287,Z1287⟩,⟨(R Z2369 u38 38),(R Z7673 u44 44),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3771⟩,⟨⟨Z503,Z5453,Z503,Z503⟩,⟨Z1479,(R Z6987 u44 44),Z1479,Z1479⟩,(R (R u116 (R Z2698 u100 100) 116) u124 124),(R Z4718 u112 112)⟩,⟨⟨Z722,(R Z5963 u82 82),Z722,Z722⟩,⟨(R u36 Z1770 36),(R (R Z7165 u44 44) u118 118),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u127 Z3163 127),(R Z4846 u72 72)⟩,⟨⟨Z982,Z6454,Z982,Z982⟩,⟨Z2131,(R Z7400 u88 88),Z2131,Z2131⟩,Z3458,(R Z4991 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5070,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1074,Z6614,Z1074,Z1074⟩,⟨Z2177,(R Z7504 u88 88),Z2177,Z2177⟩,Z3574⟩,⟨⟨(R u65 Z239 65),(R Z5320 u22 22),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1366,(R Z6824 u44 44),Z1366,Z1366⟩,⟨(R Z2477 u44 44),(R Z7787 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R (R Z3974 u72 72) u76 76)⟩,⟨⟨(R Z590 u44 44),(R Z5650 u124 124),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1534,Z7056,Z1534,Z1534⟩,(R u127 Z2834 127),(R Z4757 u72 72)⟩,⟨⟨Z758,(R Z6114 u88 88),Z758,Z758⟩,⟨Z1923,(R Z7216 u82 82),Z1923,Z1923⟩,(R u127 Z3248 127),(R (R Z4887 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5135,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1176 u88 88),Z6732,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2240,(R (R Z7555 u88 88) u118 118),Z2240,Z2240⟩,Z3637⟩,⟨⟨(R u79 Z344 79),(R Z5372 u22 22),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1397 26),(R Z6858 u44 44),(R u26 Z1397 26),(R u26 Z1397 26)⟩,(R u113 Z2540 113),(R Z4098 u76 76)⟩,⟨⟨Z686,(R Z5819 u112 112),Z686,Z686⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7097,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u49 Z2932 49),(R Z4783 u72 72)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6190 u82 82),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2025 u104 104),(R Z7248 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u63 Z3268 63),(R Z4916 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5191,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1208 u22 22),(R Z6753 u82 82),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2347,(R Z7638 u44 44),Z2347,Z2347⟩,Z3745⟩,⟨⟨(R u65 Z446 65),(R (R Z5414 u22 22) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6932 u88 88),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,(R u116 (R u113 Z2624 113) 116),(R Z4508 u124 124)⟩,⟨⟨Z709,(R Z5863 u112 112),Z709,Z709⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7124,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3061 127),(R (R Z4809 u72 72) u112 112)⟩,⟨⟨Z965,Z6310,Z965,Z965⟩,⟨Z2104,(R Z7309 u88 88),Z2104,Z2104⟩,Z3372,(R (R Z4951 u22 22) u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z5245 u124 124),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u58 (R u26 Z1292 26) 58),(R Z6794 u88 88),(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,⟨Z2381,Z7688,Z2381,Z2381⟩,Z3817⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5461,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1495,(R Z7027 u44 44),Z1495,Z1495⟩,(R u49 Z2705 49),(R (R Z4733 u72 72) u76 76)⟩,⟨⟨(R u15 Z730 15),Z5991,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1812 u100 100),(R Z7177 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z3177,(R Z4852 u72 72)⟩,⟨⟨(R u116 Z1006 116),Z6495,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2136,Z7424,Z2136,Z2136⟩,Z3488,(R Z5007 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5084 u22 22) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z6675 u44 44),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R Z2186 u122 122),(R Z7512 u88 88),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3589⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z5326 u22 22),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1375,Z6830,Z1375,Z1375⟩,⟨(R u49 Z2524 49),(R Z7833 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z4006 u72 72)⟩,⟨⟨(R u15 Z634 15),(R Z5705 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1541,Z7071,Z1541,Z1541⟩,(R u127 Z2846 127),(R (R Z4764 u72 72) u112 112)⟩,⟨⟨(R u15 Z762 15),Z6131,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1968 102),(R Z7223 u82 82),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u127 Z3252 127),(R (R Z4894 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5145,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1187,Z6737,Z1187,Z1187⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),Z7568,(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,Z3665⟩,⟨⟨Z359,(R Z5396 u22 22),Z359,Z359⟩,⟨Z1404,(R Z6884 u82 82),Z1404,Z1404⟩,(R u49 Z2548 49),(R Z4126 u22 22)⟩,⟨⟨Z691,(R (R Z5833 u112 112) u124 124),Z691,Z691⟩,⟨Z1617,Z7108,Z1617,Z1617⟩,(R Z2961 u122 122),(R (R Z4788 u22 22) u72 72)⟩,⟨⟨(R Z887 u22 22),(R Z6199 u82 82),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z7253 u82 82),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,(R u63 Z3272 63),(R (R Z4921 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5201 u22 22),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1273,(R Z6758 u82 82),Z1273,Z1273⟩,⟨Z2352,Z7646,Z2352,Z2352⟩,Z3758⟩,⟨⟨(R u65 Z452 65),Z5432,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z6949 u88 88),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,(R u113 Z2635 113),(R Z4634 u112 112)⟩,⟨⟨Z714,(R (R Z5869 u112 112) u124 124),Z714,Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7132 u44 44),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z3127 63),(R Z4827 u72 72)⟩,⟨⟨Z970,(R Z6370 u88 88),Z970,Z970⟩,⟨Z2110,Z7333,Z2110,Z2110⟩,Z3432,(R Z4958 u76 76)⟩⟩,⟨⟨⟨Z194,Z5267,Z194,Z194⟩,⟨(R u58 (R u26 Z1297 26) 58),(R (R Z6801 u44 44) u88 88),(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,⟨(R u102 Z2392 102),(R Z7723 u44 44),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3858⟩,⟨⟨(R u15 Z518 15),Z5491,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1500,(R (R Z7039 u82 82) u88 88),Z1500,Z1500⟩,(R u113 Z2738 113),(R (R Z4739 u72 72) u76 76)⟩,⟨⟨(R u15 Z741 15),Z6015,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,(R Z7192 u82 82),Z1817,Z1817⟩,Z3213,(R Z4856 u72 72)⟩,⟨⟨(R Z1045 u22 22),Z6538,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u58 Z2146 58),Z7449,(R u58 Z2146 58),(R u58 Z2146 58)⟩,Z3495,(R Z5011 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5047 u76 76) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1053,Z6555,Z1053,Z1053⟩,⟨Z2164,(R Z7489 u88 88),Z2164,Z2164⟩,Z3545⟩,⟨⟨(R u65 Z221 65),(R Z5309 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u58 (R u26 Z1304 26) 58),Z6808,(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7743 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3868⟩,⟨⟨(R u79 Z556 79),(R Z5506 u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1512 26),(R Z7044 u82 82),(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R Z2750 u118 118),(R (R Z4748 u72 72) u76 76)⟩,⟨⟨(R u79 Z747 79),Z6058,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1892 u38 38),(R (R Z7205 u82 82) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R Z3227 u118 118),(R Z4880 u72 72)⟩⟩,⟨⟨⟨Z35,Z5094,Z35,Z35⟩,⟨Z1130,Z6718,Z1130,Z1130⟩,⟨Z2217,(R (R Z7526 u44 44) u88 88),Z2217,Z2217⟩,Z3614⟩,⟨⟨(R u102 Z292 102),(R (R Z5359 u22 22) u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1389,(R Z6837 u118 118),Z1389,Z1389⟩,(R u113 Z2529 113),(R (R Z4042 u72 72) u124 124)⟩,⟨⟨(R u79 Z656 79),Z5735,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1549 u90 90),(R Z7087 u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,Z2855,(R Z4769 u72 72)⟩,⟨⟨(R u15 Z767 15),(R Z6151 u44 44),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z7232 u82 82),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,(R u127 Z3259 127),(R (R (R Z4899 u72 72) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5180,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1192,Z6744,Z1192,Z1192⟩,⟨Z2319,Z7584,Z2319,Z2319⟩,Z3697⟩,⟨⟨Z406,(R Z5402 u22 22),Z406,Z406⟩,⟨(R u26 Z1409 26),(R (R Z6903 u82 82) u88 88),(R u26 Z1409 26),(R u26 Z1409 26)⟩,Z2594,(R Z4270 u22 22)⟩,⟨⟨Z696,Z5846,Z696,Z696⟩,⟨(R Z1653 u88 88),Z7114,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u58 (R u26 Z2984 26) 58),(R (R Z4796 u22 22) u72 72)⟩,⟨⟨Z941,(R Z6218 u82 82),Z941,Z941⟩,⟨(R u40 Z2040 40),(R Z7268 u82 82),(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u127 Z3299 127),(R Z4936 u76 76)⟩⟩,⟨⟨⟨Z158,Z5210,Z158,Z158⟩,⟨(R Z1283 u90 90),Z6767,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2361,Z7656,Z2361,Z2361⟩,Z3764⟩,⟨⟨(R u26 Z475 26),Z5443,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1470,Z6972,Z1470,Z1470⟩,(R (R u116 Z2695 116) u124 124),(R Z4680 u112 112)⟩,⟨⟨Z719,(R Z5935 u44 44),Z719,Z719⟩,⟨(R u102 Z1755 102),(R Z7158 u44 44),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u127 Z3153 127),(R Z4837 u72 72)⟩,⟨⟨Z976,Z6411,Z976,Z976⟩,⟨Z2121,(R (R Z7390 u44 44) u118 118),Z2121,Z2121⟩,Z3452,(R Z4980 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5053 u76 76) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1070,(R Z6583 u44 44),Z1070,Z1070⟩,⟨Z2171,(R Z7497 u88 88),Z2171,Z2171⟩,Z3551⟩,⟨⟨(R u65 Z232 65),(R Z5315 u22 22),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,Z6820,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7759 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3882⟩,⟨⟨Z586,(R Z5606 u124 124),Z586,Z586⟩,⟨Z1528,(R Z7049 u82 82),Z1528,Z1528⟩,(R (R Z2778 u22 22) u38 38),(R Z4753 u72 72)⟩,⟨⟨(R u79 Z752 79),(R Z6083 u44 44),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1900 102),(R (R Z7211 u82 82) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u63 Z3239 63),(R Z4884 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5101,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,(R Z6726 u44 44),Z1167,Z1167⟩,⟨Z2236,(R Z7535 u88 88),Z2236,Z2236⟩,Z3632⟩,⟨⟨(R u79 Z340 79),(R (R Z5369 u22 22) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1394,(R Z6846 u118 118),Z1394,Z1394⟩,(R u113 Z2533 113),(R Z4078 u76 76)⟩,⟨⟨(R u79 Z660 79),(R Z5749 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7093 u88 88) u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2912,(R (R Z4780 u72 72) u112 112)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6182 u82 82),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2016,(R Z7238 u82 82),Z2016,Z2016⟩,Z3264,(R (R Z4903 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5187 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1202,(R (R Z6750 u82 82) u88 88),Z1202,Z1202⟩,⟨Z2343,(R Z7600 u44 44),Z2343,Z2343⟩,Z3706⟩,⟨⟨(R u65 Z437 65),(R Z5411 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1413,(R Z6911 u82 82),Z1413,Z1413⟩,(R u116 (R u113 Z2621 113) 116),(R (R Z4308 u22 22) u124 124)⟩,⟨⟨Z704,(R Z5857 u112 112),Z704,Z704⟩,⟨(R Z1657 u88 88),Z7120,(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u63 Z3025 63),(R Z4802 u72 72)⟩,⟨⟨Z951,Z6246,Z951,Z951⟩,⟨(R u40 Z2050 40),(R (R (R Z7285 u44 44) u82 82) u118 118),(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z3324,(R (R (R Z4948 u22 22) u76 76) u112 112)⟩⟩,⟨⟨⟨Z162,(R Z5220 u124 124),Z162,Z162⟩,⟨(R u26 Z1289 26),Z6783,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2373 u38 38),(R Z7678 u44 44),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3810⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5457,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1482,(R Z6996 u44 44),Z1482,Z1482⟩,(R (R u116 (R Z2699 u100 100) 116) u124 124),(R Z4720 u112 112)⟩,⟨⟨Z723,(R Z5974 u88 88),Z723,Z723⟩,⟨(R u36 Z1771 36),(R Z7168 u118 118),(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R u127 Z3164 127),(R (R Z4847 u72 72) u124 124)⟩,⟨⟨Z984,Z6455,Z984,Z984⟩,⟨Z2133,(R Z7401 u88 88),Z2133,Z2133⟩,Z3460,(R Z4999 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5077 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1075,(R Z6655 u44 44),Z1075,Z1075⟩,⟨Z2180,(R (R Z7507 u44 44) u88 88),Z2180,Z2180⟩,Z3575⟩,⟨⟨Z244,(R (R Z5323 u22 22) u112 112),Z244,Z244⟩,⟨Z1369,Z6825,Z1369,Z1369⟩,⟨(R u49 Z2510 49),(R (R Z7789 u44 44) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R (R Z3986 u22 22) u72 72)⟩,⟨⟨(R Z591 u44 44),Z5651,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1535,Z7057,Z1535,Z1535⟩,(R u127 Z2837 127),(R Z4760 u72 72)⟩,⟨⟨(R u15 Z759 15),Z6118,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1955 102),(R Z7217 u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u127 Z3249 127),(R Z4888 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5140,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1177 u88 88),(R Z6734 u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2241,(R (R Z7557 u44 44) u88 88),Z2241,Z2241⟩,Z3639⟩,⟨⟨(R u79 Z346 79),(R (R Z5393 u22 22) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1398 26),(R Z6869 u44 44),(R u26 Z1398 26),(R u26 Z1398 26)⟩,Z2541,(R (R Z4106 u76 76) u112 112)⟩,⟨⟨Z688,(R Z5824 u112 112),Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7098,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2953 113),(R (R Z4784 u22 22) u72 72)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6194 u82 82),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2027 u104 104),(R Z7249 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3269 63),(R (R Z4917 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5193 u22 22),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1235,(R Z6754 u82 82),Z1235,Z1235⟩,⟨Z2348,Z7639,Z2348,Z2348⟩,Z3746⟩,⟨⟨(R u65 Z447 65),(R (R Z5415 u22 22) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z6946 u88 88),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,(R u113 Z2632 113),(R Z4538 u112 112)⟩,⟨⟨Z710,(R (R Z5864 u112 112) u124 124),Z710,Z710⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7126 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3062 127),(R Z4810 u72 72)⟩,⟨⟨Z966,(R Z6358 u88 88),Z966,Z966⟩,⟨Z2107,(R (R Z7315 u44 44) u88 88),Z2107,Z2107⟩,Z3375,(R Z4953 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5264 u112 112),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u26 Z1293 26),(R Z6795 u88 88),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u102 Z2382 102),Z7691,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3823⟩,⟨⟨(R Z510 u90 90),(R Z5462 u124 124),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1496,(R (R Z7029 u44 44) u118 118),Z1496,Z1496⟩,(R u49 Z2706 49),(R (R (R Z4735 u22 22) u72 72) u76 76)⟩,⟨⟨(R u15 Z731 15),Z5995,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1813 u100 100),(R Z7178 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u58 Z3194 58),(R Z4853 u72 72)⟩,⟨⟨(R u116 Z1016 116),(R Z6526 u118 118),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u58 Z2142 58),Z7426,(R u58 Z2142 58),(R u58 Z2142 58)⟩,Z3489,(R (R Z5008 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5085 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R Z6683 u44 44) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨(R Z2187 u122 122),(R (R Z7517 u44 44) u88 88),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3591⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z5341 u22 22),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1376,Z6831,Z1376,Z1376⟩,⟨(R u113 Z2525 113),(R (R Z7844 u44 44) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R Z4008 u72 72)⟩,⟨⟨(R u79 Z645 79),Z5706,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1542,(R Z7082 u88 88),Z1542,Z1542⟩,(R u127 Z2847 127),(R Z4765 u72 72)⟩,⟨⟨(R u15 Z763 15),Z6135,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z7227 u82 82),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,(R u127 Z3253 127),(R Z4895 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5146 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1188,Z6738,Z1188,Z1188⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),Z7569,(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124)⟩,Z3670⟩,⟨⟨Z365,(R Z5398 u22 22),Z365,Z365⟩,⟨(R u26 Z1405 26),(R Z6887 u88 88),(R u26 Z1405 26),(R u26 Z1405 26)⟩,(R u58 (R u49 Z2549 49) 58),(R Z4184 u124 124)⟩,⟨⟨Z692,(R Z5834 u112 112),Z692,Z692⟩,⟨Z1629,Z7109,Z1629,Z1629⟩,(R u58 (R u26 Z2972 26) 58),(R (R Z4791 u22 22) u72 72)⟩,⟨⟨Z917,(R Z6202 u82 82),Z917,Z917⟩,⟨(R u40 (R u36 Z2036 36) 40),(R (R Z7255 u82 82) u118 118),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,(R u63 Z3273 63),(R Z4922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5204 u22 22) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1274,(R (R Z6759 u44 44) u82 82),Z1274,Z1274⟩,⟨Z2354,(R Z7647 u44 44),Z2354,Z2354⟩,Z3759⟩,⟨⟨Z455,(R Z5439 u112 112),Z455,Z455⟩,⟨Z1447,(R (R Z6954 u44 44) u88 88),Z1447,Z1447⟩,(R u113 Z2636 113),(R Z4636 u112 112)⟩,⟨⟨Z715,(R Z5870 u112 112),Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7133,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u63 Z3128 63),(R Z4830 u72 72)⟩,⟨⟨Z971,(R (R Z6383 u44 44) u88 88),Z971,Z971⟩,⟨Z2112,(R Z7338 u44 44),Z2112,Z2112⟩,Z3433,(R (R Z4962 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5288 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u58 (R u26 Z1298 26) 58),(R Z6802 u88 88),(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨Z2393,Z7735,Z2393,Z2393⟩,Z3860⟩,⟨⟨(R u15 Z519 15),Z5496,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1503,(R Z7040 u82 82),Z1503,Z1503⟩,(R u113 Z2739 113),(R (R Z4740 u72 72) u76 76)⟩,⟨⟨(R u79 Z742 79),(R Z6023 u118 118),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R (R Z7197 u44 44) u82 82),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,Z3219,(R (R Z4857 u72 72) u124 124)⟩,⟨⟨(R Z1046 u22 22),Z6539,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u58 Z2153 58),(R Z7451 u118 118),(R u58 Z2153 58),(R u58 Z2153 58)⟩,Z3496,(R (R Z5034 u76 76) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20370 ok20370)
