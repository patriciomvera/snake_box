import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s28434 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 1035920284480454790) (lf 105564391079976) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 53331750412305) (lf 122606686879780) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867093) (lf 972886381095862292) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 92368641532038) (lf 1597486) (lf 92368641532038) (lf 92368641532038)) (node (lf 32439284424723) (lf 1116998272247857216) (lf 32439284424723) (lf 32439284424723)) (node (lf 12618104422856248573974) (lf 909830485197799484) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9298289549712696230074) (lf 7674755355251759988778) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15944596496389) (lf 9664462864) (lf 15944596496389) (lf 15944596496389)) (node (lf 138001260109995) (lf 136353267253326) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 129756869156972) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 9003074065242245660740) (lf 3219847) (lf 3219847))) (node (node (lf 846764701413228692) (lf 1116998268757737496) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5302181895) (lf 1004410478170505224) (lf 5302181895) (lf 5302181895)) (node (lf 132507057873069) (lf 1098959680723648524) (lf 132507057873069) (lf 132507057873069)) (lf 3440961))) (node (node (node (lf 1335431) (lf 927848735286345744) (lf 1335431) (lf 1335431)) (node (lf 2751766537) (lf 864783493874843688) (lf 2751766537) (lf 2751766537)) (node (lf 63228026216531) (lf 115455096930340) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023543) (lf 1098969576328445988) (lf 2023543) (lf 2023543))) (node (node (lf 9887580933094851559428) (lf 1597536) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 65424767508531) (lf 12885426222) (lf 65424767508531) (lf 65424767508531)) (node (lf 136354006221012) (lf 122610043617348) (lf 136354006221012) (lf 136354006221012)) (node (lf 141304224719037) (lf 9002947954557074407474) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3691192343) (lf 94568469200920) (lf 3691192343) (lf 3691192343)) (node (lf 103916399599773) (lf 136355548954736) (lf 103916399599773) (lf 103916399599773)) (node (lf 15906676933) (lf 6789068426640514777096) (lf 15906676933) (lf 15906676933)) (node (lf 3326229) (lf 9003074072938827055186) (lf 3326229) (lf 3326229))) (node (node (lf 1269903) (lf 927836091707932700) (lf 1269903) (lf 1269903)) (node (lf 565257) (lf 81370235961356) (lf 565257) (lf 565257)) (node (lf 7584211023) (lf 945863679390810124) (lf 7584211023) (lf 7584211023)) (lf 3440975))) (node (node (node (lf 4630683653) (lf 89620667432988) (lf 4630683653) (lf 4630683653)) (node (lf 102815948431499) (lf 100067101294638) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929206032956583854226) (lf 936853736994242598) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528440393785) (lf 936857579513495588) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1140973581) (lf 138549404860512) (lf 1140973581) (lf 1140973581)) (node (lf 35737953558553) (lf 116554675683374) (lf 35737953558553) (lf 35737953558553)) (node (lf 2072733) (lf 1062958370959122502) (lf 2072733) (lf 2072733)) (node (lf 2105591) (lf 7674755362948341383224) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 100067101294616) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 954876377143345230) (lf 1581247) (lf 1581247)) (node (lf 8121098341) (lf 6567806576947399835656) (lf 8121098341) (lf 8121098341)) (lf 3227941)) (node (node (lf 6509830161) (lf 7084369465202851627036) (lf 6509830161) (lf 6509830161)) (node (lf 14027415749) (lf 111057050353676) (lf 14027415749) (lf 14027415749)) (node (lf 925805) (lf 882786895388770324) (lf 925805) (lf 925805)) (lf 3391835))) (node (node (node (lf 13355901063) (lf 1597612) (lf 13355901063) (lf 13355901063)) (node (lf 7449468971) (lf 16107536496) (lf 7449468971) (lf 7449468971)) (node (lf 134704470319301) (lf 882803389875388466) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153058410315055288) (lf 972885282792177702) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3422724115) (lf 9297915697060171284496) (lf 3422724115) (lf 3422724115)) (node (lf 136352328261814) (lf 117660227125306) (lf 136352328261814) (lf 136352328261814)) (node (lf 876645) (lf 945870277333106768) (lf 876645) (lf 876645)) (node (lf 8658067521) (lf 1098997068951617596) (lf 8658067521) (lf 8658067521))) (node (node (lf 8043618171440365453450) (lf 12482723864) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 1117012562409160794) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 8707745983091911983112) (lf 15906726091) (lf 15906726091)) (lf 3195187)) (node (node (lf 10773348921001831055364) (lf 981879288041783336) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912858300559) (lf 122605478903828) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679219) (lf 7674674278363839266836) (lf 7852679219) (lf 7852679219)) (lf 3309929)))) (node (node (node (node (lf 90119) (lf 3359103) (lf 90119) (lf 90119)) (node (lf 2751782949) (lf 11275075624) (lf 2751782949) (lf 2751782949)) (node (lf 7583965201) (lf 107764957872164) (lf 7583965201) (lf 7583965201)) (node (lf 13724936103172250566740) (lf 972891878654083092) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 2885787659) (lf 13087719478) (lf 2885787659) (lf 2885787659)) (node (lf 11289920815357025861650) (lf 1135020367338766414) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 119311441649815) (lf 891820484734795844) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926889558077) (lf 9002920928561263624234) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10182981046450943836164) (lf 927820694518611984) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150620029082) (lf 131955623329876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 134154915053663) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 9002947965552190685254) (lf 3285391) (lf 3285391))) (node (node (lf 221207) (lf 981901273039798296) (lf 221207) (lf 221207)) (node (lf 127008023109831) (lf 909801897895477256) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104396091621) (lf 114354578292748) (lf 139104396091621) (lf 139104396091621)) (lf 3227973))) (node (node (node (lf 1597579) (lf 13087637528) (lf 1597579) (lf 1597579)) (node (lf 101716168335497) (lf 927833888658145320) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438002440724053245970) (lf 14967046180) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986798647) (lf 891813885987192868) (lf 7986798647) (lf 7986798647))) (node (node (lf 1206980094371930116) (lf 16107724912) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 101717107957927) (lf 786478) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626072694859) (lf 1098986074036666436) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980549869) (lf 7231970454783723536440) (lf 16980549869) (lf 16980549869))) (node (node (lf 14429642899) (lf 85768349646872) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472861) (lf 9150449851752004452406) (lf 139101174472861) (lf 139101174472861)) (node (lf 843847) (lf 7674512142180183867400) (lf 843847) (lf 843847)) (lf 3490073)) (node (node (lf 1564815) (lf 864776894657445916) (lf 1564815) (lf 1564815)) (node (lf 58829979607051) (lf 105014769303564) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175194347) (lf 936857579513495564) (lf 16175194347) (lf 16175194347)) (lf 3260753))) (node (node (node (lf 13221666949) (lf 11274838056) (lf 13221666949) (lf 13221666949)) (node (lf 837764100167843978) (lf 11543511086) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 46734814781461) (lf 122610043371558) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259515448) (lf 118761215098916) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 44531361882121) (lf 94567663861776) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279136281) (lf 105565330604086) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 936859785985917002) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 972892980581646392) (lf 2056439) (lf 2056439))) (node (node (lf 6107144219) (lf 11543511064) (lf 6107144219) (lf 6107144219)) (node (lf 4362575929) (lf 1080977167783559246) (lf 4362575929) (lf 4362575929)) (node (lf 925737) (lf 972870987127537672) (lf 925737) (lf 925737)) (lf 3162407)) (node (node (lf 12953329809) (lf 927827291588378652) (lf 12953329809) (lf 12953329809)) (node (lf 15906463941) (lf 115461539381260) (lf 15906463941) (lf 15906463941)) (node (lf 132507192107217) (lf 1098959680723779604) (lf 132507192107217) (lf 132507192107217)) (lf 3440993))) (node (node (node (lf 13745036271621) (lf 116561320181844) (lf 13745036271621) (lf 13745036271621)) (node (lf 7583686697) (lf 927841590339813430) (lf 7583686697) (lf 7583686697)) (node (lf 16443449557) (lf 118760075051058) (lf 16443449557) (lf 16443449557)) (node (lf 8389615723) (lf 1098997067475222566) (lf 8389615723) (lf 8389615723))) (node (node (lf 10134659219) (lf 864785696119324688) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 136351925076026) (lf 33539064487979) (lf 33539064487979)) (node (lf 942187) (lf 122610043715664) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 8707755023276515573828) (lf 8657969249) (lf 8657969249))) (node (node (lf 33537050976269) (lf 14362001432) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630403) (lf 14497079391) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 972888579313844232) (lf 16846250187) (lf 16846250187)) (lf 3424567)) (node (node (lf 30239724199943) (lf 1135001675372658728) (lf 30239724199943) (lf 30239724199943)) (node (lf 113813078204559) (lf 882786897200971796) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 9002839851673342902292) (lf 16846332147) (lf 16846332147)) (lf 3309933)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212047581200) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 335911) (lf 7084369471799921393704) (lf 335911) (lf 335911)) (node (lf 14027448465) (lf 108858027065380) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028053) (lf 1062968269248233492) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11476787339) (lf 12885450816) (lf 11476787339) (lf 11476787339)) (node (lf 133603213598867) (lf 1080983768879988826) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191327264458147414166) (lf 1004413780731969604) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067245805) (lf 9002839868166017318962) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 954848892909928580) (lf 954842292282884112) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738222026781) (lf 131955757547606) (lf 35738222026781) (lf 35738222026781)) (node (lf 827429) (lf 1099008066416705644) (lf 827429) (lf 827429)) (node (lf 3178765) (lf 8707800062571324244042) (lf 3178765) (lf 3178765))) (node (node (lf 778263) (lf 774711505353768988) (lf 778263) (lf 778263)) (node (lf 1035941177349128326) (lf 1004418174752014344) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104396091565) (lf 909820588183601164) (lf 139104396091565) (lf 139104396091565)) (lf 3162439))) (node (node (node (lf 1089541) (lf 10939531288) (lf 1089541) (lf 1089541)) (node (lf 101166412513416) (lf 963862685677174824) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092925651) (lf 134148203995172) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130775) (lf 118759872757796) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 16913031292) (lf 5301985295) (lf 5301985295)) (node (lf 100617327796375) (lf 837769590141796398) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569883) (lf 909835982755938374) (lf 14698569883) (lf 14698569883)) (node (lf 9445872513900345131196) (lf 7305793459875714990136) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 963870385950048390) (lf 11274616856) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1135012671898730652) (lf 927847082797678656) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6912794663) (lf 882780298319003656) (lf 6912794663) (lf 6912794663)) (lf 3490077)) (node (node (lf 2214830105) (lf 105563585773596) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519691862294538) (lf 103360468844556) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911055) (lf 1062963868517138444) (lf 16040911055) (lf 16040911055)) (lf 3227987))) (node (node (node (lf 4765048839) (lf 927848736896958504) (lf 4765048839) (lf 4765048839)) (node (lf 1053944578863022218) (lf 12215222326) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1531287650685304852) (lf 860288695306485802) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 141303956283609) (lf 129756868476964) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 114908697059465) (lf 7084252365015470014480) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279021593) (lf 119858981978166) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827031) (lf 1004418179181199434) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 7305793462074738245692) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 376856) (lf 10537361547) (lf 10537361547)) (node (lf 141300197728417) (lf 963886874932985940) (lf 141300197728417) (lf 141300197728417)) (node (lf 7449976939) (lf 7453313342881852227592) (lf 7449976939) (lf 7449976939)) (lf 3162411)) (node (node (lf 352291) (lf 981870487116922908) (lf 352291) (lf 352291)) (node (lf 1941713) (lf 14496292876) (lf 1941713) (lf 1941713)) (node (lf 132507124990160) (lf 6789167512429386874900) (lf 132507124990160) (lf 132507124990160)) (lf 3539297))) (node (node (node (lf 2751668233) (lf 11544060000) (lf 2751668233) (lf 2751668233)) (node (lf 4362412049) (lf 1116992774689718326) (lf 4362412049) (lf 4362412049)) (node (lf 134704738771093) (lf 882806688410271800) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980599027) (lf 972878685990748202) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013723795) (lf 1116987275252531216) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 117660629778496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 1099000918584492112) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 7748569367438147846212) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478020867438799912972) (lf 16912449560) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 6778691653) (lf 666607518017028104) (lf 6778691653) (lf 6778691653)) (node (lf 68727060930661) (lf 81366276538380) (lf 68727060930661) (lf 68727060930661)) (lf 3309881)) (node (node (lf 88858040197222780681601030) (lf 954855485616799784) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8781650092566125297806) (lf 936830092729516052) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880243) (lf 972880883537641492) (lf 16577880243) (lf 16577880243)) (lf 3178869)))) (node (node (node (node (lf 1335429) (lf 9663963152) (lf 1335429) (lf 1335429)) (node (lf 2751766537) (lf 837761896110571560) (lf 2751766537) (lf 2751766537)) (node (lf 1728595) (lf 122609103093796) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863572) (lf 882796790993436708) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 13624500363) (lf 13826023502) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376418857106) (lf 1117024660526923888) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 136903762043093) (lf 1004417079266902084) (lf 136903762043093) (lf 136903762043093)) (node (lf 139105067180221) (lf 7674737345251296985138) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 116558702747780) (lf 8855419019271705673744) (lf 116558702747780) (lf 116558702747780)) (node (lf 1423172670715281436) (lf 136354072559706) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7852564549) (lf 882780298318807048) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 1098997070293794896) (lf 3457297) (lf 3457297))) (node (node (lf 1319055) (lf 7084306414808068325404) (lf 1319055) (lf 1319055)) (node (lf 4765294601) (lf 1062972116733624328) (lf 4765294601) (lf 4765294601)) (node (lf 15906676909) (lf 118759604289548) (lf 15906676909) (lf 15906676909)) (lf 3260747))) (node (node (node (lf 1409392645) (lf 107213927710748) (lf 1409392645) (lf 1409392645)) (node (lf 58827831894059) (lf 1134999473396383784) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605092909203) (lf 860288695038050342) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781975) (lf 945863679390810148) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706443) (lf 1080980466318344227) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 954868679756480558) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2072795) (lf 1004417079401119814) (lf 2072795) (lf 2072795)) (node (lf 1007735) (lf 8707746009480191049784) (lf 1007735) (lf 1007735))) (node (node (lf 10330428900450345598996) (lf 1080956277062172696) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 532543) (lf 981890278326222912) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 6272640657369000624136) (lf 16577781927) (lf 16577781927)) (lf 3490079)) (node (node (lf 2214797329) (lf 10469769244) (lf 2214797329) (lf 2214797329)) (node (lf 13893197963) (lf 108864469516300) (lf 13893197963) (lf 13893197963)) (node (lf 7584211053) (lf 747678904554389524) (lf 7584211053) (lf 7584211053)) (lf 3424597))) (node (node (node (lf 13355786375) (lf 1080971124227833896) (lf 13355786375) (lf 13355786375)) (node (lf 129754989961386) (lf 14228488276) (lf 129754989961386) (lf 129754989961386)) (node (lf 119311307530389) (lf 909832139498405930) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153058410315284696) (lf 9002812839971183280166) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 114359947894926) (lf 92368640737296) (lf 114359947894926) (lf 114359947894926)) (node (lf 136902151184567) (lf 138550679928886) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585337444088922144) (lf 1062960575552520266) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 9445859000902036996286) (lf 972886383780216892) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 131948911902744) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231151776) (lf 9298239993616737894484) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8255266891) (lf 972880882732335112) (lf 8255266891) (lf 8255266891)) (lf 3178801)) (node (node (lf 1466531) (lf 819749701456150568) (lf 1466531) (lf 1466531)) (node (lf 44535523139655) (lf 134153237331980) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990771) (lf 9002812830075578630164) (lf 1990771) (lf 1990771)) (lf 3342691))) (node (node (node (lf 756683911430455428) (lf 138551552737404) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1369129474180055056) (lf 954868685662224448) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 134704470204565) (lf 936849883938816056) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315707) (lf 7674728333653995716650) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161436819) (lf 105562780467216) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393267) (lf 136352327729216) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990887) (lf 1062964968028889170) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 972892981386952772) (lf 17248952513) (lf 17248952513))) (node (node (lf 103914654638229) (lf 927847081589604376) (lf 103914654638229) (lf 103914654638229)) (node (lf 15369543813) (lf 860278797419986952) (lf 15369543813) (lf 15369543813)) (node (lf 1639378441399517284) (lf 882786895388639244) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3309885)) (node (node (lf 100616656707719) (lf 1116985074618056744) (lf 100616656707719) (lf 100616656707719)) (node (lf 6510223439) (lf 1062930883168428052) (lf 6510223439) (lf 6510223439)) (node (lf 9224480056519836713138) (lf 972885281584218132) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3424633))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 8486322021408760414342) (lf 113260972589096) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62127843434513) (lf 105014769303588) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936103172250681428) (lf 9002902902068126203924) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 92368641532036) (lf 12214255651) (lf 92368641532036) (lf 92368641532036)) (node (lf 63225878470707) (lf 1135012670757371968) (lf 63225878470707) (lf 63225878470707)) (node (lf 119311441748167) (lf 118760075132988) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 7748542331546732412970) (lf 2072701) (lf 2072701))) (node (node (lf 46731190542357) (lf 131951059927056) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260044443) (lf 138552290541646) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990851) (lf 129756868477023) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 972888583474593862) (lf 3227907) (lf 3227907))) (node (node (lf 270363) (lf 1135012667535654936) (lf 270363) (lf 270363)) (node (lf 6912925767) (lf 891817738707189768) (lf 6912925767) (lf 6912925767)) (node (lf 16980484331) (lf 91262015537164) (lf 16980484331) (lf 16980484331)) (lf 3506497))) (node (node (node (lf 1597575) (lf 963877532305375248) (lf 1597575) (lf 1597575)) (node (lf 3825541129) (lf 8855301938875533361192) (lf 3825541129) (lf 3825541129)) (node (lf 50033618214931) (lf 122609640030244) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147495) (lf 909820588183601188) (lf 8121147495) (lf 8121147495))) (node (node (lf 1206973497100812292) (lf 16107044899) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 93694038668630720082395158) (lf 13825065006) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16644776150) (lf 1062957277017636932) (lf 16644776150) (lf 16644776150)) (node (lf 17249050861) (lf 9002956961756329164850) (lf 17249050861) (lf 17249050861))) (node (node (lf 5838675991) (lf 85764994203672) (lf 5838675991) (lf 5838675991)) (node (lf 139100906021037) (lf 138554572243056) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443547845) (lf 6936642379230459625480) (lf 16443547845) (lf 16443547845)) (node (lf 3375385) (lf 1099008065946943596) (lf 3375385) (lf 3375385))) (node (node (lf 1564827) (lf 94568469757980) (lf 1564827) (lf 1564827)) (node (lf 663561) (lf 12818087948) (lf 663561) (lf 663561)) (node (lf 7584210991) (lf 118760409694220) (lf 7584210991) (lf 7584210991)) (lf 3457359))) (node (node (node (lf 4630814725) (lf 94569275613224) (lf 4630814725) (lf 4630814725)) (node (lf 129205167038635) (lf 105564659515438) (lf 129205167038635) (lf 129205167038635)) (node (lf 8929206034056095482002) (lf 945860936248999974) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147449) (lf 118760543928356) (lf 8121147449) (lf 8121147449))) (node (node (lf 1140973577) (lf 1117024659922944112) (lf 1140973577) (lf 1140973577)) (node (lf 66524816023607) (lf 1080980466318344238) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553096568988) (lf 1062972120894373958) (lf 138553096568988) (lf 138553096568988)) (node (lf 2105583) (lf 972888582535069752) (lf 2105583) (lf 2105583))) (node (node (lf 1946378259) (lf 105564659515416) (lf 1946378259) (lf 1946378259)) (node (lf 1564859) (lf 8855392031758801862734) (lf 1564859) (lf 1564859)) (node (lf 991333) (lf 7231889363602151653384) (lf 991333) (lf 991333)) (lf 3260709)) (node (node (lf 6510092321) (lf 8855256896282189807644) (lf 6510092321) (lf 6510092321)) (node (lf 1712331) (lf 114362027737100) (lf 1712331) (lf 1712331)) (node (lf 7584194641) (lf 936830091722522644) (lf 7584194641) (lf 7584194641)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 113261241720910) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943849737030778894) (lf 16644407416) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 117112149942421) (lf 1004410480989077554) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410180837560) (lf 9002893904764476096550) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 5570207763) (lf 94567664042000) (lf 5570207763) (lf 5570207763)) (node (lf 136351858475176) (lf 119859250413626) (lf 136351858475176) (lf 136351858475176)) (node (lf 942181) (lf 1004418179583852624) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 7453376426261984362564) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286173) (lf 12885426200) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 1117024657037197408) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 7674737322161552801800) (lf 15906726059) (lf 15906726059)) (lf 3277107)) (node (node (lf 1315106069256880132) (lf 94569275064360) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405666967751) (lf 860278798225293332) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986896947) (lf 7748461254658811691028) (lf 7986896947) (lf 7986896947)) (lf 3342697)))) (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 31338833174565) (lf 131952670539816) (lf 31338833174565) (lf 31338833174565)) (node (lf 62128917192721) (lf 107758515421220) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104933028083) (lf 8707800032884510294036) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5033271307) (lf 13087752250) (lf 5033271307) (lf 5033271307)) (node (lf 102816619585683) (lf 1080980470345105492) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 1004411581708681284) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366077) (lf 972891880130478122) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 117108525670547) (lf 8855364976076177129488) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150619963546) (lf 136353669906516) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 893029) (lf 134155385634932) (lf 893029) (lf 893029)) (node (lf 3293443) (lf 1062968272603676742) (lf 3293443) (lf 3293443))) (node (node (lf 221199) (lf 131948912312344) (lf 221199) (lf 221199)) (node (lf 118211393151111) (lf 1004413776705437704) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175177957) (lf 14495809548) (lf 16175177957) (lf 16175177957)) (lf 3260741))) (node (node (node (lf 1335443) (lf 286744) (lf 1335443) (lf 1335443)) (node (lf 101166412513416) (lf 8855364989270316662824) (lf 101166412513416) (lf 101166412513416)) (node (lf 102158438020455122562727954) (lf 129755190755364) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 936849882931986468) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973575) (lf 16643981347) (lf 1140973575) (lf 1140973575)) (node (lf 135802102669491) (lf 16107044910) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765696389844703002650) (lf 1098986069003329604) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 139104664527037) (lf 7305757431078695960632) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12282159239) (lf 1080949679992307736) (lf 12282159239) (lf 12282159239)) (node (lf 139100905906333) (lf 8855401025763917086774) (lf 139100905906333) (lf 139100905906333)) (node (lf 843815) (lf 9002677715489687502856) (lf 843815) (lf 843815)) (lf 3326235)) (node (node (lf 1826959) (lf 1080949679992455196) (lf 1826959) (lf 1826959)) (node (lf 12175328519692063694914) (lf 105015306240012) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194343) (lf 118760543928332) (lf 16175194343) (lf 16175194343)) (lf 3293521))) (node (node (node (lf 107762072748165) (lf 13087604776) (lf 107762072748165) (lf 107762072748165)) (node (lf 1053944578930204834) (lf 131952938975278) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 64327135158293) (lf 1062954526560845862) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554777) (lf 1062963868517138468) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5435957261) (lf 9663873040) (lf 5435957261) (lf 5435957261)) (node (lf 35737953443865) (lf 113261912113206) (lf 35737953443865) (lf 35737953443865)) (node (lf 778327) (lf 936859779543466058) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 9002956965054864048184) (lf 2056431) (lf 2056431))) (node (node (lf 6107389979) (lf 131952938975256) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 1135020364117311566) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 991273) (lf 9002812823478508863496) (lf 991273) (lf 991273)) (lf 3211559)) (node (node (lf 105563922071696) (lf 954848889352650780) (lf 105563922071696) (lf 105563922071696)) (node (lf 1941707) (lf 115455096930316) (lf 1941707) (lf 1941707)) (node (lf 141303419347153) (lf 7231871355800711905300) (lf 141303419347153) (lf 141303419347153)) (lf 3473761))) (node (node (node (lf 22541666230281) (lf 117659288232022) (lf 22541666230281) (lf 22541666230281)) (node (lf 4362461201) (lf 963870387358842934) (lf 4362461201) (lf 4362461201)) (node (lf 14564368533) (lf 118759201955890) (lf 14564368533) (lf 14564368533)) (node (lf 8389615707) (lf 7453286339975785627690) (lf 8389615707) (lf 8389615707))) (node (node (lf 10403094675) (lf 954857688666898448) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 138550948364346) (lf 32439015923739) (lf 32439015923739)) (node (lf 106994141370981130044981282) (lf 1062963874087403600) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969217) (lf 9002902928456405270596) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478020867438799962132) (lf 786456) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1663171) (lf 105012487356424) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 972891877848776712) (lf 16846250155) (lf 16846250155)) (lf 3506487)) (node (node (lf 56628540203047) (lf 11274666024) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405532684431) (lf 1004410478975811604) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662547) (lf 7231970434992514236436) (lf 16443662547) (lf 16443662547)) (lf 3342701)))) (node (node (node (node (lf 1106053) (lf 878294295977984016) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 819747497601056808) (lf 31338833174537) (lf 31338833174537)) (node (lf 132505178595473) (lf 122608834625572) (lf 132505178595473) (lf 132505178595473)) (node (lf 136905641205973) (lf 1098997066267262996) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13624270987) (lf 13087801408) (lf 13624270987) (lf 13624270987)) (node (lf 837769598262853778) (lf 131952938975328) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798002144061571222) (lf 936856480001851455) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599029) (lf 7674728338052042227762) (lf 16980599029) (lf 16980599029))) (node (node (lf 116558702747794) (lf 8855391997673941401616) (lf 116558702747794) (lf 116558702747794)) (node (lf 68723839311931) (lf 138552827412566) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852630117) (lf 666607512983797768) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 9003074068540780544074) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572614215221262) (lf 756690502392545308) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035945575395639430) (lf 118756383383560) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177901) (lf 1098976173398310924) (lf 16175177901) (lf 16175177901)) (lf 3424585))) (node (node (node (lf 872488965) (lf 131948911812632) (lf 872488965) (lf 872488965)) (node (lf 12349415560) (lf 8855401018067335692328) (lf 12349415560) (lf 12349415560)) (node (lf 118211795902611) (lf 134155384815652) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130743) (lf 891820483057057828) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956875) (lf 102265520914490) (lf 9731956875) (lf 9731956875)) (node (lf 7010591510958326464662) (lf 864791188308672558) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16846119115) (lf 1004413780866187334) (lf 16846119115) (lf 16846119115)) (node (lf 1056887) (lf 7674728341350577111096) (lf 1056887) (lf 1056887))) (node (node (lf 31337759301653) (lf 819747494782369816) (lf 31337759301653) (lf 31337759301653)) (node (lf 1135011022429847708) (lf 8855365002464456196160) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16040911047) (lf 891787497707962376) (lf 16040911047) (lf 16040911047)) (lf 3522845)) (node (node (lf 2214830097) (lf 113260167282716) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385788735498) (lf 107764957872140) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080995317913796814) (lf 1098993765584617484) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3277139))) (node (node (node (lf 9597689991) (lf 963877533915988008) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884139) (lf 12483657786) (lf 130304812884139) (lf 130304812884139)) (node (lf 14564368595) (lf 882810541734133802) (lf 14564368595) (lf 14564368595)) (node (lf 141303956283577) (lf 134154915053604) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 114909770817673) (lf 9150287701274697891856) (lf 114909770817673) (lf 114909770817673)) (node (lf 11511308769138242404392) (lf 12214599734) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1827023) (lf 118760813355082) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 7674728343549600366652) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 105557411610648) (lf 12550643867) (lf 12550643867)) (node (lf 869299194305118368) (lf 8855401042256591503444) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8255283307) (lf 7674674271766769500168) (lf 8255283307) (lf 8255283307)) (lf 3195179)) (node (node (lf 417827) (lf 1080949679992864796) (lf 417827) (lf 417827)) (node (lf 1941701) (lf 14967046156) (lf 1941701) (lf 1941701)) (node (lf 1153054011731837136) (lf 7453250299084138692628) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3162467))) (node (node (node (lf 79790579942186610048679940) (lf 13087637600) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7583834153) (lf 102266124894266) (lf 7583834153) (lf 7583834153)) (node (lf 16443416773) (lf 1004410481391730744) (lf 16443416773) (lf 16443416773)) (node (lf 16980599019) (lf 7453331375972059414570) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161207443) (lf 9664053264) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 119859653066816) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 118761350226002) (lf 1876163) (lf 1876163)) (node (lf 17249050817) (lf 972891881875308612) (lf 17249050817) (lf 17249050817))) (node (node (lf 103914386186389) (lf 864791188308672536) (lf 103914386186389) (lf 103914386186389)) (node (lf 5704818693) (lf 1004384089891045384) (lf 5704818693) (lf 5704818693)) (node (lf 13429788193594314408036) (lf 747678904554258444) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359035)) (node (node (lf 88859811120685952419553314) (lf 963862685005758504) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8781650092566125265038) (lf 1004417076045676564) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315731) (lf 8707709960891962720276) (lf 16846315731) (lf 16846315731)) (lf 3277173)))) (node (node (node (node (lf 1597573) (lf 10939924496) (lf 1597573) (lf 1597573)) (node (lf 335909) (lf 7600923341861002149928) (lf 335909) (lf 335909)) (node (lf 50033618231379) (lf 114362027737124) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027414004498644) (lf 909818389160312868) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 909820593553129611) (lf 14228676692) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 8929061901273685835922) (lf 1135039059036438640) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136354006221012) (lf 945863680263340100) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980598973) (lf 9002902918560800620594) (lf 16980598973) (lf 16980598973))) (node (node (lf 1237015) (lf 1080943082923098128) (lf 1237015) (lf 1237015)) (node (lf 106115557187757) (lf 16107044960) (lf 106115557187757) (lf 106115557187757)) (node (lf 7852564517) (lf 891787497707765768) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 9003074071839315427408) (lf 3178773) (lf 3178773))) (node (node (lf 1564833) (lf 756690505747988508) (lf 1564833) (lf 1564833)) (node (lf 663623) (lf 1098953083654496264) (lf 663623) (lf 663623)) (node (lf 16980484269) (lf 1062950674377408524) (lf 16980484269) (lf 16980484269)) (lf 3293515))) (node (node (node (lf 2483134469) (lf 10469269532) (lf 2483134469) (lf 2483134469)) (node (lf 10994520702000933650442) (lf 9150666016837537234984) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8929206034056162730178) (lf 1004403883113906214) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577781943) (lf 118760409694244) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 1080981565829988387) (lf 13892706439) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 105559559241774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794205) (lf 1004418178912763974) (lf 1794205) (lf 1794205)) (node (lf 1007711) (lf 9002893914660080746552) (lf 1007711) (lf 1007711))) (node (node (lf 10330428896601853558792) (lf 1116985074618007576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516155) (lf 1080969471202164800) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 6789149491433807593480) (lf 15503777959) (lf 15503777959)) (lf 3522847)) (node (node (lf 4362346521) (lf 131951865233436) (lf 4362346521) (lf 4362346521)) (node (lf 14698504331) (lf 108858027065356) (lf 14698504331) (lf 14698504331)) (node (lf 925807) (lf 801722100888141844) (lf 925807) (lf 925807)) (lf 3359063))) (node (node (node (lf 11208351879) (lf 11544059950) (lf 11208351879) (lf 11208351879)) (node (lf 129754989961386) (lf 14362706006) (lf 129754989961386) (lf 129754989961386)) (node (lf 14295916741) (lf 936853737262678058) (lf 14295916741) (lf 14295916741)) (node (lf 1153058410315284664) (lf 972878685722312742) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 936836693155233928) (lf 6862945479326081286160) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 136901614297257) (lf 105565599039546) (lf 136901614297257) (lf 136901614297257)) (node (lf 12987084341976450596896) (lf 1062960569982378058) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105473) (lf 972891881338437692) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 136347495284760) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231119008) (lf 981902372954128470) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181262891) (lf 7305793433487435923464) (lf 7181262891) (lf 7181262891)) (lf 3244337)) (node (node (lf 1315073083908046852) (lf 864785697729937448) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 100949364644900102929465358) (lf 134148203995148) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986913395) (lf 7231952420594004721684) (lf 7986913395) (lf 7986913395)) (lf 3178857))) (node (node (node (lf 79174032212100) (lf 376867) (lf 79174032212100) (lf 79174032212100)) (node (lf 1369155862459121680) (lf 963875884916981824) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 9002984002601856041108) (lf 118760075100216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846250203) (lf 972885283060613162) (lf 16846250203) (lf 16846250203))) (node (node (lf 7748434236364146507923) (lf 113259361976336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 138551351017536) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892547) (lf 1062972121699680338) (lf 1892547) (lf 1892547)) (node (lf 1157563659344281792) (lf 8707809066472044118084) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 10805813397) (lf 963875879145439256) (lf 10805813397) (lf 10805813397)) (node (lf 1026937276495052932) (lf 1004393985495842824) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1639378441600868452) (lf 936830091722391564) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3350935)) (node (node (lf 127005875314855) (lf 1134999473395974184) (lf 127005875314855) (lf 127005875314855)) (node (lf 7583965263) (lf 1062972117538930708) (lf 7583965263) (lf 7583965263)) (node (lf 2007157) (lf 8707745989688981749780) (lf 2007157) (lf 2007157)) (lf 3449251))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 116559507521576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7584096337) (lf 105015708942372) (lf 7584096337) (lf 7584096337)) (node (lf 13724918087124272316500) (lf 7674755343157132083220) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1138699) (lf 12215148598) (lf 1138699) (lf 1138699)) (node (lf 11289668611578869858322) (lf 954876382243618894) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 119311441748119) (lf 1062952873400983612) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732084845) (lf 972888581595545642) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182728842672787832836) (lf 136349106503696) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7010609527555859234970) (lf 117661971955796) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990819) (lf 129757339123820) (lf 1990819) (lf 1990819)) (node (lf 3252619) (lf 972891882009526342) (lf 3252619) (lf 3252619))) (node (node (lf 270359) (lf 113256140750872) (lf 270359) (lf 270359)) (node (lf 5839052807) (lf 891787499385962504) (lf 5839052807) (lf 5839052807)) (node (lf 139104127639725) (lf 101158828146700) (lf 139104127639725) (lf 139104127639725)) (lf 3547567))) (node (node (node (lf 1204363) (lf 107213658325016) (lf 1204363) (lf 1204363)) (node (lf 466985) (lf 9150449844055423057960) (lf 466985) (lf 466985)) (node (lf 102158438020456222141603906) (lf 14497079332) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147479) (lf 1098976173398310948) (lf 8121147479) (lf 8121147479))) (node (node (lf 1206980094371930122) (lf 16107462768) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 93696104730989123407855638) (lf 14227767342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16644776148) (lf 1062957271447494724) (lf 16644776148) (lf 16644776148)) (node (lf 141304224653501) (lf 1098997068280528946) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5838921751) (lf 10469212184) (lf 5838921751) (lf 5838921751)) (node (lf 106115557073053) (lf 138555109113976) (lf 106115557073053) (lf 106115557073053)) (node (lf 134156258156740) (lf 7231790284410349322248) (lf 134156258156740) (lf 134156258156740)) (lf 3408153)) (node (node (lf 1237135) (lf 1080958479038808092) (lf 1237135) (lf 1237135)) (node (lf 1477224662940811272) (lf 105014500835340) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 7449927727) (lf 1062957271447273484) (lf 7449927727) (lf 7449927727)) (lf 3490127))) (node (node (node (lf 10000343173) (lf 92369915854888) (lf 10000343173) (lf 10000343173)) (node (lf 129204227498123) (lf 113261241024558) (lf 129204227498123) (lf 129204227498123)) (node (lf 1744981) (lf 1004418176765280294) (lf 1744981) (lf 1744981)) (node (lf 8121131065) (lf 936859778536783908) (lf 8121131065) (lf 8121131065))) (node (node (lf 5435957263) (lf 1117024662070427760) (lf 5435957263) (lf 5435957263)) (node (lf 31339772715033) (lf 131948912312366) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826911) (lf 1098987168514957382) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 972891881070002232) (lf 2105567) (lf 2105567))) (node (node (lf 1946378251) (lf 113261241024536) (lf 1946378251) (lf 1946378251)) (node (lf 1564855) (lf 963883576398102606) (lf 1564855) (lf 1564855)) (node (lf 827433) (lf 7305676339897124077576) (lf 827433) (lf 827433)) (lf 3309861)) (node (node (lf 10805813393) (lf 864776896805077020) (lf 10805813393) (lf 10805813393)) (node (lf 15906513099) (lf 114355585286156) (lf 15906513099) (lf 15906513099)) (node (lf 1056881) (lf 945837291111481364) (lf 1056881) (lf 1056881)) (lf 3375457))) (node (node (node (lf 1122313) (lf 113262785298510) (lf 1122313) (lf 1122313)) (node (lf 4362461225) (lf 16912842876) (lf 4362461225) (lf 4362461225)) (node (lf 134704470319253) (lf 1004411580500721714) (lf 134704470319253) (lf 134704470319253)) (node (lf 2056315) (lf 972891879862042662) (lf 2056315) (lf 2056315))) (node (node (lf 3422773267) (lf 11543904272) (lf 3422773267) (lf 3422773267)) (node (lf 136352328261800) (lf 12483035194) (lf 136352328261800) (lf 136352328261800)) (node (lf 876647) (lf 118761216008272) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 7674737355146901635140) (lf 8658034785) (lf 8658034785))) (node (node (lf 15944730714125) (lf 13825064984) (lf 15944730714125) (lf 15944730714125)) (node (lf 680003) (lf 1135039055815114848) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 972886380290555912) (lf 16040943819) (lf 16040943819)) (lf 3326259)) (node (node (lf 1368103) (lf 1080958479844114472) (lf 1368103) (lf 1368103)) (node (lf 114912858267791) (lf 1004396185324437524) (lf 114912858267791) (lf 114912858267791)) (node (lf 7718199347) (lf 972878684514353172) (lf 7718199347) (lf 7718199347)) (lf 3178861)))) (node (node (node (node (lf 155659) (lf 3473791) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 136350717116456) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396716473473078771728) (lf 122608700391460) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 136905641320661) (lf 9002947938064399990804) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5033385995) (lf 12885426211) (lf 5033385995) (lf 5033385995)) (node (lf 133603213631667) (lf 1080981569856733270) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 909834889686761540) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227619388) (lf 1098997067743658026) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 117108525670533) (lf 9150512881256066826256) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227823600260169882) (lf 138552693194836) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 958565) (lf 1099008064269221996) (lf 958565) (lf 958565)) (node (lf 3318163) (lf 9003074066341757288518) (lf 3318163) (lf 3318163))) (node (node (lf 778267) (lf 1117024657037197336) (lf 778267) (lf 778267)) (node (lf 1035945575865442498) (lf 936823495659749384) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 132507057823917) (lf 129749620129804) (lf 132507057823917) (lf 132507057823917)) (lf 3293509))) (node (node (node (lf 1597587) (lf 548888) (lf 1597587) (lf 1597587)) (node (lf 12349415590) (lf 954855486422417448) (lf 12349415590) (lf 12349415590)) (node (lf 102158438020456222074355730) (lf 129749620613156) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130803) (lf 118759604289572) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154255887) (lf 16643981379) (lf 3154255887) (lf 3154255887)) (node (lf 101717107859607) (lf 16643981358) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569931) (lf 1099000917779185732) (lf 14698569931) (lf 14698569931)) (node (lf 16980549821) (lf 7674692312553558081592) (lf 16980549821) (lf 16980549821))) (node (node (lf 14429642887) (lf 94569274605592) (lf 14429642887) (lf 14429642887)) (node (lf 864795044787617948) (lf 1080963973644025910) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7449927719) (lf 747672307484622856) (lf 7449927719) (lf 7449927719)) (lf 3391773)) (node (node (lf 8191210140627507527822) (lf 100066027552796) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175256455500754599946) (lf 105015708942348) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194319) (lf 936859778536783884) (lf 16175194319) (lf 16175194319)) (lf 3162451))) (node (node (node (lf 1105927) (lf 878301994170105896) (lf 1105927) (lf 1105927)) (node (lf 1053936882281627786) (lf 136350985551918) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 64327135043605) (lf 1098983323579875366) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554745) (lf 1098992666072973348) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5435957257) (lf 6198808649475800924176) (lf 5435957257) (lf 5435957257)) (node (lf 66524816023593) (lf 116560447045686) (lf 66524816023593) (lf 66524816023593)) (node (lf 778319) (lf 1004417079669555274) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 1062968271664152632) (lf 2056383) (lf 2056383))) (node (node (lf 85232590957988797898440714) (lf 136350985551896) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115557171361) (lf 9150666037728258162766) (lf 106115557171361) (lf 106115557171361)) (node (lf 13282196226605658701864) (lf 7231952413996934955016) (lf 13282196226605658701864) (lf 13282196226605658701864)) (lf 3260711)) (node (node (lf 303139) (lf 8855392004271011168284) (lf 303139) (lf 303139)) (node (lf 1712325) (lf 122609640030220) (lf 1712325) (lf 1712325)) (node (lf 1153054011731837136) (lf 7748380189865518874644) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3490145))) (node (node (node (lf 1677860873) (lf 117660831809622) (lf 1677860873) (lf 1677860873)) (node (lf 7583834159) (lf 100067101638710) (lf 7583834159) (lf 7583834159)) (node (lf 134704738771141) (lf 1098976173398417458) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389615675) (lf 9002812842170206535722) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013707411) (lf 94567664451600) (lf 12013707411) (lf 12013707411)) (node (lf 67623924949035) (lf 113262583201856) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 1062963868517261392) (lf 1892581) (lf 1892581)) (node (lf 8657838145) (lf 7674755369545411149892) (lf 8657838145) (lf 8657838145))) (node (node (lf 10478020867438799962124) (lf 16107044888) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1728707) (lf 74773166129160) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 8707800026287440527368) (lf 15772246187) (lf 15772246187)) (lf 3522871)) (node (node (lf 56628003266567) (lf 819747494782418984) (lf 56628003266567) (lf 56628003266567)) (node (lf 8781650092566125297862) (lf 1004411578487455764) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662515) (lf 7453331363877431509012) (lf 16443662515) (lf 16443662515)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 94568939913232) (lf 1138821) (lf 1138821)) (node (lf 2751782921) (lf 8855256902879259574312) (lf 2751782921) (lf 2751782921)) (node (lf 16174948497) (lf 111063492804644) (lf 16174948497) (lf 16174948497)) (node (lf 9298276040563618513108) (lf 9003074038853966594068) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11476885643) (lf 13825064995) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376620322978) (lf 136350985551968) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798002144061472918) (lf 936856487451033668) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067245757) (lf 972885283597484082) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 116558232961156) (lf 8855401004873196158992) (lf 116558232961156) (lf 116558232961156)) (node (lf 68723570860061) (lf 14630518874) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 74769206706184) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 972892982192259152) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 92369446043676) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 122610043125768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484325) (lf 882806686598234124) (lf 16980484325) (lf 16980484325)) (lf 3162443))) (node (node (node (lf 1409359877) (lf 131948912074776) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 1080956277062631464) (lf 1400875) (lf 1400875)) (node (lf 133604958691475) (lf 860285396503117862) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880279) (lf 909834881834975268) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 1080969474624847936) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925158) (lf 100062001020974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 936857586962661446) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 7748515317645549535288) (lf 1056879) (lf 1056879))) (node (node (lf 31337759285257) (lf 864783491727163416) (lf 31337759285257) (lf 31337759285257)) (node (lf 1135012671898615964) (lf 954868680561950784) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16040911015) (lf 936823494652755976) (lf 16040911015) (lf 16040911015)) (lf 3359007)) (node (node (lf 4362346525) (lf 116558702215196) (lf 4362346525) (lf 4362346525)) (node (lf 14698537163) (lf 107758515421196) (lf 14698537163) (lf 14698537163)) (node (lf 1974385) (lf 129756868476940) (lf 1974385) (lf 1974385)) (lf 3293523))) (node (node (node (lf 10134560903) (lf 107213658783784) (lf 10134560903) (lf 10134560903)) (node (lf 12617883818) (lf 12886310976) (lf 12617883818) (lf 12617883818)) (node (lf 119311307530437) (lf 1004410480452206634) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641107641) (lf 1099008059235991588) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 87970662170760) (lf 774711504548462608) (lf 87970662170760) (lf 87970662170760)) (node (lf 11511308769138242289688) (lf 131953610063926) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1585337444088922192) (lf 118760812568650) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 1958111) (lf 972885284268572732) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 113254932529176) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231151800) (lf 981901273442500692) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742795) (lf 972878683709046792) (lf 7315742795) (lf 7315742795)) (lf 3309867)) (node (node (lf 1368227) (lf 94569274654760) (lf 1368227) (lf 1368227)) (node (lf 129756332376260) (lf 129755190755340) (lf 129756332376260) (lf 129756332376260)) (node (lf 140753663541456) (lf 9002776801278559600660) (lf 140753663541456) (lf 140753663541456)) (lf 3260771))) (node (node (node (lf 92918464454791) (lf 131952939393136) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583637521) (lf 1080966176693944378) (lf 7583637521) (lf 7583637521)) (node (lf 14295802005) (lf 891817741928415288) (lf 14295802005) (lf 14295802005)) (node (lf 16980598971) (lf 7305793452179133595690) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013756563) (lf 100065222246416) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 12885688384) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876131) (lf 118761349439570) (lf 1876131) (lf 1876131)) (node (lf 17249018097) (lf 8707800059272789360708) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361557) (lf 1080963973643681816) (lf 10537361557) (lf 10537361557)) (node (lf 11953940565910645915652) (lf 74773166325768) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1639371844329750628) (lf 828743699054886924) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3506491)) (node (node (lf 88859811084653856798556166) (lf 92365419561000) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092016033906830) (lf 118760074805268) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 7305793440084505690132) (lf 16846315699) (lf 16846315699)) (lf 3309941)))) (node (node (node (node (lf 1138823) (lf 9664225296) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 7822284270745919422504) (lf 31338833158153) (lf 31338833158153)) (node (lf 63227757764691) (lf 114355585286180) (lf 63227757764691) (lf 63227757764691)) (node (lf 1135041812513980628) (lf 936839987327189028) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 15944059559947) (lf 14362894422) (lf 15944059559947) (lf 15944059559947)) (node (lf 1499191) (lf 12214255662) (lf 1499191) (lf 1499191)) (node (lf 14564376788) (lf 1004418178778546244) (lf 14564376788) (lf 14564376788)) (node (lf 141304224719085) (lf 9002920932959310135346) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1677910035) (lf 9298275985030361579536) (lf 1677910035) (lf 1677910035)) (node (lf 106115557187741) (lf 16643981408) (lf 106115557187741) (lf 106115557187741)) (node (lf 6778560549) (lf 118756382703624) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 1062968273408983122) (lf 3277077) (lf 3277077))) (node (node (lf 1826977) (lf 8855193845887406506012) (lf 1826977) (lf 1826977)) (node (lf 581641) (lf 1099000913752653832) (lf 581641) (lf 581641)) (node (lf 9298240007368016167084) (lf 891820483057057804) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342667))) (node (node (node (lf 4630618117) (lf 10469531676) (lf 4630618117) (lf 4630618117)) (node (lf 10994736874783047434250) (lf 9298239969427482083368) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8043744303020015894674) (lf 882810541465698342) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577650871) (lf 1062957271447273508) (lf 16577650871) (lf 16577650871))) (node (node (lf 927820697673220230) (lf 119857706958938) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1515577) (lf 113256140750894) (lf 1515577) (lf 1515577)) (node (lf 2072789) (lf 122610043633734) (lf 2072789) (lf 2072789)) (node (lf 115457138689183988937637950) (lf 7674737348549831868472) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330428900450345598984) (lf 11543101464) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516151) (lf 9150666030031676768320) (lf 516151) (lf 516151)) (node (lf 1108016365720617126) (lf 7231871349203642138632) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3178789)) (node (node (lf 6509830169) (lf 136349911810076) (lf 6509830169) (lf 6509830169)) (node (lf 129207314800843) (lf 122608834625548) (lf 129207314800843) (lf 129207314800843)) (node (lf 8657969261) (lf 828743699055018004) (lf 8657969261) (lf 8657969261)) (lf 3424599))) (node (node (node (lf 13355835527) (lf 13087637550) (lf 13355835527) (lf 13355835527)) (node (lf 15839232173) (lf 14631141466) (lf 15839232173) (lf 15839232173)) (node (lf 16443416787) (lf 118760074985514) (lf 16443416787) (lf 16443416787)) (node (lf 9445854497302812229816) (lf 7674728331454972461094) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 114359947894920) (lf 7084306408210998558736) (lf 114359947894920) (lf 114359947894920)) (node (lf 136902151184553) (lf 113262180548666) (lf 136902151184553) (lf 136902151184553)) (node (lf 12987084341976450596896) (lf 1098989367538212938) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067577) (lf 8707800054874742849596) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 138546786975768) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 1080981565830070358) (lf 1597507) (lf 1597507)) (node (lf 16040960235) (lf 7674728314962298044424) (lf 16040960235) (lf 16040960235)) (lf 3309873)) (node (node (lf 1315106069458231330) (lf 927836092513239080) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 100949364644900102929432590) (lf 134155384815628) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255348851) (lf 7305739396888977145876) (lf 8255348851) (lf 8255348851)) (lf 3211625))) (node (node (node (lf 756683911430455428) (lf 1335342) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1369155863667081232) (lf 105564659777600) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 1761367) (lf 122610043519032) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 7453376411968333201450) (lf 16846250171) (lf 16846250171))) (node (node (lf 1220629) (lf 116557896908816) (lf 1220629) (lf 1220629)) (node (lf 138001394393259) (lf 13825212494) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 1098993770618060882) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 1062968272469459012) (lf 3162371) (lf 3162371))) (node (node (lf 12684894365) (lf 105559559241752) (lf 12684894365) (lf 12684894365)) (node (lf 1630279) (lf 882810539452432392) (lf 1630279) (lf 1630279)) (node (lf 139104396091627) (lf 945837291111350284) (lf 139104396091627) (lf 139104396091627)) (lf 3375425)) (node (node (lf 819747502366670982) (lf 100066832859176) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5436465169) (lf 1098959680724262932) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867123) (lf 9002893894868871446548) (lf 68727597867123) (lf 68727597867123)) (lf 3506553))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 548869) (lf 548869)) (node (lf 1384489) (lf 117659019165736) (lf 1384489) (lf 1384489)) (node (lf 6510223377) (lf 103360468844580) (lf 6510223377) (lf 6510223377)) (node (lf 13724936101522781798484) (lf 9002920916466635718676) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1006739467) (lf 12214362166) (lf 1006739467) (lf 1006739467)) (node (lf 11289920813158002606098) (lf 113261241172046) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804250415303) (lf 891820491177246788) (lf 135804250415303) (lf 135804250415303)) (node (lf 70926889558125) (lf 8707773023381373927466) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10182981044251920580612) (lf 138548129792016) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150620029098) (lf 14227865684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8929278100447367282850) (lf 134154915668084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 8707800060372300988486) (lf 3260675) (lf 3260675))) (node (node (lf 778273) (lf 1080977167783411736) (lf 778273) (lf 778273)) (node (lf 98531217821735768159698950) (lf 1004411577682149384) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726061) (lf 107756703219724) (lf 15906726061) (lf 15906726061)) (lf 3178821))) (node (node (node (lf 1335435) (lf 11544059928) (lf 1335435) (lf 1335435)) (node (lf 335881) (lf 9298023796645367906344) (lf 335881) (lf 335881)) (node (lf 102157552558725185994768402) (lf 14496292900) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147447) (lf 882806686598234148) (lf 8121147447) (lf 8121147447))) (node (node (lf 1206980094170578948) (lf 16107044931) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 93696104730989123407757334) (lf 14630469678) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 1062972120760156228) (lf 1794139) (lf 1794139)) (node (lf 17249050813) (lf 9003074055346641010738) (lf 17249050813) (lf 17249050813))) (node (node (lf 12282159251) (lf 864776894657298456) (lf 12282159251) (lf 12282159251)) (node (lf 139101174472877) (lf 8855301946572114755638) (lf 139101174472877) (lf 139101174472877)) (node (lf 1892455) (lf 7305577260705321746440) (lf 1892455) (lf 1892455)) (lf 3424537)) (node (node (lf 1564823) (lf 10469359644) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 122606686879756) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 1098986069003108364) (lf 7449731119) (lf 7449731119)) (lf 3211601))) (node (node (node (lf 13221568645) (lf 11274616867) (lf 13221568645) (lf 13221568645)) (node (lf 129205167022219) (lf 116559775957038) (lf 129205167022219) (lf 129205167022219)) (node (lf 64327135158341) (lf 118760074952742) (lf 64327135158341) (lf 64327135158341)) (node (lf 8658034745) (lf 945870276460675108) (lf 8658034745) (lf 8658034745))) (node (node (lf 1140957193) (lf 702640708586242064) (lf 1140957193) (lf 1140957193)) (node (lf 66524279136297) (lf 102266795671606) (lf 66524279136297) (lf 66524279136297)) (node (lf 794719) (lf 1099000917913403462) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 8707800052675719594040) (lf 2105535) (lf 2105535))) (node (node (lf 3959660571) (lf 117659287601176) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 981897974907617358) (lf 1581121) (lf 1581121)) (node (lf 991345) (lf 7453250292487068925960) (lf 991345) (lf 991345)) (lf 3326245)) (node (node (lf 12953329821) (lf 8855301932278463594524) (lf 12953329821) (lf 12953329821)) (node (lf 1663173) (lf 122609505796108) (lf 1663173) (lf 1663173)) (node (lf 925777) (lf 118757188206612) (lf 925777) (lf 925777)) (lf 3408225))) (node (node (node (lf 13745036271623) (lf 116559776604244) (lf 13745036271623) (lf 13745036271623)) (node (lf 3154452497) (lf 864791195556511798) (lf 3154452497) (lf 3154452497)) (node (lf 14564368581) (lf 936846585403932722) (lf 14564368581) (lf 14564368581)) (node (lf 8389615731) (lf 9002956955159259398182) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570453523) (lf 819749699845537808) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 131953878499386) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 118761215221840) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 972886384317087812) (lf 8658034753) (lf 8658034753))) (node (node (lf 33537051025429) (lf 14227767320) (lf 33537051025429) (lf 33537051025429)) (node (lf 1614019) (lf 107764958093380) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 8707754990291166740488) (lf 16040943787) (lf 16040943787)) (lf 3359031)) (node (node (lf 30239724216359) (lf 1116987276863143976) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532717255) (lf 882810540257738772) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896691) (lf 8707691946493453205524) (lf 16577896691) (lf 16577896691)) (lf 3244397)))) (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 138549740404776) (lf 2751782949) (lf 2751782949)) (node (lf 16174948559) (lf 108864469516324) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028069) (lf 972892978165727252) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5033517067) (lf 12886237248) (lf 5033517067) (lf 5033517067)) (node (lf 133602945163411) (lf 119858310938714) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061571270) (lf 909834883244310596) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020102025499227553852) (lf 972878686527619122) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 85771907383428) (lf 9298086833846011674640) (lf 85771907383428) (lf 85771907383428)) (node (lf 1548349) (lf 14362083414) (lf 1548349) (lf 1548349)) (node (lf 827461) (lf 1099008059235991647) (lf 827461) (lf 827461)) (node (lf 3293449) (lf 972891882277961802) (lf 3293449) (lf 3293449))) (node (node (lf 188431) (lf 1135039055815114776) (lf 188431) (lf 188431)) (node (lf 963883583311200390) (lf 1004417075240370184) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16980517101) (lf 134148203511820) (lf 16980517101) (lf 16980517101)) (lf 3342661))) (node (node (node (lf 7158066364012550996100) (lf 1597464) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342758024) (lf 8855392010868080934952) (lf 11342758024) (lf 11342758024)) (node (lf 120410953392339) (lf 129757338239012) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130791) (lf 936852081955274788) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301739535) (lf 16912449603) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669479) (lf 16912449582) (lf 135802102669479) (lf 135802102669479)) (node (lf 16846119123) (lf 909835989198389318) (lf 16846119123) (lf 16846119123)) (node (lf 16980484285) (lf 972880885953560632) (lf 16980484285) (lf 16980484285))) (node (node (lf 14429905047) (lf 92362064068632) (lf 14429905047) (lf 14429905047)) (node (lf 1135012671898730668) (lf 9298239977124063477814) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7986798631) (lf 828737101985251336) (lf 7986798631) (lf 7986798631)) (lf 3440925)) (node (node (lf 1318945) (lf 102265050841116) (lf 1318945) (lf 1318945)) (node (lf 12175328513094792527882) (lf 105015977410572) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943823) (lf 118761215098892) (lf 16040943823) (lf 16040943823)) (lf 3195219))) (node (node (node (lf 2617319431) (lf 864783498371137576) (lf 2617319431) (lf 2617319431)) (node (lf 8633913990596238000266) (lf 138550008840238) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1531270608053633044) (lf 1099000915765919782) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905775325369) (lf 1098993765584617508) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 82209907356971112272592904) (lf 85771570872336) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 66524816023577) (lf 117659958689846) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 945866978798223434) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 1098997068683182136) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 138550008840216) (lf 10537361555) (lf 10537361555)) (node (lf 141300197728441) (lf 8043744303011894837332) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925227) (lf 7305739390291907379208) (lf 1925227) (lf 1925227)) (lf 3309863)) (node (node (lf 319523) (lf 963856088607408156) (lf 319523) (lf 319523)) (node (lf 15906513093) (lf 14497079308) (lf 15906513093) (lf 15906513093)) (node (lf 140753663541484) (lf 9002758786880050085908) (lf 140753663541484) (lf 140753663541484)) (lf 3514795))) (node (node (node (lf 2751602697) (lf 119858310889507) (lf 2751602697) (lf 2751602697)) (node (lf 7583686673) (lf 1080963977670688822) (lf 7583686673) (lf 7583686673)) (node (lf 119311307415701) (lf 1098976173398679602) (lf 119311307415701) (lf 119311307415701)) (node (lf 8255135803) (lf 7453313361573549899818) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161191059) (lf 1080958478233501712) (lf 14161191059) (lf 14161191059)) (node (lf 94902964506261946789871642) (lf 116561118134336) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925349) (lf 1098992666073096272) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 972888583340376132) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478020865789331144716) (lf 16643981336) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1613893) (lf 122604673400840) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 1062968268442927112) (lf 1941613) (lf 1941613)) (lf 3277113)) (node (node (lf 56628540137479) (lf 864783491727212584) (lf 56628540137479) (lf 56628540137479)) (node (lf 8191291231262545068174) (lf 909808494965243924) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880275) (lf 7674692292762348781588) (lf 16577880275) (lf 16577880275)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 107213927612432) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 9150404808059149271080) (lf 3825541157) (lf 3825541157)) (node (lf 131955422773392) (lf 111057050353700) (lf 131955422773392) (lf 131955422773392)) (node (lf 1135043461982863588) (lf 828753594659684388) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13624369291) (lf 13825065027) (lf 13624369291) (lf 13624369291)) (node (lf 1089971177395601554) (lf 138550008840288) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798001593970114710) (lf 936856481008582724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599021) (lf 9002893911361545863218) (lf 16980599021) (lf 16980599021))) (node (node (lf 954848892909928580) (lf 981863890047156240) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723839311901) (lf 131956025983066) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693605) (lf 828737101985054728) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 1062968273274765392) (lf 3326221) (lf 3326221))) (node (node (lf 1319063) (lf 6715371533333206204444) (lf 1319063) (lf 1319063)) (node (lf 581701) (lf 1062924286098661384) (lf 581701) (lf 581701)) (node (lf 139104127590573) (lf 936849882931986444) (lf 139104127590573) (lf 139104127590573)) (lf 3244363))) (node (node (node (lf 2483101701) (lf 131954482479128) (lf 2483101701) (lf 2483101701)) (node (lf 32438747488267) (lf 1116985074618466344) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410953375891) (lf 1004400584578973734) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 936856480001851428) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892722831) (lf 116559172075604) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925142) (lf 1135007169977434158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794261) (lf 936857580520210502) (lf 1794261) (lf 1794261)) (node (lf 1056863) (lf 972885284000137272) (lf 1056863) (lf 1056863))) (node (node (lf 10330320810210796666888) (lf 92365419511832) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1564735) (lf 8855392024062220468288) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 118756382900232) (lf 16577781959) (lf 16577781959)) (lf 3473695)) (node (node (lf 6509830173) (lf 117658213859356) (lf 6509830173) (lf 6509830173)) (node (lf 15772278987) (lf 122608700391436) (lf 15772278987) (lf 15772278987)) (node (lf 7584211053) (lf 1099008059235991564) (lf 7584211053) (lf 7584211053)) (lf 3342675))) (node (node (node (lf 11208302727) (lf 1080956280485314600) (lf 11208302727) (lf 11208302727)) (node (lf 15839109290) (lf 13825835086) (lf 15839109290) (lf 15839109290)) (node (lf 134704738771155) (lf 891817740988891178) (lf 134704738771155) (lf 134704738771155)) (node (lf 141303956054201) (lf 7453250308979743342630) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 114358941237384) (lf 756683905322778640) (lf 114358941237384) (lf 114358941237384)) (node (lf 106115288719529) (lf 136351656640566) (lf 106115288719529) (lf 106115288719529)) (node (lf 1585320401457250336) (lf 122610043666506) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 1958079) (lf 7674737350748855124028) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 6442827800) (lf 12550627475) (lf 12550627475)) (node (lf 9445602264933595545760) (lf 1080980466318442580) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742763) (lf 8707691939896383438856) (lf 7315742763) (lf 7315742763)) (lf 3457327)) (node (node (lf 1400995) (lf 11544100904) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 129749620613132) (lf 1695823) (lf 1695823)) (node (lf 140753663525072) (lf 7748434233061047418900) (lf 140753663525072) (lf 140753663525072)) (lf 3309923))) (node (node (node (lf 92918464454789) (lf 138550009159804) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583834129) (lf 927847087897952320) (lf 7583834129) (lf 7583834129)) (node (lf 16443416725) (lf 1004411580903374904) (lf 16443416725) (lf 16443416725)) (node (lf 16846315739) (lf 7453367404769078444074) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161240211) (lf 102264245534736) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 131954281152576) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925351) (lf 122610043732050) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 9002947964452679057476) (lf 17249018049) (lf 17249018049))) (node (node (lf 12684861595) (lf 1116992771199516696) (lf 12684861595) (lf 12684861595)) (node (lf 15369674949) (lf 122604673597448) (lf 15369674949) (lf 15369674949)) (node (lf 1639378441600868458) (lf 846758097832804364) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3522875)) (node (node (lf 88859811120682653817520134) (lf 1080956277062221864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712209) (lf 1062954525352886292) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 7674728321559367811092) (lf 16309182643) (lf 16309182643)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 13087408144) (lf 1204359) (lf 1204359)) (node (lf 3825541157) (lf 7896071247040891846696) (lf 3825541157) (lf 3825541157)) (node (lf 63228026200147) (lf 122609505796132) (lf 63228026200147) (lf 63228026200147)) (node (lf 1135043461982748884) (lf 118758396182564) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 15944059559941) (lf 14631329882) (lf 15944059559941) (lf 15944059559941)) (node (lf 31339772796967) (lf 12482723886) (lf 31339772796967) (lf 31339772796967)) (node (lf 136354006221012) (lf 118760409915460) (lf 136354006221012) (lf 136354006221012)) (node (lf 17249050869) (lf 7748569357542543196210) (lf 17249050869) (lf 17249050869))) (node (node (lf 1677910023) (lf 756690501989793816) (lf 1677910023) (lf 1677910023)) (node (lf 139101174472891) (lf 16912449632) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443613413) (lf 666607514057605128) (lf 16443613413) (lf 16443613413)) (node (lf 3293461) (lf 1098997070428012626) (lf 3293461) (lf 3293461))) (node (node (lf 1269911) (lf 11544002588) (lf 1269911) (lf 1269911)) (node (lf 663621) (lf 105013292728332) (lf 663621) (lf 663621)) (node (lf 1957999) (lf 936856480001851404) (lf 1957999) (lf 1957999)) (lf 3359055))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (node (lf 10994736881380117200906) (lf 1409070) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929188018558074372242) (lf 1004410480183771174) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2039929) (lf 1098986069003108388) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 119859854442586) (lf 1187857) (lf 1187857)) (node (lf 35737953558569) (lf 1080977167783411758) (lf 35737953558569) (lf 35737953558569)) (node (lf 1745053) (lf 1062958376529264710) (lf 1745053) (lf 1745053)) (node (lf 2105595) (lf 972886383511781432) (lf 2105595) (lf 2105595))) (node (node (lf 10330428900450345582600) (lf 1409048) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516143) (lf 9298239982621621616704) (lf 516143) (lf 516143)) (node (lf 843817) (lf 7305658325498614562824) (lf 843817) (lf 843817)) (lf 3195173)) (node (node (lf 4362346513) (lf 138548935098396) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 111063492804620) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194641) (lf 846758097832935444) (lf 7584194641) (lf 7584194641)) (lf 3473751))) (node (node (node (lf 11208417415) (lf 1409187) (lf 11208417415) (lf 11208417415)) (node (lf 3154468903) (lf 1409120) (lf 3154468903) (lf 3154468903)) (node (lf 14295916693) (lf 882810542271004722) (lf 14295916693) (lf 14295916693)) (node (lf 1121531563521802424) (lf 7748515307749944885286) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1204243) (lf 756683908678221840) (lf 1204243) (lf 1204243)) (node (lf 105565532897448) (lf 116560715481146) (lf 105565532897448) (lf 105565532897448)) (node (lf 843877) (lf 1099000918181838922) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 9002947960054632546364) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698373275) (lf 12214255640) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 1080983764853325914) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 972885280778911752) (lf 16846266603) (lf 16846266603)) (lf 3162419)) (node (node (lf 10773348921001831055364) (lf 954857690277511208) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912858300615) (lf 81370236092436) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852679251) (lf 7453313349478921994260) (lf 7852679251) (lf 7852679251)) (lf 3228009))) (node (node (node (lf 92368171745412) (lf 548910) (lf 92368171745412) (lf 92368171745412)) (node (lf 1466419) (lf 1080969475228827712) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 882810542942093372) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846119099) (lf 7674737340853250474026) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944596496403) (lf 117657408552976) (lf 15944596496403) (lf 15944596496403)) (node (lf 102816351084699) (lf 131955220676686) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 1098993765584724050) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 1098997069488488516) (lf 3187075) (lf 3187075))) (node (node (lf 12684861589) (lf 1080969471201902616) (lf 12684861589) (lf 12684861589)) (node (lf 5839118407) (lf 882780300131205128) (lf 5839118407) (lf 5839118407)) (node (lf 16175177963) (lf 118757188075532) (lf 16175177963) (lf 16175177963)) (lf 3408193)) (node (node (lf 1035927981128999074) (lf 102265856147496) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 62128917192783) (lf 105014500835364) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727597867109) (lf 7674737328758622568468) (lf 68727597867109) (lf 68727597867109)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p28434 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24ea731c15103012ca66e78e670892398a50bc36b0ada141a184c343061125de4bb82cb0582285a4bbca25058a2ca249dc97712760afc4c04fbd81de110203cc01b004601e27ddcfb31f6d3ee6268849e9f6f015c1014fb5899e134421d4fb38a7214d436c428783a60a1a7d8c67506113d763788f5c887f0db421f470f8f861c3a7d7c04500fd0c2e1a1830a9f5b0d0c33a830a9f57071406c4fa98682071c1a94fa39f463e9a11dc1d1011208ea7d3c1d1011208fa7d2c3a1073a3b9a7d1c7510e213e8606580cd1a2d3e7e7cf8fa115920b3c56b4fa185820b2457c4f9f92de257c16189629f3b1b2435f86609f370d0c2f485ed06193e6601e8f96811f0744047823e9f2f14541ba478d8f861e327cac71d020d1c7e3e1871e9f27147c35586169f231ab47c7c4690c311c863bd87208d0313dc27c86809f1b13bc27886809e5f14ec797432986523e2e37983589f131b841a544db898e1ba420584da9f0f07241ac4f8581121c323d9c5130f653e0e3a8873c8ebf023c11e40dd8ffe1d7a06bc0dd0332035a7c0cf810a36145c7804f819c7a144c71f4f7f81f2110a152c33d05490a3e0178f31051e0ada7bec7c70e5b201439646718ce619c4283420183aa0802797c1d51e5d0d6e1a086f705b20d6a7bcc34106b53dd60e480dc9ebf1e0c3e6c7cf0f9919be337814b05e13d762d486d89eb7133c1a1867f0db13d1e2fb80f9052d3a3e0e480d48e0b1134070810883c3025427e84fb09ee09440ab802e819307846aa8e2d04423d6c2848f5d03be1d0438287131d1e3b0c6cc808b014603247a34f5d83c2198e3ca8d548cbf198c360865e9eb700dc7164e8f9d1e0f1c75b4f599eda1d02747c1e10742355272dc163021d1f9e3dd880b0e451e561d08eb68e1b00cc06480a283c31c3476685211d6e3d740f047498436077a386ce2d0ade07843ca85250e1a15547ac470d83c23b0c6cc80991ce2155c0e685091eb61bfe7af874083c338b410d8e2d0dfe379401f81cd0a1207843a087050fce1c3475b85211eea3b3237fc74909ea13cc3ca8ecf1c5a1c3475b8047005e037c0e6850909de03b474785e11ef21cf437f875f05120b9c72d82511ce13dee05f807a9cb7396c3868eb70a423b2611a82569cb738b43ca8ecf0e921c3475b85211d9a13d42798047005e03b474780df039a17842848f790e7a1bfc3af828905ce0a1c14e87d301de3b241b284ef09da093c738855709d614ac1028e5a9ef3078c6cc4f77843638b20f1c1cd03c53dd61e683c71d8a3b0c7b9c5bf1ecf15542ba470d9c5a010c1af81cd0f2a3b3c2848f67008a37943868f529ecf38b402181cd0e921e54767850909ea13cc0178f730e1b1e3438687451ecd3dce1af8f5306ea379422380ef1d913dae34585768e931d24716803b1b311d2602b8e5b0e923daa7b8c3971d6d3dbe3c48f6d8fee1f9a7b5c1cf0a1238b410781e08e9338b402680591d7e1cf437f874900ae396c0e78529041e07d47b5825f1ce13dae27a84ef049a3dac2cc8ecc9ed7016475f852900ae396c39e86ff0e9201340e7820f03ee0a743e983610f2a14242b7852507363b147b584eb0aaa0f047614f6b803e3b3c27a84f10bc20a5c7474f6982c604423cace2d0a463adc02181cd0a3e3b3428484f309da0e7c1cb83a11d8a3afc6aa805907220f7c76185550f2a3d9e10d81e08f2b1cf437f87950a463adc1af84f309da3d9c761839707423afc6aa805907220f5c1d7808b1b313d9e2918eb707863d8a7b2c63d025e0ada7aecf5d1eca3b0a7aecf691ece36643c487050e2614240428f5d01453da60218e2c9ecf0d7c28484ed010a00a400e8f671d9e147c7668e2d0aaa0e5c75f839107ae0ebc3ca86ff0e7a1f940ef85490ae93d9e1af850906ea11147a984471bca3b247b3802909e20094220815d087e13b400e801518f631f41c8848d017206b40bd81169ecb3d947b3c3971d7d3d962768029003a0e441ef8f63873e3b127b0c7950ffe1e1a7afc7050fce3d5a7aec78d0e1a1d1471680bf003a00540ef820700fa031c6aa4f5b9c5a078e01d81e29eb31484766850909da02141b183cd1d8a16fc7ac85751e7e0eba7acc029003a0f5c1ec83911d7d3d5e2e085749eab007400a807a9ea71464020844d06e93d4622580e302113d3e28d81e29e9b18f409784929e9706dc0c984d90e6a202c3e24f4982121c763a187ed0e393d1e1e68ec49e8b1e543ff87108ffb1ca43e787fc8af711c40414119881e044e2d685d28107046400b81128103020c00980808aef15ec27085768baf3d0c08745d18ba21b0c2eb4f4381d603a40d64f2b83b23caa1f8c4d307e11f763ff87948f231bfc3c847518ffe1d423d9c68b0af11c2638487b28e031c043ee47638e121d8a3b0c7970fee1ec23a5c74b10021d827a0c5791e7f1e543ff87e49e7b20043a5479b8e1a1e6a3a9c74b10021d4a79dc7ff0e913ce61b3837a9e6f03bc22c81169e6b1f2c38cc7ef0e313cce094812d005d3cc60958127005d0d661a083589e5f018c1014f2d81da0a5a30fc07500ee00ba30cc61f09e21862795c0ed0bda0a5a6b2c39707423592794c2a905c1077e0e681de9e4f075427c828d0409347e076802f0a060a6268ac05b00be06b2689cd151a2600cc01b8d709a27345468f803b1a25345601a8039007e3452792c1c30695) (ReplayFast.packedGroup 6 0x44c801501b8c6a1b6280cc5a707b517c62f886d8a02f071c80ac6f906b1404e380873ea023166c12e500f80b201ea806c67d0615402e37e873d0e9140260d990070b4b0c542d250078dbe1372802ca632007164c12e4ff98e4e1f2426b4fe984de2ab2179c66d05e52ba62b1824a82273fa457c896f0376044c531414b8a463ce2089cff902260c3c19583210b262c945748b1d04ae08d40a550018df217527ffc68f0fb21dfa7fec77b0fa93fee3de84809ff32c847a78fe99fd2044a7fbc1c100da3fd626e8fd302793eee03281e5045d383e2c78b0b882a1742089ca63163a044c1938af9064626f4574896f1c1e12f45854f5d86963d7409e4b0181620f72089c11314c522b633f84b482272c045908113115710547f547f78b1a141a089cb01137a2c9458e890502262be41358aac8c5318ac092848082272c8436f81b7061e22b445586f906362ba408985a58cda051c19d86df036e131c3e287c70ee61cb43ec82f305e205ac0b6868f0d1a1fdc04485570bc203842ba87e50ea2037439d823d050e18a42d287d2960326f45928b1d16023d3e57c826d15592c0636f81b71e9e24140e48b011f753d3e36f8f4f09b53fce31482869fe319e40ab82910619201e39381388e671ccc4034b0187ee036405b83fb16013fbe7df85ce9fdb094412b4feb8b2617427f4c32514c52c6602b8200829719b436f84bb1632052c17987750f9a3f6249dc93b09b93f9e0d8896e8e4b1c9409b4fe58a2e3f8e7eb8f590af13f860e28f969fbf0ee404d4fdd880a2c727edc10302d53eee7a784dc9f2f02dc06c41198b1e04627c4cf5f09b91c9639687249ebb1ca43c1411389ba0fdc20283f916422c042c981129e9f1f1c3ec87c50ee60c3c18d8ae9028e19b4179868f1e9708d42b782569e4b1c243c544ab8cd612aa68fcfd912771a3c499c7d90f8d203e3c68736901b11ac041480b8e161f12404c1c71ef1201602980550359200e0c987d4900316b41f944eb8fae13aa3ffc6df1fb11dde3bb87d08ff703e42fb82988fef1a34289868e851f0d1414747f3898e3d2a3f7c1d51f75136637284d88fdb076468f46738ce63d723e7c93312751f0e19c8f888ebf0d7c7cb455b8ab61d7a3d2c03f1e9d1c160208704850b074c14241db839a076a11fc1d1047d08f60e8823c87670d8c1d942a7867a0a9a0fbc1cf03ed07ce0e781f283eb073c0fa41f1839e07c21d7c363075d0a8e19e82a284c70cfc13141dd839a0772144c1d305111e1619c8f2486970ce41a5437586be0dd2214c36508510e1e1b08386884b0d94212442d86ca10b2213c365084d0f6e26683da8e571e1439547778f0a1dda3b6c7850ed9064e3e781928e631f3c398477b8f9e1e92394c7cf0e5105363bd814c8e8f1dec3a347178ef61c5a3b2c77b0ec900463e180108f571f0c3d547158f861c523dac7c30f691e8e3f787a28eaf1fbc3ab47b98ff61ee23dec7fb0f791e4e3fd87928fb3201440147c1900a1f023e9c80b0fa51c2e405870a8f77202c3dd479f90161e7a3b9c80b0ee51d9e40587668faf1fb43f9476f8fda1dba3cbc7f70f2d1d6e3fb875a8e271fdc38947a790021e9a39dc7ff0e751bf63ff86fc8f5b1ffc3d646bd901a1af23eac80f0d791f4e40486bc89d71f54275473b8fa613aa39cc7d909d51cde3eb84ea83271ce40c947358e6e064a395c73b03251c2e39a8192829b1cac0a640118e160042383c70700211c0e38180108dfb1bf400842ef86760bba178c33b05e10bce19d82f289571324255447f899611fa240c4cb09010f7626683dc875b0d8c1d643b186c60ec21d5c363075510ae1b2842a9fb3131c26c44d5898e135226bc4c709ad397e0e18e5e86f70d9c1bd4fb783aa3eda50bc1d7142d3ec61a18fb09f7b0db47de44db8382136a047c55b011d3dfe2fb8f7e9ea70d7c7a94fd78a2e078a337c33b0cdd0fd626983f48493075c124424d83ae0932125c1d704950efe1b583be9e5b076479643ef89a60fba1f6c4d307d90fce26983f2856b0d1415a42b9868a0ae215dc345057510ee1b6843a861b0d0c186430786860c1a182c3430609080e0ea820283ff07540ff420583aa0812127c1d7049d0a4e0ec8292852f076414b444386da110a21ec36d087907f60ea81fc87270da41c9449789a2125a24ac4d10929124e268849285670d1415942b7868a0ada14dc1d905350a560ec82948533076414c425183ae09421cac36907290e461b48390871b0da41c6438f86d20e3a220c36d0881123e268848e89231344248435586820d521abc34106ad0d4e1a08352896b133c25a4fc986d23f227dac36d1f690ca60e383289e9b13447a64f4783b23d1a7b2c3451ec9036e06d805b04013f5609c8fd38f921c9e3fd87269fa303bc08b4fcf89f2185a3b4c7fb0ed1372e0a981809653372c5944fcd838e0d623fac71f0fe93f2e2be85890a0d3f26031853b07293f1e27d80230401397e26386ed09b1383e376810312ee3df47e34dcd9b9a112c2238df89b9b383c2268ef89b97372c6e6844d1cbd372e22584471b953f1e0da83111f8b051c0b54fc3816606b27e0c1b70fa205ac399c7850e65137626384dc86f7011c1bd4fbf8b5616a42834e678f921fe63fd87f892ef131c0db84d8926725dc7338935058624ca733c2cf059228424bbc2d1058e0b344b9493b92ee)) (q (ReplayFast.packedGroup 6 0x2e0c5e181df0dfe1d047b68c4d0aae155462b90c1195d2f0e10d8c0e8dff2e0c5b58c0f0a22077c3a08f6d073631342ab85550dfe316c8608cc88dff0f3437f4b8397062de48598cbf0dfe0e6c1e68cea97070f4c37fcb7921661bfc03283a1190d1bfe5b58c0f0a222de485986ff03be081c83c8b8316f91bfe5b58c0f0a222de485987411eda2f0c1cf8397196a0f4465f8c4d0dfe43125e1c7411eda1d1438a8bb321c2028c06590df07a232525b5cb6b181e00ec0218bb316f2303c01d90b3079e2ee41cd8bc296d72de4607851116d641e410390cb03b92dae607803700762daa865cc0f00761d047b690cb17a9437e607851119463d5c2ab855521bd432e62685570aaa2ea48608bbe981f432c6048b792166303c1cd83cd1835439e02b903aa1972de485990caa1cb17ac21f50e386864372870c0890116437e62990c11919437612e82550ac6094286dc2c9059e299a86cc8e521af28fc1358a5497070e5c1d08b82990f321c1ce8b7c8f7f1e8c3df50d582fe0442869c7010a994346256843aa0f741ec4fe50cf8c8a044a866c4ff0c2d432e1cb8c0ea193004c00f8114a18b43142ab90c118ad32a61a183451952311c62f50c78112028a862d0b3072e32ba37fc55500861bfc3a450c389ee0812860c343217f15b485ec09904a142ee01b81daa1731bf439e81dea16f038c2ef8428a16b133405881928f6b1ed43a250b3868a42c629d80630409424e01f81352125100e39e87450e821f7438a8f6d075e028c2018574a15f18fc25250ad8116427a855c5bf0ae942a624190a780b20e4a852c08b014d428e241849ca1431e341ba509f8e8a1c54053509d8bd6185284dc343068a03e42fb829aa1172f8c0514a7195020b04538507d86862ba25ffc2c305821fd608387f50c092de65bc8bfe9f4f2bdc1358aaa989b142c7ab4c478bda0a52621c31115d530f604480a69873009408a4c3585d2155c7d34be38e261d0258ec04916392e9632a82e096f3422c61c8c3520fa081c1a283410a222e9461e804303b61d0c3eb83a1188e2de4170863f0caa31342f08605089a11142238be31886011484650998d52186284bc5eb0d52187284ac18102d2312e4d889af062626fa620c6af06612e96288908b20fa081c1a2834105c218fc62586d703521b1c0cd83cf174a310406c85d50196171c481508f8e7e1c043a08f6d0a2217048475093820e1c740ed50918c7e0b82625cc4b0b8207743a0873f1eda1c04847c57509ca1532846c0ef0229422e116907ca0ff148c236837a963b148c58e4c39a0fa081c1a1834506820a547a3902d0bda310c5f18c4d089600fc28d81df0e861f5c83f863f05c23e7c61c50898e921814842c7d70e8541f61a2907d06822b2484289fca10f012479c508584ca2a7283ec34506820b7c83e50838a460dea840c5e10c0941fe1a18345052a17642f68605189941f61a0907b18713ef62f58fbca0f741ec15f82c512c541ee49882c1140141e61a2907780ae07f2400c413100141d619d866d0fa541ce0cc81a103011d9e3b3877c887313e41c88439092d17d637a85ce8be317d42f8468f8cda1a3a838c03f03b541be0cc83f0a03302c480c50398d821b3c2e747bb838202bc81c84dc8d6b02bc3df87bb0f461f141ee86b520cd24ce36f8932a04706f40368407204541b605980b5005d41ae0a3866d05e106ce31d82ba82cb06cc3e287cb0e161c640b280cea0d30c941ac50678382101c26e50658392418e16e905ca0c3048c312847ea0bf1d1c39c505d8dee3de282dc227043634ba3b6c4dd054e1db43e8505988ae125a5a6c405169903de16480f6854f0b240908627054d0a8e3b482a2a0af04bc24b5055837a04f207bc121209903ce07b80f30359414e023807ea0a30114088504f802a007403f504d8dca3fd60de8ff4a0970d0c0a981aca093054c18550478d7e1752822c06d204d40967939024969b0fe45a64fdf81723f7a80ec1252039410e2b1824c921b101c1fc890c9017131c091880b09b9410628f8616a07f013c0fb503d80da04f2394c13d0e521daa81dc04500f540e61ed90378f461f2a818c1bd126540b60768292a05304bc24a49339fb224cc346493b8dbe24ea810c5ed1f25407631582a4a00b011403d8ffb803e043a7f3cffb0f411cce399868c9fbb048409c4f4f8a76018c1c94b218e2e1e3a3aac0110ea9241603281e50461044e0898905164119f633e824306152c960228805005d2be67708df1089a3b52556c9331fb124167ee890492ef06dc081902112ed24164828af902262ab41368b21a00a2c8258ec4791e7126f6076811492df093405980d8920b044c4de8905038a40a47d581a10302035c4b780fd00ca3e1c1a98b1d0db60af4531c1bd204526f64de8a6295af1bc42ea49bd822640444de8b24941b090481849bd937a3f9c531811320062c847a78b1d200e3f4c482902901ae044c0e4902f06a62ab459082bd04d2283416b896f15ae04848164fe98f7a1f22482c90514c6407459049059fd2241281ac7bb20671f1426e5031851600ba817c6f91f0d053e0a781510c3d1c1e08f811d050e1d8c38342f3828e0bca816c065027940ae0a78151005d40a68148a6285e70c54179502982260f4412e5027824204f27c5c1c91f1540961588296a0471374810cfd3027d407e38b87eaa03b) (ReplayFast.packedGroup 6 0x244e23b846b07a600ec2888cf717da1e3c386c74703c5106e076810e800b2dcc20d803d0e1a001220fc3d1000f06ac0ce8c9901b2171c48940058daa1b142e788bb006600f467b8c2f000a32745c8910d079a32ec1cd8ce2800b06ac0ce800508ea0f3406c8a8d19d10016285803d000e000400284d1192244b42aa85c11eae1f943ee873b0762177c210841f195a11dc5a94a8d8b7e244e06584d1099e244a45dc46b220122e636286d507a217523c4c3751642029a20dc41b185e15e4386c3d3181915e61e88d0a88372dcc36a86c50ade173c2bc841b088a11d423b8cdf227232b220dccf718321c342e0841a8e1b155428584d31eae1fa438a8f3d017e032c20b8ce2883715bc26884cf186643dc12e8a8b151a106c548457996e632fc60c850b19ee15e43c4856f19ee0f3438647898aaa022c1b185fb0daa1b142b785cf0a1613445f98c9d225a177c2e08f570fca1f7439d83b11172106c45d45798aaa022c267878f0f121c5c2bc4cbf96e611ac65f855519ad32fe5b98475088a142c67b913b19a232441b285c1197e3e6289dcb7308d611d42228ca122731704664513786c61cf43a2878d06ea3274656912d0bbe1cea678c50b19e2313c60fcf7307b21f945aec7dd075d1c3628586d50d8a307c2e68f730e1a2d743f287dd075e0f648868c12a26b133c3a287410e2a15e67b680a70af2058c34184c29233440466b49158a56013c10a81f49227244c48c841b12291c36045850b1ee6407c3864b5d8a1613445c58b91171e022c2aa85bf1ee61f943f487dd0e2a0ebc1d88f3d08022d5c20d8b5ca1ef05fc26784772209342e1d08397073e32e48868b8e99ef117c87b4bf38d8a13443688bf3093a1962600cc011f92304a65ac5ed08ee3dba5f9c375088a3ee45f6cca11a1632d467b4b7396e644dc1e6839b17e52dce5f6910d16e644d41d08beaa26b0f3489a4ffd9ffa0f7289bc39717d544d65f9839b17da44341d18b72a26711bc880513182c6029a897c3a116ed44b626884d30a5614a4895cc3f1f92322a624c4d109a631247e48cbca253011411490fa989f13442698c4f1f92331a893c0591f5d449626884a2a2470124890c5211e71447e8808ca0a23b158c2ce41e38a22078a88dc55518994466076829897b317b45ec4e5b802a009472d511788b243da88ac4d121e743cc30251139ec21d7a888c01709e23ce2887c6551f71421e291846d210d443626884d321e1442e22a837aa213133c2699107813215b41df51058d5a130a881c5ed05312eae5d5878ea203134424e50f589a2133c87a50ff8b1e105a389c58f0b9d1c0e3898702a1fb061426e50fb80ae01fa87bc4d1099e43da87cc5eb1f6943de077843ca1eb0db47bf50f38c7e128a5d3cbbd1f922e9a878c059071d43be1ce84809993155428a8cc89ccf075411644d9898e180426c8e670c9143b6230837aa1831bd433050b98196028a82bcfd70807022c2aa84028e371eb438d503f8e8e3f5a809c1691e921d227c8c24d09ee08027a0d01303bd3cf604580a299fb129460786f50db105560aa84b4981f1294318849c97b30bd414c43af811615541d74bc9873a3c2a5dcc2a904052ebe295903e97571c840834ba98bbe038c0e687a50e7a1d0c3d687d70852181423e84a18c7e12825cfcf951fad2e0e31e90568e97022c2aa8f41075d0c16120815b0609082e073828904161d22273cf3d0e7d0a0e1a1834102fe2eba026cbb3009a2e8c28e8043088a2e0a026c04d176508de28d85e103be0a1c105c0dd0e7907ce105873d03be138c26f82870e9607ca105cf3b01ba33f2026c2831746303c37f80430a3a2eac5cf80e1046e2ea45ec8bad053e082c0ef873d1e76037414384e70bb217940fb8bc9009a01445dc8bcf0686120c1c9843f09ee00941284bd99f2211345e78bd90d5a43027c8c51d00862e0e37f8b83177f08240ef423781c208dc37f8343068a2b3456f90b9154908de070851d008611242268bc9179e2f642f58237175a0ece32a8f90846f1bfc14f820b03be1cf479d80dd0fba0a1c14284e909ce07cc0fb8237009a01445dc8483071e10ec1eb84a7095a0ecc5df50b9846e1474021835f039e079c0f490b8a1d714740218748a197147402190ca975f1ab4198428385062eba85ad0b50fa93dbe3548ba58a3e1872141cba3181e066c0d18bb317562e7c0c080430a3a1d2439e87450e8e1c7c14147058dfe073c1a18ba4850703841af86ff1ede0a7c5d690e90e0a43ac1748283175143ae1af86ff039e0d0c54f81e90dfa021487142838dfe073c1a1834105060c445508ba583d607a439c86fd0a9e02141284705868a0d043828bd9174a2f3a874c3430682437e5298a550622267a865cb830e9143162ab8578a12f147c84b50c18caa18623b2c7650e71428627f86149edf0d0c1a28341158e2b2418889ac99fb07cc2738286981f303c5d14ca99e7607d2607c27f181e147428d8ca899d7010c62d4cc986ea32fe7b78574996b111c1ba4caf8e8a1e347a94c9586860d146234c87804a0a4a039c04f026a01ca62dcb8303bd303e1a18345205a303a62bc6450c09303e5cf8bb300861bfc10781db0e8a1e347a980430dfe083c0ed909b06860d146078c4719f9303e3a2878d178711241ba4b83a1421d125bcc1dd16d73d642ba46ff96d6303c2888b792166))) (q (q (ReplayFast.packedGroup 6 0x45462e08f169c1717047054e1f8422387a8a7c6550a49452e0e1914aa29b06ec8a5c3f91f11452602b80550575451e372913f837a1372471d13f04d209d4471514582423fd28a1c9d70ea709a451f41f58ea607d28a0c25f13a944fe46a826f13a944f61f185b2a27717042e38e4aa27313bc27685b2a26f34dc71d83991c8544d689a8a808ecf0a9c3b3834a85870b0c4a0513584da2932127c2fb049d44b60dd8f88a2573f5426e512586fe120288fc1c31f11445e089911594aa0b3c49f5111834a03527afc0b70b653ba61ce83a11dd11e1672f8f5f0f093e263768f890f093ae60e48f789aaf3ae41d08d569b37355c0638d9a9adb36c40638d6ca21f28fc13788e487b30f6452d48e9a21e09bc13688e8a21f290c13b88e2822f130408b40a988d21292052c655094900060548001014943e652a827313ad43de57b8113059e25b2879c26b149543b62a38112a11f423c4f250bb832a068406a4fcd94ca294c189831514aa3f344cf50b9838a0602855c1231fe9425e02c8390a1270f8c6324cc9807a3322847c54713cd41e6084800d014d41ae0e280d4a0d303842505061803a093282dc307061202541264e1d84223872823c5c114c12de628b8b78841717941054b9f80762e7a822c6cb208d202e0de880a851f140c1474c578a1a315a7b9c41501ad2f0e28b8f72842701045e14073842601ca809c03b2025136636e84d8a06b142c85550318436423a35ac3fd0d691eee20087baa04b017c81250298dbe40c2803c1b920893fde2038ff69f9310547cb47efa0f21fba685cd0b10293ef601d81de9f7300fc0ef4fb5807a0dd27ccc50b1ee53e0e22e90969eff1be47bc4c49825631225d7c215175d3d5e29190ec9e930c548354f09836e401a720c35f1f31156e0e8855a8f4b07343d247858dda1e126b1c4651f79200605b88009ab706540d080d89a230e6c1cf8e329a17099c4214d0583b2075c197833502a60c3267dc5c113c933de112905a99e302242ab823c99c7011408a4b878a1e010c5c34cdf8c7a40a266bc1cd19a31bf439e81da997f071c83442a58c4e0a9265cc4dd206e0f72659c04700f531de03882c520a931ce36786cb0bf23efa48dc061071d10e600f81290871242e485891b07fa10245a4491b921624241fd891a9217101c20283f9121531962998390989f01740d64c4983f20ae2622c1c5016a06b2617cc45073a3114617839b1ab931166228c2f1ab531161d083a31dc930fe1cb839f1c8130ee1cb839f1e1130de29581f49867239452b840114bd30be1cf83971ac5308e2f88298983f134c05b81ac980326c4577810312c52fee1938f8a97db16bc2834be18d960fc25eec6ef0cb12f4e2088bcd816e2e9e0e480d886af071c1ab4b43836e05aa45cc1b702d912862f0828687b31b940de903520c1088611088b9174e2f4c00284a10daa1b142698473078e0f4c1e68cd71a0a173467483d90b7e2d0a5d3c8b90af208825a9c05700f52a462f68616923300fc7a481de91731344234849c8da307343d28f830ab512861108397088a1b4448c803f0a2222e411084d11942443c639821f03be12841cd8c9907a2423c65346d1923200fc45c8445044213442678a91187e32b42258c9d06da3dfc21e8fb518c6037c27c839d17021b44489829d043608da368ccad0d8a1b4432d90cf18e52a461cb8220923322e448c8c0d089a30ca48cc9191172111411090f9072e327248cc8b9088a112488f48b9888a22e427885231f6a2464619844b1845246611088b9088a13c47da85230a420f1c1e6891908962a4245cc44506f622e2548ccdf17ba33c468849198a222f346688ce3183e33ea45cc221088a0e748808b948443088426884d3180108866178be1174e22e462785df12322d4c01b82210a2213442228c4903be1d0c3eb90f2917324645a9822115222dcc61b8c4908e222e41198a04952330dc48c8b5304422fec8498a91189219548924be197c22fb46274be189a2133c1b68f7f17c231146328445089a10f47da91111875319648c8b53044242ec3a187d7189217842889114988b2dcc88b8c4898771344269912a986f1114617d101189130a61c780131e712fee07180e117f62e9c2fb8be0923344346098c29197230bc05f891903c61d1438a800500723cf41e18cb2985f44346148cb909a6105c8868c2919721b5436283d10b9d30a636283f70daa17542e384d318332bfc1fc8b1a97f7134426780df01c6110c5d34bf3889618125f6d0f908ae31225f2ca3507f228aa5f0c4d109a631947e48c36974f13442698c451f9232ea5c3c21f03bd2dee222849c96a713442698b871f922dea590c4d109a60e32548c4d109a631dc7e48c3a951b088485d491989a2134c5d3491384523eda45cc65508e23ee22bcc3971941001e0bf8082800b001c0028be0883f117487c4007800a22ec61440058076001426784d303c61d1438a80070ac20f141e483bf1a16021485c8c98800f078c3a08f6d0a220014884800717ca2fec2ab8f56800f1b5436285cf03c61d143c6803b0a2233dc45c83c70786342c0038c9c800b2dcc00285110076107c0f189130af244046824579839a144401d81e3122615e448c49138e8a1e3445cccf708ea11dc2358bec8af315540458cf7226a111423a8477226d107e48983d319ee22e42bc841f1939) (ReplayFast.packedGroup 6 0x443c53085ad037a47643e2879f0b3e28fc52b8a5123c22c0206dc6c30cde07241ac910f0d722fb443c83f714c216a42d5896f01b6394c25f8e689d1b069406c4e698b5616a49008e69097a0cca734c6cb0d9e0a3490682ba9ca719bc0e4887907ee1b0c5f686b9221e29842d580db0b5225bc75c8359061e4734194861923f2127c3008e8d1ca639a41049140a3f316ac2d486cf025e0aec43984a5092547364cf86e5057a473481948798d8619bc75c8bed0dca06f415e86b90b3e1b3c8ec87c50f3e47142d485ad0b56295c4eb8a3f240247ec58091f914b521de43b88790a0d47e61be812f1706479e8fc8494a38b443c53050d7a3ce2322337c8e50cde435a434c5a90d96054c824830903ae093414692108cdf044c52f893f11ca485c8e9910f0d860d547bc81af14c216b40cb81950d7221a42d585ad0b520c3c36782b704fe21cc90d86e50d96167c52b8c3314a61eec8ec83a70f8a12d43b9866f14b921c6372887090d31b946198a5110d2471290dc28d240148662188492a42f24fc8e982bd0dca0b5c52888e5242b04847fb5213832a0d62908c0291f7d483e28085b2a2870e445c1510fa21e46627e9cfd31fb1443e876910f20ca450a906c19f0619482e0e29209816e104406c46018c0229928bbc1d503b20ad2819c1b11fb21f243e387270e5a04e68bb8138948f291c1368a7897db0b5c75c46b58b622fb2359c123015e0dfc35a83dd09021e7c3599032a3fb1b3c8fe52078206135c902cfd3026d47fe09791ff1705480e2e08e10a403218442f8506a3ff17dc15d51fd893247f28cbd19714a947f621890db8926123c096839094e30db41b4848e920b436c538487383b20db42fb850690e31db4434c90501ed209e41388290a0d218e43188650a0d219e43888730a0d11fe43388690a0d049631581250d961b3c3de876908fd47ee09182271fe947e621884a49c3f086c70f51f7a39e24fa40bcf33092911fe23f901d083209fc2fc4815902e20542834a45948a0fe41328a76a3eb162c58551af892a46bc24751f381220932782cef3072e3c12524c4b5033e125a522ca4507f2292263bc12118ed47c608189a69fab06f40908fd4a3df1cb45a151ed81623f9e0928fe6955b2ab4347512d859e44b27f3c37f0c563f9a8f5c24d012203528f4c12123ab1b7c7fa4f5f862e45aa75ecebd072e3aca775c455092d30ee18b89a294b330ec1cd8eea8c03180452c46b9a3aa3d7c35c85d0a2eb0fe452b502987f2277235cc6b9082a3d7a06dcb1901b5387610d8e1c8d7345d447244d9837a136430086b9205145d68ba90d6a3cf24f413589428e071c0c05351e585ea092a8bad17511c9478e16b88f523c30e7407b51df8c4e41d28ecc6e509b945d67af917507ee162c2e85175927e297c03691d31ebe1b0c8ba81c71ef2418c16b919ba336044a8bac5ad22ea477c0895175933e13b436186cf23760b74831866123b217ec3098197093a29941198a59239e3c2484b91750f91477e52b806d0d861b3c31f86e501ee419c52887c905ae31243de8f7918ca43cc0cb8a5b23bb45bc66f51db804a007c05e4fd59faa135a8ecc60f2375475e09782ba827f0fe409f51d58b163d7a8e9c8e513ae099c51f51d19376040c58451cf933e47360818a58a3970484393822702793eee7dd80f6a39301941174fc19f8213728e3c2d90cb5471652f876d14a1470e58d91c181ee2b528dfc113209a2c6a8dec05907dd46ee36186cf05ba196a8dcc5c701ed46de090919e9fcf3f9c1ee51b5838a307a8d9c12321e61f9e3f3813ca3630c5c3c251af82521102700cdf9072e380273fce7f072e39e28d6cc3b1ded30fe61f8e36a1e7048c87951ab844e086c69a42a582420a928bdc27f054943e6372876ca1e70dfc7d2c62509011db60de876c9acb1ba426e48ef9f4a3592474c8e911de43cc53f4a4ba2f643e453f8265149538ce1d0839d1c6546a64a1893d04da252a62dc4a50086111462d51a787f62cc28d2cff502422b228d1c6ed1fe93d7e7af8a60a32b03d40d64f5fa32a3d7a8d0c12114a12a1e1fd8405150d467e37484051fe93d7e8c58a550392462c27784ed0b6610447af519d82421ba47fa519b81ee29427afcf5f231546668ca8a54a32f0b04528519584da28fa8c9c6850fa546461368a48a31f290c167893c870f14c41c347fd8dca04f43fe8648a31b04bc15c518ba21e29828c4c727200d461e2358006a30b010c0ef4b53808e2d4a654cca90e79460e6719181803e01ea785cefd072e3c2a8bfc405081223b279ac1c109ba3cd4067517d852e0c223e0c1b5062e1f0a3bfc7c10efd45ee87c89e487ff0ffc4f151798076060c8634185807600040c1cbe303bd05c66b78efd07323c2a0b7c16f030605c209fc6e514c504ee09f8185027545de0c4816aa2eb1ee424b841908a145ce0a28010a2e3113486548e391c627944778267149545be25284a308a6125a8b6c1570c3d45ae3738f5ca2d3345c1d08d94a2cf044c56a82c912d93d7e27784ed1ebe03627aec1bb1eb945963fd82baa2c7015424b516182be0c328afc063040134b61088d2c96672ccc1fc8b3aa2bb170472847678dce06ec3b3515b95ee1e1458d4b2b8246048459551598c4e13626b2cd651abd455e03084890725455657b8b1b12da453457f51538b823bd2705c5c71c15)) (q (ReplayFast.packedGroup 6 0x11fe7b88ebe85df036c36182ef08fe32fc892447f85de40a406d86c308fe2fb44ab895b0a8e43dc4bf877d125511fe17790290aba02fc10380db0b3e11fc2d98527118a43b4495898d106a256441989751316261c19f8627098e1b940db80b107f213742a187c90f8a1fe43cf87d30c920f6c2ee85590e761d643be827c918b1b0c461c2bd1d723e7a23fc2ef08fe25b23bed1b10b36263a23fc2ef17a6151c4ad42ef92fa40a42ae806501b61b0c87682ef197e43dc23f877d1cce230c8dd89c3038a01dc03a86d70daa1b3c15b91f9016e307c82591bf02a20a3c14c48c3838a019436b8b63118a2cf40a786ed243a3f0a3bec47f12fa43b436180db05de32fc87b80650efa46ec46189c3a43a2c9a461c2290d8632fc03b80751d1a0954187920b22a91df611486c3197e071403b807500ca1b5c4618b63118a2cf40a786ed243a3a3460f8255169a0c3c72f447f92fa1b0c06d82ef197e01d417091e085df25f487680650dae1b0c08982ef03923ae45f682bd16361b9490e91c107ee356c60f847e85df40a406d859b12fa43b487b8113205201d403280db0d9e465c4e18af722d64504593811b031244b41fb90590b324554177920f23cd0bbe57b91cf0efa1dcc0ec827f0d6a0a341988255046a0bbc57349c3a376270c0908fd31676274c7af8b649fa704840de8fd320a93f0e60f91f89d1b075c0e286d70d9e0aec7e18153141a307c746521d823620e41fb8ff4a37f1b5c36a80f1232940a64be86c320522fb48df921ba1da25b28dfc1c901b61b0c7c3831b04ae3f0c41c83f702363ae415e8065237e036c3618f870636095c0e48fc310720fdc08d8eb9057a2fec65f80650b3e044c371904d17a642d64dc8aa9163e2bf456990b515c9485e120809a9f871b5c36a917b241a3f0a8b6c15b22d947f6375834aa05340a487b915b01b60c3c12e5029a24a044c900830f164e47f48145211856e483e11482baa41b02548bd520184ba036a8fec405225947ee25280c8a16b06c419f81470cda189c26690b4a3f316cc29a822c8ffb06f43fe51ef808600fc6fc51e78d9e0adc8f0c8770459473e373834aa0b30da48e7497da0b2035c2e4855d12f93b761368ac0965f170476e4b27950a2bd24e1cb27165e270c8d88b2ca39f0dac74691cd816e0fba7e6cfcd15ed46ee37286e7167546b62e08ecca34310cc24951518b8e4542493c1c3036e06f4493519793762bdc18b8b22a2f7159c1284ae38292051c5714d6b9ad60e847795111832e44424adc95b1319452e43b822e92b72604136895aa24b44944b15141836a06ec495826d124544964b6911584da254282ccf7301b6035c12b856712fb104482c4957931625f41368956a21f3124147481794e2205a87ec25704ba0c8412849c592fa06c44e2486b95da2c0455044d9894a128c36784d910d6125c22a85251f7d43be0eb8256a0b341642d9506184b20c2412850598a6a08ba814c54715ed3f9e5578b0116053f364dd831115cd3a3627d920e90ef1b5c36586d50d8621da72fcb63223e2cf2542cb1b14d709b45544a698c4a0dfc1ee87a10f3e1ef43e290fd2249017602e8390948b152c511496f812a06b243bcfb3040921ae82c84a290c704bc43982ba90b70e8468e4839832e3a32337c2cf0cdd209e7b287fb092d1fce0a487f2902b0b2454e46b980aa04c2359c103140913668f3849688ff0fe457f4125824245ea06dca5f0d72036c8e286b30b5616b42d486c30b3e1b3c09286610cb61264306861110d6209c431885b10ee06f436f8a7a824b167c8e285ab0b5a291406d86b30d7211fc15e82db09b247f4306896f0dda070c40a8a5b024a1f2472f481594d2290453d8a6a8d67297c35c80db238a2914359893f0b5216b42d588390d9e1b0c330849d10ce11fc8cb881490cf1b3c6248f65025e31944398496907324fc23f82bd05b6205652a85ad22ea46848d180651ee51ace35c80db238a291486c847f8b5616b42d486c30b3e1b3c832906305ba46ec0d7866108fe183424c8827102a219c4318fcd0d6621aa23fc2dd0d860d5418786cf0cc2399c83181c7032e06548dd9065093a2a1423f883910cd2a16367860b0bd60ccc24b8f9b20c20e4241cc827102a141c5428838948b291452f4fcd87f2218a522d1d30d86291475c8ecf947e275c1328a54948b474c8e285ab148a07fc2d689d7082a45d470e4a45a38a16b406d82d9148a47142d58e6913ae387458c91aa9cd310548e2486d8d561872435c86d10d63efa42dc85d10b63efa729c4bd093929ee1fc837f14f61372542c103037201b420384d7240e1f1c0c491ee92df29dc1fc896e94f740dc5804a5980420e42522ca452051290e05883f91fcd25be5218a7714f647b4533487994b246b23e1c1d504551cc627c84ff0b6519be091862503761b9c18b87c31eba1e043de90ee8273040c0dd83170f861e043c187270e6204e206dc93f022619bc06d8e0f238921a61b68369170621b226cc5ab0b52480206dca5f01b6445443484bf09b104ae15b82b502560802434c0db0c03299452a91b1133d136606d84d9120a0b8430c860112dd136688780db14c216b435c86c3222a21e453284d9061e21a47e6496f894a3b3a26cc4d914f2452c54248798c02186404191cf094a384a06dc93f0226297c8878a6101b616b48ba40db81b6) (ReplayFast.packedGroup 6 0x2343618cbf12560bbc203811305de06fc3b542ef85de1b0c06d808d197e23e4177890105de03142d6883305de1b0c06d808d197e2cf40df8f708ed70b3c7c44543864209720dfc08d01b60c84900408d818a036c0468591037e0f76193825c87b72204178c26b112506fe17881bf04ff25441358962837f0bbc0e582f101b6023406285910b5a16ac2d4859f022609fc0df83db057a35fc7cf886716990f6e062808d05e2044c1ed89b104d6269a1edc92b0dca16b41ed9023097a30021edc26b154624348a641bf818a036c1ed81be85e30bbc465827f05de031459e85ad05e10f6e17780db04ae45ec0488f550a850bc648088cf11f623dc47c8311229909fe06d80c5011a16441919200837f163412e419380f608ba092c59321dd03960eb8254811b02344b5808d018a16b40728835011a26e406281bf011a03942d69197163e044c0dc86c301b6167c3678125057a0b241aa8f7915fa2aa4569830f0636065c266833f0325049606281bf011a039458f85ad232e044c0dc80db15fa133436e86c30b3e1b3c554833f024a0b5c1aa8f79061e0c6c0cb819395ca0adc0a3866d04fe1fec17887750ef6064c1ee812306fa2e0c587412595520cfc26686cb0d86167c5698121216a0c6c1ac8195061209fc7a382a50ed61dec0c983db02920e9c25a8b1481cb4554046c1bf018a036c04680e512e2101c2d685b5024a24920a6c31b04b9049678487c90ed21b7c0e086c30d96167c3678965105620b42d280af197225841be831b06aa0d6415e82d7032a065c4af830904fe3d1c80e849712d1039617788ca811b06fc3f98113104e101c06d80c50b5a04940de91d90f8a1e7c37284c70b3e269c4d9833f015a1eec1ee837d01ca26b4164808c81cb1b0c2cf86cf05ae0d547bc831b032e26bc15b90750ff618945c189b6811b20f441d81bd23b21f243fc87690f8a1b9426389ad2012189c090876d054a0b9c3e986490e1614ac2f080e50cd619a42ff808d029a1ce2092c1bd23b21f143cf87730dca1b0c06d80c50b5a16d4365859f0d9e049415e82c906aa3de418d8195032e3f0c19f80ad20521eec1ee83a706c60df4441880b056d220e44185a5158d04960de91d90f8a1e7c3b986e50d86036c06285b50d96167c3678125015e1eec1ee83a706fa221416b83551ef20c6c0ca81971f860adc19f880b84fe1fec7a48b83096a2b84571880a910b1b940de86cf112e2214444806d23663fdc567811b121e125244bd1890f9104963e487690d8616b42da86cb112a225c2d28add06360d541ac82d7032a2b2c0928308904f1fcc20389bf02261fcc06d81bf018a06f48ec87c50f3e1b9436185ad0b3e1b3c7f38b03155e0df4057833f104e0af416483551ef22b6418d819715d60adc0a387fb10162e0c58948278b5a2c0c0de91d90f921c9c37281bd0d861b3c803806d23663fdc16b8b1302360d547b2849706361fea3f9c1bf05de044c48380c501b60bbc2d688f311f60fe405881bd0b3e263c1be86e5037a1b0c2cf86cf23c629ec1aa8f7910e223fc18d8197104e23d23c1c7fb170506fe17780c50b5a1fcc49582ef018a16b43f9811311a625740df8962880301440fb41bf9afe09ac0df892312aa1e0c20087cd1e11234e2cf82ef018a16b406d87f30226249c7dd86e511262a840568aed080232e41be88d3111e16b42cf8b4d19be04bc487c59309b12436372895702d2408a469c2e110e22b223f9c901167a249c46588f9131a1bb41a587830f9a1fcc066914d121d1fce469891d121a3c22062c6c301b6031465f8a48818b0bbc06d86c30d9e031452482d706aa3de418d8327035e065c15b827f13061fcc4d3826f13751fce08987f316462c6c57388a3114e169406647f384de2abc4c387f3153d260e467811311ee241c48087f39e921ddc066c6dd1fb103164c1898713063a3415e81131cbe371c20580c5019a1b943f94e5f9b8e3a3415e8e5e9307044c1778f5e92bb25741358982925724ac57a5197815e02b455e517384660ab4117515585de24028a0c98712012b061378ac091a306ec0d888d0a24b3b1482cc6451e3140a644b88950b4a2b72803cad9200e25c2804c9ad23be26ba7ddcd7f1f753f4e56491df15b53f0e4d3887f10f6402454f4fbb84d6269c8d88aae9f1307041358f89153e0c4c5574fa7838613727b8c1c31f12241c18988f68fe72aac56a89bb067e04844bb87f3161212dc58b4e5f9ee2397c56a4f71838247643e487690f8a1b94263826f10fe21ec4d38a9d067a04848dc876d054a44ac061806700d22454070870b22e61d3a7afc5471205165e2cb85069d1b08cc116805710ed397e3728fbb0ed9371e4a8826f12d935fe167826b12a12fb607c8440969b2bd45508af115da1b940e08a7a94d302c41fc86e514d12cf608988f9059e232a524c97d05de256a4e1c05d092d0e1e0288386931f1b7c65c498d920e0c5c46741bf84d606fc8e78923062e25724c3caa904de2c6a4adc95b11e525f67d3897584ee09bc550495b920609b447c49578dca01b42038ff7031e3cd2368c25f0da124ae1358aa8918b0e746d5483587fa2bf2419c3f911f51df648184071635150e36b86d504ae08cc11782e1055a150c0d6475988d606022eec6cb0d9e29222a1c2fb24190bbe17780db0b26150a2accdc7007635fa2a1cb0b05dd)))) (q (q (q (ReplayFast.packedGroup 6 0x1e668518c9a8e3714241e5839f176a323c1d6871b0f391cde1cd8c888e371d1c0f18c0a8e1b0e7c64f450987a614222b9c3a316d914fe12990428a132f5c28483ad078e336a284c53f1a06003c2e187990e12109467c84550a1114fe00784450a130dec1d18b9686f315842834111890632c2007c5c30e36003c2908c2d078e2f5c66d807d875a1c343ce400f8a121324265839b074616fc1e387af0bbe0de41bb800f1712305c6588cd500b22f0401d8a4900fa2fbc3849127085a081c03d80df017e04440b18184801f177c1b284c9099615545cd85730f3a1e643cd868b0e8e1c24212842d0896003c00180df0e6e14fc4168c0721aa2f7a3d7c4ed0f5e2d9c3da8b8919aa42a465845738aaa2e6c79f857296cf333c3dacb9b0fba1f945e147af96ea304461390a918411e9e37a85cc8e371c6c2e143ad899a13241d644258992132c2ef84248e370e7c27684c909960e6c1d18c8916fe327c02c90a70906326c2ef871b010201ec1038031008a2fa4605844b084a1ed40ed471b873632241d18b7f193e13b485384831936177c84b805922ae133426380bf016e1c6c2e38b670f5e1e9c2064b678992132c216842501be038c222905117d11c6e2ef8b6709ea13cc26484c50996058c0e281ad205600c40228be90896109438d8f50995701142ef84c9099600ec655873d0e8a1eb438a8425085a111400680df198b3da40534cab808a2d7453f4bfd8992132c22385df0ebe3c942124b9b899a13242aa83aa96bb081c03f47a9843e3ee21d6c08b0759170e2e1839f1955170e7468bdb17362ff402383d31a1e133426484cb0072170c79c84ed0a1230c41cd85bf198a342402c90a7090633fc071807d0e1210b42749035078e1f945ae8cdc80fb133426387430f52077c2068207017e01f22e1cb9b17fa3ad43d483d31a1e133426385c29d6b1114384842708b633fa213c4c90996038c2134b9b9736337475a871117b6022c61880cb0076028a75ac4cd09921f741d6808b17b52e6e75e8eb51d960ed468484cd098e343c2df8b4907ee129437a83a3073617345cd89af19893b2e75a8d0f0992131c1fb85bf0ba22d7a75ec39f195611bc68445c38b863aee065840c9d6b0e7c1e48caa9d1b0e8c5cd4e8b8de60d5273ac2e904be08ea5dfc51d177d12066b28fe909013996305860f0d69397e1a286330db11fde2c087f69a67018c6994e4f8c62196a68acd150409350e73a839d1a8538ce6d183971b5534c67198d309c73236403689309a6714ec1c84d319a620e5c6994dff80e201bc46544958c7212526f4c5f10529378e28d90888bdf17cc2f786d89b8f17a42f386d898fb19d41864c7b98fa31ec0d64dc58b2217422cbc62f0c5a141a2c2c5850b2d368637a8fcb0c5a182c32d4d7f8c62126432c4d2d9e7a3d141d74d1b82463e92668c6f71d7132e60dc903c97db01c48cf4be38c162f725d4c6ff041e30925a6c631092925f629b86d892b725f44ad48d784ee09b446b4b3f8a8e282a599cbe318791c7601f81df0e3a0412596c4f90c3529e628f90a10b3923ae4758a7904ee2a2a52cc4fd14b12c4e27684f70b392c0e1928f8696031b2c35f85ce95c704bc66f8f4d14e64592570c6f50ba92b760e6820d009e3342565c21914fd264e4c9899d04da2662512cdf7072e37fa4f8c36913e1221637486df167d220e442888293f327e41368a2480e700d40394ac581e240924a6c567129923460dc88d0958718d490c42a585920a9255dc63d23fd2a8e2d38b00887318d421c4a7f8a2e3ef253ac63d231929ce29d915e9493112c5d4470782421c1a517c05922c5285641c82b89423125c25149f18a66141a4e2c1bd240926fe00b801f00fd218e4318f4c936f025417f80f502c126ce00c802100fd26be02c8c64934b39247328daf1d16144410791789347467c8d18a2293070e7c4c1498f8a660f9c84b498d80ae24121ffc3ff13c9261e2258da093072ca410788d291f7260c47d8dc89307111c2268dc4926b24d44bb8a1c92bb09941398ac292af14d40ff4885910a09941398ac49107220c5104955927224d4136892e92a728444f6826d1429253629a85b2925327644f1892d01ee279a1ffc3ff13b9249e299913c8eef1ddc53e43fb97ca0fec2028a2892470e5c68d477b8ef629fa48ec227043634b2487c9f1143a09b4517490d9bb637a42238de2842b085470b49058a6a080247fc8ff089a112476548ff9d76112c75a48fb8892393a469ce391b82112c71f489784d2254a442cb3b04d22aea441ca3504da27d2435cb830945219e2fb8bec905b145c0ef476b8ed620b241ec905128520ee81b901885872414161894c906b129477584a290673af41cf839b1d6120b649389c48ef71dec4d2482b966610148d348278a2245e2405cb2d0582262a3bbc77713451fce1da83ee8ef70c4453a4777862229ca3bace711b323adc716850f22f11db623584a48ed7249c0dd81b512511366252843309450f6e07c847a85df3c243bb82f284ff147c54841bf8732368a062c6d70daa159c128920d012206b2046c0db018a164c04684c101b602343618cbf05de09fc17780db011a1b0c65f892b05de101c08982ef037247643e2879f0dca131c3b580db018a023487786c3197e16b42cf86cf07b606fc57d8b4d1fa621ac097837d09b212523b5c2ef01b6) (ReplayFast.packedGroup 6 0x103c2ea48bf8df20d5245ec3271d1522de6998cde91671be475c48ad8d321b62420c4ed09f218721f5c6f707d520f6124809112dd20c6257843a8e1b145c386482d91fe2432405c86717051ed628881dc846f039c11b47379da60e6c76842c3858620f2399ca71092606b4077906c8e1b00ec82b43118dea0b6c3304127868a049c8ca82798c660ada0f4d02b0301028622590911bc5002e0f480a10016095a0f4cc09176607a41a190bf191a002c65181f38aaa17040f341e98dfe082460441e78a2e2dac53f40a18686002c6518733147e079c132826d0141079e0058ca30b820d040058ca30e661bfc51f834514ce079c1a180a18496153c5bc8c088017002c83e873280171cdc1a1800b0e1a158c1288bb3181200ec01286ff0412076c39e87450e2a0c4462f80a11cb607a20f8c025002a043a0f4cc0900760d0c38690bf214a3232050c3430e1a42fc646808b06c60c3c37f81cf03360d141a08be71cc605a407080a10dfa09ac0f489c08017302439b83430f6a314c85f8563191a09445d9836301162ecc01d80250dfe08241888c5f04f2076c0f9873d00163cec0f8431186860d14149427997660d0c54f86ff041200ec0ed828115ba2df413c80bf1ea909e63a0875b0e8a1c5413c831101411ed6187823504a91cde63f87371766302401d81e30e8a1c542cd8bb321c20d0c1a0913106611cde63f871b0e671c3451f471b84a641f2386c6ff04be314a161c34705851aee7a18ce28d6f384477e84491e3906ae2d391ec833b06ac0ce84d301b2242a0e8c1d101121bf234fc5cf079e175233dc61117b9137e26f8dd9088e375a26fc44d08923a8a0fac0890cf6138426f81f5047919ee0ef85dd0e7a13943a8823c8bbb32a40ef45bf8df2173a284c1b7126513160cb8f78892b18c424743e98c26183428343bd9f7e17520afc4b9168d05760ae8b74801f003c3da4119864a4052007c3bd17c20464284815f001e1a7c25b861c877b046400786510d3e3e3a1c5c1c906a5057e284800f0bd6046436186bf07ee0ed41f683e907e1046600784c707ee04640af838b0bd217ac2f383bd115a14245b383e909260fc423485ad0b8e2d5a1dec4c9098e0ed458a438b8232003c1c58469098e2c1a1c5cbe107ee057c2df83bd02321314263871b07150ef61b6836b06d217721c5c6b516fe125433b8507077a0fc40d4838b0db116fe08c800f0992131c5aa847308d21c321f5c2d906ad0f9e838803f01c23e520afc4cb098e04645a884c9096e2d6a0acc331076a1e620aac15f0cfe0c2208cc82d02aa06a405b81590232003c26484c5098e0fdc45f88bd122e2d84318840916be16b46e386d90b9a147c2af850707121cdc1e483ec82331324263815902aa02dc48b8445001e0fdc2048b5f0b5a046428f85cc823306a4262800f0992131c05b891708122d7c2d68dc70c7e046430a438b8d92122c1f4415982b2055425c81a9098a003c6e38445071618542528bc2871705641fb83b507da055425c81a9098a003c6e386bb031a061c35b84c70c623d6c36c867b088a0e241b48b93076a17ec25d87330a0e147c1ea415982aa0694222800f0d9e16c42d783eb092e0db42f58b930e6d055628483f715fa22dc284800f02aa12e47c741558a121b2c45b844517d2120c1f384b502b205740ca879907ee05542d685af07160da45c2800f0bf61aec0c681870d6e131c25c8733005e202c83f8b93009216fc1d1898b23a22dc2399c8c11062210439988b29017003c32a84c707ee29241ea851f1ef227c42f685bf1eca202c59d4be987ee1fca5cbc4f50a0a1852399c3150e663f6a5c9c5231e7200642834b858b620e241f94737873e1cda524c39f18e116fe00785eb0bda17642df839f074629241e98c610992132c6478c9b176a039c216876107592926652907f172d22de00784c909960fdc5c288b7172617642f685eb14920f9c66a8cf518d6039c21687b10f2e0eb45e84b938d9e16bc222800f235e1c342918f39003227c245bc445001e13141fb83f107e62e4c1c4870d06d6148c79c8019116d0de61b5851f06f12e161fb8b8515f92e4e6e385eb0bce069c2494b8597c2003c1fb8b930bd61b3c53885af0b622e142834be1801e2f0e291870c97271b3c524849307ce2d9a5c2c505088a003c25c861c96ff13e427e838909292dd60ac802e892b1ad41f683f3077a069424a850696cf067c0d28be109692bf61da83f087d306841f484b49493124424781a50d9e0fca1a5cfff069522de1db8506915b0fb41f786cf034a125a416c4cb098e2c3a3dac4cd098e2bf23ccc15f11591c6e25b88b68bbb17741f646778cee19ec28345c38b5a0fc22b9c0b707e5142626484c7162910963a38a7e8807131c20184c91629100e26684c7076a2bf2007c00f073e2ed4007871b084a170c284839f18160e7c1d18b7f00b2100c5f4846b19561e62201c39f07462dfc20180590b7e133426387a50e8a1eac7bd840c88070e7c2df84cd098e01145f487a50e8a1eac75d400f884a14242e1850d001e119c1bd8f39078e00c4024857307462e245b88b7508061e923d7c047201d1c6e212839f001e0e6c1d18c89170a119c1bd4425873e327c38d8509001e170c1d18b9319ea0dec1e3844519aa10943b08b9a8e370e7c64f800f07462e4c22d837a8a13142438d839f1949)) (q (ReplayFast.packedGroup 6 0x18ac505840509010fee539805900fe011c4c1823d1fc21dac4418857093a29d41fd49839c3a0e7c382484f9c3a260c40743fb80ca25544a98993141604848cf84050582481c50e423d80b2215c539910d00ca0df411e90f10722319427c83fb0db6195c37b8a151106213c70e895512a606f409084dd13461f14160879f13df27bc5518a1a87f726fc03283fb1106213c70e8955037a2dfc50a895302422e164d182c1141627bc50d8d65206e2a8a5bfc95514960af44d1812112a6397c5bec2df047e0a6418082f904a90fee0e48eb906b60af41fd8e1d165f171c60c43fb87f628245058931233a27f242bd10d00b22afc42b83410dee07241ac8d5b1072307c11e90f10722319432c88af09da13e436c869508ba187255fc6f50baa16b44d7485780b229cc441863f10ae2afc597485780fe01140238883017e215c55fc4051c3e282a51eca271401215e5258e1d12aa26946d78ef31c923824129850f030a040c07f90131db5213e44183f91056101455f826517c9211642b884504da213a513ca0b04da27aa4fdc9fb147a09b45134b75861243722afc55d0abe1b625b8c121059241525b4ca0111b228ce13589ea90c718f443148d791ae28ca5b3c5eb0c3928ce57b8a331205235e46b88f904ea280246bc27311ad2d662cc85870a0d2cde8e8896c939b273459b8b5723622d625b0c6bf0bf126663778660926b24d44cc4b3393c6276c4c891b113d12cbe78b8e491b5e40c40f14afd89de433207cc0f91e992bae56a896d05822bda55cc63123412ade36786c30cc12ad6288850f0a1638f2559c60b0c1e141a558c3251f5129162e39152946709c45054a1f8b8e2cba4aeca3313e609b450f49338c7a0b8a48cce11089a3c8a11ec5370c620e52004c25f0aae30dc004823c915f18c4249480f92ba2ae41348b368fcf1bd41de4783807a032c86347058436084470c46cd8436084470d46878bc20a22342c21b0422385a297c6c10d9e1752296c7fb1ec9129e09187e71a35128605b85ad08260fc21d8c3e91afd0ba61348aa08507151c522428181b6173a12dc25b11aa01c4464425b80de01b4496423f8c7a475a105c4ad10cd07b61ef891a83d70f7c699416d828e0c540b641cf8f063d920d3c4ef09fe1872050c0151fd9023e1609026809b2f3c0268d01184a00ec04786ff0686082453f873d0e8a1d4438a81a318ba42fc8528cd2811f023c64183430682058c198832d0142166c68040a1979e309428b83410686023c6418163066202843418fe28347097c67840a18686155c2aa8c5d217e334a047c19b03460c3c0478bf5030202840b48bce814302840d3808f17ea0c3c1a186a9179e340401c90e9184a096c7eb90bf0e8a334c38a90a4834f0284366830f0d8e1ac4026c04d07a6002a050c08f17ea0c3c1a1819b03460d0484a8bce811f30941a18345205a31a4026800b011e0f4c1e38d01179e334c28b803b0505023e026800b1a0e146c1a18345205a31a42f0830f0d9a1b1c1e98d010d622f3c3458aeb007625bc0f688af15b22abc140873d0e8e1c1462e404d979e073c680808f0e36317402686ab184a010c37f834306820cc40b18b33177d023e0268c25014231a4021851d039e34041a18c83179e1d243a28715011e31742b18251010a028c06583d119c9023e3a4873d01ba1d4404482e9047e082c04784e919e6334c14485eb08ba12b406f8440809b341c612804d179e073c6808343068207ac0d38c8283d7432c2238cf301de11140508c690086073c680834312de1cf43a287510e2a07ac62e856304a200540428cc483d739d437f41a782fe3102026cc25014231a428e81cf1a020dbc37f834306822fd4026844d01c2404c64186af0662058c10489188143426c6798c951a0e177c223836f008614740d383430352066c0d18345068240b41498bf508f6037c5668aef17fe028463d41cf86860d140f58d07039e311c6344337895a358a0e7c1cf18ba14545e7803d184a0cdc0b18c3d0e2a1d143a44337839e31745e78c2503da320c2ab851506860d047f18683066107b661a87510e7a3f5a0e7c1cf008630920e7c1cf19060d0c85f8cd303d6341c28a81ed179e3094141c08b0aaa3f5c7f1873d0e8a1f7438a83b1014e129c18a8d63041633ca0f6c1cf19060d0c85f8cd317ea14545e7808b02d2029c38a87450e9230920e7c1eb1a0e0d0c85f8cd30dfe073c5e7828317ea155428a81ed101e33cc01e845d0d5a186431f8c25175207be81881de83db0a0c5fa80e1179e0c3c0f58d070dfe1ab419b81630a5a07bc0f684a08a5b0d0c85f8cd3011600f41af86ff039e1c0a250c343068a0d045588ab7156619b455a81c312650cde1a1834106610a0e0f582831a0d07ae28a835f0dfe073c5b48343066e2bf42238cf3213631a42f08c25008607ac62e90bf19a62f3c2aa808b0e1a3f5c7f1873d0e8a1a1434387dd0e761c541d785310a5e14b405180af1ff907ae612804315fa111c679909b18d2178428a835f0dfe073c2ab87490e7a1d4406e873b03d61284006825f047907ae37f81eb19e22f3a57ecbcf1c821e3c3a38fd718492b761938358844308846e34a4989a2406a4e0c2ef07ee036208cc1c702311fd62ef80e30fe904567a18114901f0d7c10985e5101d25be28d8748921b14747da48ff867a048439548c18b5a) (ReplayFast.packedGroup 6 0x7342988023003647bc6fc84230e7a2d74838442386da0d9c77c80e70bca0dac77783691dce0d743d68429070a1bf40458da287530db41b38ef9022e039c71d836b1dde0da4773835d0a360ea46fc84231d6e10ac10f81dc88570db41b38ef90bca1d0c3eb8c5688470d9c1b58eef06d23b9c298835d225239840288da308430734210411786ce0d741b48ee706d63bbc1b68ef91c763a5408b8eff0a360734281802d052e0a645c18799113a227c1c284231b46108601d808b20150ea62ef851b039a00fc3d280e30e7a1d1c3d6842908560e0c1c2873907521bf208bc367022e37e471d91ef0a0600b41b4836b06da0a5c14c8b830f3210841b6836b0f3217ec1b38ef91dde218455f8ed5064212a255fc36d06ce3be407185112026368a538c1cd0a2e155482f874888430d9c71d81cd06da3be41b58eef06d23b9c1ae86a91dfa145c2aa889f113a1d24210838320bd045e281802d09e6006c23b81170c3920fe28e8cea8d9b1bdc7c346978d9a1a5a254c83f1162227c45084a90a1128ee011801b00fd07d601d81f4946f00dc28b8b6b03bd28c637b835490a7214c1bf88508a630da41b388ee862318cc18844018a621002513c36706da28766e68eff1c26112478f4a1b8cb61b24358477586d20dac3ba4a1988224732509c49d181e125a4fdc2af040527e60e3906293eb0c9c80849f1894a23ba4cec66d12b9265e2d28f0892a71bcc18f92131f6124ce3188a708d1f0c54347491f8046006c03d484f86d20dac2d683f48eeb16b41f6470585b20d521adc2d90c660adc0cb835a8dcf13b427c8fee8d9b0c5c62546979886312a332c40f1a65151620785d088271a8c34b86d887f710441e583f085ef1044699423d83920d6a050c0a1010105062f7844081630c846e540a181622f4c0a080b100b201fc0238031137e08f405f8a73221a43c41c88c6509ee247c050828307f61c145978e1d078a1b3404580a30e2e1e3c2a28445094a387a141d0ed1415028612e831b014102c605881410b2608f442782f7144e0a0a058c0b1047a0504427825d061e1994209895505ee1b9c2028a23059e1e12373d12d0505104e20985d08ccb016403f8257209e097449a910d0722319427b853701420d0c19186d916161bea0a0c0b106fa036c3738141149624b40de86650ba2173c1fb84130db613743e2879f13aa2a8c4ee46658cca050452583cb09411996827904314e608f40a08a4b0dce016403f804721e2105452580db017e175437882e514ea1f3c3ba8b33097e12920a0c0db0682072449981410a6e1992499c23d0dce036c2df908e8dcf08f406d86e7126616fc4a982690a9629324a9c54b153124ce5858a4a8dcf08f4539868501b61b9c17248ad8a6e18f485346e78682050429b8933214d05060e4910d0dce050427686648dcf072427b8665a412425a0a0c66502821672332c6f3115a3e2a058c23d016219942a58a948ccb02c44f14141882a4002058c059137e413c11e8a7300ca0df45548953109e265c878839105ca13e453a87cf067e28dc51089371452284c37381bb099a02c42d38627024204f47ae8723061e1c2c3e990dd028219948be4997910628dc510893708260b3c0dd8fe11b8a129c4cd8a3914620c5c172916b14ea04845094953847a29cc4a98bd3146e26fc886805921e231942a38a35123f1be448f8eb892a729cc11e8aa900b226fc886868504d22f4c8788c65123e152c5b1491f86821be4817831b05c6308c11f484f847a29cc3d1c2e50d091cd60ad92168b0b3bcc78c844d1c110c0e0db8fc085ef27e451d423d9306161411e80d300b2424c1fb910d00ca0df442789f1057a0bdc1a086f706b60d6436c83030cca104448f89e3126e27d45098a2906362c0c19f8121099a2a8c0588a1913361e8c0a381b10e69247e4a9830f17f62c0c12b856f123e2574507491f923e265c090919f133925760db893a92a7279449691b713b10bde4f8884f137e0bdc2c2823d00b2424c1fb8a73221a0194208888321e20e4427c8b7e85ef16144c1823d01a2034c1fb8a73221a01944aa88830cae1b1c36d8a4b057a3fd408d8123024206b44ae895315c608fc17f82f704a927c64278585047a0fdc539806506fa33444f890f114ea25544a98121110606f45c249f1882208f24d1c23f05bd0c0e82789830b0a08f406880d300b2424c1fb910d00ca1b642b5893504a20d641818955035a046c4d18882930714dc31890a6926b15ac17e8250909f29cc02c8685126a213c4c186cc8d0b08943424983878608f249ac03100fd213e5398857109e1c1242bc05920a5213e1fd808b00b202fc05187170f1e084410d850f06ea387c7d786551b72113471045458a8a3ed22c2c41504790fee108821b1b0508f655f823d016e2e9c525823d016e016442b910d01b2066c1fd86570c9e161424c83930a660fc436c83b5097a0f2c340825705fa09722c2c85707f6195402c807f008e3ebc539849d0906213c11e885700b212741c4864f0cae0af405b80d90336292c7f0888300fe26cc4df8a73221a01944c982df047e260c2d7858513f61b7c8d889348b0b011c5258585051a166c050458586d216148a789f093071b642f88b7c87f708f47f080590ed6220c03f804710ae29cc4c18a1b09320fea50dc95514e601641be839312ba14dc0918a1512a6))) (q (q (ReplayFast.packedGroup 6 0x165a3fac22d010104d609a87f494f7038c22484288c6b18d40948490903708fc17045cb847e0e520c9c81b10fa09bc0c981251149064e0c985ca90db147c436406180c2313a3e0c0990ada09323bfc0bb005d12ae0a484ab0efe1f0231ac48f19be18d414b421f8a36087c62b908503b929c65508aed159206ac5784a43839e34cc53a4a3b8cd61f4c3e287fe92fb1b3c361865a8fcf14cc4be4435886a17b407d401b80361f9a513c01b1565286600d8b588dcf006c37343b180360ec21f4c01b07d119de00d8676941b006c7f7415d803605720f4c01b03d10ef600d83bc92df006c6d045978036165a48fc01b1cc91fde00d87f6916b006c50648a9803645b20a7c01b029d1ad600d86b49143006c639489f803641b244ec01b1649226600d8fbe8ce3006c338489380363cc2445c01b1e65187e00d861e805f006c01745078036141a444cd5b0135221609191a2908b17846f14707836e1c1a34bc3470d2d1c8e391884487f702dc1fd42218dfe088240fc043177d204e282881e886310c440948819a0a0392147c505051d169e0ab85a690d3126455c48318dda3e9a382c6f70e0917ce2f9883090cb00ec4b747a98a221ea2430c62d17c5217e3768884801f003c5f8485d801e325a42cc00f171921560078c6690a7003c63c4851801e3072427c00f178921360078cec9097003c6654837801e3382417c00f19dd20a60078cb6904b003c6734823858a472a383c6df1559074e0e98706904306c47ed481f8c6e443a409c4f9228520466888c3e8eeb0b3c8b5428f8c6e0a3a066c1b101991d9e160876681cb039442f4759816e0fc20c9c02103aa00640c9472390fa099413488b48c7b0b7451845cb9a1621f2262c6c303323de2196cc7d06590ad615a82b30d8213122e4c2dd0101169e145830c8a03120c7a744fb89322d32215c64b0ca21b621fec5c90b96371a1b6c6cf0d8619621b4c62f0a790bc618a8afa822f04bc31e91dc8037045c00d881f04de220208bc117040e3f1c1b64117822e0bc4449906510950d9e24b849c85e3006c136888080f31ba4215401b80362182037c0db15c100a616e88bc803722a400d8feb07ee0bc4450401b80de045c00d82dd06ce0da4617841511262204135881e804707143ac401b80520da41b3806f106601e401184fb00360814445823085e301bc08b882f0046006c03d90651126019403c80290dda4514444406f8046006c03f807900de008c178436d8046006c03f891c85e313ec101891c80df01bc03c8859109a0bc4409836d07ee0ff43ba885086db00a44128121197206e439387c909ae2152178c82502420da440088510052215482a81bd07f23fe209ec5a7148501be037806506ce0da46178415106e01c442c406f827a01bc412429b84222ca203cc11700f20b6c00d8367004601fc1b48d310436212a09ec071053501e609e807910b220dc014802306ce006c1b4807f00e214046a64079827a0bc408b885d00f23f1c458406f80de204203cc1a5109e0da41b68b8300f200a41b48723104a204c42988288e4700a41b4827110462044391882090bb04f4011801b00fe3dca391c0710e4520a60368d4e827b04f4454472386fe353a09ec2f10046006c09e8723115601ea391c36900520d9c39187399d620e746a6472386d200a4281c3a10a030e5c6a7413d90d208cc414812303762174014836706d2019409e87230f3e247c400886510660dfc1fb8aa285e3045c44986f705e23f1c26288b085e308cc08b88930046006c51d906500f500b61fa8416805320bc0148739057a045c281802d09f60a6417886330a02224c832812a8a030bc41b4836d170600a40dd88a10dda2204136889885e300a408b82f120ca140244cc3691152228444e88811002226c44c45019432224a178c84b058a222214dc06d102500a644080290e72045c281802d0532207c1ad82f08053207c44087391112008c27d8205005a140c14d801b00f601b4014850104a2227c1b3836904be34fc1cb8d3c913f350414f8d388e73227c1608889113e289c40f873911320da41b68b83113a06ec44088a10dda226a513c89f04d6220250cc2c11111227e15e811711261bdc44f8354916318cc15c489f91260c6c430436b8dee0c6c1aa411786d6129408b488b882a01ea215c1bd2255108e3798eb886d712f44588113022e0da41b6882f11020dac164886b11110dae41781131142128c26384230dba10ac1b4836b06da2e0c44481211fee207c50c8a270fa641d4335888b0f32227a513c3690b46169c45488011131286639187c516e20e8c8a3442386d20db43128627084524ce16881129137169c53d473986d20dac50c461b862a3f12298c6f315b913ce1bf8aa28953097412b831b04a110ae19f8880884722245c1889c883b14748c243a9872e3b6208bc5310036008c03f820700f6045c1b4835d0a3a010c0ef87450e2a0e5c08b836906ba010c05f836706d63c0c79e8e3287070e7c782435d872e390a0e6c4cb099210b208bc02d06ce006c1b58eef1c76045c22281cd1b4600ec045835d0e921d1438a8cc486bb140c1b385170a363bf47b78efe839b0d9c1b48ee706d63bbc1b68ef91c76045c8f78a27088a140c279835d06ce0db430d8f6f12661adc44e8383083a29c208bc36707523bfc08b8e3b039a11dc44d41cd86ce) (ReplayFast.packedGroup 6 0x42c264ec6e50dba2d92588c1ad0c3d06ae5558ad515fe06ac5884c9ba3e2254264cca1d12cd325e2f885ef08f506fe68e81bf1b5503e607c8f64983319e418646c598321b1264aceb30c8a3bda648c5970cb11c4e37887128b4f169c44f467f8cfe4582646c6f10b9d317e62f85d29917147c57e859c991316542c18c3499073d947a741a987720fc20cdc19b03520352296c52d1e9931fe16e8be698fb0b7411947218dee1c8263dc05f03f931e637d819c98e71b2417c82ba98e3107c2eb4c3f8d3630fa634cc350339317e36482f9056d248e62f83a11245319e002838e98c71bbc2e94c61894623ba62fcd9d073a346231acf470c69292652486390a0d31764b58c5b85922b4a62acad9059225c2629c4a51c9e12720a0c445181e050450e48c5918a3472627c4ad220d311e24e86ef1c9d3116224844d1b65310e079843e988335e46c084471af930fe353819c987b1b641c84c37986e0e841cb8d26986f34941ce8df4986b18ec31b850698530fa41b649c5938a44fa48cc9191df9193632686530339309671383971c51308e6d483971b3d0d761ae8e3a984334dc1d08e3a983b158c2834c1985f6029a609c6990d4a0672608c64f0cae0672606cf65094530261c79097091207840534c078c3e227c04d4bff9d5e19147704bf58d8e1b5c2e747378e6e0e7c1cb8ed697e30e846a44beb9dd235841cb8d6697d3350c1cb83a11a89284626c8a1097cf165c32d485b90b6368a5f2d0bb21712f8e35f830897c325f42fa49fb8a7227ea5e7c6f105012f1e0f286ff014e224c2eb4bab8d921afc32d41318262029a1fec5890de20ff43488baa85230a442834bc58d3a17c25e1c22916312efe244838e977b1d64597451d8a3a316a5dbc40715e92ece20f82049757107c2834ba9a182197c28f8596973f03b40174b9d80a646f25b3c52308c22d9a5ccc8fd1196040c4674b959f46431a5c9d19914c1251e27f8294902b044c40a89509283250449e89450356251a5c8cb8b0e892e3e4458496971b066c0d480d896e701545b94b8b80721c7c38a907882c305840534b8181e204c25bfd09f03b52dde02384550946125c5178b73907201ea138c26704e22a825b7c25705f609725a6c5170a363852590c0cb030700ec0c18ae2959f2bc44b482c1159d2c2e445849095c700ec79e4add8aaa079a53dcc491f3d074686381d10e21285e8ba8a5e9177382478a8daf1e2e22ec724490d89a20a5a2b4c569077d041e04581069177038c5cf43bb82ba0eec04d489d81b2356c07d889e82b7056c0ab802e912b35a41ce8f02907720ec7844831880a20c241eca170ac60f52402c2f50ff5017e02f805b014d1fc62ef8a7a8fdf01141bf47e794e642c416d8f648e67025405347218c66471a284c66d062a1422386c2dd117d1bf636785370eb20e42030c51703b9001600280608db300143f343fd800a0ff2215c00508551b560028de88abf00142af4141800a0502209c0050825045600281148d8b001441e46bb800a1cca339c0050d75049e00281268cbb001461145ef800a17ba2f8c0051b8d175e0028d148ba7001472f4579800a3112269c00519f9134600285f0899f001482540f3800a03ca253c005113911ce002880488430014339441f800a3eca1c2c0050fdd0dfe00285d6835b00147a1419d800a1b62053c0050359019e2cb865c801b001403083908007003400180a2800b029c268849d00ce134c268800521e20e5c287819d16e601040538065088a11a42298b25198e32ec3c3878f0f16177c07187ad0e421f5c62b8b0b14f63d442538604833b22ec053c06706de134c268800521e215e465e4067814e0f4c05383cd0daa1b142e980a700ce0f340ce4067814e019c1e68ce880cf019c0534365a116078a083cfd7020b00ec84540a7800a32848868c8b171a029c6568add09a2134c251849d0c7e1114235845317d63274071850d0c0a1fc43d68bb70852041401c837f070a225437e40a7814e13445bf849d1941041604580891699029e239800480cf119c8804005800a2b8c0338c0d1642304c1ce8b7680cf44bc002c41f07422b8c033800516e644cc5db406795c6107c03383d307a22e4c64c406780ce2edc59083cd177a0e6c5e3406780ce329c590839d1985019e01b8fd70e8a1c7c38a806702c60004053800d00da0412033c4cf00ce119c1e383cd09861a0c1d18fe50aaa3332033cfd70e8a1c5438f8517006e133c3868683098611142298c9d06ca038c4868c9108423cf40338106921b44241e18c551f0a3262386cfd70e823db428b90c51fca31542aa91091921107e5b7841f17020f1c5c583d317321c341e68b8e883f2e445b7841f121a1e3c3a390ea972300145b7441f889a11245ce841f17212e4e1d18b8095c72e5457183a119d20f34650414982920c0a253c1b1094d2e361af836119152e16233849c964313442698b2108ce13b4614447588ea001a239c47321052d6628f8b5896ff11a42398ca096fb004c7fd4b6b88d6338a51bc219146d2d76022810e95c70e8c1cd8ae317292d662b186ab04a616725a6cc9122123152594c60709d21eca592c50f00820dd2585cf5300822eaa571d10d19792b762ef85e1193a43d46314abf8c5e18b436787f70be91d9e3b3812103ca47243ba4ab98dbe3fda559c57f0b16141a556c5830b2a)) (q (ReplayFast.packedGroup 6 0x2a2405080810f0a01944a7872305ca1264503494f8142253a058c1c501611c8e5048a0b140a24c450086e912ee1c8c4ca49db937e34140404785a39a2cba391cb8d0e46276c1878785110534264b6826912a12aae57b82651555341e2cd841381b6104a503ca07141224c44428a009a0b3ebc2bc8b5c91631a14458907a9a0343c485385b10eb10b361668931140233fe167811299fb318c16f4cf381de2d72653c081017e02848e68ced194d33be0e4847300fd33b65448b2e994f39246d78ca71e1d33ae6098f8a99d302841c143db81da0f6a673c6f7197d332e6658a0b11b209bc4f54ccb9996099c13a8aaa9997240c13488f2998f277c14c4c698ad6159c32649cd93be440a163c2c712bd26ae3548c8a882b010c20a49a98dde2f9a4c9c34518d124be4978a0a907b26ac4d48273132510fe21f8a1c820f38ac6cb8ec7020e3b02370c4f709de20f209cc7850dc209cc09c89cc921f24d40ce480f901e243a661c03d1985105601d803f1af1054e0a984148963130c24284b1129132b602c9092938f1b2435f8658935726ac4e347fd8c4e04843fe4c4f913e2e9a5c5c16917152d9662783d4925f09b44f682c1125d2cee73c91791b3d274e290837a931714440c241399676274c4c5813916c9329e0458364993b0da450c4c3b89e216725fac2251eed2cae5959054972305a45c84b778d6a0fca599ceab072e3aa2587ca190d921b2c29e49ab932609944d549a9932609a44d44ab399120aea54bc4110eb12a564a48382951304fc040463b8ab200e46c546378c6e18ec3fb9038806b112c01a41e981ca07a2371c6e319391ffe0db87fe90d304945594129825221a2092c1250325107e0f2841e94ef111459b48b583b222d2368c45721390a4673c8eed1bee3bdc3688e5c82af055c148483d89fe20f2536cedf1da611346f743bf87aa12dc1df4a49907e3bca455c5ed19d104fe455813e94732c7c57a8317137128b615b917711250ace65381d505652226017889f1111285612b89df04a127a6827825093cf354c10c8e2a93bf095c17a825c93b707146ad80d72172413c663466f822626e45878b1f12d619bc57a4431894610c4252421f8bbe087a4d0caed20322a821fcc59107f1266e57a896b05822b4a185c32304a10a460728291061503d607a80a692df3cf480f8f66929f086c408494585ba0cc249bc1b5069510e6149843905291b8651c8937145a288409c899a86971b841a548b391521052400d17b003a21da148c24305220c2221ac619086a4102178c2f115b51e8e4b18fd515911b9e858822e8b13222c249457d80ee187c44580f3092d128637886e70b9e16a4513836c882b02541284125824a04fa1fec0c504ad0a3e49a8256815302a465641f983f2399c1fc828f04590fe673386f117ea0fe20fcc6f10baa07e42e8413f9c1e04fa1fcd0390dce2f842108a26851f079437f86f10b1215f41fe8be683f316ac4be896f0d56039209fc415027e0fe411985d1129e075440083f903f62acc2bf91f503f214bc665813f00ee0a3c01284a1072220e46ad921110e63c9c24b8ae90946301c1e4838287f3332c297894f027e22cc3d189db125a27a453989e7059e278c1fc883922de3b12400c94f027e2684119894f1342332c858813f11660b0c29785d100ea081427688011d8a2ddc4194801900204fc45982c31066251425f837a934341dc06b494f882a04fc116852f199604fc45987a313b624b44f489e703760b3c4f18b33142a27648ac89de9293034c06880a687f304fc45987a313b60fe48d889dd2416264209fc415027d2486524819c91031bd4373413f827e29dc11480d68e0f299461d8a548b4f169c4a4413f827e08bc53b4601862a1c1a09fc13f0392034c0e285d10b1e0af453645a79286253c8d88920827f10542e8858f13422a2415e8a7705ae3f2452f8113127e41142e8857f00ee169c440806514ae180409f814f01fa42e24efc4bf13bd2a2616d8a778f46275a4d0c415134129b63008a5e9343036c037900105c125164a28a6d07f229dc54491b1134129b653e8a9514da2a5c3b34945928a0fe44a4421599ce08546974ce98bd603ea54bca9714f9339e1048219042e34ea672c05f04011e8e06d87a287b3297c08983d9127d338671890cb1da91e8e20a87a2999b089c10d8d369633128c252845917051e8e06b84150f45285e17c865c8f47081c50b852f163220e43d190fb0a76011c8b783828f47081c50b90010f452c66800820716323332669c0a11065333610387a3142f105406b86f50baa16b4103898d142e38722d3c881066a0cbc7d591f30b4d2dde2908b7706f5332e20a806e998f26fc2534c3b862e267a54bcc3b152d24366ac83a31db50cb6196833486cb00ec1b2441f8dfe107a30ac51f0c290c1e1858157121a0c1a662c6df1a3d006e37a852f0036147c32d413188e604c2250c3b909410e0e782838307363b9a661c0411ae10b361668112997b18e429e42cd85a20b344b14cbb835a03cc23d4cb98cb641fc3304cb7822e128a5dfc4ed09f2185204bc09702ba0efa501cf07072e3bd209ac4671e7100d601a8134827b281c4fe89eb141204f45014005800a2efc05348b7916e08fa656c6f10d6132ae29782b69953206c2514ca7986a0ada127c095049d328e61a82ba9943071c7bf4c9f9eca) (ReplayFast.packedGroup 6 0x474a466c5b504b51f3e5db88f88c6f048455c425b941e27fc5048847109223ec4ca422b8456164c12d8231045618dc3e78a750946198a31bc13f03263dfc0cb82c70c6e0ae2115c22b11a5096e12d82310b26234a212c8df119a238430088da84b717441fb82310cc60854494813f094a111412d830f1aae45a446e80c71a9a39043c784251a5d237646e911f11bd096e11885d1042a198c2518a75027e096c2528445081e16d412c88d922d226fc25b9106937f366c0638d4d1a2e33246a8425b84b6278c20388d492531be47bc8197046240e42e885bf0cc616a449484a9003a424c8b749298df20a0212dc25b1251246e0898af5059e25aa463c1c1036e231a331c5d10cc619944774663a07243042e88663058e29d415c88ef081e246a4dacbf11cf526ce2f7843a92ff08d44afca09141e265417789fe8447085c1118d3492b3007450a42bf857e41ea4aac3b50985253e20f8ce4871b34cc1c649378dd2052247dc5a50ffd18b661a82b8871b29d41c6891b0a6e0ae2142c0e1050918266b583a3073e357a301cbc91add138e69b839d1c850b2e30484e30c050b16317862c857f0b144b182bf12bd0b1616582c51591234e67b89d6912f10442b9462d8c5a21a23bcc0f505310d5e37b835686332e2c3bc831886272b941898b1e90eb3a641cb8e928ad30f54259856890db13fc61d417d82fa0e4a421cdf71722367a41ec8fb11a5203e10781dc8d7326e458a8af509562c7a342caef15be2c344da86970cda24da2a5c4150e9105f634086d882ef05f40bb80a68a7320f4081880e89af057425a44b1827e292a253c6d30d8e19621c2c4ed1f9d0b1e08982c7022627f4164893085370a64398865c84e721f4421826910e905864aa816112b209944bf40f581e203d211ec53918262c4a083c8690b5614f203fcb3f0682041c03f80811366413c4df80d3094e05d45ae422189fe2852083c07f079a041a0b0c273112d041e0838161094a020454482210caa33441744221967e01fc040810702c2129437b8cd1057a08f4544907704422fec5818341093a0fdc032854b053627f45048a0f23d224c214dc4b105350886528893f02422caa0b0c4d70d720584083807f0102034c4a78cd10dee0d6411083851c3e275c5fd831b04ae069c4f4438580fe1044342422183ca3edc29a82211f6e0e14276886c929f135c35c8161020e01fc05083f700ca0b7c5fa894f05be2fd43188495133217ac30e907b01912cae4eb8a5f127e2fb453046b989ae0584083807f0102034c06883f71512019432f82bd05be0d0437b86590c5a18c46218a1d0a95135e0b08a89010208f4174410782c202040838cd1167d041e0b0807f0102034c06883f71512019415e8b950cae126482789bf167e08f41ac86b909ae2c0c25b810689af275c68484d7163609a455444d7837a135c3e48727165631dc1348a9c905727fc4158a0885ff437417f8254991325c449282ef12c12e560408161167e08f403f8411172a41dc70f813c972b1bdc050849508ba35fa59fca8905d30ba451e42d198d20fa2163c2d1058d2b3652f919b127d2aae4eb875314c1110e23d80f3096e110a0b0ca8902c1295619290b88b3b147c2af86910b39281e06d819c93b7170477e494fa0f6281a436c6950c391a1603f80d31512194c16f834106b2268c436454b92ce2c1c566919d16110d3652a893f0596275a0b0c1130a962cfa083c341069a0c6c0b0407f8102356c5c68107008e33bc083804700fe2a2487d8e1d1479041e0838685010232245d380b3172a253c4eb42e9955609cc17446858d0a2a241128a3c8d0b028441982e505be33a432a80811ab620e44088345053a028403f887913b628943d2873d0e8a3cec06e878d20d23d4c7498ee50552086c2008e5c80ff02046ad8b8d00fe011c677868498531b3c3618cb880ff1a146148081174e02cc5e6807f19a2041c5448c89172a0ffc10b89332276252a644c3cb020d30a603f8cd28d571aac745498d919625ac205896c8d0b01fc5448081014233b42b9898d0d0a28f25cec3e9144e130a5cac2570ada12a209cc9a30c3901fe040813900fd28161a08bfb01b633aa4fdc7c1063642fa4d1c7310be115962b285b1185125de46c8a0b0816282203fca8900fe28f2391c437115d01fe17282df0c66041c544894f0792011c03f8a4b2292095c4ef90be8a7f19541c1443d895a10f2148c5571729041e65381070142020441c89a30e4626cc0838081137e313c0238341209e07246ad84a7194e028441c89771c3a0f54408829106b21b0437b916e8523289429f83b3052221e4657841c9347334475c86c122dd25de0408d5b020e0d040e484731072329c05089fb20ee08f48b748b189ee12a2415ca0f0c0226523c2cc891a0d13161f784c507d91c8e083808102730d0441c8d5b0392307c67641358d563e2a083c107057a0b3409a804700fe43ec02a88b0826b041c54480a11022085c51e4107994e2a24032878502721c8c02390fb010226fc09a8a4b1c3a02fc2788cc7020e268c50341398f0a02846538a8907aa011c03f8081137e04d402a8053173a292c2788fab04ba20ac1878377181e127409c8497097211023c2ca890142329c0328723008e1484885807f21f62e745978e1d1496166c441895510be45145038b8313f91c8e0508833194e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f24072859b02fa0f4439b82f11152134403a80770452081c12a82410c3e037c45a83090d920c1206fc81105161cdc43c81dd0e7a037417882e701be1a1c20a88390d2e1d0c3eb8383057a0b8431f86570c9e05547a38301092e06742cf849d088a378c165876b1472199c2ed8689098e3f643e287d3067a0cfc54e41558e6e0bc407d815510ea106418c44d187a205f45e488110516081c43c81dd0e7a03741c180e50dc601dc114859b0a663eac0a78023016626f45ba84d121b914ce39b80e500ee0bc4087841b05ce22a418480df0d961a1c2b9850d965e21d2268c6c90d9619e426844a781ca09542b188b281e3166c2868bc9094e08a40be83310686094c03b853d1152252433780f10a6519be29e833104a60c3460c8b0e8a7b21f4447826d114914ce1e28c068a1b166c5e484a701a60344114817d057a039412a8563116614cc16d853d04aa0394286453d81ca09542b188b300ca08d407283f7164e217c29e83090d9619e464e453d85e232248a2911f159114ce12a823501ca01dc1fb8065057a0b841a28949023604bc4498241022619bc8268c888a1b143401290e301e9143630f82410525129e5e4895b05ae17241fb8065094d05e622c886a82e705e40b9847289a314f450c44b5996e0b82244cf53073e28921edc01723010a2e288850f0a1a38fa075c35917c6437205cc0b907e503a65ae833101d603a4639830c82fb2f241458cad02fa26bc1ed8fe10a6642a4339898f0d96166c6ad84b50986126463343db97920f6c145c17d0b362fc41458bc90caa128c244851f00fe08a403b84a508e213446ad9041152210d42828c4f13d113465e4865508220e1484b428b979205f403f828b05b60b744c18bf10b3615bc1e88b8d1822134424c83fb212e1a1415e84bb0d0202c407e8b2f164e1e8c581826d15bd1a1632b80830d0a3d6c261468585ba0af44a282f1165e29b434244d187f643c218cc6b9080a2c8c57b91b113750a2e0be8bc90b362fc425184890906121c03f8077040e016425283d105160b5c5e68a59179a07241a384a5088a1db444e843905ce0c6c59786bb063214440ee883f10850a2e6ad8b8d179201fc03b822905c21bec15d819d03b2134450c83cb096e1a0414588b5180d10263be8409080a2402253cc390226151c8e1417d82fa2f242538673195a1b3c03f807716e6124c7c1817d0aba2f242538533135e2f0c2cc867310c62f4c1b682e0894f05f45e483db9946319a0becbc917e201642cd807f00ee05f41e88b73094e0f6c7c188ae8d773b4c41f8e2e8cbb292472444a7a0820e1430c8ac3072505f65e4807f17e201dc02c859b07a205f416e84a7088a0f6c09483fb079612fc52c88890c3e094c12082f119c1129e5f88bc900fe08a41e8859b00ee05f416e8d5b16e6161c2cc84a7017e1aec1ed83fb0cba42e41298b2f1349197652c88af094e016432e819900ee0f2c26184370c3e222439a825315f119766ad80d9183e02cc52c861f0e46130a1edc3cb1a0105f65f88bc907a2166c2cc8587171a356c03f807716e605f41ed81c9174e2f3462580b3212e296430f853723410f6e02c807f05c21bec4569211033a0f6c32e8a17116a09520becb8d1ab601fc03b8b730d7605f40e48ba7179a312c059909714b2187c29b8493086e2954261417d80ee0b8437d88ad242206740be8f4d095e219a0bec1d900b2340487883b503520a2c0be46bb8106423467181c50056312c35d86c112a906a601780b903512fc65e4807f0dc72fc43714af985e22be46704b75800e2dd2371cbc900fe166c15e895b05ae044c3718c390a8e240c56a92151635328e2e4895a8ce714cc85341818ce6060264bc5112025319e04680a09897307c6334c45845e0b925e4c7d5179131061a786fa89b309b4552404b91de1294251849709b21164025889e9877013464b4c3992da232c13789509793332c1e88bc9185d2fc616e895a97db0e7c74b4bc98dce256a5dbcdf7074234a25cac901120e233c30088f68b972df488c85ca97230d0416b85d7045d26764ca8a09141e26744ff4b8b935a249487c89b895cb2b1c4b090f915c92cfe85d85d68dcf0b5c3734b2b85ae452a324c6e50c91133e2678250963f08bc16d90b0961b3d3c7a690b0960725b47ea8ad495bf25447ea8a9c90370abc170449f9036127a55cc3b50d010c1618288dc9513081416d8200949709fc4f4cafd19460b824dfc1e50dfd255e11782db0bad1f561e880d68d2f0d041a182f080b729cc0fe895700b60fd2178c69705e2312a3bfc5a30fa902e605c877e87131ad41c449878d8614f21c4c3891979255636984929253005461c48e18136222a2eec52b0bb9237644982ba919b1b04466431386262bd2016c3c50059233636486cf12410a5614a87310da90c666e18d8902d20c62438c03d1b111b4e36486cf0da6248239cc11314be2944438893e8cef19dc25a47339882198e62289871b4d052637681488123024439940618aee3d64030450392aa0f52115d1f30d8908962818738842b23742c98225046208ac37a813f0326220481c85cf0cc6196c2d483e9042a0afc53a849c844b23742c9822b0dea237465f88bf06360c9c1188215044a233246fc49d187a125a10ac13f046208ac10a893111b218fc6ab806d1a9a34ec6979031103d237611888db827e) (ReplayFast.packedGroup 6 0x2aaa49bc45f21190ffe4f289e113220ffc49b89e293e3105466149a38ede0b4a494c49d116318c45c746058a3607743a187d70c0a42042ef8e9e9113095c12e82410661216e09f8b2e8193445c06447778102234a24fc13f11b102f602980bc85170a2c42d42af855e2222200c0d707a2007e06b840104ba0fdc02f82db003e03f415e849e8baf08bc69988ee8803007c0bf805f20ca007c04185d701ad0cb63608b60837f12a4170417182e206fc89b8a7f107e100211ec9a312d606ec57a410b880a1dda02fc10b003e035c20883cf045e34cc4f880d7082204fc3b6822f1a660f3c25f823d00be05e60bc88ee80bf017c170423d845e42ec0f88b7d047a3ca4821832c847b08bc85d813f03922cac11e8b908217042c45887ed81ae0fdc16b822f03ca1fb2458c10b0392035405990bb11622e42085c13f1726042c00f813f04ba020c49490c9098241ac19086fb142d042e09f8b93045e075488890bb003e042c00f80d7045e07c417082af082204fc12e8257129a24d40ce84bd0df52866192825c8ad715ac1264a17845e095c147917b142d042e2bc906b0166042a50bc19d055e2eca4f4ca7d23222a4a00fc01f01ad279e5438a60936b119c1ea405f827e07247c58b1300bd268e0de81c312c5007e1e8801e80bf2cfc117401f803e0724831805f11e1266631a8b8080bf007c16b81c9045e42ec06a825d00be0a3c1a78bb291db18c45ee469b949e2a0c1368a9a803f007c12e832a84f7170413d447b879a11ea00fc01f065704fc5c9401f803e0cac2ebc2db061e44441fb82bd027e2c7c27d841114e206ac88f8a6a86570f3411782e1055e44442088d3322de23ba0a0c9b9018b040c4b5401f818a0f3400f40c584ae444485d822f027e0714835832b016202cc14780c511da13dc2eb8957055e31040ce401f845e266416d8257027e268c8588257134a007c17e8c1111dd007e19886ef097230fc34d801f0281269609f84d89333095c117813f1332268e208894c933308bc17082af04ae2664170852503aa04fc191824305fa1bec4c94999987e0cc24c3c4851885255609f91a8928f05a46d248f1827e044c2a38a60918f231c5ab48ed81623fb2473c6c30d961ac2470c65f13321872440c6d9072506ce11f81b307290a3e059828e90b7220442d48c98d4e310226ccaef09b22c22463cedd1669202e4058f64915f291c54548a589da2cb244ec41b092d223e22980fa911325340ce48858a1e3e02440c9b522f2308243ec0df04ad167636486bf0b3921ae5578b2304da2bea431c341217631ea422c9df128e28522dbc4bd066909c62db919284cb09c413245a58b4a0332219c0250866162231accdf0c69210e5838967160a2214577481387961e62407c8e711e2232487c88ec8fdb044c49f8a5f21f229423d1ca6514be267c3008a5286bf0d7c1b08ee28efb131c26584cd1689088e11189e68edb0f3c06f4723879e1c762c980de8dc7107c1024157804a055c12841b98372033a369c6c1130d0ea61d48af48d772efc84e867689cf4494089427184e22da2132c8d911f209944794305860a044a071c0e31db5100627384008d7317b450c40098422002234bc511101d1a2627e88808d0b159c8f9466f83b22e7a333c1d71839050636081408c9f016460445db80ee301a2cfc4c91475006e00d85d08a7f1bdc63f453d83aa2f1a299c81303f62862286c35506a61b0c83744a7894e1372282c19f034a2382268c03b16fd042e086810b005d12d68bf8a60894f06f4463449f927e297c7ea8a5088033b9c2008e6086330c64089441b8d821b4a1d4c1c111f10d9e5ff8112869707ec15c431995420b3c4a8430593620b3c492415181ea0a4a071ce091e2a038c7248c971b5d026e0a8809a85970fc41f785b107250aae58b8af3052b09b4553401f803e2eca0bec511164105561e980de81e30b6c8a540eb81d600e401f8d8881d7370c01d8d7a81bf2f2406f807e81d30ea476a40df8b36037c074834105ba41043718bd301d60d3c4d140eb81d2166c06f82dd0dc607245e480772082141428f8a91094e03ac01283d1189d03a606f859b01e203a428284bf174903c64ad80df02fa166c0aa8253066203c46ad8f9b0a7e41020aac0e501d3256c06f817d0b3603a432a83d1070503a628f8bc904520b845259041068a20e420886fb1345037e103817d07a21b8c05f80df05ba20441a3828b022607743a0875b0a8e09f206fcbc90dc60f44145820702fa166c03282bd01be2e34074815506423f841c18811082a077c39e80dd096a0b6c32b829510f220440b1828b165e289443a8b2720d2038442f91450e39055607486e307a2037c41c8253061e2f241458229040e05f42cd856f057a0cc41c1881110f210540ef87430fae055431f82db0c9e0aac7a38497060a11143b586050596199c662834b15e90c1624e8382855718fc408841510f2356c33f830d0d9615cc2618445108a14320aac8391ab62e34170808d18e60c341558c7881d31b8c1e880df10722f2403a8077051608a40be80e91f560c8405987ed07062044182849f0c9e0552182c163017e081c2228185107e367c1cd8d9c82ab42341b340e98dc60f4406f8d5b04a62f2403b822902fa166c198810f08360c347f8802b01d21b2c64e82e081bf1b8c1e884d101be41cc7d540df8dc6)) (q (ReplayFast.packedGroup 6 0x45c41d98e88819701cc0f98e77103e0e7c7408d9101a603443a2871500fe010c288820f017e31640728e73030a028c0b480851622374a043c07303ca1162039c1e5017e351c10e82091cde032c7448073074239da039c20d0e8a1c3c03980871ba50836106829e8413351c13d8208853f364453f83cf1d0d08267448d4703ca0e841048e7684f70e8473b8e8508da029210ecd4707463a020f9c1f31d1241fc74241f3843a364474081e30e7a0e6c3d68e851cfa07cc6808dd308fa120c741844b216d0876288852b041e01940f2813f017e0f3c03f8e8704ae364453f85c10e7a1d0439f894b1e761d6c380827d0a9a3a1483f8e89043a0c3c3b3877503ef047c0fb42099cae08242fd8c591a8e032c20083a31d0204fc1e78e8704ae33ea10ece570d2e1d047b68e73043a0f3c74385c11ed5087612a80db027e3a043ac89e683e701242378f3909da0f34740839b074639f46a390972416020a065c0bf1cde032c3a2870f0e7a3cec72b80731ba63a145d783a1053e39dc735804908de26f2065c51b006e08740ef4087a10e3a12004c1f31d42021c00481f30cfd00260f98ea1107607cc75080cb1d2e002402380878746352a004ce25010e396410781f31d420e8c6a58857045a1bcc753800914fe364a004c1f31d420e8c6a588571c4a021c11686f31d4e171c05f8e590a56083c288873d0e821cfc3a88f3b0eb63db4380800904fa3e642a68e6d068e3a7431f81d701320b8445688dc81730f6c05c4263808a3cda0f9c0871cb2389410480cb1d2e0f3c1e08ea71b2607cc74e40cb810e39647128209103e20fc1d08397088a352c7528e9b014208b43798ea7215e40c2043c0870b82171c75383d11d41021e712821b01963a5c20e83971d3614ec3a2878d010e02fc13190e709bd098e065876d1d2d032e1318ea7079e032c043426384c609ec74e85551c4a086c0f38d9284f7021c1e080cb9d42032c6c942639c4a086c2888e97083a1d047b68f67072e3a7474d839f03d63a82043c8071d4e1efc6a581e51c4a31bc636807f04523a446c985c10436144401d81e322f213940f387450e82191c32185510aa61c543ad86bd014609ec3ab808704c520ee1cd8e9a900f389410d8511100e3a5c1e78ea11b260f245908e9c900f389410d841d0e8a0e7c1cb87151d423a6c0f588068f7f389454687450e2a1efc74e8ae31b25201e6c988071c491efe1d083a30f7d201e5718e9c8f7f3a5c1e08ea08edb0e846a544df9bb22c9426f83971d4a42a474d46f38de61efc3b68e248f7f3a843df8d9307923a7403f820702fa38923dfcbed1d411db609f80bf043614443b68d9300763ef43a2871515c6431c74e87c11cd91e86114807e8de70f4433fcea107360e7c74d87af1d2d139653f81e70e7e1394869463780b21264680807a88731fec5c184388c4b0af409f85cd94a2299452f88e50c6e24fa258c8db11c605c458988e300fe066c85d8411079e173425881c919c917360cd90bb017e12c40e485cd001a248c5f4891d104e34c22e6c56323d5172e336831512b9169e53a8a73039d167e4738c8c89e727c41ba4459845a01fa1ffc38d17050f6601d90ad1f790e9e103807f19ed0e5649f81bd0dca1894091839514c20e9c2028481073a42aa1d3c39514c210141ca8a610c7e445c49f8a3f0b460cfc15e862508fa06f437284c7228e0f643e2841904de23940e483530846299483a859f14a6297418e8799133e0e9c41d83b514ad0e56372893f0c7e048c09f88e5098e24fc203806d20ce27147fb82bd222e328451f899f067e02b40b243678e0e0d9a064c65f01910cbe1998ca1065d0ca611988d285f3036c2fa88e8858b04fc457810312a90abe17c833283f30b740fc429b80fe234a147c65b058a1732145c7bf09e505e63b5813f0b4e27a442f8fd90f921c9c82a81211482299c1368a6e82e301fc06b413580fe3dd2086c459211901e6202807880bf01140e4805f02e20b64431891d026a04340b881c905b2017c02283412176444460f80d707ee03f415e817906fa24b44ea89dd1322276455181b10242201c3d0417982e204340418045222213ec0e4805f05b20d0485d8c1f027904d60e481710dee0d64022805f05b2218c09a810d01ae0fdc5fd8257063608d448e895e82e3017c09a810d0682011485d81c92222307c06a8015027e05c412e825709520a3c171834f01060c6c27b84ff055e172c022804902f105c6145810d010612f40b8428b80be011400a80131f2224744eb4171821a04d402f82e302e20114024808308d602fc666828a82e30a7404184450682011485d81c92222307c02480130af611941c28f4d19ca0e5448e817080bf0d0402290bb0392004c83282d700be0a6c1c28b9085370d047c586f30d2a2ecc1174135808a01241a0813f01be0a6c832805f026a322a14dc329027e012406f810d0682011485d81c92222307c06a808305c60a6c589805d02f10a6e0228341217607248888c1f0032005c09f8f8b0de60c7c34c829b129e2aca194c015027e012406f8045208604341a090bb0392444460f80fd0dee0b641ac8863061e0ca448e8341217607248888c1f027e12e41ff4329808a2474187813f0092037c07e886d06663cb433f83fe821b0114194810d13c20d04832861900bd278609f804913c2037c50c49e1827e) (ReplayFast.packedGroup 6 0x118c7e840b587a2032412580b501c6093406d83fa849b216c0bcc65f09cd032612580c9223a1f5405a80e302f23e2c1954179a0fa158c0eb824f0d321a94648807f00ea05e42088949187a09344cc82e112a62ba2126c0db132505e603f856303ae1a94648817923ca20e41708c35242103262b1824b23e60f440648fab0b2a2e9c19a40c984960f44064856323e62e9a064c24b016a13c43ea80e3019201fc478856305b6271c574824d20b50a5e20082de8497094c12580d70e46038c1c582e9046f066c11b424b87a201fc03a80770b3202d4071856303ae20e41258c35242222d43fd8f4d07a6037c373865f09ce3d3c85f91cd10b5092e05a80e304960f4c373424b8f42015c32f84e710b6087e43b90b10ae505e62b18f8b063e092a096c065057a23c483282db02f102d605a83d10ac647cc5d38b92816b038c1e980df052e08cc116807700ea02d41fb883910b604b48588f4f1eca22d485f875912fa0232096c5730d9e25f48b740b5825a0f4c06f80e3016a094c14b8233045a0e2c0eb880d07a2087c17882410c3e0c0424e84c3086e204a180c56301c602d4096825307a6037c14b81d704660e2c116880d07a2087c17882410c3e20e40f286ff00ea01dc459845301f60c0445a8bb310ee42c437d83fb09f620cc1a48a70843f087c536811309b212647a78736852f0f440b8422b8b3218b2104cf270a0e07ec14b412d8b3604b20a9c41b0b2e128a096ce5320fa104c351856303ae1b3c31c8670816b04b405a87d4825b158c0a9802304a62ba418e8b92816b04b42b1849d016a0822096c563002a011482180b104a102d60e2801d016a04b42674209893a07141048485045624dc0f4422b8ac6094c38d822a8413448424e8c0f07a207142b1920b1072036424b91f31a661b9a071c69100fe1aa428f80e30452199c2f482090bd23e7482040e38a3e1aa488e869100fe01d45ac86e70792420c1e7907f163a3d5c222883901c6340437e84928ccf1a445ac86670792420c1e7907f163a3d5c2228b0d01c7473442d80e28ccf2d64348807f04520e2c0f286ff0a3e1aa42b181d70d3a199c29a853b11661c3c5d29041085612fc0f286ff05e20c245628a948e1f147c34e86670a6a2d640f286ff0d522e94820844508563382379c2f101d11a762f385ed09f21a4403f807500ee081490883d116e509361268025052d1a4606b83cf0a3e1c3c88e869d0de61a4483e856303ae036c5e2819d1242199c29b8c608e1f1c3c1198b5907160ba2387c72301ad1bce0eb851f0dde158c348859720fa281a373c0df08b119c62ca8671124115762ae85b28d7b34cc22c46b39a6608b2248c493092214dc1c841f183e219ba342c39f1a4919ae1cf8dea8a9314442878e36843308641d7443f9c5620fc759430b888a10fa113c25d0616095a0bec7f50461002646b80df06a5000e001817d1c19000e6c080030786381a001c2271c2a37240048dfd008614540018219075e0f5c20b80bf0b8225ba274c3df212d089e0be83d11c1905f6004839f1bf900266c080091a563724023817d040e083c87d8dce82fb0f3470683c71c0e05f46e442198a221e743ee87470fca076c2a48f66801336040048e15079e19aa004c5c10a16031c019896f1c0e0f0433540038d0a34ac6c080c70066089c70a85b51b9208645a68acb0e7a1d1406e8715146e45e400180a309d2153c6ea808504a2093417389df05120022113c6b30d0a089c69546b39b02164c3428d2b027e031c1ce88d51c0608cc37390d88d0b1acc701868500fe081c35e86f31b011af63598e030d0a0f3c70a807f040e37242da86bd03ce360235ec3cf1c2a15541e08e068d671acc35e8d811bfa0f34379cdc90a2238342e88b210792381a35ecd811c261af41cf8e0c8d7b1acc6e481e3107e1cfc3808665088a1acc6e485110b6a373c29590af0a991ace10d8dc88d0b0e5c6fe467f840e01fa335c3a31c19134e2d684d28c8f0db4570464387b62daa2afc66b1989018e28f80630a760e4c24390b303aa19442af85070bda1f9a238c471014917ee445889c8aa708cc0fe455195822d5a28dd0c304a1137e4a489bf08b1123e88882ba88f3099409f8a3c88db2c6c09f8900876700f43c4439588a6129217bc3ed0d0a0fba14fc3d30ba109ee77d8f01089637ea00fc01f05c908de2008232843f3ab43228ede843b251c6fd420d82ba11020dac1b1036a250a104c4690c39080e0898a5f072a296a0adc15b1f5907ce35989948197177c5f940878706425c3044073919a123a01ace2318b201cc72b8035010e351c01b8219073a39f4742827b0a76018c2808e8908022ee41018e831cd60a7411b4087806a01cc3d08e56806b07cc6e98e6f0f521d0c3eb80871cee00d422280cb1d12315c2ef8e8308aa197c86740cb88da3a1201ac0871cee00d474480cb2106351a01ac1f31ba639bc3d480731cae191401a82091a8d00d63228511073a3a1401a8e7d0a023a0a104c0871cee011c89090311d0d07ce73780871cee085c0658d470a2207740f9908322463a247438645206107ce222847908c63a2410f8e82819701cc72b806504660e745398e7c810f021c1cf8e80810f021c1cb8e7c810f01cc17b8e5680e7032c03981f31cee3644742881f0e8a1e3404380430a22083c05f8375030a11140b180831ba6))) (q (q (ReplayFast.packedGroup 6 0x120c1cb882882eb13340bd40c9878e0324425416b80fa20dc41284530a261324265836f1ea611343df87870f1612b4105879101ba1f5c5a78855090641a4840882902ea2622064c4cd075e1e743a3871700fa20dc01d87a5214a0324007407d80fa21740af83c71095057e266817b10a101f601e8bfc80e3086403e851300e2057c01e8bfd0f1205ac1e18cce82d701c40af821900fa144c3c484c90996131c0c383c317de117c66a8b5516a212ec241826302d5061e10c807d00e2057c1e1803d0a260dd43c787470f4a1e2460b415f879a057a0bac2c9030e06440ba82a7073a1ca20c6c4cd098e1df42178b4082bf0e1c10c807d0a2613342aa83af0f3a1f7438b87470fca0f346058ae314fe09d42ba40c982c60322038c07100fa057c1e6818d070f0f0c647418d899a302c0bdc3af207e1e720afc4cd007a0f0c66a83af1a5a1de43ce82750e8e10746134071843201f428983cd00e2057c26683c30e96323a0afc071043201f428984cd007a2ff4226817b0786057c223417b899a0f0c28c4175899a132c1c3415f80e2057c222849d090612140c68263008a05ec0ba870308e601ea0c6c07d0786086428984cd0e9605ae5c483991961057e26684c9098e057c5a54071843201f43458445099a13240c681870322131c2528725130a2d1c25d89c9020605ac3978727026e01b40388909145204fc8328b49166209b455e4725843201f426484c708221c9425d8b148e4b1a2c0c681870322131c4b589011372208403681030e4914663a58cce888f1d2c5f7407d8f06111c65283c119b601f461644478f06340c10c85190f060e5c660844719f2120c3ea8cdb16f61e223eac48307be1df2223c7830432146422387890786336a3dfc84f1096217428c844d0f130eb47b08fb48f071e0c10c4217842e3ef23c1c7830f0b0f44427478387a22144432873d0fba1dfe1d683cb1095086610c8d0f07a220ba244c48917351de61d784899e7e122210ccc3117b600ec41784cd0786086466e40358112022c01a4775897e12ec405849c8edb3344163476781be09723abc08d0ba91cfe1e2809a830307140a781808e3715bc1a0470f96a608b214bcd73041e35c2005c00b052d1c0e00591b489a7002c26944438016110a00fc00b003d05ce00581728123002c0484073801601ca200c00b08011c0600588808dff002c4c342d180160b420a8c00b02a1060600581808837002c20d46fd801626ca21bc00b086d1b9e005894e8db3002c3bc46d7801632ea07ac00b01e905de00581768b3b002c2ce46d5801631a2363c00b121d1b160058c128afb002c2be46a580162522351c00b124104c60058130800b002c002469f801630f234ec00b18e11936005864c8d33002c608464f8016193a342c00b0fdd0036005800c8cf3002c36c442b801610aa338c00b0da9045600581148be3002c2f8466b8016307a2bcc00b0af103ce00580f288e7002c2394421801610821bfc00b06fd06b600581ac833b002c0ce40a78016029a2f7c1b71e123df40b645dd80161cc42f741a5834a270a047c1bb011d1646495846c8ab73d042a644ef83623f7224ac5110bb90b3e16791ce87b3253411643418f8a1dcc1a0434585ae22f21a1c591191904e6005813886833b24179431780161b1217bc20700fe247212fc7c105ed055e072850704a219e40ab42119b7e08446f5825f1be6086c41f841d088a40c48578df0842308441e68dee842319ac12f8df30746142c691807f040e35dc1e382111bd9097e12f83d11bdd097e1e9866a84232c846df41f7868e1c1c187824e834726b4564831715b1066e24c849480a30cfc3bf404d81161c0a005c00b00a2119c0264051868201440d188d700fe066a0d1c1a300160f345c641a380161bfc0f2822f06f613bc0239121068201441a188e91eaa3fb2028c00b0dae1b1c34f400b8d3a0d0c02890bf0dfe0844005850f068a0d040d180b505c218fc026865503ee2f546158cd907b219c40b1880c83ef1bfc108852b0016143c2e0854d0fc61f7c3a38f6d103e1a120d1c0510686068c38e8ae883471b5c36383410b9e256a028c6ff03ca0d0402881a3045e3b3c0fac71d04ad068e37f800b03ee2e8c601825f03ea1f6c3f087510e2a068c2ad8783185630541e28c1a83eb1bfc0fb8c0304be019402881f5042214ac005850f068a0d04170863f0a9a0e7c2da85c510fa24f4520914513d107de028834506820b8437f852b0016207c39f8701073e1cf479d806500a207d4108850f068218fc2a685b50b8a21f4474895513d2467c8a281f680a307d437f821103ca08b434c8c51175a3014050825f00a107d615e869c80a307d40288c748d3b1bfc0f284590d331bfc0f28341046208540cd88d68d231c7412e46859ece3052338cd0d22e22fda333c17f16b918e604685be8c5b1704063896e8a2b367c0b48ed289f71a2c2898b2889cf2edc1d1868485170a2c87944cf915a0aea1ddd10b09da42a2013c0270775056e072815a891314547b34433802e10ca231c2db00fd0d8e1b789f086bf0d8c1af40b5827e02d221bcc0f11bd106e4ab823281e303c4119441386de12221fdcb1f04650c1e1a18306877700741dd434983ae22ca18ec3450f090c061da8a96849f04fc12e80b504a909360a790ba8497172c7a582ee81c7097438340c98092) (ReplayFast.packedGroup 6 0x236c53041cf80fe46aa0bbc07f0c1104ae25e84a480df10146b2405b840e01bc17b812b00b605dc79780db112e238a0bbc05b01b61bdc319872105b20d6c38285d3030e2024157405b840e01fc02d82d919ed016e037820705ee016c0bb81cf064e1bdc20f831b1571073e03782f7040e3cbc0bb85b10dee0d640cc83f300b60f1412e4177840e07fc17b412b80de1bdc460406f80de1bdc103812b0d120bdc14085cf03fe08042d4895906b504ae0bb82f702560b64103807f0392218a0bbc20700fe105c0e7412b840e01fc37b8eb902ee088a037c06f0256081c03f82728447242c1114273840e05c40e7c90b235501be2c9806f0257081c1d3872302560494139412b8e46081c2588aad025505de75c84168257281487f401d89120074223834d02560af4650825d06423e7c52181cf025e0f940bb401d891240e415e801d0906111c0958ca1093629ec09f83db1eaa04ac25182bd003a120c1a682070b6a130481d807b21fa011c2a784ff15fa0d7418584268937128c248c3cd11dd12262c9834c89073d3c0be44479fd60d3615e8ca1222e04ae00e82bd027e064c37a812b069a13e427f84f117522f9c2f685e9088e1bd415e8050869b04fc0c982bd00360f4409542cda1ce08b2095c2bd207200740958c490dea173c86085d121261dd2095c2bd0dea2c04028801d857a328409f819300fe0b3437a848320722c043448be10b9e0afc2d4812b0bda22642918215070e007487e834c8907164c03f82bd11a50b3615e8ca10599111e223827888973c5478c844b1c1111860bf873288af104435e4035817e00d40514449890a1272223d1570ee907ce0f98930887b1b24318870087eb014c1fa417d827e05f2213c83f084d10be728883f1df910b67798e490b0a20fa213cb791df9100e0bf825c87c70cc44ef833482e7011481d8173021d069624b83e503490f861f080bc875b044c5728c5d17160bbc62a43ab87823ada0ecc1d90d4a034406988a90db10e76127832a873347dc7004387883e080219bc13f03262262028c22d0466015c371400f801e0142138c00f04e10a9e007880284c7003c47f4165801e059210cc00f20e9082e007870a839b003c395418d801e1f4a0c3c6a10d2a06720bdc233045e193440d41758dde160c2ca8be682d72c042e9411181b202dc42d40e7a416216a064c3e5014d031606d900080fb12441c74071990642c2007c0e7001e032403e8071099a132426381cd018a27440888371088a100c1e8910509861a0c0b5816917de1d2c5fc416b899a32143a58c808223100c26484c7018a2d54064807d00e2143c3c4846919a9031600784cd098e12dc0628b410822103c2a88910818b003c1e883c301ce01f40ba8111098e0312088c111096e003c1e181cd00fa032401e84c7139605ac0bd8449199d044600783c3039a132c2638419030e04444e74187896e003c1e1807d0192131c0c3818d0822103c4888b5704ea20fc60b850f0f11061e00783d10786039c03e8175099a131c081898501920dc400783d10786082c25780e7001e03241b7807d00e2152c0c3873d0fba0eb410c8cb107c6120c21584a2841701f406484cd182e30b42e08778839b003c0b180c90992132c26383c3097612fc5ad8b5502d61124088c1cd00fa032401e817b199e086408841cd80fa032401e817b19a905ae073807d019200f40bd8bee81cf039c0b584bb010505ae23b807081cf01c423b84c9098e132c5ad80711ac6100c03e816b1e9a335467a8f2b01cd05ae26484c7099a2d1c007807108e21044207891716be09dc5478b3902bf2ac404140e798d60eb43b0816a801f0324038815f001e11dc0e680c901ce0dbc1ea80e7109a01c40af800f019201f419b883702d61edc3a38219074220a442c9127040e29fc42841cd90aa03b41d0820a81cf073441b815f00e2003c65a885508ee032426484cb01ce179421688250f6e1d1c84c80710caa214c5c388508417338c42c415f904a082c10c882900e2057c41b845d019217ac1b7848321a20f5210cc3970191082e0af8837039b0324038851f0d52117484e83970742209441488590ca2016424185f30e01057e03e80c90892109c3d887090f2e1e2c720877f1099032603e80c9079a0f4c1e3815f109905d65f78bf902ea2f7a0c3ccd502ea340a0afc15f1095032642e8187019106463548469085618520c3c07d0322061c6054191878621720c3c175191d05ee1d68f45214903261e88ca480fb01c403e8ba101922c745da416b8bca039c0e640c9909e1e145eb85c109120f0c5e0407d909e01c426684c900fa11140648bb5008205ac5eb83c517822f4422b8bcb084e1ec438487970f160eac270837482d703245da804100fa1114038875f0f0e1eb42138bcb08ae2f42064c07d088a01c42308bcb084e1ec43cb80c91782213c5cd83cf17ad03261e0884e80fb213c03e83cd176901f603e844917962f44427807107420e5c5b68bbb195a120c2f9842b093501f603e8bb50082213c1e18bc107a203245eb407d879a213a038c07d079a01c2077c13f118d03268898b9a80e301f4038878304320f0c5eb8bb5178215545cd87dd0f0e1f947a98ba100e22f44038878317ae08643d99187176101f6427807180e208643c1884d00fa20dc412845310a2032442e816b001e03bc0ba884b087a)) (q (ReplayFast.packedGroup 6 0x23bc304843d21261b1a0acc2df0092011417482151e5e0afc02280490449042e0ac80c70742042a0acc0c70092056406f840282b3031c088cab112b5042e17480c7008a012420180df0465031e08581ff008a0124119822f018e10042388465161a23ba063c0c721b1042e06390d9021607fc02290bb0802020c0e284c11082106c30c410b83fe038e0228232818f07fc022823303fe036c022804900be0b7416b80e3045e40040f283f7101e42c449180c71599038e02f918a80870c3c071403b8216010c01d8d9e821721c471b40bb87aa0394261405386da16bc2d883e8804300fc029846b00a600c405d80b70216008402c83ae821700c402980bb016e042c015803f00623eac087410b806200fc02980bb00fe419405b83af130619ec0858d5b10721c0c679849305960f2c15e813f22a204b412e830f22b5042e029803f006202ec32f8465016e0ebc5868458817702ec8078193075d02ee05d807a817313b427c862f11c1014e01f803100a602dc04181c50229014e01f8031230500fe6898363082a00fc029907f079a0f1c4be83a3007e02e46898363082a014c1e6907f12fa1e9c59780ea81cf0344069845901ea26dc26f82b1026102e61b184151a26014c83f803f00620f3c4e983c901d618dc4be83ed165e1bd4147403f807e014e266863a807f014c0188363082a344c01f8f5503261ebc4588b84807f0d8c20a83cd06c6105423380eb1a260d8c20a806f0cae1954029803f13a602e46898363082a274c03780eb01ce130c08886b1063a097433a810a822303ac18782bd0b8e456a05cc4b90976132c597815904b9014e689807f1a2602e41b1841508aa442c27883bb007e00c408883db00f6110402983cd01d61fcc48541119a260d8c20a80b9221613d42788455006201d408880d301a203cc37f820d014d044668980b906c610541dd803f01d62cbc1e391cc8173344c20c803f06c6105415e8031052e10ec05c807f00b20b7403d83cd01d6044459781c510d60c042e389bb15ee12ac58b44cb8e0e0cd418e40b986c610541e6829701d602e4264c57310b502e60758d13052e00fc01881930172242a21dc363082a116c6898363082a3d5c5ee863110c212e421d429786c610546898f5706d900fe1b184151a2604fc0c984c9099616a401f829706da289c5b34297a21614841e685d0807f132c6898463007e04fc7aa80db0b26211201fcd1306c6105423184c9122616d431f84e1007e00ec6b982970a5614442a687e30e8e1a5a270c363082a344c265863b0b5204fc0c986f50caa228404085c919663d542908281044e097487e81cb128a2dbc23944cb8dea132c2e744cd807e1562265c363082a0f3c57044c98c5e1bd42d5819d15c20f3c5804415882a361c01c8dc0898f128c01944b18bba1102257c5ad23b512b60378cd0893744d454c448988ae11fa0d6c1ad0c3e0352206c38b00df01bc876840c80df4194037805b14111036037813f16350e86192824e80df0e845fd813f00de093c18d832502260d062a383f484970fdc088406f87421b3418d8ce705b241945fd813f00de25b44b8892512c21014125406f837a0fd403787c90e4e1034244849b068215bc300449b941e31dc56c4489935a31dc4ca440d93fe31dc56343f593762b9c59186010e361ffa1d0c3a120ca016c4eb43a1874201fc16b8065027e298452f840515990e863f681fe863b0fd41d0840d063a216a1fac3a1063a0f4c1fa840d879a3b6a1fac3f70ba2242a1d0c46707410fbe3878080875f0fbc2b283f2863b0ebc18e804707821044161807a875f0f4c900431d87a60c721d5c51709c90e8e54b87af07d90da655b83688743011c89083cd063b287c2e8825d14c10b0e02c83f4839f081c0e741758a761162095c5350ab9039635780e5063a04aa085c10b0ef504ae3578e8b0b2a160c2cd812b0d5e039435489a9058504ae019812b0d5e03943548174831312940194181831204cc5a14023829e0344011818083d71d6442d40338066355471681eb017e11645fa8d990a2245e40f1898b1ce21d143a080b50f561d6c7b68ecd235a0eac2bb827d08ae34cc8d88ec507ae10320f5c1eb07a23d8c1d18eb683d70e8475b8f631c5a0e8475b8ecd17ea10743a08f6d075e0eac88d81ea875f08b4019807f1aa90e861e683a087573afc1cd8ec5079a11fa1d1cd9907420f4c7668ec510b60eac3f48f9907450eae1eb879b075e0e8e1e38ec287433b140198d5507361ebc75f41eb83d63b0a019c3a307563b3428583a11d8600cc6cc43ab874615bc244879487430e841d543a387463b12244c3cf1d99120e0cb80d4888f170471e4427a3a2020c108441fa31e29321f2c25d03fd0f166ff8e3886f7027466b4105820a29fa03ec3e500f90d6632b8c40869b33f4172430b8afe2ea2157c2dd03fd088e10d85110ab508061008de104460f346ed42238446379c10083d11bc1088e6ba856f0402378411183a11a4202841cb8ddc806700cc3164201873e376c1fb820084e721cc1594223840e0f346ed803d1bce36f40ed83970e8237747b6822d03d6446c6ef42018402348433f8223040234846f0839b0f5e3772111c2011a4202fc1118de7016a35d46e888271b79088e6f0850b0b8e35d4111837b1b7a139431f91fa8447119c6f24201874637820ffc9d70ea6) (ReplayFast.packedGroup 6 0x30bc1498ca3020d037e7f580b701be166c2cc8587022204cc4ad83cb098904ce61783831022086c03f80b7008a09c412f890b1dca367c64983610266240c4b68aff13760e0407f837a826702dc48580df106615bc61783db1022086c3da87430ede1cf43a881930a8e16ec2e2811312b60d1c831863d063614fc16a82d304a6440c0998e7f10ea06bc1508b95018209bc11d82eb05da0a9a088cfeb01be02dc08842938706204410d8feb148a02dc59b8a77097a11a4229840916360fd443c8c9513be181212fca25073637d2109c1ab03bb09b454e40b7985e01fc10380bf03ba02d4109885b03ba20e46ad8c2f00fe01d403b813f070615cc05b91cd24160ee404680db01be1664733897d16ee00bc2bd88aa83bb20e46ad8c2f00fe01d403b838307aa0a4c0eb86e1013200bc0ee825f2416089c50a8503101a223a0eec3d501321b8441c8c2f00fe01d41c1910716ca07741df84b3086e041c3618698852730bc03f8207027e02fc10982570b8e29820eecc2f00fe399c1ea807707061b8404c8b65077e24a40ee42139022152473f91791845083e03f8c2e83bb0e0c41c8833196e45bc36088c2820f30bc1c1807f0f4202340ee85d1200214bc25182e11576041a0eec20f12b6083c165829305fe32fc0ee83270636044c1a0914083bb0e0c617867f00fe2ad440881dd0e823db43a187d702260b5c0328737081212945018445107e13ec522821285ff0d3c12e429381be0b2a107c06f041e037c5c9420f985e0e0c03f8811011a15cc1078a61148a19fc28e420f87aa21f488384b709490546149820f02a10ae627f828d04a10aa683f8232842725b456a82a9163505ce1ed817282c32b6456989ad0a122b1a04bca8104da107a001ce550006144404b8f1b1b6e01fc10383c705fd025e1e680038cfe3c0415c80972076000c6db8885083a1d143c681611e1a0e5c78041619e463ed4109844521463c8204bcdb71e020ae479180bf069a01fc06880d300ee078c3a28715072e3c340b084e907be13dc27e8097000905860b08db6869b3c041cf8f1a857319fc6db82b91e020f341e38f1b0a220bfe5908f12857301641cb8f0c82c32b8c7894123827e0ba203cc56f00f22fec1c5831b064a20aa03cc13f00f227dc511893907ee0df451a86ed227e1f143cf8aa3082228aa03cc07907ee0df451086e902c244fc3e2879f082227ba03cc37d02c206ec03f83f714e604fc1368079071a29d405b89f31106048c240862109060ae203cc26d06fa058403f83f7027e24bc4f68121110620c403c8033223e1f2407e87bd0c52151c4f98113093214e41878be482c304fc0b042e38d9205ea16fc2c909dd0b462cb8660859f326c55242cd88921a92165c8e9056b01bc8c542ad8c8a3932154c2c90ff90a5e1fb84c8851f255486b416b81a20f82013c4fd02d5005600a802684e30d8c20a422b83760b3a015c02b0865088603785c8841f04fc257420d889622ea096c12d03fd08260ea820883fb0dbc27941f58b7a09c20f8cb970d750646107849482d713b41c4410d83ae0b42022c07f059a064c0b58045057a40ec02a8059021a2df4260871d231615fc2c5889d0946118c2e6416b88de274a085ca7305ed03c6354886d0b3a0642071c06f084503265be800903e1031e36f906680bf01bc75c401981ae356c2ed40178842089a004c0e3002e04fc02f8019001203c406380450092004c12e816b055a0aa40fa840302160234646880d03960cc40fe88ef16de032445b41f58d122a220b5c0c7080605ac022822f018e097402f800901e20f8c11f82e5018e097412b8015126a005c022804900261bd4380880d11dd05ae063825704ba005c07880150de20c8c0fa917b02d507d6022822f00be042e1728008802f0024063804910fa1d9c06f805f01e2011400b8015002624d40ac81f502160e1c4828a73069a0d64477410b801203c400a8045018e017c02480df0216005c0ac81f505b6020c0fe880d08be3d320fecf4f18c107d64ad848f0c6631120acc221198d017e00480f105ae017c66580c7002a038c12e825706361be48bd85ce81c70564004401980920024063871d008a031c024825d230e1822004c01901c629cc0048045009230ba00cc0450012035c0718049051d00260228cf703ea031c45e8ab101c603c41fb81fd056a002412b89df12fd002607881f503fa0ad40248045042a33dc06388bd1562038c00c80150ade20ac18d82ff0716002433e8197045507f60718a7303fa15bc0228cf703ea031c45e8ab101c60124009882b063624141c588bf0012066401641fd83ea031c071804519ee0fdc12b823504ba0c6c45e8ab112bd07d60228cf701c611e20acc0490e3a031a078c0c702b203c40fa81fd00920b8438e863883eb01140ac822f01e207f40638049002a004c3b3887d05c20c6c28d40f183fa031c02481f5008a05640fe80c70092005400980f107f623bc34c89350d2107f60718159818e0114024801302b208345588cf7117a0a5c12e8257063608d40fe82cb19a225dc4af42cb917a2ac4163895f07ee3e847ba88d883fb07f410a4297841a01140248013052e154c10a429782b2031c1068ab1008a33dc45e856f1996093c18d882a851f0854665420d8092031c38e8159018e286440680c704ba0564171834f04ae011402480150026)))) (q (q (q (ReplayFast.packedGroup 6 0xf4422e838508221e8475c86c121b601fc10383cd088a10bc1a3847704e2079425b84bf002a01dc1fb80bf04ae0c6c11a80e701d228b4042814b04fa1d7438a878d01461d7c6d1414ba2ba20fc4ed40e9875a00ca021c331111222a429e403f9152224c352401580fe01dc04380050c3211dc069807503d2103423483d10086021c00283850822425c1e680e8800b01fc832839d007e052c24e8087034e01fc06880d310821954733864b00ea00142be8025002a2f647b282050459052e234803e822b0a5458b409b92d625a44a8889b12c900fe03f807701a2034c01f8115010e210414981d720ca0f441e68075040e02fc04d82db024e187c0428091025e43941c98e33134a1adc082835c8137021c01f81a710820a4c03f906507a20f3403a8207027e02fc20890971c662ad41ae818502c6043402180e905fa08142d9864d08b100fe14981d700fe419404383cd01360fa42089097097e00fc30f8247021900fe03f829303ae00fc04d83e9097e104484b8f9d20ca021c1e680d101a603d408688a9048616dc184410d86621bca04dc09b021a104403f906521e2052c132410d821a14ec22e819a821b00fc22c409b807e0f34244403f897e021c1e6813f00fe0a4c0ad8767021a0f4455a8653088a419431f820701a2034c3428331007e0bf433c842f03de0d7200ac3c3002a026c5ce429387a2095c0ad419f8b8236920adc07f20ca0caa0a5c2db03f60da2052c6ef00a1021e0cf861101c6034406984c10d0a0a4c05280870d2a47dc10840a581a6034403f807700ea1304342819f0c22052c14984110dde038c09f869f0d5a47dc10890df1c02056c21580a507b1067e25e84c1033e0a4e356824e833f229403f807702960344069868500ea10441c884a507310016208807f00ea03440698391033e0012146c13f14c2151c24d4265827e2bac1fb8a71042609b41608950833f14dc20890f1033e13f403f824d00b201dc0ae823a84bf031422c423b89861174234849284370024846420f8b1e167a0f9c2e9027e09920f8c739058d06be1928356832b1b8412b417791fa2c241378aa482bf189c164864882ab020c59b8200824b158c3e091f30b8503160928593024a163c062815505ae18940924155824a04d609f90d8824b04940aa918a824b0554072c06f0655009e27c81fb004d031605d815503fd02ee2c981fe810f437c33a870680e71bbc50d406780ce163c02e806f0b260af40ff82d70b99019e02e806707a61c72033c2b500bb039400cc01900ba0a6c2c98bd31995017602e829b0b26019c0b8890b09fa13dc276813502260e14892406785362ac42b783f7082e1034187831b074e267202ec01907a60a6c2c98067082e01fc747805d11dd019e1e9817700330f4c119806707a20f2c00c8cd10dee01fc0c98f7903320c2c1038ab707e206ba00cc01901ca02ec1e883cb018a2c4c4d5807303fe081c0928351010e092c2164125840e3ae404340c5824a22fc2c58ca10df2411419983bd05363de40288197051a32aa043c4b5085901ce286808680330f441e580bb01ca00640c985990b0e03147c1813504fe0e140af807300e21fd20afd0a7008104d637b82d0818b01fc10383d1079602ec07280190b2610242164019826a419405a8d5b107207241038e670032092c21a842c8177019c1e880bb026a0724103824b0cb902ee1e880bb097e401430440bb817606540624067888a019c05d815f032b01bc041817f202e0b2a0afc44500ce0316041817f1f5102ee38e815e80cf11141e883cb01761abc06285930b0e166438e8325098607c482e8cd10dee06540c980671f06210433b41f18d5e111430c803303e20d442c2824b081107c60898eb908124162062c3d1018a07c405d83d1079607cc66886f71ef220240cc8f9d01b6267c25a85d307e206747048631020625020f9c6af088a0f4453c8a610b8e16120f8c0bb0d5e0f4403780c510da0abc7c984b50b0902ee1e880bb03e201bc06282ca83e302ec1e883cb01ca22fc2868b13010d02ee22283d10796164c2cd85990e3a0e2c5588a3106a602ec2868195121607c42c241af921619720a8c151026607ca0a8ca0b027e02040a8829f09cd054616c89fd057a0fdc4988fd5141104ce505811903fd04460a88670808302dc088804112b504467f58107822206bc2d6820f008230bc083822915c2445c4194107822206bc61785ad15c2041c22c411182663fac06d8ae1020e20cc00e81331fd6036c2ea86f1185e0e0c05b85d1008a0444020821b1846267c0b483350e6d086e7f58c32835f010405b88e88267010405b895a81bf168437487ba808302dc6178081043604cc05b8c2f13f2037c8028111008220442a487490e8a1e340d7841310f106be1a3821b0c7e081c0d78833026628c46178383016e27e480281111022152406f80410e921d0c3b782d3053a08b402b906303323d5437b864b10ee061c1f985f10856097c222823a84bf2e942b4421b835e086c05b825f1562462a12fc2070266037c408851d070508ee1038133107e037a10dc6f90ead06be05b8c2f01020b740834133826640047f580da826702dc2044111944a0e7c12f40df985e02dc8028a25016e037c088859b0ba2291425e8b368223036c56b918a81bf02dc06f80db133e145419a90012315037e06f85d1016e) (ReplayFast.packedGroup 6 0xfdc032811b008600f202ec99b1eb9010e03f8e670006001432f800100ee0f0c25f8505093900fe56c808f15f500f611e813f06620bc412c856f05562c9c2af8ff515b20b0457d4025800200145d5807f1cce22a418686a5158a1162011c00300fe41941958003004601fc733800517560004454830d0d4a0ac422c40238006093c03f8005175625f473380d301a2049c30f8c630002095c068800100fe000c832873f0661000e000807f00ee034406983f700ca104400188f10046108c1a9805f15620c6c36d837f007a009408980bf007e0804021854708d9010e05f9145209a2b1c44389ad15b2047408f89c10bde04040e8403f822604fc62d9167102a3154164913f0b462b1c0b087c50c82086201ec13f2435008e0018411007a010c02e86ed0386008c7cf803f0135008e01e805d11e201fc0018e6700020fdc019911f061e0964011859b03ed01764b58043807a23c403f80031cce1044032813f037633fc01984c7007e010c569808f0e4e1e0402e91fd04562d8a02ec00100fe0c3c12c80230b3628e2021c411000623c401e8cff098e00fc019807f1cce00041fb80650dda447c8a2830f04b2008c2cd81a2807b04fc57b8003082200f401f84c712360c6437485a3008606f4576889b15e1010e4c0897914d225ea01fc38d00fe01d466f8f65025e10c40ec403d92c63e7c1fb806515ea00be37491a4804b290c251805d04ad000e062800104ae0392000c3cd0002009405a813f14c2276c012813f14c2000406980d100fe01dc0028411016a0fdc032864f00061114252849d181e010c832849713d2255408d86e9138a03f4823827a8007009403f802f08a6000a017c13f094a4194457400381a6034403f8077000a0f0c208864f06be0094000803f016a22140eb8207017e12f425f84b708d604b44cf800309460a341a98317111602140744003827e2984002888500fe0fdc032863f20ca27a40da869b0dd213543e48793074a14a48238003043a37ec77d855f1276032c2ef886f0cd213aa000c03f004a034c068807f00ee01d400280b5110a075c05f803d010e02441ba878f0e2e028c000808502c600bc124856b01ea22a418486a51116127425190650b6d024606980d100fe01dc20880870c9e009409f8a61000a02d41fb8065088a129424e8c0f0086419424b89e912aa046c37489c5089a411c0014087804a04fc530803f007a034c068807f00ee01d400283c3016a221410380bf010e024404280a30e2a1d1420e915c8123075c01781ad01e62872043c03d03ae04fc05f83750f1e1c5c0518001010a058c017856b01e61b5c26b84c301c622ba021c1d700fe034406980f3059a025430f403f804a02d409f803f208e36d201fc025027e298401f844501a6034403f8077000a10440eb83f700ca129424e8c0f0c9e41942be89e912aa025404886e9059a046c33189c4807f009405a807f040e04fc0438a60804b02d401f8085012a010c12780e7004903a613880a30e2e1c543c787eb0e8a07f40ef8e35223638f2073c005110a01fc103813f017e058c25f817f01ce06140748b090766111a074c005107a0b341ae40e7800a01fc10380e708c20b3471940e7827e2c24043c0e9107e067a012c0d1004a02140028885082201fc10380d3027e02fc3428271010e038c25e84b90d4e12c407380a30e661362074c5c11b19039e13887150e8a077c41e89a4810f03440698685010a0014442807f040e02fc444806f20c6021c22284a506ba38cc0828918810f09c404380a301ce363c41f8da681cf039c41f90cf1b09039e8678d94810f09c438b87150f1e1d140fe81df1c7e433c7134043849e075c01f8245195a01fc00280b50a4a104487880d301a201dc01283c30e6a193c048848d00861a8c08d8065027e1a9c22b82bd00de23244a28667097e28745848967233e03ba021c41121e23d3400286bf138e017c7cf82e1006500fe05a803f126a097201fc0d301a2075c03f807700ea00bc079841100861b0401f864f0b1243c201fc04301a6034403f807700ea093c18786c103ae15f436d802f01ea06b420883f700ca04fc01f87a1145a081428d81e101620c6c352876b0236026c53880e91eb900fe02180d301a201fc03b8075000a093c3538411016a14940eb802f035a03d407983c309ae00fc09f86d308b2141c0378359048611ec043810c8087034c068807f00ee01d40eb802f01ea06b420883f700ca04fc02f869f008606742be894d0ace45ec46e834901620c24352876b061e046c22c82bd035629c43758f5d0135010e03f807508221a7c02f80430486039c25e84bf0662093a074c2c10425039e02f80d301a2075c03f807700ea00bc07981ad000a04fc6078a1d09b1021e03f807703ae034c0688075005e03cc5858005035a28741fb8065029e14f422c82bd1085010e002841101a6034403f807700ea02d429281d7005e06b407a80f30786135c01f834904a217ec0a9906101620c8c22184c2807f075c09f84f909fe1cc419685f902ae09440a980b1064630ec261401584ae0caa002c043010e001430c84bf002a0f4403f807708b201bc170833506622224877803e8087021c0028619097e00541c283d100fe01dc06880d303aa039c021833481cf1e840438005070a104430c846908ba3ae436090db0406021c002861908d2)) (q (ReplayFast.packedGroup 6 0x2e2025c001092101260158001217644442bc906b079a01f4477403b801200ac7348019033a150c0158001097642ec88885790e0600941e68681072223ba004c02b000212ec25f90bb222215e43818e69004a00c409f84a5093a00240ce803b01623e3434081390722196c005843915120aea01dc02b1cd2006420140098056000425f849d1cd241ac05990bb222215e400c86bf00760024337817f0436418427b81a4807700ac00084bf093a42ec8888703094a195c73480b114861944018803b1a6608bc0f9403b879a00040188225046e0afa015c3c30056012c09f8a848057012c015813f137609b44d3402b80960fdc01281f7223e00ac01d821100621dac09f885f09ba1f1c39687c90f72012417380191cd202fc0a4830302de05140a1804f096e1e644d2841908a2113c1b9837101461c4438a80dd0e8a1a1c10b825705ea36ea027c13f0229012e0188af5005600ec018876b07ee009409f885f09ba1f143cf841115da00c41e6800107ee2a84551837d186d012619882f1042100ee01e803b08220f3400085d6807700c409f8045006211a401d8122808b300459b826d059d00ae0418009021e20340158b7d00020f34208838f11dd00fe16d834a804b009401f80450caa0f3400088ef1cd2006409f8049124e1b5435682588093009401f80450d261932022c03f006200941728e690032000404682e3030e0972012c025007900fe01d803d8062048a01dc001046d00de0a08b06806310340378031006e00648778eb90d82072400080d5222212b41e6804a806f07240009111217619ac01d84ad027e00da018c06f000244440e490bb0cd607fc1188d3300320f345f581c90002444485d866b00de07fc1188d330f863ae436080d5095a0f341fb80bf044a248c47781f10946284415b8a4307fe227c40282e700620a445f4403b80de0e9a00cc03b024600f401d803f018a334420684230eda0c6c00c85a7094500f601d803f018a0f340008225021600f2021c0c50a6500fe00080c5065100f606283cd000201e4112403b818a009201bcd3304620a0a012c0010465008e1e38f10802b000c0e78015004611bc0249121004a01242379121078e36c47258f1101160d9405f86431ad900962e8825d208d008e58e817900462c740628f191c923c5c345915100c1008e18e890c802b11d4001400f81121d54678400380063fac011800f0006095c00a89fb07a9005612e8002801f03147598025040e010471b822d21623d3c14e8f6500460d1c00780151b3e078c4d18742802b031431f90211929003e0628041045a42c40018f4f1eca34cc0fd8233001e064c31e82550a1a3d5415c837900290096020800f0006028453988d71aba397417b804f141629142e080c5117a2ac471b8037032209bc2a3842506d6044a011c95b001f02dc0b88025045a399c0018023049e07140cb800f1a6642c401d8279007a2adc4be891f00c60f8a01ec023032e009401d8171045a42c413c8d3300061d6401e8257032a277c85e403d82e238dc1038003049e367c05f8253104e39e201dc171004a08b4759803b1c6e081c0ed87430ede003c09f90b1053a43dc18c854704da0b4a012c02301ae00ec71b8197001e04fc00180c510fa1e841ea8195148a026472e852b0082088c50a863f099e0b82011c0d702e201d471b813f0006367c6ad8839049e03640f1866b016601041c88d33135e13dc29b845904be089c43e8ef50d8e40c431f8c40801f05c400181c91c6e02fc103906500de0e2c18d8549001e29141298b3a801f3acc09f91671de6128c7cb8a428007000c77a80c51d66009401f8a61001e151c04b400f807a00fc0128023001e07fc0018ef5018a08cc02b842316263bcc1028bcd071a2c6201ec02303fe000c77a80c5007a08ca01fc02303fe000c77a80c5046604fc01ec0451de5009601181ff00063bd40628233001e041c004805703aa036c29d8f4f212e06a407687e68047008c4cf8003001e036c6fb8025007a2b848d481031de6041c7a78499058a23aa01ecef5018a445c7594025804a000c77a80c501b63dfc033803d01e2325201ec02503fe418c089402580063bd40628eb31c6e37dc3d487430ede1cf43d6800f03fe08cc011899f040e036c01283472002072401f82d505a6040c14e8ef3007a05dc24c8f4f020d00fe06d81ff00063bd406282331d6638dc6fb87a90e7a1eb401290010c7e32543558a7908d23bca01ec0031dea03140f88eb2804b06646fb8023133e000c77a800f03aa036c1478041020603fc29d90971e9e3bcc1f8847d0a023bc421485d90bbe0de477b402380063bd40628eb3003a2e4c26080031dea03140ff8ca113f2322c00acc950225003e0ff80031dea0016062822c800715bc2e89046800301fc0019065000200140628014800b04fc002896d00fe000c832911512c50016001807f20ca0cac0018023000a2eac03f80a500fe000c832823d004600940008e6700ea01dc1fb8065027e010c01e815d0d4a046c02e8ff509ba2bac3e487cd0e4e00fc02f8adb15422b24336800f0c562b3c1e1850480bf0b040ee405d95ea0c4c02e4043827e02fc42f8af50dd611b201ec07f0006419411e8023004a000473383f700ca010c352824d06620bc401e8259024215bc5698ad90abe2b42021c00300460094000807f20ca) (ReplayFast.packedGroup 6 0x21601b83e8810300dc2cb407f8002234203ec037102d01ee0008f5480f300dc45040778002207203ac001103101c6000841680df00040e54065800223f2030c00111ed017e000890680bb000447c4057800223d2029c0011201013e00088ca8097000403d404980022362021c00111c900fe00088f2807b0004481403b8002233a01bc001032500d635a808d0bd618345094031800a17d2015c5b50266020c0a84027800a0f740028bce8047001481c4021801208ca00bc65f097a311a005c00517c1002609f8081000a2c0400586f5002e00240284017800a04fc0409039001643040c98be10d1217d42d483e9093a1bd458083db002e0be2005c00b027e020400ac0050c71002e09f8081045a007c332813f07de0054010802b027e020425183ef0046045c0058f9f0de2009c19a8b32805704fc040822d004b199400f4021a22e11fa00ac005027e020481c8b0107b6005437a90c117c211a424e801780a227347b24015827e020400f80150cca05f200ac13f0102001481c822d00ae40ec12e81e504ae0fbc011801f07ee081c7aa85b500ca005c00a811b004a131c10081170016146c10286db08fe30941908385072a20b40108590804b009465b8f9e804b001404685cf0db638cc00e811b003e0fdc09f8e01060a246c59e8319094e030419f8164802b04fc7aa80052072005c12e801f22de00cc00e81cb081e02f40538b6f0029008e002830f04ba001409f82f900460094013c4bf031100962638707061e001481c8b01003e02a42608c8d084232b431a905b21bd008e1878005003a400c5e787068043129c7fa911f0f920f9c151897280170014005401f800a174200cc545000b00141e883d30081001600c807f000a03141e98d330429006600280c50d650016002840f208a134c2348005003e01fc09f80190b1e103c82285930a7621a41ed84d30afe162c7a784870a0201642b785f9097e08243d1401984be007a002c593027e03143bb80c500420e34002840f003100167a7800480330314010838d0b26049400c813f0326009c7a68f6501f217dc01185070ac2170c0d0900d0531008e06285ad0baa1bc40929045062222fc28f8367209214b200cc0231fd60064062829a803300147a780191e9a0082011c0bb0cca001200cc48d0a76008c69985ad09161b142079001018a006419a4023818a1634010858104e5008606290b10459007e06285930651006e000895a8033007401940159efe0cc2006c84504ae0904643400789ba1f1c39687c90e4e01b40c0800d026e03040b240018032093c00d863f0032001c000817101ae01d403b801f21de008c12b885b0042005401285730eb206a44c183b902521b1c85386570a4e0f1c8a8839f044638ea012d0ef0d8616bc2d88053076226d433983c7008100560008019000e007c011801510b63f84041802b057a0c3c012402b8002101401b8e0a804b04fc8ad40238032001c09f8b2f003e006c00c8001107205c406b8023004a1d641dc83b7045a285413c90b0804b260c361898f19720f52011c0010ae630a4020401f803200040b880d700ea01dc6ad80c5016a097c0118e671fbe010c10f401b803200040b880d700ee006c7338025003e097c1e48023016e0ee402190b0803f009400d801f000205c40468019002a001c06b802b016e216c1dc83b702ea429c1168a15193d00ae0008171000e20e409f822d04ae42fc2b6832105ea43dc0aa8377056642c414b4025800205c4046801903d6001a011c13f00322cbc003401b800205c40468019002a035c41c80c50f42095c0038001027e006c85f8bbc8037006c003401f8032171c003401b85ea0b842678296803304fc530832b00de33448764011823a047c00840158392092c003400d9e6a062c45c400b96020142004d063032e0b740fc870d0df2064c188835b0c661c8401f8c490bda006c004831b0fee1fec5808a0d081e184c21b400981b6317c19740078002035c000800700060f4c00080070006073c05f80091b62392c288818300450026000800700060f1c00a80eb017e142c0048d891c8a44ec4b740098002001c00183c7002a03ac0e781db0e823db4004911b1b5900260008007039e005400180eb03b61d047b687450e2a142c1e3813f017e060c4c58035020a38140b181d7010a01fc6ad88390b82313430f854f142a03ec22d8b36800f002433f8009000201fc03b8b7306de04fc127800b001a0314037822910fa0f540ca8099131e285449a84cf05c21a643268e49107e11140038584801b0004005824f00fe01dc5b9836f08b2399c0068d331e9e14ec905801904ae1ae4038401997a6000409f80b50dc20f541da86ad173a441411d86fb088a22b4461843e80170004005400d8002002c699920b001a0324038400d80020dbc0058f4f08fa152400681fd107e1e1c7268dc30f5a1fc421685011c8d0036699836f000211142c28c53094a1b0c37783010985002e1b780408013035c000c0090d9e1b240188001007a05ec11b4009800242ec888802b0af21c0c0e28025006200641e6813f097e12ec00486c30d961cc489c8c650c3a003420086e70016007c15d865910ce284a006cc5311dd002601584bb097e0094018813f001200ec37d804910ce00ac0e28001097e42ec88885790e060094018804b1a6600340d988410016))) (q (q (ReplayFast.packedGroup 6 0x456a401d80022b9a00dc00100790066000896c802f000459140158002228a009c001114d004600091c4801b000400d4009800202ea003c0a30003000402d400580be014c01d82ef00c100060028009000e18fc00082070b6a00345f58923075634c2003c0150b6a164400a8007003e0fdc01082bd223e0c3c00a900301610026000823300120036000802480130044000800504ba095c004800d118a119c252400d80220004002825d04ae002400a800d22e60b82006c0110012008c00f80050b6a20d427186030a22078c3a08f6d1ece0f0444a4009845e010437a8c7d00620b6c4008017064201ba000c011000a0034018806700460024114807b014a05640008047016a0b82000c00d00ce009c0378009000a029412e807b02b2000411482570062007c1038013217e02242b682e705f60064053829d047e07b42518e3306ba38040f180850e7a111406e883f050a3a52009c07b001a00c401180130096016402a82c322de01f40144013802600140068009014a01ec0ac82290062019c654801f081e00340028009014a01ec0ac8031040e16d401488b70032153c27b8391003900a610380050b6a43c47858e3306ba2b7478183971ddd009e0048005001a029403d8159045200c40338023040e16d487e82e10a9e13dc05a823f2292011c2518393003b38cc1ae81e71e150036006800905b60232006c00504ae09742d4800d00f602dc8bd84a921fa0bec0378472803301ec0df400d800a0974361804100a2007c00085ab04ae32b42d485ad011a0884052800d00f602cc8bd90fd05f601bc09880a7010e006432a8093090a01e200cc0851c01005e40082fb0d39004606d80670269003e00d8007801e258c02e806d003601740038011136200744b140078e26001c016401180ba026c57a8019015213743e58719015e033c04e809f02c6258c02e8af50032026c054888d1122005c31f86f5006a00ac1038031154216a444d8af1010e300481189c5024200443b882d2803b017404d8af5003202a426e87cb0e3202bc06783d70f8a1e7c446889102c6130457d8027003a298c8ea89a10072047c08e804c804f026c57a80190152137402e87cb0e3202bc067816307ae000c57b807104ea037c04584d12275006602e86e50dbe044c0038afa802f026c4b18afb00ba031c036811301ee2b243e2879f003e2a842078aed00460a2c5518af106fa04bc8ee400f80322bb2005c4db0f8e1f6439687c50ee61f4420586df06761a3c7a4814702da19b4177809d0d1a17840e980370016082a003c4c1097a020c01380070972003c02286ef11da0db437e8c98801f1bbc00b80c5008a12e426084bd0106009c00388ed06da1bf41e6820d0c8e02f2005c0ab001d001e377802b000e025c0478062800f2c9c260807f00e60c3c022840700520ce43768277223e0af40058007137500a6015840700da0114013809700520af432f402980660b6c0178af6802f011400b40278056009c04780290035023e03983230052130400180450dde0d0c1fc801f05b612f41e6806f093a14940888079090a0ff2013c4c114be010c20380271726036c0184027933e01cc1878027063e298452986e9028e0c0c25e91f680e70114107807300560b7400d4073808a000c03940458056011435686110982020c10884c10c22021401491f6810309bc01d40458c1e182c02283370056006c01480da808b1ab4349864d008a1bbc1aa40458d261bbc35680450c1e0204058404581321a4c377819d08561aa430884c121be023c7e68045240502662608611010502062e9819d060e090c040409580062862049c0c5229d0226049816a80cf00142df4063800a0a02020c005160100d60028688805b023402d4025804a08ba001c003000a4712001c0670006147c062802d011222f413f8c0d0c2e179c1c286d100b608cc11684a3145e0812001c3d1000a028c01680c50226019c2528445074e02b441f83d3000500b60158599018a08b40338005005a25f4031812b0036019c062905d032e00d2016c5990b0e03141168067000a022482e80950332018c01680408113001400d4067800a019c00d4041818a08b41548063008102160488c0104d60b3a02dc099000a0f9402d89eb017e022402d81ff010a07cc1938a0e817f016c0ff8479064a2652044c05b03fe07cc18d89fe810b021402d826f0056044c42388491262169450440858092016e187802b03fe07cc19283270636026408985b5010a099c030805f007601d403b804f126611b40d886dd019a1f243e285092066208c3b9805b0bfa17fc07f82f31e92188c14382390ec902160ff81f3013216d418d8327064a269c54f887b10fe2abc47d8aa880b719b419f8773031a0984179402b81321bd400285cf010a0db481c865b0b5a016c0f9802b0e42126409e4085800a1a2437a85cf0b520224042805b093e28cc0ff85b51402046401583550636096a02dc05b03e5025e0028096815b0ab47154037867e02b40e64035806e00d2000c00102e502f6000898c817700048a040b980020f12016c001005902de0008cb2816b00dc46e40b3800202f2058c00121b102a600083a8814b00041ed40a380021022050c0011871026e00087ce813300046654097806e128204ac0370a7d02460008b98811f00dc55f4089806e289a043c0370761) (ReplayFast.packedGroup 4 0xcf426d87c70fb21f243fc87690e4e1f1437482c9054a2dc47ea815f0bc203840348541122a1d3c3a6871f0fae1d8c0848607051207d434740159e92186c070816d0072002a009c015147e00540008013001e09dc01f4013802602544d38015801a004400080130102000400a8113001209a413781c70092013c5588531037a0af416b805f22b2015a00ac0010026002437480070032010c01d8325035e013c31e83eb057a015c05c91448027004c089800d002a00a40084015802a0004137801b001206dc00080071aca1f1c3968163088a005c02f401b8026044c00a800d0002006c021831b0c7a09a4024401b802a00661378000802f0184048861a802b004c0898a3f002a00a40064015955e00040038009036e359401f8013022611143e3872d147e09dc007802b02c618f418d82cf0c362a7a009c5470003001c016800f004e0024000801700320054009831b064a00744cb80208033009c001825c800300b400780090036070401388bd0052130415e81130032008437291470f921f2c3e887270e3200940008ff50276063c0b481b88003006c061806b00020b5c00f82df02ce098a012c4c1004e00b40078019064e12f4012402d868e0032014c32700e500060008a0a804f000453040258002109a011c0010141008600089ba803f)) (q (ReplayFast.packedGroup 3 0x86401c8f490bc6431c070871101ba3fcc39d4015812a0042007c02d001e002c00a805f13ea004200ac0090016005401d8011000e000c2f7814d00c100560058013097e0192005c01b0032002c0088001155e00a4089895104ea27ac1a280168017016c008800900021ba400380150226339c31e830f0636006443d887f12a2269c54f8147001603fc1814015802200240e08001000e00745588023228e1f143e387730e5a09bc43d887f134e007c54f83150029007e00880030299007616b8023000209bc00bc0130002001c00480171539006e4ba8000802f005c87c400b89b61f1c39681c10016040430d40178c4e) (q (ReplayFast.packedGroup 1 0x4009800b097a0192000c0150022000c0a6800b00be0004003800900763c243e28773001e01dc03a86e900c200140a383150b96155c18185710b72) (ReplayFast.packedGroup 0 0x1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28434 : (runProg 6 (evenMask 217) (s28434,get4 s28434 0) p28434).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h26 h36 h44 h52 h70 h76 h82 h87 h88 h90 h100 h102 h110 h112 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28434 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z966 u87 87),(R (R Z5224 u26 26) u90 90),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2039,(R Z6172 u82 82),Z2039,Z2039⟩,⟨Z2977,(R Z7140 u44 44),Z2977,Z2977⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z4316 u26 26) u87 87) u90 90),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1247,(R Z5371 u22 22),Z1247,Z1247⟩,⟨(R Z2214 u44 44),Z6503,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3175,Z7461,Z3175,Z3175⟩⟩,⟨⟨Z470,(R (R (R Z4822 u26 26) u90 90) u112 112),Z470,Z470⟩,⟨Z1491,(R (R Z5564 u26 26) u90 90),Z1491,Z1491⟩,⟨(R u113 Z2535 113),(R Z6682 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,Z7768,Z3320,Z3320⟩⟩,⟨⟨(R Z718 u70 70),(R Z5010 u76 76),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u36 Z1772 36),Z5992,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2783,(R Z6900 u70 70),Z2783,Z2783⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4020,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 Z986 52),(R Z5264 u112 112),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2095,(R Z6211 u82 82),Z2095,Z2095⟩,⟨Z3018,(R Z7187 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4408 u26 26) u90 90) u112 112),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1345,(R (R (R Z5420 u26 26) u87 87) u90 90),Z1345,Z1345⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6552 u44 44),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3216,Z7617,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4905 u22 22) u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1534,(R (R Z5584 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u113 Z2573 113),Z6736,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3420,Z7842,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z748 79),(R Z5080 u22 22),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z6031 u70 70),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u63 Z2814 63),(R Z6995 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4174 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1057,(R (R Z5314 u22 22) u87 87),Z1057,Z1057⟩,⟨Z2134,Z6266,Z2134,Z2134⟩,⟨Z3075,(R Z7258 u82 82),Z3075,Z3075⟩⟩,⟨⟨(R u24 Z356 24),(R Z4718 u112 112),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1400,(R (R Z5490 u87 87) u112 112),Z1400,Z1400⟩,⟨(R u110 (R u102 Z2394 102) 110),Z6595,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R u127 Z3249 127),Z7660,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z618,(R (R Z4939 u22 22) u76 76),Z618,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5819 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u52 Z2658 52),Z6780,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3491⟩,⟨⟨(R u15 Z767 15),Z5116,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1951 102),(R Z6071 u70 70),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u52 (R u24 Z2872 24) 52),(R Z7043 u82 82),(R u52 (R u24 Z2872 24) 52),(R u52 (R u24 Z2872 24) 52)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4260 u22 22) u26 26) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1133 24),(R (R (R Z5337 u22 22) u26 26) u90 90),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2170,Z6411,Z2170,Z2170⟩,⟨(R Z3122 u116 116),(R Z7357 u44 44),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u1 Z414 1),Z4783,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5526 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2510 49),Z6631,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3268 63),(R Z7726 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z669,(R (R (R Z4967 u26 26) u76 76) u90 90),Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5864 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2732 113),Z6846,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3555⟩,⟨⟨(R Z888 u26 26),(R Z5203 u22 22),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2007,(R Z6104 u82 82),Z2007,Z2007⟩,⟨(R u49 Z2921 49),Z7111,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z971 24),(R (R (R Z5231 u26 26) u90 90) u112 112),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u36 Z2049 36),(R Z6194 u82 82),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2991 u26 26),(R Z7153 u44 44),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4372 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1260 u26 26),(R Z5396 u22 22),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2224,Z6535,Z2224,Z2224⟩,⟨Z3190,Z7467,Z3190,Z3190⟩⟩,⟨⟨(R Z484 u26 26),(R Z4879 u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1496,(R (R Z5569 u26 26) u90 90),Z1496,Z1496⟩,⟨Z2541,(R Z6687 u44 44),Z2541,Z2541⟩,⟨Z3324,Z7781,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z731 15),(R Z5037 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1808,Z5999,Z1808,Z1808⟩,⟨Z2790,(R (R Z6910 u70 70) u82 82),Z2790,Z2790⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4060 u22 22) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1004,(R Z5288 u112 112),Z1004,Z1004⟩,⟨Z2107,(R (R Z6216 u44 44) u82 82),Z2107,Z2107⟩,⟨(R u63 Z3036 63),(R Z7229 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4412 u26 26) u90 90),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1369,(R (R (R (R Z5427 u26 26) u87 87) u90 90) u112 112),Z1369,Z1369⟩,⟨Z2312,Z6566,Z2312,Z2312⟩,⟨(R u110 Z3220 110),Z7633,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4917 u76 76) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1542,Z5606,Z1542,Z1542⟩,⟨(R u52 (R u49 Z2597 49) 52),Z6741,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,Z3437⟩,⟨⟨(R u79 Z754 79),(R Z5091 u87 87),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1891,(R Z6042 u70 70),Z1891,Z1891⟩,⟨(R u127 Z2834 127),(R Z7002 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4199 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1070 u87 87),(R (R (R Z5323 u22 22) u87 87) u112 112),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2145,(R Z6276 u44 44),Z2145,Z2145⟩,⟨(R Z3094 u44 44),(R (R Z7273 u44 44) u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z366,(R (R Z4735 u22 22) u76 76),Z366,Z366⟩,⟨Z1404,(R (R Z5510 u26 26) u90 90),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6602,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7673 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4948 u22 22) u76 76) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u24 Z1617 24),(R Z5832 u112 112),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u52 (R u36 Z2666 36) 52),(R Z6788 u44 44),(R u52 (R u36 Z2666 36) 52),(R u52 (R u36 Z2666 36) 52)⟩,Z3498⟩,⟨⟨(R u79 Z792 79),(R Z5168 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1956 102),(R Z6078 u70 70),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2888,(R Z7052 u82 82),Z2888,Z2888⟩,Z3760⟩⟩,⟨⟨⟨Z152,(R Z4288 u22 22),Z152,Z152⟩,⟨(R u24 Z1189 24),(R Z5344 u22 22),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u110 Z2174 110),(R Z6430 u44 44),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u63 Z3126 63),(R Z7391 u44 44),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4788 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,(R (R Z5530 u26 26) u90 90),Z1452,Z1452⟩,⟨(R u49 Z2518 49),(R Z6636 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),Z7739,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z688,(R (R (R Z4973 u26 26) u76 76) u90 90),Z688,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5935 u44 44),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6858 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3575⟩,⟨⟨Z934,(R Z5207 u22 22),Z934,Z934⟩,⟨Z2016,Z6131,Z2016,Z2016⟩,⟨(R u113 Z2943 113),Z7117,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3976 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u52 (R u24 Z977 24) 52),Z5236,(R u52 (R u24 Z977 24) 52),(R u52 (R u24 Z977 24) 52)⟩,⟨(R u102 Z2060 102),(R Z6199 u82 82),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3003,(R Z7165 u44 44),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4379 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1280,(R Z5409 u22 22),Z1280,Z1280⟩,⟨Z2237,Z6540,Z2237,Z2237⟩,⟨Z3208,Z7577,Z3208,Z3208⟩⟩,⟨⟨(R Z507 u76 76),(R Z4885 u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1503,(R (R Z5574 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u52 (R u49 Z2545 49) 52),Z6712,(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3372,Z7801,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z737 15),(R Z5057 u22 22),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1814 u100 100),Z6008,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2794,(R Z6938 u70 70),Z2794,Z2794⟩,Z3642⟩⟩,⟨⟨⟨Z35,(R (R Z4106 u76 76) u112 112),Z35,Z35⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5299 u112 112),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2112,(R Z6231 u82 82),Z2112,Z2112⟩,⟨(R u127 Z3050 127),(R (R Z7243 u44 44) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4420 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1381,(R Z5431 u87 87),Z1381,Z1381⟩,⟨(R u110 Z2328 110),Z6571,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3225,Z7643,Z3225,Z3225⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4923 u26 26) u76 76) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1549 u90 90),(R Z5728 u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2610 49),(R Z6754 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3456⟩,⟨⟨(R u15 Z759 15),(R (R Z5104 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1896 u38 38),(R Z6059 u70 70),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2849 127),(R Z7020 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4224,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1075 u87 87),(R (R (R Z5327 u22 22) u26 26) u90 90),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6302,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3109,(R (R Z7285 u44 44) u82 82),Z3109,Z3109⟩⟩,⟨⟨Z386,Z4757,Z386,Z386⟩,⟨Z1414,(R (R Z5516 u26 26) u90 90),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6608,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),Z7688,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R (R Z4952 u26 26) u76 76) u87 87) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1648,(R Z5839 u112 112),Z1648,Z1648⟩,⟨(R u49 Z2701 49),Z6821,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3517⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5183 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u110 (R u102 Z1964 102) 110),(R (R Z6083 u44 44) u70 70),(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R (R Z2908 u88 88) u116 116),Z7070,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,Z3764⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4298 u22 22) u112 112),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u24 Z1199 24),(R Z5350 u22 22),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2178,Z6455,Z2178,Z2178⟩,⟨(R u127 Z3151 127),(R Z7429 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4797 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1470,(R (R Z5536 u26 26) u90 90),Z1470,Z1470⟩,⟨(R u113 Z2527 113),Z6652,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),Z7748,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z697 u46 46),(R (R (R Z4978 u26 26) u76 76) u90 90),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u36 Z1726 36),Z5959,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2764,(R (R Z6884 u70 70) u82 82),Z2764,Z2764⟩,Z3586⟩,⟨⟨Z938,(R Z5215 u87 87),Z938,Z938⟩,⟨Z2027,Z6143,Z2027,Z2027⟩,⟨(R u113 Z2953 113),(R Z7123 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3993 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z982 24),(R Z5254 u112 112),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2083,(R Z6204 u82 82),Z2083,Z2083⟩,⟨(R Z3014 u90 90),(R Z7178 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4392 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1286 u90 90),(R Z5415 u22 22),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2271,Z6544,Z2271,Z2271⟩,⟨Z3212,Z7598,Z3212,Z3212⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4895,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5579 u26 26) u90 90),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2549 49),(R Z6721 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,(R Z7826 u44 44),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z744 79),Z5062,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1822 36),Z6024,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u102 Z2798 102),(R (R Z6977 u44 44) u70 70),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4128 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,(R Z5309 u112 112),Z1038,Z1038⟩,⟨Z2125,Z6246,Z2125,Z2125⟩,⟨(R u127 Z3061 127),(R Z7251 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4661,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1392,(R Z5457 u87 87),Z1392,Z1392⟩,⟨(R u110 (R u102 Z2382 102) 110),Z6576,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u63 Z3237 63),Z7650,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4934 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5743 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),Z6764,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3465⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5111 u26 26) u90 90) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1901 102),(R Z6066 u70 70),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u24 Z2863 24),(R Z7037 u82 82),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4244,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1126 u70 70) u88 88),(R (R (R Z5333 u22 22) u26 26) u90 90),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2166,Z6318,Z2166,Z2166⟩,⟨(R Z3118 u116 116),Z7331,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z4770 u26 26) u90 90),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1427,(R (R Z5520 u26 26) u90 90),Z1427,Z1427⟩,⟨(R (R Z2477 u44 44) u46 46),Z6622,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3263 127),(R Z7700 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4963 u76 76) u87 87),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1656 u88 88),Z5851,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2717 49),(R Z6834 u44 44),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3545⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5195 u22 22),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1978,(R Z6098 u70 70),Z1978,Z1978⟩,⟨Z2912,Z7106,Z2912,Z2912⟩,Z3774⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4312 u22 22),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R Z5366 u22 22),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2182,Z6467,Z2182,Z2182⟩,⟨(R u127 Z3163 127),Z7446,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4815 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1480,(R (R Z5540 u26 26) u90 90),Z1480,Z1480⟩,⟨(R u113 Z2531 113),Z6667,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3299 127),(R Z7754 u44 44),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z709,(R Z5004 u76 76),Z709,Z709⟩,⟨(R u102 Z1757 102),Z5966,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6891 u70 70),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3603⟩,⟨⟨Z951,(R Z5220 u87 87),Z951,Z951⟩,⟨(R u36 Z2035 36),Z6163,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2961,(R Z7132 u44 44),Z2961,Z2961⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z967,(R (R Z5227 u26 26) u90 90),Z967,Z967⟩,⟨Z2040,(R Z6174 u82 82),Z2040,Z2040⟩,⟨(R Z2988 u26 26),Z7144,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4369 u26 26) u90 90),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1248,(R Z5372 u22 22),Z1248,Z1248⟩,⟨Z2217,(R Z6514 u44 44),Z2217,Z2217⟩,⟨Z3177,Z7462,Z3177,Z3177⟩⟩,⟨⟨Z472,(R (R Z4823 u26 26) u90 90),Z472,Z472⟩,⟨Z1493,(R (R Z5565 u26 26) u90 90),Z1493,Z1493⟩,⟨(R u113 Z2537 113),(R Z6683 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3321,(R Z7771 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z726 15),(R Z5011 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1773 36),Z5994,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u102 Z2787 102),(R (R Z6901 u70 70) u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4028,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z987 24),Z5265,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2096,(R Z6212 u82 82),Z2096,Z2096⟩,⟨(R u63 Z3023 63),(R Z7194 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4409 u26 26) u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1362,(R (R (R Z5423 u26 26) u87 87) u90 90),Z1362,Z1362⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6562,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u110 Z3217 110),Z7622,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4906 u76 76) u87 87),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1535,(R (R Z5585 u26 26) u90 90),Z1535,Z1535⟩,⟨(R u113 Z2575 113),Z6737,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3432,(R Z7848 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5084 u22 22) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u52 (R u36 Z1837 36) 52),(R (R Z6034 u70 70) u82 82),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u63 Z2815 63),(R (R Z6996 u44 44) u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4190 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1058,(R (R Z5316 u22 22) u87 87),Z1058,Z1058⟩,⟨Z2135,Z6270,Z2135,Z2135⟩,⟨(R u52 Z3080 52),(R (R Z7260 u44 44) u82 82),(R u52 Z3080 52),(R u52 Z3080 52)⟩⟩,⟨⟨(R u24 Z359 24),Z4722,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1401,(R Z5491 u87 87),Z1401,Z1401⟩,⟨(R (R u110 Z2397 110) u112 112),Z6596,(R (R u110 Z2397 110) u112 112),(R (R u110 Z2397 110) u112 112)⟩,⟨(R u127 Z3250 127),(R Z7662 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4941 u22 22) u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5820,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u52 (R u36 Z2661 36) 52),Z6783,(R u52 (R u36 Z2661 36) 52),(R u52 (R u36 Z2661 36) 52)⟩,Z3493⟩,⟨⟨(R u15 Z768 15),Z5124,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R Z6074 u70 70),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨(R u24 Z2875 24),(R Z7046 u82 82),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4282 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1155,(R (R (R Z5338 u22 22) u26 26) u90 90),Z1155,Z1155⟩,⟨Z2171,Z6412,Z2171,Z2171⟩,⟨(R Z3123 u116 116),Z7361,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4784 u22 22) u87 87),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5527 u26 26) u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2511 49),Z6632,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),Z7733,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z671,(R (R (R Z4968 u26 26) u76 76) u90 90),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5869 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2733 113),Z6849,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3559⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z5204 u22 22) u112 112),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2009,Z6106,Z2009,Z2009⟩,⟨(R u49 Z2927 49),Z7112,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z972,(R (R Z5232 u26 26) u90 90),Z972,Z972⟩,⟨Z2050,(R Z6195 u82 82),Z2050,Z2050⟩,⟨Z2992,Z7156,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4376 u26 26) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1273,(R Z5400 u22 22),Z1273,Z1273⟩,⟨Z2229,Z6536,Z2229,Z2229⟩,⟨Z3195,(R Z7469 u44 44),Z3195,Z3195⟩⟩,⟨⟨Z492,Z4880,Z492,Z492⟩,⟨Z1497,(R (R Z5570 u26 26) u90 90),Z1497,Z1497⟩,⟨(R u52 (R u49 Z2542 49) 52),(R Z6688 u44 44),(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3325,(R Z7789 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5051 u76 76) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1809,Z6000,Z1809,Z1809⟩,⟨(R u102 Z2791 102),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4065 u26 26) u76 76) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5289,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2108,(R Z6226 u82 82),Z2108,Z2108⟩,⟨(R u63 Z3037 63),(R Z7231 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4413 u26 26) u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1371,(R (R (R Z5428 u26 26) u87 87) u90 90),Z1371,Z1371⟩,⟨(R Z2318 u46 46),Z6567,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3221,Z7634,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z555 79),(R Z4918 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1546,Z5640,Z1546,Z1546⟩,⟨(R u52 (R u49 Z2598 49) 52),Z6747,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,Z3449⟩,⟨⟨(R u79 Z755 79),(R Z5099 u87 87),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1892 u38 38),(R Z6050 u70 70),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2837 127),(R (R Z7004 u44 44) u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3694⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4200 u26 26) u90 90),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1071 u87 87),(R (R Z5324 u22 22) u87 87),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2146,Z6286,Z2146,Z2146⟩,⟨Z3100,(R Z7276 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u24 Z369 24),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1411,(R (R Z5513 u26 26) u90 90),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6603,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),Z7677,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4949 u22 22) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1629,(R Z5834 u112 112),Z1629,Z1629⟩,⟨(R u52 (R u36 Z2667 36) 52),Z6817,(R u52 (R u36 Z2667 36) 52),(R u52 (R u36 Z2667 36) 52)⟩,Z3500⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5174 u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u110 (R u102 Z1958 102) 110),(R Z6079 u70 70),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨Z2899,Z7058,Z2899,Z2899⟩,Z3761⟩⟩,⟨⟨⟨Z158,(R Z4290 u22 22),Z158,Z158⟩,⟨(R u24 Z1190 24),(R Z5346 u22 22),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u110 Z2175 110),(R Z6431 u44 44),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u63 Z3127 63),Z7415,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4792 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1464,(R (R Z5531 u26 26) u90 90),Z1464,Z1464⟩,⟨(R u49 Z2524 49),Z6646,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3273 63),Z7740,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z694 u46 46),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5954 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),(R Z6864 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3578⟩,⟨⟨Z935,(R (R (R Z5208 u26 26) u87 87) u90 90),Z935,Z935⟩,⟨Z2022,Z6132,Z2022,Z2022⟩,⟨(R u113 Z2946 113),Z7118,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3984,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z978,(R Z5243 u112 112),Z978,Z978⟩,⟨Z2066,(R Z6200 u82 82),Z2066,Z2066⟩,⟨Z3005,(R Z7166 u44 44),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4380 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1282 u90 90),(R (R Z5412 u22 22) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2238,Z6541,Z2238,Z2238⟩,⟨(R u110 Z3209 110),Z7590,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4886,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1504,(R (R Z5576 u26 26) u90 90),Z1504,Z1504⟩,⟨(R u49 Z2546 49),(R Z6713 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,Z7817,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z741 15),(R Z5058 u87 87),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1815 u100 100),(R Z6011 u44 44),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2795 102),(R Z6970 u70 70),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4109 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5300,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2113,(R Z6232 u82 82),Z2113,Z2113⟩,⟨(R u127 Z3051 127),(R Z7248 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4498 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1388,(R Z5432 u87 87),Z1388,Z1388⟩,⟨(R u110 Z2329 110),Z6572,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3233 63),Z7645,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z568,(R Z4924 u76 76),Z568,Z568⟩,⟨(R Z1551 u90 90),Z5729,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2632 113),(R Z6755 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3458⟩,⟨⟨(R u15 Z760 15),(R (R Z5107 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1897,(R Z6062 u70 70),Z1897,Z1897⟩,⟨(R Z2855 u87 87),(R Z7026 u70 70),(R Z2855 u87 87),(R Z2855 u87 87)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4232,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1111,(R (R (R Z5328 u22 22) u26 26) u90 90),Z1111,Z1111⟩,⟨(R u110 Z2163 110),Z6310,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3110,(R (R Z7286 u44 44) u82 82),Z3110,Z3110⟩⟩,⟨⟨Z397,Z4766,Z397,Z397⟩,⟨(R Z1416 u26 26),(R (R (R Z5517 u26 26) u90 90) u112 112),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6610 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),Z7690,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4955 u76 76) u87 87),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1653 u88 88),Z5840,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2705 49),Z6822,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3519⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5187 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u110 (R u102 Z1967 102) 110),(R (R Z6084 u44 44) u70 70),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R Z2909 u88 88),Z7074,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3765⟩⟩,⟨⟨⟨Z162,(R (R Z4300 u22 22) u112 112),Z162,Z162⟩,⟨(R u24 Z1200 24),(R (R Z5359 u22 22) u112 112),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u110 Z2179 110),Z6456,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u127 Z3152 127),Z7436,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4799 u26 26) u87 87) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1471,(R (R Z5537 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u113 Z2528 113),(R Z6654 u44 44),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3294 127),(R Z7749 u44 44),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z703,(R Z4980 u76 76),Z703,Z703⟩,⟨(R u36 Z1727 36),Z5960,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R Z2774 u38 38),(R Z6885 u70 70),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3589⟩,⟨⟨Z939,(R Z5216 u87 87),Z939,Z939⟩,⟨Z2028,Z6144,Z2028,Z2028⟩,⟨(R u113 Z2955 113),Z7126,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3994 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 (R u24 Z983 24) 52),Z5260,(R u52 (R u24 Z983 24) 52),(R u52 (R u24 Z983 24) 52)⟩,⟨Z2084,(R Z6206 u82 82),Z2084,Z2084⟩,⟨(R Z3015 u90 90),(R Z7180 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4396 u26 26) u90 90),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1287,(R Z5416 u22 22),Z1287,Z1287⟩,⟨(R (R Z2289 u100 100) u112 112),Z6547,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u110 Z3213 110),Z7604,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨Z512,(R Z4898 u112 112),Z512,Z512⟩,⟨Z1528,(R (R (R Z5581 u26 26) u90 90) u112 112),Z1528,Z1528⟩,⟨(R u49 Z2550 49),(R Z6722 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3412,Z7832,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z745 79),(R Z5069 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6027,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u102 Z2799 102),(R Z6980 u70 70),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4133 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1044 u22 22),Z5310,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2130,Z6248,Z2130,Z2130⟩,⟨(R u127 Z3062 127),(R (R Z7252 u44 44) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4681,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1393,(R (R Z5460 u87 87) u112 112),Z1393,Z1393⟩,⟨(R u110 (R u102 Z2383 102) 110),Z6580,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u63 Z3239 63),Z7651,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4935 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5747 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),Z6767,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3467⟩,⟨⟨(R u15 Z764 15),(R (R Z5112 u26 26) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1906 102),(R Z6067 u70 70),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u52 (R u24 Z2866 24) 52),(R Z7040 u82 82),(R u52 (R u24 Z2866 24) 52),(R u52 (R u24 Z2866 24) 52)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4254 u22 22) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1127 u70 70) u82 82),(R (R (R Z5334 u22 22) u26 26) u90 90),(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,⟨(R u110 Z2167 110),Z6322,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R Z3119 u116 116),(R Z7338 u44 44),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z404 u88 88),Z4772,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1429,(R (R Z5521 u26 26) u90 90),Z1429,Z1429⟩,⟨(R Z2478 u46 46),Z6623,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3264,(R Z7713 u44 44),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4964 u76 76) u87 87),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1657 u88 88),(R Z5853 u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2719 49),Z6839,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3547⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5197 u22 22),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2001,(R Z6099 u70 70),Z2001,Z2001⟩,⟨(R u49 Z2914 49),Z7108,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4313 u26 26) u87 87) u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z5367 u22 22),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2186,(R Z6474 u44 44),Z2186,Z2186⟩,⟨(R u127 Z3164 127),(R Z7448 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z455,(R (R Z4818 u26 26) u90 90),Z455,Z455⟩,⟨Z1481,(R (R Z5541 u26 26) u90 90),Z1481,Z1481⟩,⟨(R u113 Z2532 113),Z6668,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3316 u112 112),Z7757,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u110 Z710 110),(R Z5006 u76 76),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R Z1762 u100 100),Z5968,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6894 u70 70),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3613⟩,⟨⟨Z952,(R Z5221 u87 87),Z952,Z952⟩,⟨(R u36 Z2036 36),Z6164,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2965,Z7135,Z2965,Z2965⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z969 u87 87),(R (R Z5228 u26 26) u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u36 Z2047 36),(R Z6186 u82 82),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2989 u26 26),Z7145,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z194,(R (R Z4370 u26 26) u90 90),Z194,Z194⟩,⟨(R Z1256 u26 26),(R Z5390 u22 22),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2219,Z6527,Z2219,Z2219⟩,⟨Z3182,(R Z7463 u44 44),Z3182,Z3182⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4824 u26 26) u90 90),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1494,(R (R Z5566 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u113 Z2538 113),(R Z6684 u44 44),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3322,(R Z7777 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5032 u76 76) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1774 36),Z5995,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2788,(R (R Z6905 u70 70) u82 82),Z2788,Z2788⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4056 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u52 (R u24 Z988 24) 52),Z5266,(R u52 (R u24 Z988 24) 52),(R u52 (R u24 Z988 24) 52)⟩,⟨Z2104,(R (R Z6214 u44 44) u82 82),Z2104,Z2104⟩,⟨(R u63 Z3024 63),(R Z7226 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4410 u26 26) u90 90),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1364,(R (R (R Z5424 u26 26) u87 87) u90 90),Z1364,Z1364⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6563,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3218,(R Z7626 u44 44),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1540,(R (R Z5586 u26 26) u90 90),Z1540,Z1540⟩,⟨(R (R Z2593 u82 82) u116 116),Z6738,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3433⟩,⟨⟨(R u79 Z751 79),(R Z5085 u22 22),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u36 Z1840 36) u44 44),(R Z6038 u70 70),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u63 Z2824 63),(R Z6999 u70 70),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4194 u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1059,(R (R Z5319 u22 22) u87 87),Z1059,Z1059⟩,⟨Z2136,Z6272,Z2136,Z2136⟩,⟨(R u52 Z3086 52),(R Z7265 u82 82),(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨(R u24 Z363 24),Z4724,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1402,(R (R Z5503 u87 87) u112 112),Z1402,Z1402⟩,⟨Z2401,Z6599,Z2401,Z2401⟩,⟨(R u127 Z3251 127),(R Z7668 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4944 u22 22) u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5824 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u52 (R u36 Z2663 36) 52),Z6784,(R u52 (R u36 Z2663 36) 52),(R u52 (R u36 Z2663 36) 52)⟩,Z3495⟩,⟨⟨(R u79 Z786 79),(R Z5144 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1953 102),(R Z6075 u70 70),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u52 (R u24 Z2877 24) 52),(R Z7047 u82 82),(R u52 (R u24 Z2877 24) 52),(R u52 (R u24 Z2877 24) 52)⟩,Z3758⟩⟩,⟨⟨⟨Z141,(R Z4284 u22 22),Z141,Z141⟩,⟨(R u24 Z1187 24),(R (R (R Z5339 u22 22) u26 26) u90 90),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2172,Z6416,Z2172,Z2172⟩,⟨Z3124,(R Z7378 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4785 u22 22) u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R (R Z5528 u26 26) u90 90) u112 112),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2514 49),(R Z6634 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),Z7734,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z676,(R (R (R Z4971 u26 26) u76 76) u90 90),Z676,Z676⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5870 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6851 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3561⟩,⟨⟨Z917,(R Z5205 u22 22),Z917,Z917⟩,⟨Z2010,Z6112,Z2010,Z2010⟩,⟨(R u49 Z2932 49),(R Z7113 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z973,(R (R Z5233 u26 26) u90 90),Z973,Z973⟩,⟨(R Z2054 u38 38),(R Z6196 u82 82),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2994,Z7157,Z2994,Z2994⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4377 u26 26) u90 90),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1274,(R Z5405 u22 22),Z1274,Z1274⟩,⟨Z2230,Z6538,Z2230,Z2230⟩,⟨(R Z3200 u46 46),(R Z7482 u44 44),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z503,Z4881,Z503,Z503⟩,⟨Z1499,(R (R Z5571 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u52 (R u49 Z2543 49) 52),Z6710,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3326,Z7796,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z734 15),(R Z5054 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1812 u100 100),Z6003,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2792,(R (R Z6915 u70 70) u82 82),Z2792,Z2792⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4067 u26 26) u76 76) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5294 u112 112),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2109,(R Z6227 u82 82),Z2109,Z2109⟩,⟨(R u127 Z3045 127),(R (R Z7233 u44 44) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4415 u26 26) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1375,(R (R (R Z5429 u26 26) u87 87) u90 90),Z1375,Z1375⟩,⟨(R u110 Z2326 110),Z6568,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u110 Z3222 110),Z7636,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4921 u22 22) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1547 u90 90),(R Z5647 u112 112),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2607 49),(R Z6748 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3452⟩,⟨⟨(R u79 Z757 79),(R (R Z5102 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1893 u38 38),(R Z6054 u70 70),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2840 127),(R Z7009 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3697⟩⟩,⟨⟨⟨Z88,Z4204,Z88,Z88⟩,⟨(R Z1072 u87 87),(R (R Z5325 u22 22) u87 87),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2156,Z6290,Z2156,Z2156⟩,⟨Z3101,(R Z7277 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u24 Z372 24),Z4751,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1412,(R (R Z5514 u26 26) u90 90),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6604,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R Z7680 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z643,(R (R Z4950 u22 22) u76 76),Z643,Z643⟩,⟨Z1644,Z5835,Z1644,Z1644⟩,⟨(R u52 Z2669 52),Z6819,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3503⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5175,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u110 (R u102 Z1961 102) 110),(R Z6080 u70 70),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R Z2906 u116 116),Z7062,(R Z2906 u116 116),(R Z2906 u116 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4292 u22 22),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u24 Z1191 24),(R (R Z5348 u22 22) u112 112),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2176,Z6445,Z2176,Z2176⟩,⟨(R u63 Z3128 63),Z7422,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4795 u22 22) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1465,(R (R Z5534 u26 26) u90 90),Z1465,Z1465⟩,⟨(R u113 Z2525 113),Z6647,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3274 63),Z7741,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z695 u46 46),(R (R (R Z4976 u26 26) u76 76) u90 90),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5955 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),Z6867,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3579⟩,⟨⟨Z936,(R Z5209 u87 87),Z936,Z936⟩,⟨Z2024,Z6136,Z2024,Z2024⟩,⟨(R u113 Z2947 113),Z7120,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3986 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 Z980 52),Z5244,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u102 Z2072 102),(R Z6202 u82 82),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3012,Z7172,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4389 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1283 u90 90),(R (R Z5413 u22 22) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2240,Z6542,Z2240,Z2240⟩,⟨Z3210,(R Z7592 u44 44),Z3210,Z3210⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4891,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1510,(R (R (R Z5577 u26 26) u90 90) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2547 49),(R (R Z6714 u70 70) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,(R Z7818 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5059 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,(R Z6012 u44 44),Z1817,Z1817⟩,⟨(R u102 Z2796 102),(R Z6972 u70 70),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4111 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z5307 u112 112),Z1023,Z1023⟩,⟨Z2119,Z6242,Z2119,Z2119⟩,⟨(R u127 Z3056 127),(R Z7249 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4542,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1389,(R (R Z5439 u87 87) u112 112),Z1389,Z1389⟩,⟨Z2347,Z6574,Z2347,Z2347⟩,⟨(R u63 Z3234 63),Z7646,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z579,(R Z4926 u76 76),Z579,Z579⟩,⟨(R Z1552 u90 90),(R Z5734 u112 112),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2633 113),(R Z6757 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3460⟩,⟨⟨(R u15 Z761 15),(R (R Z5108 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1899 102),(R Z6063 u70 70),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2859,(R (R Z7029 u44 44) u70 70),Z2859,Z2859⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4240 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z5329 u22 22) u26 26) u90 90),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2164,Z6312,Z2164,Z2164⟩,⟨Z3113,(R Z7292 u82 82),Z3113,Z3113⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4768 u22 22),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R Z1420 u26 26),(R (R Z5518 u26 26) u90 90),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R (R Z2475 u44 44) u46 46),(R Z6611 u44 44),(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨(R u127 Z3260 127),(R Z7692 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4958 u76 76) u87 87),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1654 u88 88),(R Z5843 u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2706 49),(R Z6824 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3524⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5193 u22 22) u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 (R Z1973 u70 70) 102),(R Z6094 u70 70),(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R (R Z2910 u88 88) u116 116),Z7081,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3771⟩⟩,⟨⟨⟨Z173,(R Z4302 u22 22),Z173,Z173⟩,⟨(R u24 Z1201 24),(R Z5360 u22 22),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u110 Z2180 110),Z6458,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u127 Z3154 127),Z7444,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4813 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1478,(R (R (R Z5538 u26 26) u90 90) u112 112),Z1478,Z1478⟩,⟨(R u113 Z2529 113),(R Z6655 u44 44),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3295 127),Z7752,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4988 u76 76),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1737 u38 38),(R Z5963 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6889 u70 70),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3595⟩,⟨⟨Z940,(R (R Z5218 u87 87) u112 112),Z940,Z940⟩,⟨Z2029,(R Z6150 u44 44),Z2029,Z2029⟩,⟨(R u113 Z2956 113),Z7128,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3995 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z984,Z5261,Z984,Z984⟩,⟨Z2086,(R Z6207 u82 82),Z2086,Z2086⟩,⟨(R Z3016 u90 90),(R Z7181 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z249,(R (R Z4400 u26 26) u90 90),Z249,Z249⟩,⟨Z1341,(R (R (R Z5418 u26 26) u87 87) u90 90),Z1341,Z1341⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6548,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3214,Z7611,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z513 15),Z4903,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1529,(R (R (R Z5582 u26 26) u90 90) u112 112),Z1529,Z1529⟩,⟨(R u49 Z2551 49),(R (R Z6726 u44 44) u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3417,(R Z7835 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z746 79),Z5070,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z6028,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨Z2801,(R Z6992 u70 70),Z2801,Z2801⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4135 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u22 22),Z5311,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2131,Z6254,Z2131,Z2131⟩,⟨(R u127 Z3063 127),(R Z7255 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4694 u112 112),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1394,(R (R Z5484 u87 87) u112 112),Z1394,Z1394⟩,⟨(R u110 (R u102 Z2391 102) 110),(R Z6584 u44 44),(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R u63 Z3247 63),Z7653,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4937 u22 22) u76 76) u87 87),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5750,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2645 u116 116),Z6769,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3488⟩,⟨⟨(R u15 Z765 15),(R (R Z5113 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1911,(R Z6068 u70 70),Z1911,Z1911⟩,⟨(R u52 Z2870 52),(R Z7041 u82 82),(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4256 u22 22) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z5335 u22 22) u26 26) u90 90),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨(R u110 Z2168 110),(R Z6330 u44 44),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨Z3120,Z7355,Z3120,Z3120⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4773,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1438,(R (R Z5524 u26 26) u90 90),Z1438,Z1438⟩,⟨(R Z2479 u44 44),Z6627,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3265 63),Z7716,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4965 u76 76) u87 87),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1659,(R Z5857 u112 112),Z1659,Z1659⟩,⟨(R u113 Z2727 113),Z6841,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3550⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5200 u22 22),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2002,(R Z6100 u70 70),Z2002,Z2002⟩,⟨(R u49 Z2917 49),Z7109,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3794⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z4314 u26 26) u87 87) u90 90),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R (R Z5369 u22 22) u112 112),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2189,(R Z6476 u44 44),Z2189,Z2189⟩,⟨(R u127 Z3165 127),Z7453,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z459,(R (R Z4819 u26 26) u90 90),Z459,Z459⟩,⟨Z1482,(R (R (R Z5562 u26 26) u90 90) u112 112),Z1482,Z1482⟩,⟨(R u113 Z2533 113),Z6670,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,(R Z7761 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z5008 u76 76) u112 112),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1765,Z5990,Z1765,Z1765⟩,⟨Z2781,(R Z6895 u70 70),Z2781,Z2781⟩,Z3614⟩,⟨⟨(R Z964 u87 87),(R (R Z5222 u26 26) u90 90),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u36 Z2037 36),Z6167,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2966,Z7136,Z2966,Z2966⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z970,(R (R Z5229 u26 26) u90 90),Z970,Z970⟩,⟨(R u36 Z2048 36),(R Z6191 u82 82),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z2990 u26 26),Z7151,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4371 u26 26) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1259 u26 26),(R (R Z5393 u22 22) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2223,Z6534,Z2223,Z2223⟩,⟨Z3188,Z7466,Z3188,Z3188⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4825 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1495,(R (R (R Z5568 u26 26) u90 90) u112 112),Z1495,Z1495⟩,⟨(R u113 Z2540 113),(R Z6686 u44 44),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3323,Z7780,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z730 15),(R Z5033 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1791,Z5996,Z1791,Z1791⟩,⟨(R u102 Z2789 102),(R (R Z6907 u70 70) u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4058 u22 22) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u52 (R u24 Z989 24) 52),Z5267,(R u52 (R u24 Z989 24) 52),(R u52 (R u24 Z989 24) 52)⟩,⟨Z2105,(R (R Z6215 u44 44) u82 82),Z2105,Z2105⟩,⟨(R u63 Z3025 63),(R Z7228 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4411 u26 26) u90 90),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1366,(R (R (R Z5426 u26 26) u87 87) u90 90),Z1366,Z1366⟩,⟨Z2295,Z6564,Z2295,Z2295⟩,⟨(R u110 Z3219 110),Z7632,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4910 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1541,Z5605,Z1541,Z1541⟩,⟨Z2594,Z6739,Z2594,Z2594⟩,Z3434⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5088 u26 26) u87 87) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1871,(R Z6040 u70 70),Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R Z7000 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4197 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1069,(R (R Z5320 u22 22) u87 87),Z1069,Z1069⟩,⟨Z2144,(R Z6274 u44 44),Z2144,Z2144⟩,⟨(R u52 Z3089 52),(R Z7272 u82 82),(R u52 Z3089 52),(R u52 Z3089 52)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4733 u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1403,(R (R Z5509 u26 26) u90 90),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6600,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),Z7671,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4946 u22 22) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1606,(R Z5828 u112 112),Z1606,Z1606⟩,⟨(R u52 (R u36 Z2664 36) 52),Z6785,(R u52 (R u36 Z2664 36) 52),(R u52 (R u36 Z2664 36) 52)⟩,Z3496⟩,⟨⟨(R u79 Z787 79),Z5145,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z6076 u70 70),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u52 (R u24 Z2878 24) 52),(R (R Z7048 u44 44) u82 82),(R u52 (R u24 Z2878 24) 52),(R u52 (R u24 Z2878 24) 52)⟩,Z3759⟩⟩,⟨⟨⟨Z146,(R Z4286 u22 22),Z146,Z146⟩,⟨(R u24 Z1188 24),(R Z5341 u22 22),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u110 Z2173 110),Z6423,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u63 Z3125 63),Z7387,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4786 u22 22),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1447,(R (R Z5529 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u49 Z2515 49),(R Z6635 u44 44),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),(R Z7736 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z677,(R (R (R Z4972 u26 26) u76 76) u90 90),Z677,Z677⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5915,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2739 113),Z6854,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3572⟩,⟨⟨Z922,(R Z5206 u22 22),Z922,Z922⟩,⟨Z2015,Z6130,Z2015,Z2015⟩,⟨(R u113 Z2940 113),Z7116,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u52 Z974 52),(R (R Z5234 u26 26) u90 90),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u102 Z2059 102),(R Z6198 u82 82),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3002,(R Z7158 u44 44),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4378 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1277,(R (R Z5408 u22 22) u112 112),Z1277,Z1277⟩,⟨Z2236,Z6539,Z2236,Z2236⟩,⟨(R Z3201 u46 46),(R Z7573 u44 44),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4882,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1500,(R (R (R Z5573 u26 26) u90 90) u112 112),Z1500,Z1500⟩,⟨(R u52 (R u49 Z2544 49) 52),Z6711,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3357,(R Z7798 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z735 15),(R Z5055 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1813 u100 100),Z6004,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2793 102),(R (R Z6916 u70 70) u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4068 u26 26) u76 76) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5295,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2110,(R Z6228 u82 82),Z2110,Z2110⟩,⟨(R u127 Z3049 127),(R Z7241 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4419 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1376,(R (R (R Z5430 u26 26) u87 87) u90 90),Z1376,Z1376⟩,⟨(R u110 Z2327 110),Z6570,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u110 Z3223 110),(R Z7638 u44 44),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4922 u76 76) u87 87),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1548 u90 90),Z5651,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2609 49),(R Z6752 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3454⟩,⟨⟨Z758,(R (R Z5103 u26 26) u90 90),Z758,Z758⟩,⟨(R Z1894 u38 38),(R Z6058 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2846 127),(R (R Z7017 u44 44) u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4210,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1074,(R (R Z5326 u22 22) u87 87),Z1074,Z1074⟩,⟨(R (R Z2158 u44 44) u46 46),Z6292,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3107,(R Z7282 u82 82),Z3107,Z3107⟩⟩,⟨⟨Z375,(R (R Z4754 u26 26) u90 90),Z375,Z375⟩,⟨Z1413,(R (R Z5515 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6607,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7681 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4951 u22 22) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1645,Z5838,Z1645,Z1645⟩,⟨Z2700,Z6820,Z2700,Z2700⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5179 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1962 102),(R (R Z6082 u44 44) u70 70),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R Z2907 u88 88) u116 116),Z7067,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4293 u22 22),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u24 Z1192 24),(R Z5349 u22 22),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2177,Z6447,Z2177,Z2177⟩,⟨(R u63 Z3140 63),Z7426,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4796 u22 22),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1468,(R (R Z5535 u26 26) u90 90),Z1468,Z1468⟩,⟨(R u113 Z2526 113),Z6651,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3291 127),(R Z7743 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z696 u46 46),(R (R (R Z4977 u26 26) u76 76) u90 90),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1712,(R Z5956 u70 70),Z1712,Z1712⟩,⟨Z2753,(R Z6876 u44 44),Z2753,Z2753⟩,Z3585⟩,⟨⟨Z937,(R Z5211 u87 87),Z937,Z937⟩,⟨Z2025,Z6139,Z2025,Z2025⟩,⟨(R u113 Z2952 113),Z7121,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3988 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z981 24),Z5245,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6203 u82 82),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R Z3013 u90 90),(R Z7176 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4391 u26 26) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1285 u90 90),(R (R Z5414 u22 22) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2241,Z6543,Z2241,Z2241⟩,⟨(R u110 Z3211 110),Z7596,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4894 u112 112),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1516,(R (R Z5578 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u49 Z2548 49),(R Z6719 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3380,(R Z7825 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z743 79),Z5060,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z6023,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨Z2797,(R Z6975 u70 70),Z2797,Z2797⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4112 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1037,(R Z5308 u112 112),Z1037,Z1037⟩,⟨Z2122,Z6244,Z2122,Z2122⟩,⟨(R u127 Z3057 127),(R Z7250 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4658 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1390,(R Z5442 u87 87),Z1390,Z1390⟩,⟨(R u110 (R u102 Z2379 102) 110),Z6575,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R u63 Z3235 63),(R Z7647 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4933 u76 76) u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1553,Z5735,Z1553,Z1553⟩,⟨(R u113 Z2634 113),(R (R Z6759 u44 44) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3464⟩,⟨⟨(R u15 Z762 15),(R (R Z5109 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1900 102),(R Z6064 u70 70),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u52 Z2860 52),(R Z7036 u70 70),(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4242,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z5332 u22 22) u26 26) u90 90),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2165,Z6314,Z2165,Z2165⟩,⟨Z3116,Z7299,Z3116,Z3116⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4769 u87 87),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1425,(R (R Z5519 u26 26) u90 90),Z1425,Z1425⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z6612 u44 44),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨(R u127 Z3261 127),Z7698,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4962 u76 76) u87 87) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1655,(R Z5847 u112 112),Z1655,Z1655⟩,⟨(R u49 Z2707 49),Z6827,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3540⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5194 u22 22) u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,(R Z6095 u70 70),Z1977,Z1977⟩,⟨(R (R Z2911 u88 88) u116 116),Z7101,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,Z3773⟩⟩,⟨⟨⟨Z179,(R Z4310 u22 22),Z179,Z179⟩,⟨(R u24 Z1202 24),(R Z5365 u22 22),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u110 Z2181 110),Z6460,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u127 Z3162 127),Z7445,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4814 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1479,(R (R Z5539 u26 26) u90 90),Z1479,Z1479⟩,⟨(R u113 Z2530 113),(R Z6656 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),Z7753,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u110 Z707 110),(R Z4989 u76 76),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u102 Z1755 102),(R Z5964 u82 82),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6890 u70 70),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3596⟩,⟨⟨Z941,(R Z5219 u87 87),Z941,Z941⟩,⟨Z2030,Z6162,Z2030,Z2030⟩,⟨(R u113 Z2958 113),Z7130,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3996 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 Z985 52),Z5262,(R u52 Z985 52),(R u52 Z985 52)⟩,⟨Z2089,(R Z6208 u82 82),Z2089,Z2089⟩,⟨(R Z3017 u90 90),(R (R Z7183 u44 44) u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z258,(R (R Z4404 u26 26) u90 90),Z258,Z258⟩,⟨Z1343,(R (R (R Z5419 u26 26) u87 87) u90 90),Z1343,Z1343⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6551 u44 44),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u110 Z3215 110),Z7612,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4904 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1530,(R (R (R Z5583 u26 26) u90 90) u112 112),Z1530,Z1530⟩,⟨(R u113 Z2572 113),(R Z6731 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3418,(R Z7836 u44 44),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5074 u22 22) u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z6030 u70 70),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2806,(R Z6994 u70 70),Z2806,Z2806⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4136 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1048 u22 22),(R (R (R (R Z5313 u22 22) u26 26) u87 87) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2133,Z6256,Z2133,Z2133⟩,⟨Z3071,(R Z7256 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z353,(R Z4696 u112 112),Z353,Z353⟩,⟨Z1399,(R Z5485 u87 87),Z1399,Z1399⟩,⟨(R u110 (R u102 Z2392 102) 110),Z6594,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨(R u127 Z3248 127),(R Z7655 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R (R Z4938 u22 22) u26 26) u76 76) u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5751,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u52 (R u36 Z2657 36) 52),Z6770,(R u52 (R u36 Z2657 36) 52),(R u52 (R u36 Z2657 36) 52)⟩,Z3489⟩,⟨⟨(R u15 Z766 15),(R (R Z5114 u26 26) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,(R Z6070 u70 70),Z1923,Z1923⟩,⟨(R u52 Z2871 52),(R Z7042 u82 82),(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4258 u22 22) u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1130 24),(R (R (R (R Z5336 u22 22) u26 26) u90 90) u112 112),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u110 Z2169 110),Z6410,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R Z3121 u116 116),Z7356,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z406,(R Z4780 u112 112),Z406,Z406⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5525 u26 26) u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2509 49),Z6628,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),Z7717,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5863 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6843 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3553⟩,⟨⟨(R Z887 u22 22),(R Z5201 u22 22),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2004,(R Z6103 u82 82),Z2004,Z2004⟩,⟨(R u49 Z2920 49),Z7110,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3795⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z4315 u26 26) u87 87) u90 90),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1235,(R Z5370 u22 22),Z1235,Z1235⟩,⟨(R Z2212 u44 44),Z6494,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3166 127),Z7454,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z460,(R (R Z4820 u26 26) u90 90),Z460,Z460⟩,⟨Z1490,(R (R Z5563 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u113 Z2534 113),Z6671,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,(R Z7762 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u110 Z716 110),(R Z5009 u76 76),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u36 Z1770 36),Z5991,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u102 Z2782 102),(R (R Z6896 u44 44) u70 70),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3615⟩,⟨⟨(R Z965 u87 87),(R (R Z5223 u26 26) u90 90),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z2038,(R Z6170 u82 82),Z2038,Z2038⟩,⟨Z2976,Z7138,Z2976,Z2976⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28434 ok28434)
