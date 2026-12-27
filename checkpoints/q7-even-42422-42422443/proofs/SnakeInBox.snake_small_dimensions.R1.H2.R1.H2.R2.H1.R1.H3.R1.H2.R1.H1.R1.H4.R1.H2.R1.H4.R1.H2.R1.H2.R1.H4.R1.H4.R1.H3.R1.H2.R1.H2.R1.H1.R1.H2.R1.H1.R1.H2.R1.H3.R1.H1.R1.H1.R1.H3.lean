import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s23112 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131952938975248) (lf 90117) (lf 90117)) (node (lf 12416524455) (lf 8855274920576303972398) (lf 12416524455) (lf 12416524455)) (node (lf 119311307530437) (lf 747678904554389524) (lf 119311307530437) (lf 119311307530437)) (lf 3178765)) (node (node (lf 1006739467) (lf 819747494782369816) (lf 1006739467) (lf 1006739467)) (node (lf 4094058533) (lf 131949449314400) (lf 4094058533) (lf 4094058533)) (node (lf 16980353243) (lf 101158828245028) (lf 16980353243) (lf 16980353243)) (lf 3227987)) (node (node (lf 1237015) (lf 954857689472204828) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 860288695843356722) (lf 1548349) (lf 1548349)) (node (lf 16040943819) (lf 118759201587248) (lf 16040943819) (lf 16040943819)) (lf 113262784528408)) (node (node (lf 221207) (lf 954855488033030184) (lf 221207) (lf 221207)) (node (lf 12175256455500754599946) (lf 134149545689096) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255135803) (lf 990893080339775544) (lf 8255135803) (lf 8255135803)) (lf 1080977173353726030))) (node (node (node (lf 1597579) (lf 1080963973643681808) (lf 1597579) (lf 1597579)) (node (lf 8633913990596238000266) (lf 95665565466670) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510330671253) (lf 828743699055116308) (lf 121510330671253) (lf 121510330671253)) (lf 3440927)) (node (node (lf 1206980094371930116) (lf 11543511064) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 135802102669491) (lf 105012756086796) (lf 135802102669491) (lf 135802102669491)) (node (lf 876645) (lf 134152767078436) (lf 876645) (lf 876645)) (lf 3285391)) (node (node (lf 1269787) (lf 8855274910680699322396) (lf 1269787) (lf 1269787)) (node (lf 106115557073053) (lf 891820491177246788) (lf 106115557073053) (lf 106115557073053)) (node (lf 16175194347) (lf 990899676335603760) (lf 16175194347) (lf 16175194347)) (lf 107212853674012)) (node (node (lf 8191210140627507527822) (lf 95669055127598) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13557596300) (lf 7231952413996934955016) (lf 13557596300) (lf 13557596300)) (node (lf 139105067049149) (lf 1098993770953326660) (lf 139105067049149) (lf 139105067049149)) (lf 138551552344184))) (node (node (node (lf 10000343173) (lf 113256140750864) (lf 10000343173) (lf 10000343173)) (node (lf 855780147877691534) (lf 1080966173204283450) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061571222) (lf 828743702544842772) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391797)) (node (node (lf 927837190347636870) (lf 864793387331960856) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 66524816023607) (lf 134150351216660) (lf 66524816023607) (lf 66524816023607)) (node (lf 1597603) (lf 16376332324) (lf 1597603) (lf 1597603)) (lf 3383707)) (node (node (lf 33537050976269) (lf 1134992876326617116) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 134154513014866) (lf 1581121) (lf 1581121)) (node (lf 16846332147) (lf 7231970451485188653106) (lf 16846332147) (lf 16846332147)) (lf 117660831809622)) (node (node (lf 352291) (lf 927847087897952320) (lf 352291) (lf 352291)) (node (lf 925775) (lf 118756383490056) (lf 925775) (lf 925775)) (node (lf 2105595) (lf 1098999269451071570) (lf 2105595) (lf 2105595)) (lf 94568469200912))) (node (node (node (lf 13356032135) (lf 8053850128) (lf 13356032135) (lf 13356032135)) (node (lf 11216124835161333628944) (lf 1080977167783559246) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 9224371956382669815962) (lf 1098989369685524500) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522881)) (node (node (lf 14161240211) (lf 131948912312344) (lf 14161240211) (lf 14161240211)) (node (lf 12416630952) (lf 860285396503117862) (lf 12416630952) (lf 12416630952)) (node (lf 16577781927) (lf 882798990016774186) (lf 16577781927) (lf 16577781927)) (lf 117658683621392)) (node (node (lf 121506840682645) (lf 783718702192640040) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953940565910645915652) (lf 666607514057605128) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121147479) (lf 972885284000137272) (lf 8121147479) (lf 8121147479)) (lf 107214598307894)) (node (node (lf 6715398561535624495238) (lf 119858310938714) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 118211795902611) (lf 990868890009862156) (lf 118211795902611) (lf 118211795902611)) (lf 8658067553) (lf 837761893560287248)))) (node (node (node (node (lf 155659) (lf 837765192095219728) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 7896071250339426730030) (lf 1400875) (lf 1400875)) (node (lf 134705007206611) (lf 882786895388770324) (lf 134705007206611) (lf 134705007206611)) (lf 3326221)) (node (node (lf 9597722763) (lf 92365419511832) (lf 9597722763) (lf 9597722763)) (node (lf 4094107669) (lf 105012487553032) (lf 4094107669) (lf 4094107669)) (node (lf 139103053717661) (lf 7248150564) (lf 139103053717661) (lf 139103053717661)) (lf 3244381)) (node (node (lf 12282159251) (lf 1135001674567352348) (lf 12282159251) (lf 12282159251)) (node (lf 8389107771) (lf 118759201955890) (lf 8389107771) (lf 8389107771)) (node (lf 15772246187) (lf 882806686598234160) (lf 15772246187) (lf 15772246187)) (lf 10939531288)) (node (node (lf 1319067) (lf 981877084186689576) (lf 1319067) (lf 1319067)) (node (lf 14698537163) (lf 6789167505832317108232) (lf 14698537163) (lf 14698537163)) (node (lf 16980598971) (lf 8117450201319434911804) (lf 16980598971) (lf 16980598971)) (lf 981902379597906006))) (node (node (node (lf 1089541) (lf 102261024309264) (lf 1089541) (lf 1089541)) (node (lf 12617883818) (lf 1135002771931463726) (lf 12617883818) (lf 12617883818)) (node (lf 8117540287063797563540) (lf 990873288056373268) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3227941)) (node (node (lf 95118293049477) (lf 819750793317302296) (lf 95118293049477) (lf 95118293049477)) (node (lf 135801968418983) (lf 882810539720867852) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925349) (lf 134153035546660) (lf 1925349) (lf 1925349)) (lf 3449251)) (node (node (lf 10537361555) (lf 8855301932278463594524) (lf 10537361555) (lf 10537361555)) (node (lf 864795044787617948) (lf 107764958199876) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16040943823) (lf 134153706717232) (lf 16040943823) (lf 16040943823)) (lf 878304193193394216)) (node (node (lf 4362346525) (lf 864791195556511798) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 1098979473275420680) (lf 1695823) (lf 1695823)) (node (lf 139104664395965) (lf 1098999268511547460) (lf 139104664395965) (lf 139104664395965)) (lf 95660598820880))) (node (node (node (lf 13221666949) (lf 963886874261880848) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622121) (lf 927847084408291392) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564376788) (lf 7453331363877431509012) (lf 14564376788) (lf 14564376788)) (lf 3424567)) (node (node (lf 1140957193) (lf 954868679756480536) (lf 1140957193) (lf 1140957193)) (node (lf 8120705081) (lf 105014769303588) (lf 8120705081) (lf 8120705081)) (node (lf 6778560549) (lf 118758396264486) (lf 6778560549) (lf 6778560549)) (lf 3539327)) (node (node (lf 85835946946058649289785356) (lf 864785697729937448) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 869299194305118368) (lf 16376332479) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16846315731) (lf 8117450195821876772914) (lf 16846315731) (lf 16846315731)) (lf 131954482970736)) (node (node (lf 1466531) (lf 105564659974208) (lf 1466531) (lf 1466531)) (node (lf 7583948817) (lf 666609713080860684) (lf 7583948817) (lf 7583948817)) (node (lf 2105535) (lf 16376332396) (lf 2105535) (lf 2105535)) (lf 864776894657298448))) (node (node (node (lf 22541666230281) (lf 138546787581968) (lf 22541666230281) (lf 22541666230281)) (node (lf 102816619585683) (lf 963886874932985940) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555816989) (lf 118757188796436) (lf 53332555816989) (lf 53332555816989)) (lf 3227973)) (node (node (lf 46730922074131) (lf 1135039055815114776) (lf 46730922074131) (lf 46730922074131)) (node (lf 94905178124558541550665770) (lf 882810541734133802) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16108011748) (lf 7453313361573549899818) (lf 16108011748) (lf 16108011748)) (lf 10939727888)) (node (node (lf 121506572181645) (lf 819747499211669544) (lf 121506572181645) (lf 121506572181645)) (node (lf 5839118407) (lf 7231790284410349322248) (lf 5839118407) (lf 5839118407)) (node (lf 16577880247) (lf 7748524324844804292664) (lf 16577880247) (lf 16577880247)) (lf 927848738104918074)) (node (node (lf 8486322024707295297670) (lf 11543707744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410953375891) (lf 1098976175008923660) (lf 120410953375891) (lf 120410953375891)) (lf 8658034753) (lf 92365419511824)))) (node (node (node (node (lf 1204357) (lf 981880382318559248) (lf 1204357) (lf 1204357)) (node (lf 96218878664843) (lf 9298023799943902789678) (lf 96218878664843) (lf 96218878664843)) (node (lf 134704470319253) (lf 6936723450620822208532) (lf 134704470319253) (lf 134704470319253)) (lf 3490073)) (node (node (lf 11476787339) (lf 95669054717976) (lf 11476787339) (lf 11476787339)) (node (lf 1387141674337337364) (lf 74773166424072) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 794719) (lf 97863783039012) (lf 794719) (lf 794719)) (lf 3408225)) (node (node (lf 14429905047) (lf 8043564128240474112028) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311901) (lf 945860937456959544) (lf 68723839311901) (lf 68723839311901)) (node (lf 1639371844329750628) (lf 990893079265738800) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 138551552344088)) (node (node (lf 1826977) (lf 1134999473396383784) (lf 1826977) (lf 1826977)) (node (lf 14698504331) (lf 891787497708060680) (lf 14698504331) (lf 14698504331)) (node (lf 16846250171) (lf 1098993770416455740) (lf 16846250171) (lf 16846250171)) (lf 119859854639194))) (node (node (node (lf 4630585349) (lf 954868679756480528) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 1080963973644025910) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834291348) (lf 972875385979420692) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162411)) (node (node (lf 774704907278172292) (lf 95663954444312) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076653869361651826838) (lf 134149814607884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925351) (lf 134153572483108) (lf 1925351) (lf 1925351)) (lf 3219847)) (node (node (lf 14698111123) (lf 954848889352650780) (lf 14698111123) (lf 14698111123)) (node (lf 532543) (lf 118760544133190) (lf 532543) (lf 532543)) (node (lf 16040714415) (lf 134154512121904) (lf 16040714415) (lf 16040714415)) (lf 1135014319756378152)) (node (node (lf 6509830169) (lf 1080963977670688822) (lf 6509830169) (lf 6509830169)) (node (lf 113813078204559) (lf 972885280778911752) (lf 113813078204559) (lf 113813078204559)) (node (lf 1139548161054572732) (lf 118760544239686) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 113254932348944))) (node (node (node (lf 9597689991) (lf 116556286296080) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446959) (lf 8855419045659984740416) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794139) (lf 846758101054357524) (lf 1794139) (lf 1794139)) (lf 3391803)) (node (node (lf 5570453523) (lf 105561169854488) (lf 5570453523) (lf 5570453523)) (node (lf 35737953443865) (lf 105015977410596) (lf 35737953443865) (lf 35737953443865)) (node (lf 6912794663) (lf 7231952430489609371686) (lf 6912794663) (lf 6912794663)) (lf 13087637520)) (node (node (lf 85837127663780156267462668) (lf 1080958479844114472) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 565315) (lf 134155183317084) (lf 565315) (lf 565315)) (node (lf 139104664576213) (lf 1098989371698790450) (lf 139104664576213) (lf 139104664576213)) (lf 138551552737404)) (node (node (lf 88858040197222780681601030) (lf 113261241368654) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7584096273) (lf 972858892767887372) (lf 7584096273) (lf 7584096273)) (lf 2023663) (lf 981870486713761808))) (node (node (node (lf 79790579942186610048679940) (lf 864776894657298456) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 837769598262853778) (lf 981902372954128470) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725987057749) (lf 91262686642212) (lf 68725987057749) (lf 68725987057749)) (lf 3162443)) (node (node (lf 5704491029) (lf 7822176177757792567324) (lf 5704491029) (lf 5704491029)) (node (lf 103916399648923) (lf 105015306240048) (lf 103916399648923) (lf 103916399648923)) (node (lf 16108011688) (lf 1098986072626987050) (lf 16108011688) (lf 16108011688)) (lf 13087637528)) (node (node (lf 8117288054694580748428) (lf 8855274917277769089064) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 963883583311200390) (lf 765686706262540296) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 206716776947830) (lf 1098987173078155320) (lf 206716776947830) (lf 206716776947830)) (lf 107214866743354)) (node (node (lf 22542605918217) (lf 138550008840312) (lf 22542605918217) (lf 22542605918217)) (node (lf 8929206032956583854226) (lf 972880883000770572) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 17249050865) (lf 95669054717968)))) (node (node (node (node (lf 1204359) (lf 1135002771930857488) (lf 1204359) (lf 1204359)) (node (lf 102816082649227) (lf 8855401021365870575662) (lf 102816082649227) (lf 102816082649227)) (node (lf 134704738771141) (lf 7231889370199221420052) (lf 134704738771141) (lf 134704738771141)) (lf 3490077)) (node (node (lf 9887580933094851559428) (lf 113261241024536) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 93696104730989123407855638) (lf 134153237495816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 891813885987192868) (lf 1827035) (lf 1827035)) (lf 3539297)) (node (node (lf 10330428900450345598996) (lf 9297942725255005323292) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 139101174472891) (lf 882810542942093372) (lf 139101174472891) (lf 139101174472891)) (node (lf 1957999) (lf 990895278289027120) (lf 1957999) (lf 1957999)) (lf 878301993364799516)) (node (node (lf 1237135) (lf 837765199745728558) (lf 1237135) (lf 1237135)) (node (lf 13624713357) (lf 6789203534629336137736) (lf 13624713357) (lf 13624713357)) (node (lf 14020102025499227553852) (lf 972886384317087812) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 13087211616))) (node (node (node (lf 2483200005) (lf 1080969471201902608) (lf 2483200005) (lf 2483200005)) (node (lf 96218744414351) (lf 8855301948771138011194) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441649815) (lf 7305739396888977145876) (lf 119311441649815) (lf 119311441649815)) (lf 3309873)) (node (node (lf 13892706443) (lf 864791188308672536) (lf 13892706443) (lf 13892706443)) (node (lf 3825655849) (lf 860288693830090772) (lf 3825655849) (lf 3825655849)) (node (lf 1990891) (lf 115455969345572) (lf 1990891) (lf 1990891)) (lf 3441021)) (node (node (lf 8043618171440365453450) (lf 981870487116922908) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581247) (lf 118760812568650) (lf 1581247) (lf 1581247)) (node (lf 17181843694) (lf 134155183292464) (lf 17181843694) (lf 17181843694)) (lf 102266125443130)) (node (node (lf 12953329821) (lf 954865387127341114) (lf 12953329821) (lf 12953329821)) (node (lf 1071978770998050958) (lf 972888579313844232) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1007735) (lf 1098999268914200650) (lf 1007735) (lf 1007735)) (lf 131948911722512))) (node (node (node (lf 11208351879) (lf 119853210615824) (lf 11208351879) (lf 11208351879)) (node (lf 62125695639569) (lf 1080969471739166784) (lf 62125695639569) (lf 62125695639569)) (node (lf 9224371956933029675210) (lf 882786898073387028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375425)) (node (node (lf 14161191059) (lf 116554675683352) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719529) (lf 120959097602084) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892519) (lf 1098986072358551590) (lf 1892519) (lf 1892519)) (lf 105564055535632)) (node (node (lf 121506572230805) (lf 6862972514117985091624) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630403) (lf 6789032397843495747592) (lf 1630403) (lf 1630403)) (node (lf 138554908754132) (lf 1098999267303587890) (lf 138554908754132) (lf 138554908754132)) (lf 107214061633582)) (node (node (lf 96218610196615) (lf 1080980470345105492) (lf 96218610196615) (lf 96218610196615)) (node (lf 102158438020455122562727954) (lf 972870987395973132) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 9445859000902036996286) (lf 1134992876326060048))) (node (node (node (lf 92368171745412) (lf 1080949679992307736) (lf 92368171745412) (lf 92368171745412)) (node (lf 8929061901273685835922) (lf 1080983764853325914) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839366271999406669852) (lf 93461709930532) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3260753)) (node (node (lf 116558702747794) (lf 8855193845887406506012) (lf 116558702747794) (lf 116558702747794)) (node (lf 7010609527555859234970) (lf 14497079344) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8255283307) (lf 134154915495978) (lf 8255283307) (lf 8255283307)) (lf 107214866432024)) (node (node (lf 8117414157133615890572) (lf 864783495485456424) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4765294601) (lf 882780298319003656) (lf 4765294601) (lf 4765294601)) (node (lf 1693423836756623416) (lf 1098993770148020280) (lf 1693423836756623416) (lf 1693423836756623416)) (lf 107215269396544)) (node (node (lf 31339370061861) (lf 819750797746552878) (lf 31339370061861) (lf 31339370061861)) (node (lf 51132995624981) (lf 990910674673303564) (lf 51132995624981) (lf 51132995624981)) (lf 3162371) (lf 113261241024528))))) (node (node (node (node (node (lf 155653) (lf 11543707664) (lf 155653) (lf 155653)) (node (lf 11342766217) (lf 837765196256067630) (lf 11342766217) (lf 11342766217)) (node (lf 134704738771155) (lf 81367081975828) (lf 134704738771155) (lf 134704738771155)) (lf 3195149)) (node (node (lf 2885787659) (lf 837761893560287256) (lf 2885787659) (lf 2885787659)) (node (lf 4094058517) (lf 1135039055815114848) (lf 4094058517) (lf 4094058517)) (node (lf 14832853149) (lf 103358119936036) (lf 14832853149) (lf 14832853149)) (lf 3277139)) (node (node (lf 3691192343) (lf 981879287236476956) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026781) (lf 860290894866645042) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040943787) (lf 97863783039024) (lf 16040943787) (lf 16040943787)) (lf 117658683621400)) (node (node (lf 778267) (lf 9298113868637915480104) (lf 778267) (lf 778267)) (node (lf 12175328513094792527882) (lf 747672308155727880) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980599027) (lf 1098999267706241080) (lf 16980599027) (lf 16980599027)) (lf 1135020368882270286))) (node (node (node (lf 1335443) (lf 100063611633680) (lf 1335443) (lf 1335443)) (node (lf 8633913991695749628042) (lf 1135002771931267118) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134705007206549) (lf 846758097833033748) (lf 134705007206549) (lf 134705007206549)) (lf 3490079)) (node (node (lf 95118293049483) (lf 131952938975256) (lf 95118293049483) (lf 95118293049483)) (node (lf 101717107859607) (lf 860285394758287372) (lf 101717107859607) (lf 101717107859607)) (node (lf 876647) (lf 882808885621522468) (lf 876647) (lf 876647)) (lf 3252619)) (node (node (lf 3959660571) (lf 7600923335263932383260) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472877) (lf 891820484734795844) (lf 139101174472877) (lf 139101174472877)) (node (lf 16175194343) (lf 134153572483120) (lf 16175194343) (lf 16175194343)) (lf 1135014318951071772)) (node (node (lf 1318945) (lf 1080959579624177710) (lf 1318945) (lf 1318945)) (node (lf 14765605004) (lf 7305739390291907379208) (lf 14765605004) (lf 14765605004)) (node (lf 141304224719069) (lf 990910678431400004) (lf 141304224719069) (lf 141304224719069)) (lf 85763786211344))) (node (node (node (lf 13221568645) (lf 1080977167783411728) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664260774) (lf 9298239979323086733370) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061472918) (lf 1098979474080727060) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3424565)) (node (node (lf 26939175854093) (lf 102261024309272) (lf 26939175854093) (lf 26939175854093)) (node (lf 66524279136281) (lf 134153237594132) (lf 66524279136281) (lf 66524279136281)) (node (lf 8929278100447367282850) (lf 134155183292452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408255)) (node (node (lf 51129237020685) (lf 1080949680529866780) (lf 51129237020685) (lf 51129237020685)) (node (lf 96718788228421268288241696) (lf 134154512228434) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443662547) (lf 972880885550907442) (lf 16443662547) (lf 16443662547)) (lf 119859855065178)) (node (node (lf 417827) (lf 954868685662224448) (lf 417827) (lf 417827)) (node (lf 647185) (lf 134154915217416) (lf 647185) (lf 647185)) (node (lf 2105591) (lf 134154512334930) (lf 2105591) (lf 2105591)) (lf 783712100156669968))) (node (node (node (lf 7305658333200028598407) (lf 138546787385360) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 113257751511118) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 945837292856688660) (lf 1810525) (lf 1810525)) (lf 3547567)) (node (node (lf 14161436819) (lf 8053850136) (lf 14161436819) (lf 14161436819)) (node (lf 12886417576) (lf 860288695038050342) (lf 12886417576) (lf 12886417576)) (node (lf 15503777959) (lf 118758664699946) (lf 15503777959) (lf 15503777959)) (lf 10939531280)) (node (node (lf 103914654638221) (lf 9297942731852075089960) (lf 103914654638221) (lf 103914654638221)) (node (lf 15369674949) (lf 6124985639985762959368) (lf 15369674949) (lf 15369674949)) (node (lf 8121147447) (lf 8117450199120411656248) (lf 8121147447) (lf 8121147447)) (lf 100066497855542)) (node (node (lf 8486322024707362447522) (lf 1080983768879988826) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605361361107) (lf 76973062094860) (lf 133605361361107) (lf 133605361361107)) (lf 8658067521) (lf 864783491727163408)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864786790262095888) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736881380318601250) (lf 864786792409727022) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 121510330785941) (lf 118757188206612) (lf 121510330785941) (lf 121510330785941)) (lf 3375385)) (node (node (lf 10403029131) (lf 1080956277062172696) (lf 10403029131) (lf 10403029131)) (node (lf 3825508373) (lf 747672311309844488) (lf 3825508373) (lf 3825508373)) (node (lf 16980353181) (lf 16374956068) (lf 16980353181) (lf 16980353181)) (lf 3277149)) (node (node (lf 14429642899) (lf 6715398554930970476572) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 990896933328093234) (lf 68723570860061) (lf 68723570860061)) (node (lf 1126030764498567338) (lf 909828284765110320) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 13087014936)) (node (node (lf 1319063) (lf 9298140890235679752232) (lf 1319063) (lf 1319063)) (node (lf 15772278987) (lf 972870987127537672) (lf 15772278987) (lf 15772278987)) (node (lf 16846315739) (lf 1098986073834946620) (lf 16846315739) (lf 16846315739)) (lf 117660831187030))) (node (node (node (lf 872488965) (lf 102262634922000) (lf 872488965) (lf 872488965)) (node (lf 11611226252) (lf 8855301946572114755638) (lf 11611226252) (lf 11611226252)) (node (lf 9003002018649834406036) (lf 81371108605972) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3309861)) (node (node (lf 10537246853) (lf 837765192095219736) (lf 10537246853) (lf 10537246853)) (node (lf 7010591510958326464662) (lf 118760074739724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990885) (lf 891820483057057828) (lf 1990885) (lf 1990885)) (lf 3506553)) (node (node (lf 12550643867) (lf 864776898415689756) (lf 12550643867) (lf 12550643867)) (node (lf 1135012671898730668) (lf 134153573490756) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16040943791) (lf 118760812396592) (lf 16040943791) (lf 16040943791)) (lf 927848736896958504)) (node (node (lf 6509830173) (lf 927841590339813430) (lf 6509830173) (lf 6509830173)) (node (lf 5302214727) (lf 972880882732335112) (lf 5302214727) (lf 5302214727)) (node (lf 1153060609606975708) (lf 134153572810820) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 100059182202896))) (node (node (node (lf 882786900221427845) (lf 981901273039798288) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 26941189333009) (lf 8855392024062220468288) (lf 26941189333009) (lf 26941189333009)) (node (lf 14564376788) (lf 7748479269057321205780) (lf 14564376788) (lf 14564376788)) (lf 3506487)) (node (node (lf 3288473613) (lf 981890277923356696) (lf 3288473613) (lf 3288473613)) (node (lf 3825541145) (lf 12818186276) (lf 3825541145) (lf 3825541145)) (node (lf 2007269) (lf 134151559053350) (lf 2007269) (lf 2007269)) (lf 10938941456)) (node (node (lf 85837127537679366701088780) (lf 927836092513239080) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1153027620231151800) (lf 16376332383) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846315699) (lf 882803390747803698) (lf 16846315699) (lf 16846315699)) (lf 11544060024)) (node (node (lf 10773348921001831055364) (lf 1135012670757371968) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 925793) (lf 666609713886167052) (lf 925793) (lf 925793)) (node (lf 2056439) (lf 134155183423580) (lf 2056439) (lf 2056439)) (lf 927827290380009488))) (node (node (node (lf 1677860873) (lf 756690501989793816) (lf 1677860873) (lf 1677860873)) (node (lf 133603213631667) (lf 981901273442500692) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605909) (lf 134154915315732) (lf 68725718605909) (lf 68725718605909)) (lf 3260741)) (node (node (lf 1946361877) (lf 6420223628153316507676) (lf 1946361877) (lf 1946361877)) (node (lf 94905178124558541550665754) (lf 118760074985514) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 131956832239784) (lf 972878685990748202) (lf 131956832239784) (lf 131956832239784)) (lf 13087211536)) (node (node (lf 121508719730837) (lf 9297978760649094119464) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023109831) (lf 972858892499451912) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781975) (lf 972886383511781432) (lf 16577781975) (lf 16577781975)) (lf 954870335869190202)) (node (node (lf 1384489) (lf 138550008840288) (lf 1384489) (lf 1384489)) (node (lf 133605092909203) (lf 7305739392490930634764) (lf 133605092909203) (lf 133605092909203)) (lf 8657969249) (lf 1080956277062172688)))) (node (node (node (node (lf 1335429) (lf 95663954444304) (lf 1335429) (lf 1335429)) (node (lf 129204361732267) (lf 927837187193028654) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510599237829) (lf 972868788909555732) (lf 121510599237829) (lf 121510599237829)) (lf 3375389)) (node (node (lf 11476885643) (lf 100067101294616) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 882810539452432392) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 134152364376100) (lf 778331) (lf 778331)) (lf 3440993)) (node (node (lf 963870385950048390) (lf 783712103512260636) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107741) (lf 118760075100216) (lf 8389107741) (lf 8389107741)) (node (lf 1639378441600868458) (lf 134152767078448) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 878294296783290396)) (node (node (lf 1269911) (lf 1080956277599633448) (lf 1269911) (lf 1269911)) (node (lf 129207314800843) (lf 118756382998536) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846119099) (lf 990910677894529084) (lf 16846119099) (lf 16846119099)) (lf 1135026965952036954))) (node (node (node (lf 1409392645) (lf 963875879145439248) (lf 1409392645) (lf 1409392645)) (node (lf 26941189349415) (lf 1135007169977778230) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761367) (lf 1098976175545794580) (lf 1761367) (lf 1761367)) (lf 3178801)) (node (node (lf 3154255887) (lf 1080959575597105176) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 105013292859412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990887) (lf 118760543928356) (lf 1990887) (lf 1990887)) (lf 3375485)) (node (node (lf 12550627467) (lf 9298113862040845713436) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 134153707708486) (lf 516155) (lf 516155)) (node (lf 8855513644349823500462) (lf 120960775323696) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 107214062059566)) (node (node (lf 4362346513) (lf 100067101835318) (lf 4362346513) (lf 4362346513)) (node (lf 131405532684431) (lf 1098986070345285640) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153060609204125884) (lf 134154915725382) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 116553869885456))) (node (node (node (lf 10134560903) (lf 1135023662652096528) (lf 10134560903) (lf 10134560903)) (node (lf 62125695688721) (lf 1080969471202164800) (lf 62125695688721) (lf 62125695688721)) (node (lf 51133398278219) (lf 1098981673104015380) (lf 51133398278219) (lf 51133398278219)) (lf 3440955)) (node (node (lf 10134659219) (lf 1135012667535654936) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023593) (lf 107764957872164) (lf 66524816023593) (lf 66524816023593)) (node (lf 1958119) (lf 972878685722312742) (lf 1958119) (lf 1958119)) (lf 95668450738192)) (node (node (lf 85837127663781805736230924) (lf 94569275260968) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 614467) (lf 16375447647) (lf 614467) (lf 614467)) (node (lf 139104664461525) (lf 945853785531105330) (lf 139104664461525) (lf 139104664461525)) (lf 95668451147822)) (node (node (lf 88859811084653856798556166) (lf 1135020367338766414) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1513271053890732048) (lf 1098959682334261260) (lf 1513271053890732048) (lf 1513271053890732048)) (lf 2023615) (lf 85768349646864))) (node (node (node (lf 92368171745412) (lf 927827290380009496) (lf 92368171745412) (lf 92368171745412)) (node (lf 1089973376620322978) (lf 1080981565830070358) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332555767837) (lf 828753594659684388) (lf 53332555767837) (lf 53332555767837)) (lf 3244363)) (node (node (lf 117108525670547) (lf 7895963154052764991516) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916399583387) (lf 105015977410608) (lf 103916399583387) (lf 103916399583387)) (node (lf 16107995304) (lf 972886382572257322) (lf 16107995304) (lf 16107995304)) (lf 107214061027352)) (node (node (lf 8117414157133615939732) (lf 9297996775047603634216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1035941177349128326) (lf 74770012209160) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1693423836756623416) (lf 972888582535069752) (lf 1693423836756623416) (lf 1693423836756623416)) (lf 1080971125435793466)) (node (node (lf 31339370061863) (lf 7084369475098456277038) (lf 31339370061863) (lf 31339370061863)) (node (lf 8929206034056095482002) (lf 1098981672567144460) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 17249050817) (lf 100067101294608)))) (node (node (node (node (lf 1335431) (lf 864791188308672528) (lf 1335431) (lf 1335431)) (node (lf 6862972516324592599178) (lf 981880382721572910) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311307415701) (lf 972870987932844052) (lf 119311307415701) (lf 119311307415701)) (lf 3522845)) (node (node (lf 1206973497100812292) (lf 116559775957016) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 93696104730989123407757334) (lf 134149546172424) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 118759604289572) (lf 1827031) (lf 1827031)) (lf 3178861)) (node (node (lf 10330428896601853558792) (lf 819740900531290140) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916399599773) (lf 118760075132988) (lf 103916399599773) (lf 103916399599773)) (node (lf 7584211023) (lf 134153035546672) (lf 7584211023) (lf 7584211023)) (lf 927848736091652124)) (node (node (lf 1564823) (lf 864786797510000686) (lf 1564823) (lf 1564823)) (node (lf 14832722061) (lf 972875385174114312) (lf 14832722061) (lf 14832722061)) (node (lf 14020102025499227422780) (lf 1098987173883461700) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 138551552344160))) (node (node (node (lf 4630683653) (lf 105561169854480) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971431) (lf 927843784262795322) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116164807) (lf 7453313349478921994260) (lf 135804116164807) (lf 135804116164807)) (lf 3326257)) (node (node (lf 11745222791) (lf 100062001020952) (lf 11745222791) (lf 11745222791)) (node (lf 3825655833) (lf 860290892853379092) (lf 3825655833) (lf 3825655833)) (node (lf 1925315) (lf 134154512121892) (lf 1925315) (lf 1925315)) (lf 3506557)) (node (node (lf 1286173) (lf 8855419025868775440412) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 990902981514461258) (lf 1564859) (lf 1564859)) (node (lf 1990771) (lf 16375447600) (lf 1990771) (lf 1990771)) (lf 107214867365946)) (node (node (lf 12886220956) (lf 102266124894266) (lf 12886220956) (lf 12886220956)) (node (lf 1071978770998018190) (lf 1098989368880218120) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1007711) (lf 134153975464010) (lf 1007711) (lf 1007711)) (lf 8053260304))) (node (node (node (lf 13355835527) (lf 1080983764853276688) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446929) (lf 9298239982621621616704) (lf 62126769446929) (lf 62126769446929)) (node (lf 8191345281055680184474) (lf 1098986071150592020) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3408193)) (node (node (lf 12013723795) (lf 117654187327512) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897448) (lf 12818677796) (lf 105565532897448) (lf 105565532897448)) (node (lf 16040911047) (lf 972886382303821862) (lf 16040911047) (lf 16040911047)) (lf 107215269134352)) (node (node (lf 103914386186381) (lf 7084333443002902364200) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663171) (lf 972854494452875272) (lf 1663171) (lf 1663171)) (node (lf 134706416615636) (lf 134152364851250) (lf 134706416615636) (lf 134706416615636)) (lf 878304194132918326)) (node (node (lf 127005338443943) (lf 116559776251988) (lf 127005338443943) (lf 127005338443943)) (node (lf 102158438020456222074355730) (lf 828739301008605196) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 2105473) (lf 94569274605584))) (node (node (node (lf 11275411590) (lf 1134992876326060056) (lf 11275411590) (lf 11275411590)) (node (lf 4094107699) (lf 119854821277786) (lf 4094107699) (lf 4094107699)) (node (lf 14832853205) (lf 118758664650788) (lf 14832853205) (lf 14832853205)) (lf 3293521)) (node (node (lf 116558232961156) (lf 9297915703657241051164) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227824150620029082) (lf 12818677808) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315742795) (lf 828760191729549360) (lf 7315742795) (lf 7315742795)) (lf 105564055535640)) (node (node (lf 270363) (lf 9298023796645367906344) (lf 270363) (lf 270363)) (node (lf 581641) (lf 891787497707962376) (lf 581641) (lf 581641)) (node (lf 206716776947768) (lf 990910677626093624) (lf 206716776947768) (lf 206716776947768)) (lf 107215269593152)) (node (node (lf 26940786647049) (lf 9297978763947629002798) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734814781461) (lf 118756651925516) (lf 46734814781461) (lf 46734814781461)) (lf 3285391) (lf 116559775957008))))) (node (node (node (node (node (lf 286725) (lf 138550008840208) (lf 286725) (lf 286725)) (node (lf 12416524425) (lf 9297996778346138517550) (lf 12416524425) (lf 12416524425)) (node (lf 119311307530389) (lf 828743699055018004) (lf 119311307530389) (lf 119311307530389)) (lf 3244301)) (node (node (lf 5033271307) (lf 864783491727163416) (lf 5033271307) (lf 5033271307)) (node (lf 3422855189) (lf 138546787582048) (lf 3422855189) (lf 3422855189)) (node (lf 16980353237) (lf 107756703318052) (lf 16980353237) (lf 16980353237)) (lf 3359063)) (node (node (lf 5838675991) (lf 94568469757980) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 882810542271004722) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846250187) (lf 134152364376112) (lf 16846250187) (lf 16846250187)) (lf 117660831105048)) (node (node (lf 778263) (lf 963862685677174824) (lf 778263) (lf 778263)) (node (lf 12175328519691862294538) (lf 6789149491433807593480) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980599019) (lf 134152767504440) (lf 16980599019) (lf 16980599019)) (lf 116559172075604))) (node (node (node (lf 1597587) (lf 1135007169977434128) (lf 1597587) (lf 1597587)) (node (lf 103915460059277) (lf 1080959576134516782) (lf 103915460059277) (lf 103915460059277)) (node (lf 134704470204565) (lf 882786895388868628) (lf 134704470204565) (lf 134704470204565)) (lf 3178789)) (node (node (lf 10537246859) (lf 11543707672) (lf 10537246859) (lf 10537246859)) (node (lf 135802102669479) (lf 860288693293219852) (lf 135802102669479) (lf 135802102669479)) (node (lf 942187) (lf 118759872757796) (lf 942187) (lf 942187)) (lf 3375481)) (node (node (lf 6107144219) (lf 8043645193033766928412) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472861) (lf 909834889686761540) (lf 139101174472861) (lf 139101174472861)) (node (lf 16175194319) (lf 118760543928368) (lf 16175194319) (lf 16175194319)) (lf 107213927809064)) (node (node (lf 2214830105) (lf 95669055324206) (lf 2214830105) (lf 2214830105)) (node (lf 120959836651660) (lf 972878683709046792) (lf 120959836651660) (lf 120959836651660)) (node (lf 141304224719037) (lf 118760410021956) (lf 141304224719037) (lf 141304224719037)) (lf 92361661284368))) (node (node (node (lf 10000375941) (lf 113257751363600) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260750) (lf 927847082797678656) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798001593970114710) (lf 7231970434992514236436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3359031)) (node (node (lf 26939175854089) (lf 1080966172666970136) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362543145) (lf 134150351478804) (lf 4362543145) (lf 4362543145)) (node (lf 7315693637) (lf 16375447588) (lf 7315693637) (lf 7315693637)) (lf 3441023)) (node (node (lf 51131384569877) (lf 9298239962830412316700) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557171361) (lf 120960776134748) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443662515) (lf 1098981675117281330) (lf 16443662515) (lf 16443662515)) (lf 11544060000)) (node (node (lf 1368227) (lf 105564659777600) (lf 1368227) (lf 1368227)) (node (lf 7584096335) (lf 1098999264485015560) (lf 7584096335) (lf 7584096335)) (node (lf 2105583) (lf 120960775454812) (lf 2105583) (lf 2105583)) (lf 819740897712504848))) (node (node (node (lf 1122313) (lf 131949449314320) (lf 1122313) (lf 1122313)) (node (lf 3959873587) (lf 1135020364117311566) (lf 3959873587) (lf 3959873587)) (node (lf 53332555817045) (lf 1098993767732101140) (lf 53332555817045) (lf 53332555817045)) (lf 3178821)) (node (node (lf 1220629) (lf 138546787385368) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 134153237741606) (lf 1531963) (lf 1531963)) (node (lf 16175128745) (lf 7231925411090868355114) (lf 16175128745) (lf 16175128745)) (lf 13087014928)) (node (node (lf 121508719763613) (lf 7084369471799921393704) (lf 121508719763613) (lf 121508719763613)) (node (lf 14295801989) (lf 6789068426640514777096) (lf 14295801989) (lf 14295801989)) (node (lf 7986667575) (lf 882806689282687032) (lf 7986667575) (lf 7986667575)) (lf 107214598504502)) (node (node (lf 8486285992611741450374) (lf 1135026964408533082) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120410819158163) (lf 134149814222860) (lf 120410819158163) (lf 120410819158163)) (lf 8658034801) (lf 927833887449874448)))) (node (node (node (node (lf 1106053) (lf 954858784151683088) (lf 1106053) (lf 1106053)) (node (lf 10994736874783047434250) (lf 8855301942174068244526) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 134704470319301) (lf 81371108507668) (lf 134704470319301) (lf 134704470319301)) (lf 3408153)) (node (node (lf 11476770955) (lf 92367030124568) (lf 11476770955) (lf 11476770955)) (node (lf 4093943829) (lf 765686709819359240) (lf 4093943829) (lf 4093943829)) (node (lf 1135028616763703452) (lf 882803388063301668) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3318163)) (node (node (lf 12282159239) (lf 7084333436405832597532) (lf 12282159239) (lf 12282159239)) (node (lf 4362575901) (lf 134153237839922) (lf 4362575901) (lf 4362575901)) (node (lf 13429788193594314408036) (lf 945857082320945200) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 10939727896)) (node (node (lf 1319055) (lf 1080956277062631464) (lf 1319055) (lf 1319055)) (node (lf 13893197963) (lf 828737101985349640) (lf 13893197963) (lf 13893197963)) (node (lf 16846315707) (lf 972886383780216892) (lf 16846315707) (lf 16846315707)) (lf 119857706958938))) (node (node (node (lf 1409359877) (lf 1135009369000722448) (lf 1409359877) (lf 1409359877)) (node (lf 103365704237196) (lf 864791192066850870) (lf 103365704237196) (lf 103365704237196)) (node (lf 9002984002601856041108) (lf 134150351093780) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326245)) (node (node (lf 11610988677) (lf 864786790262095896) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651925158) (lf 118756651819020) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876163) (lf 118760409694244) (lf 1876163) (lf 1876163)) (lf 3539321)) (node (node (lf 14698127515) (lf 927827291588378652) (lf 14698127515) (lf 14698127515)) (node (lf 1135012671898730652) (lf 134153572704324) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911055) (lf 134153975185456) (lf 16040911055) (lf 16040911055)) (lf 963877533915988008)) (node (node (lf 2214797329) (lf 954863188104085558) (lf 2214797329) (lf 2214797329)) (node (lf 100949364644899552838074382) (lf 1098981672298709000) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1153060609606975676) (lf 972888583474593862) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 102258473893904))) (node (node (node (lf 2617319431) (lf 116554675683344) (lf 2617319431) (lf 2617319431)) (node (lf 62125695688745) (lf 8855401031261475225664) (lf 62125695688745) (lf 62125695688745)) (node (lf 1777878) (lf 972880883537641492) (lf 1777878) (lf 1777878)) (lf 3522871)) (node (node (lf 3288473609) (lf 105559559241752) (lf 3288473609) (lf 3288473609)) (node (lf 8120639529) (lf 105015306240036) (lf 8120639529) (lf 8120639529)) (node (lf 1876165) (lf 1098976176753754150) (lf 1876165) (lf 1876165)) (lf 89620666875920)) (node (node (lf 85837127663781805736280084) (lf 954857690277511208) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231151776) (lf 120959097733212) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16309182643) (lf 1098986073163857970) (lf 16309182643) (lf 16309182643)) (lf 13087637624)) (node (node (lf 1368103) (lf 113261241172046) (lf 1368103) (lf 1368103)) (node (lf 794641) (lf 6789068428839538032652) (lf 794641) (lf 794641)) (lf 2056431) (lf 954848888546885648))) (node (node (node (lf 2751602697) (lf 94568469200920) (lf 2751602697) (lf 2751602697)) (node (lf 133602945163411) (lf 9298140914424935563348) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398294557) (lf 1098999265290321940) (lf 51133398294557) (lf 51133398294557)) (lf 3293509)) (node (node (lf 46731190542357) (lf 7084306414808068325404) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550600218) (lf 118758665084970) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 131956832239784) (lf 972885283060613162) (lf 131956832239784) (lf 131956832239784)) (lf 138549404860432)) (node (node (lf 121508719730829) (lf 7084387486198430908456) (lf 121508719730829) (lf 121508719730829)) (node (lf 118211393151111) (lf 1098959682065825800) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781943) (lf 8117459206319666413624) (lf 16577781943) (lf 16577781943)) (lf 963877535123947578)) (node (node (lf 26940786663461) (lf 131952939040880) (lf 26940786663461) (lf 26940786663461)) (node (lf 8043744303020015894674) (lf 972878683977482252) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8657969217) (lf 92367030124560)))) (node (node (node (node (lf 1597573) (lf 1080959575597105168) (lf 1597573) (lf 1597573)) (node (lf 102815948431499) (lf 927837188803641390) (lf 102815948431499) (lf 102815948431499)) (node (lf 134705007239381) (lf 1098969578475929620) (lf 134705007239381) (lf 134705007239381)) (lf 3391773)) (node (node (lf 13624500363) (lf 102266124582936) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 118760074706952) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 846777889042399268) (lf 778327) (lf 778327)) (lf 3490145)) (node (node (lf 31337759285257) (lf 8855220867485170778140) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115557187757) (lf 122610043519032) (lf 106115557187757) (lf 106115557187757)) (node (lf 1639378441399517284) (lf 882808885621522480) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 107213927710748)) (node (node (lf 1269903) (lf 9298239969427482083368) (lf 1269903) (lf 1269903)) (node (lf 8634058124478159274122) (lf 990866690986606600) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2072701) (lf 134154915643452) (lf 2072701) (lf 2072701)) (lf 131952334995552))) (node (node (node (lf 2483134469) (lf 981890277923356688) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060971) (lf 1080963974181027894) (lf 61026184060971) (lf 61026184060971)) (node (lf 12618104422856248573974) (lf 6936804515414115024916) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3211569)) (node (node (lf 5301739535) (lf 95665565057048) (lf 5301739535) (lf 5301739535)) (node (lf 1515577) (lf 105013292957716) (lf 1515577) (lf 1515577)) (node (lf 1892547) (lf 134153706717220) (lf 1892547) (lf 1892547)) (lf 3391869)) (node (node (lf 14698111115) (lf 963856088607408156) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 134153706922054) (lf 516151) (lf 516151)) (node (lf 1974385) (lf 14496399408) (lf 1974385) (lf 1974385)) (lf 100067102187574)) (node (node (lf 6509830161) (lf 1135007173199233078) (lf 6509830161) (lf 6509830161)) (node (lf 1071978770998051014) (lf 972886380290555912) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1056887) (lf 118760812675146) (lf 1056887) (lf 1056887)) (lf 117653515730960))) (node (node (node (lf 11208302727) (lf 117654187327504) (lf 11208302727) (lf 11208302727)) (node (lf 35737416572945) (lf 105561170116672) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510733439179) (lf 972885281584218132) (lf 121510733439179) (lf 121510733439179)) (lf 3506491)) (node (node (lf 10403094675) (lf 113256140750872) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023577) (lf 111063492804644) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023655) (lf 1098981674311974950) (lf 2023655) (lf 2023655)) (lf 100066497314832)) (node (node (lf 86322065875085) (lf 1135001675372658728) (lf 86322065875085) (lf 86322065875085)) (node (lf 680003) (lf 5460866824533992112136) (lf 680003) (lf 680003)) (node (lf 1135041812513980628) (lf 1098993769745367090) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 107214061436974)) (node (node (lf 88859811120682653817520134) (lf 981901278542774356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102157552558725185994768402) (lf 828739301008506892) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1958111) (lf 1080949679992307728))) (node (node (node (lf 9195012228) (lf 981870486713761816) (lf 9195012228) (lf 9195012228)) (node (lf 1089971177395601554) (lf 1135024762163822678) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725987057693) (lf 882796790993436708) (lf 68725987057693) (lf 68725987057693)) (lf 3490127)) (node (node (lf 117108525670533) (lf 8043537106642709839900) (lf 117108525670533) (lf 117108525670533)) (node (lf 138001394393259) (lf 107764957872176) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925227) (lf 990910676686569514) (lf 1925227) (lf 1925227)) (lf 100066497314840)) (node (node (lf 8117414157133615939724) (lf 864783493874843688) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1035945575395639430) (lf 828737101985251336) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1693423836756623416) (lf 1098989372101443640) (lf 1693423836756623416) (lf 1693423836756623416)) (lf 107214866939962)) (node (node (lf 26940786663433) (lf 819750796135940142) (lf 26940786663433) (lf 26940786663433)) (node (lf 1744981) (lf 972885281047347212) (lf 1744981) (lf 1744981)) (lf 17248952513) (lf 102266124582928)))) (node (node (node (node (lf 1597575) (lf 927841584031383568) (lf 1597575) (lf 1597575)) (node (lf 8633913991695816810658) (lf 8855419035764380090414) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 134704738771093) (lf 1098971777499217940) (lf 134704738771093) (lf 134704738771093)) (lf 3359007)) (node (node (lf 1206980094371930122) (lf 117659287601176) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 101717107957927) (lf 860268902083624972) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 990893079265738788) (lf 1827023) (lf 1827023)) (lf 3244397)) (node (node (lf 10330428900450345598984) (lf 8855256896282189807644) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 139100906021037) (lf 105015977803836) (lf 139100906021037) (lf 139100906021037)) (node (lf 7584210991) (lf 891820483057057840) (lf 7584210991) (lf 7584210991)) (lf 963877533110681628)) (node (node (lf 1564815) (lf 927837192293302318) (lf 1564815) (lf 1564815)) (node (lf 14832672909) (lf 1098976174740488200) (lf 14832672909) (lf 14832672909)) (node (lf 139105067245789) (lf 972888583340376132) (lf 139105067245789) (lf 139105067245789)) (lf 131954482544752))) (node (node (node (lf 4630814725) (lf 1135012667535654928) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971407) (lf 1080966172667281466) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571270) (lf 972878684514353172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162419)) (node (node (lf 13892706439) (lf 1080963973643681816) (lf 13892706439) (lf 13892706439)) (node (lf 8120639543) (lf 882810540257738772) (lf 8120639543) (lf 8120639543)) (node (lf 1990851) (lf 120960775323684) (lf 1990851) (lf 1990851)) (lf 3539325)) (node (node (lf 51129237069837) (lf 9298140883638609985564) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564855) (lf 134153975357514) (lf 1564855) (lf 1564855)) (node (lf 7718199347) (lf 972878686527619122) (lf 7718199347) (lf 7718199347)) (lf 113261241720910)) (node (node (lf 303139) (lf 1080966176693944378) (lf 303139) (lf 303139)) (node (lf 8781650092016033906830) (lf 1098993766926794760) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974943) (lf 990910679370924114) (lf 974943) (lf 974943)) (lf 138546786795536))) (node (node (node (lf 11208417415) (lf 1135026961187029008) (lf 11208417415) (lf 11208417415)) (node (lf 11216124835161333678120) (lf 963883576398102606) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 9224371956933029675162) (lf 972886381095862292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440961)) (node (node (lf 14161207443) (lf 119853210615832) (lf 14161207443) (lf 14161207443)) (node (lf 105565532897448) (lf 16376127524) (lf 105565532897448) (lf 105565532897448)) (node (lf 16040911015) (lf 118758396756006) (lf 16040911015) (lf 16040911015)) (lf 113260637044752)) (node (node (lf 88521223348365) (lf 783718700582027304) (lf 88521223348365) (lf 88521223348365)) (node (lf 1728707) (lf 8117197971152999383048) (lf 1728707) (lf 1728707)) (node (lf 1135041812513980628) (lf 7231970454783723536440) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 864791194952532022)) (node (node (lf 100616656707719) (lf 1135023665873649748) (lf 100616656707719) (lf 100616656707719)) (node (lf 120410953392339) (lf 846753699786522636) (lf 120410953392339) (lf 120410953392339)) (lf 8658067577) (lf 783718697226534928))) (node (node (node (lf 11275411588) (lf 94569274605592) (lf 11275411588) (lf 11275411588)) (node (lf 3825623077) (lf 1135026961187078234) (lf 3825623077) (lf 3825623077)) (node (lf 139103053766869) (lf 134151827439652) (lf 139103053766869) (lf 139103053766869)) (lf 3162451)) (node (node (lf 954848892909928580) (lf 819749700650844188) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150619963546) (lf 16376127536) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315742763) (lf 846774590507466800) (lf 7315742763) (lf 7315742763)) (lf 107215269134360)) (node (node (lf 270359) (lf 927833888658145320) (lf 270359) (lf 270359)) (node (lf 565257) (lf 118756382900232) (lf 565257) (lf 565257)) (node (lf 8389615707) (lf 118759604715576) (lf 8389615707) (lf 8389615707)) (lf 113260637192270)) (node (node (lf 31338833158153) (lf 7084387489496965791790) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132995510293) (lf 134154915250188) (lf 51132995510293) (lf 51132995510293)) (lf 3211529) (lf 119858310889488))))) (node (node (node (node (node (lf 90119) (lf 819750793317302288) (lf 90119) (lf 90119)) (node (lf 101166412513416) (lf 7822284274044454305838) (lf 101166412513416) (lf 101166412513416)) (node (lf 121510330785989) (lf 846758097832935444) (lf 121510330785989) (lf 121510330785989)) (lf 3293453)) (node (node (lf 5033517067) (lf 954855485616750616) (lf 5033517067) (lf 5033517067)) (node (lf 4094107685) (lf 1135039055815180400) (lf 4094107685) (lf 4094107685)) (node (lf 14832803997) (lf 14495907876) (lf 14832803997) (lf 14832803997)) (lf 3490135)) (node (node (lf 5838921751) (lf 1080958479038808092) (lf 5838921751) (lf 5838921751)) (node (lf 4094124061) (lf 118760075051058) (lf 4094124061) (lf 4094124061)) (node (lf 16846250155) (lf 846777889042399280) (lf 16846250155) (lf 16846250155)) (lf 119859854393368)) (node (node (lf 86441664369572614215221262) (lf 9298122875837170237480) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385788735498) (lf 972868788104249352) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980599003) (lf 972885284268572732) (lf 16980599003) (lf 16980599003)) (lf 116561319559252))) (node (node (node (lf 7158066364012550996100) (lf 864793387331960848) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103365704237196) (lf 9298239972726016966702) (lf 103365704237196) (lf 103365704237196)) (node (lf 9003002018649834406084) (lf 118757188304916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195173)) (node (node (lf 11610988683) (lf 138550008840216) (lf 11610988683) (lf 11610988683)) (node (lf 100617327796375) (lf 860290892316508172) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892581) (lf 103361341259812) (lf 1892581) (lf 1892581)) (lf 3424633)) (node (node (lf 6107389979) (lf 864776896805077020) (lf 6107389979) (lf 6107389979)) (node (lf 139100905906333) (lf 118760409915460) (lf 139100905906333) (lf 139100905906333)) (node (lf 16175194287) (lf 990900775847247920) (lf 16175194287) (lf 16175194287)) (lf 878301994170105896)) (node (node (lf 2214830097) (lf 1135002775152721966) (lf 2214830097) (lf 2214830097)) (node (lf 14765555852) (lf 828737105475076104) (lf 14765555852) (lf 14765555852)) (node (lf 141304224522429) (lf 134154915708996) (lf 141304224522429) (lf 141304224522429)) (lf 11542921232))) (node (node (node (lf 13221601413) (lf 1135020364117164048) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664227982) (lf 8855365002464456196160) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564376788) (lf 7305757411287486660628) (lf 14564376788) (lf 14564376788)) (lf 3408183)) (node (node (lf 26939175837705) (lf 927847081589604376) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362543129) (lf 105014500835364) (lf 4362543129) (lf 4362543129)) (node (lf 7315693605) (lf 828753594659766310) (lf 7315693605) (lf 7315693605)) (lf 3506559)) (node (node (lf 51131384569869) (lf 783720904437121064) (lf 51131384569869) (lf 51131384569869)) (node (lf 141300197728441) (lf 14497079404) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577880275) (lf 972885283597484082) (lf 16577880275) (lf 16577880275)) (lf 13087637600)) (node (node (lf 1400995) (lf 1080969475228827712) (lf 1400995) (lf 1400995)) (node (lf 6510206993) (lf 134149546278920) (lf 6510206993) (lf 6510206993)) (node (lf 2105567) (lf 134155184308316) (lf 2105567) (lf 2105567)) (lf 837755296490422288))) (node (node (node (lf 1677795333) (lf 1135039055815114768) (lf 1677795333) (lf 1677795333)) (node (lf 92487031319406406267060242) (lf 9298239990318203011150) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 68725987057755) (lf 990910675210174484) (lf 68725987057755) (lf 68725987057755)) (lf 3195205)) (node (node (lf 1677893651) (lf 131949449314328) (lf 1677893651) (lf 1677893651)) (node (lf 33539064487979) (lf 105014769352746) (lf 33539064487979) (lf 33539064487979)) (node (lf 16175112361) (lf 7231952432688632627242) (lf 16175112361) (lf 16175112361)) (lf 131954482479120)) (node (node (lf 103914386137229) (lf 819747497601056808) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026937276495052932) (lf 6936642379230459625480) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577880279) (lf 1098986073566511160) (lf 16577880279) (lf 16577880279)) (lf 1135014320695902262)) (node (node (lf 8486322021408760414342) (lf 131952938975328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605361377491) (lf 6789203536828359393292) (lf 133605361377491) (lf 133605361377491)) (lf 8658034785) (lf 954855485616750608)))) (node (node (node (node (lf 1138821) (lf 963865983540641808) (lf 1138821) (lf 1138821)) (node (lf 102816082665643) (lf 864786794020339758) (lf 102816082665643) (lf 102816082665643)) (node (lf 117112149942421) (lf 134150350995476) (lf 117112149942421) (lf 117112149942421)) (lf 3424537)) (node (node (lf 13624254603) (lf 1134999473395925016) (lf 13624254603) (lf 13624254603)) (node (lf 1387141674337452052) (lf 105012487651336) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 1826911) (lf 118759201587236) (lf 1826911) (lf 1826911)) (lf 3375457)) (node (node (lf 14429642887) (lf 7600842270470639566876) (lf 14429642887) (lf 14429642887)) (node (lf 8389140541) (lf 882810542673657912) (lf 8389140541) (lf 8389140541)) (node (lf 13429788193594314408036) (lf 118759604289584) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 13087211544)) (node (node (lf 1564833) (lf 92367030583336) (lf 1564833) (lf 1564833)) (node (lf 15772377291) (lf 882780298319101960) (lf 15772377291) (lf 15772377291)) (node (lf 16846250203) (lf 1098989372369879100) (lf 16846250203) (lf 16846250203)) (lf 119859854442586))) (node (node (node (lf 2483101701) (lf 927847081589604368) (lf 2483101701) (lf 2483101701)) (node (lf 12617883788) (lf 927841585239539766) (lf 12617883788) (lf 12617883788)) (node (lf 9003002017000365523092) (lf 7231925398996240449556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162407)) (node (node (lf 11611119757) (lf 927837185984806936) (lf 11611119757) (lf 11611119757)) (node (lf 9076653869361651925142) (lf 134153237528588) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876131) (lf 107759387836452) (lf 1876131) (lf 1876131)) (lf 3187075)) (node (node (lf 12550627475) (lf 8043735265026314502172) (lf 12550627475) (lf 12550627475)) (node (lf 1135012671898615964) (lf 118760544919622) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16040911023) (lf 118761349333040) (lf 16040911023) (lf 16040911023)) (lf 107213658980392)) (node (node (lf 4362346521) (lf 100067101638710) (lf 4362346521) (lf 4362346521)) (node (lf 131405532717255) (lf 7748515291257270468616) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153060609606779068) (lf 990910678565617734) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 105557411430416))) (node (node (node (lf 4765048839) (lf 1080980466318344208) (lf 4765048839) (lf 4765048839)) (node (lf 35737416622097) (lf 981890278326222912) (lf 35737416622097) (lf 35737416622097)) (node (lf 1777876) (lf 8117414150532183326740) (lf 1777876) (lf 1777876)) (lf 3359035)) (node (node (lf 5570207763) (lf 1080969471201902616) (lf 5570207763) (lf 5570207763)) (node (lf 8120639513) (lf 105015708942372) (lf 8120639513) (lf 8120639513)) (node (lf 16443547845) (lf 6936804525309719674918) (lf 16443547845) (lf 16443547845)) (lf 11544059920)) (node (node (lf 85837127663781805736280076) (lf 94569275064360) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231119008) (lf 134155184103516) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9224480056519836713138) (lf 1098987172675502130) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 138550009159804)) (node (node (lf 30239724216359) (lf 1080977171810222158) (lf 30239724216359) (lf 30239724216359)) (node (lf 925713) (lf 6936642381429482881036) (lf 925713) (lf 925713)) (lf 2056383) (lf 963856087935844368))) (node (node (node (lf 2751668233) (lf 783712100156669976) (lf 2751668233) (lf 2751668233)) (node (lf 133603213598867) (lf 1135023662652194900) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718605853) (lf 134150351585300) (lf 68725718605853) (lf 68725718605853)) (lf 3342661)) (node (node (lf 5704458261) (lf 7600815248872875294748) (lf 5704458261) (lf 5704458261)) (node (lf 103916399648939) (lf 990896932791222314) (lf 103916399648939) (lf 103916399648939)) (node (lf 15436906664) (lf 882798992701292586) (lf 15436906664) (lf 15436906664)) (lf 107212852920344)) (node (node (lf 6936696433977169445004) (lf 837761896110571560) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1035945575865442498) (lf 747672307484622856) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577650871) (lf 891813888537444408) (lf 16577650871) (lf 16577650871)) (lf 981891933633462330)) (node (node (lf 31338833174565) (lf 1135039059036438640) (lf 31338833174565) (lf 31338833174565)) (node (lf 8929188018558074372242) (lf 1098979473543856140) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 8657838145) (lf 1134999473395925008)))) (node (node (node (node (lf 1138823) (lf 95665565057040) (lf 1138823) (lf 1138823)) (node (lf 129205167038635) (lf 8855392014166615818286) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510599237781) (lf 6936741465019331723284) (lf 121510599237781) (lf 121510599237781)) (lf 3440925)) (node (node (lf 1155085) (lf 105564659515416) (lf 1155085) (lf 1155085)) (node (lf 93694038668630720082395158) (lf 118756383383560) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778319) (lf 882806686598234148) (lf 778319) (lf 778319)) (lf 3514795)) (node (node (lf 84626873552489231146975240) (lf 783712105122873372) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106115557187741) (lf 134153237889080) (lf 106115557187741) (lf 106115557187741)) (node (lf 1639378441600868452) (lf 118759872757808) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 878297595318222876)) (node (node (lf 1564827) (lf 1134999473396580392) (lf 1564827) (lf 1564827)) (node (lf 14832722117) (lf 134149545787400) (lf 14832722117) (lf 14832722117)) (node (lf 68726792364093) (lf 1098999267974676540) (lf 68726792364093) (lf 68726792364093)) (lf 131954482479200))) (node (node (node (lf 4630618117) (lf 105559559241744) (lf 4630618117) (lf 4630618117)) (node (lf 61026049810471) (lf 9298239977124063477814) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311441748167) (lf 7231952420594004721684) (lf 119311441748167) (lf 119311441748167)) (lf 3244337)) (node (node (lf 11745222795) (lf 1135002771930857496) (lf 11745222795) (lf 11745222795)) (node (lf 4362543159) (lf 860285395295158292) (lf 4362543159) (lf 4362543159)) (node (lf 1892515) (lf 118760812396580) (lf 1892515) (lf 1892515)) (lf 3416479)) (node (node (lf 14698373275) (lf 8855401011470265925660) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 118760813355082) (lf 516143) (lf 516143)) (node (lf 7584194609) (lf 16376332336) (lf 7584194609) (lf 7584194609)) (lf 107214598930486)) (node (node (lf 6510092321) (lf 864793394579767354) (lf 6510092321) (lf 6510092321)) (node (lf 999912930287337614) (lf 1098987169856929800) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1056863) (lf 134154915758154) (lf 1056863) (lf 1056863)) (lf 6442647568))) (node (node (node (lf 13355786375) (lf 1080981565829988368) (lf 13355786375) (lf 13355786375)) (node (lf 62126769446953) (lf 1135012667535917120) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510733439131) (lf 8117450179329202356244) (lf 121510733439131) (lf 121510733439131)) (lf 3350935)) (node (node (lf 12013707411) (lf 113257751363608) (lf 12013707411) (lf 12013707411)) (node (lf 66524279021593) (lf 14497079332) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892551) (lf 972885282792177702) (lf 1892551) (lf 1892551)) (lf 102265520603152)) (node (node (lf 103914386186389) (lf 6715398561528040243240) (lf 103914386186389) (lf 103914386186389)) (node (lf 1614019) (lf 630578717038575624) (lf 1614019) (lf 1614019)) (node (lf 138554908754148) (lf 134154915561522) (lf 138554908754148) (lf 138554908754148)) (lf 1080971124630487086)) (node (node (lf 100617059377319) (lf 116559776055380) (lf 100617059377319) (lf 100617059377319)) (node (lf 102158438002440724053245970) (lf 118756651335692) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1958079) (lf 85769960259600))) (node (node (node (lf 92368171745412) (lf 85768349646872) (lf 92368171745412) (lf 92368171745412)) (node (lf 1089973376418857106) (lf 9298239994716249522262) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725718556701) (lf 118758396182564) (lf 68725718556701) (lf 68725718556701)) (lf 3211601)) (node (node (lf 85771907383428) (lf 756690505747988508) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 111063492804656) (lf 102816351084699) (lf 102816351084699)) (node (lf 7449976939) (lf 118758665191466) (lf 7449976939) (lf 7449976939)) (lf 107214597963800)) (node (node (lf 8117414155484147122316) (lf 8855301938875533361192) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581701) (lf 846751500763168776) (lf 581701) (lf 581701)) (node (lf 206716307161144) (lf 972892980581646392) (lf 206716307161144) (lf 206716307161144)) (lf 1135014320964337722)) (node (node (lf 31338833174537) (lf 8855256906177794457646) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132995625029) (lf 972886380558991372) (lf 51132995625029) (lf 51132995625029)) (lf 141304157569216) (lf 105564659515408)))) (node (node (node (node (lf 1204363) (lf 100062001020944) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 1080959575597514798) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134705007206597) (lf 801722100888240148) (lf 134705007206597) (lf 134705007206597)) (lf 3408159)) (node (node (lf 1206980094170578948) (lf 119858310889496) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 101717107957911) (lf 105012755988492) (lf 101717107957911) (lf 101717107957911)) (node (lf 12987084341976450695200) (lf 101162317971492) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3342701)) (node (node (lf 10330428900450345582600) (lf 7084387479601361141788) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 139100906021021) (lf 134153237921852) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449731119) (lf 118760409694256) (lf 7449731119) (lf 7449731119)) (lf 107212853477404)) (node (node (lf 1826959) (lf 954858790057574446) (lf 1826959) (lf 1826959)) (node (lf 14765605060) (lf 6936804508817045258248) (lf 14765605060) (lf 14765605060)) (node (lf 139105067245757) (lf 1098989372906750020) (lf 139105067245757) (lf 139105067245757)) (lf 1135039060579942512))) (node (node (node (lf 9463472261) (lf 981897974504865808) (lf 9463472261) (lf 9463472261)) (node (lf 131403384938639) (lf 1135009369001033786) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191327264458147414166) (lf 8117396136133673811988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3375413)) (node (node (lf 13892968591) (lf 100063611633688) (lf 13892968591) (lf 13892968591)) (node (lf 35737953558553) (lf 118760074805268) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990819) (lf 14496399396) (lf 1990819) (lf 1990819)) (lf 3359103)) (node (node (lf 51129505521677) (lf 1080949679992864796) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564847) (lf 118761349439570) (lf 1564847) (lf 1564847)) (node (lf 16577896691) (lf 1098979476093993010) (lf 16577896691) (lf 16577896691)) (lf 113262785298510)) (node (node (lf 319523) (lf 102266125090874) (lf 319523) (lf 319523)) (node (lf 794703) (lf 990910674404868104) (lf 794703) (lf 794703)) (node (lf 115457138689183988937637950) (lf 134154915823698) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 756690501989793808))) (node (node (node (lf 13355901063) (lf 131948912312336) (lf 13355901063) (lf 13355901063)) (node (lf 11216124826914795094032) (lf 981897974907617358) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9224371956933029609626) (lf 1098987170662236180) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3506497)) (node (node (lf 12013756563) (lf 1135026961187029016) (lf 12013756563) (lf 12013756563)) (node (lf 12886417590) (lf 16375341092) (lf 12886417590) (lf 12886417590)) (node (lf 16577781959) (lf 134154915463206) (lf 16577781959) (lf 16577781959)) (lf 113262784528400)) (node (node (lf 103914654638229) (lf 8855220874082240544808) (lf 103914654638229) (lf 103914654638229)) (node (lf 1613893) (lf 1098955284019249160) (lf 1613893) (lf 1613893)) (node (lf 138554908639444) (lf 1098981675519934520) (lf 138554908639444) (lf 138554908639444)) (lf 981891933365026870)) (node (node (lf 100617059360903) (lf 117659287683158) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605092925651) (lf 118756651433996) (lf 133605092925651) (lf 133605092925651)) (lf 8658067569) (lf 819747494782369808))) (node (node (node (lf 1138699) (lf 783718697226534936) (lf 1138699) (lf 1138699)) (node (lf 3825623061) (lf 9298239996915272777818) (lf 3825623061) (lf 3825623061)) (node (lf 121510733455517) (lf 97859890708516) (lf 121510733455517) (lf 121510733455517)) (lf 3195219)) (node (node (lf 116558702747780) (lf 927836091707932700) (lf 116558702747780) (lf 116558702747780)) (node (lf 9224227823600260169882) (lf 16375341104) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181262891) (lf 882803388063301680) (lf 7181262891) (lf 7181262891)) (lf 113260637044760)) (node (node (lf 778273) (lf 954855486422417448) (lf 778273) (lf 778273)) (node (lf 12175328519692063694914) (lf 990866690986508296) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8389615675) (lf 134154915610680) (lf 8389615675) (lf 8389615675)) (lf 113262784675918)) (node (node (lf 31339370061833) (lf 837765194645454894) (lf 31339370061833) (lf 31339370061833)) (node (lf 121510599237843) (lf 134149814714380) (lf 121510599237843) (lf 121510599237843)) (lf 3293449) (lf 11543511056))))))
set_option maxRecDepth 524288 in
private def p23112 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xba20e1c1c304cd0f5e1988dcc86870cc41a1436186a20d821aac35507ad0f6e1aa83da87ab0d541ea46618cc61982326c6630c99061e34b81868c331a5c30c46578d2e19d2308c6970c2118ee32b863a8c5b195c31646098cae182233dc68d0cf5181e34686068c871aa432146a18d6e1ad2328c6b70ca1190635b86408c431b0431045f98d8217e2342c6c10d09193e360864e8c8b1b04322468b8d421a2a344c6a30d1119ce35186728c6f1a8c31b46058d46181233bc6b10ced18d6358863480171abc005467d8d5e19f22dfc6c90b7d1b0e36185be8d7f1b1c2df46238d8a16fa310c6bf0b7d061e31181868c3b18840c345f98c3a061a005c5f900150bae19982ea85db0ccc1764435892a10d21d6c49707590e061a98380870b0d4c1c2437f86a60dfa1ecc35507b139be248849e9a3306dc68c436786ae0d9a735c1c51cd539b60e38e709ccb0cec7324e3786ba39b21f9c54d07e538260e48e089c5f0ccc7174499893238da07fc33f01fd37a62668de884870cfc12143bd893a0ef210dc1c70435087e0e3821e843b071c10e4459893211621cac35b0729157e0e4855e876f12741db43b5893a0ed21ddc49d07750ab619e82ac85630cf415842b3867a0aca17fc33b05fd0be619d82f883cf07140f341e9838a07a2110c1c7044109c60e4827084eb072413a43ed86ba0fb21bac35906e9111624d84448887126c221444189361102155c33d05550abe19e82ae9bb70cec6ed4279839209e2139c1c904e509de0e482768447071c111437386b20dca1b7c35906dd0dc61ac837087e30d741f8443d893610f221fc49b087d0d2e19c834a86930ce41a444618932118222ec49908b9116e24c845a88bf126422f4e5b838e396a260c4c11cdd39260dc8e489c0f126c7034e2b839238aa706c33d1c190a8e0e282a29d2f1adc35a859a9d2b132c2ab4e9380b20792748c1190c1f1a4c122c6a90c1d07860f081e709ba0912747c0d901f9187e30f81869d1b12cc2ab46878d2e1a1a324c6a90c913a2e0dc834c847f176411f81a09d1302ec05b80269d0f12d400e81e49a3312442f7849e985330a468c814117c10fbe1ae83ee9d0b048c0a646998bce11cc73e81ab0d32053430dc6630c350d9e02183669d0713642774e818a4614842614e7f8d261a9e35486a69cfb12440d58473093d39ee26c84ea9cf301547304dc198da36a41fd8dc09cef170c2e585aa87df15341f74e758be216b2739cc531b220fec6c543ef81c60fba397c72f0e1e01a43754e7186b614242614e6f896a00740f342fb86760bea736c0d907e101ce00a801d00e539ae02a81e69cd3138426e85d89ccf094c5074e658b120bea716c5f11c59398e1ae83ee8bff1a342ff4e61808201e272fc35909ae0dca0f1c1c509b2078a17ec33b05f9397609581749cb7142404a82209cb317742cd4247867e091a72bc33903720d2272ac2430a5714bc29584c29ca7394c5c680c917b5394e06580cd16b1394601b8e4f898a0d82336c68d0cd939362d484150ab1377e2718dde9c9717cc2d74e49864a17cc1a64e478bc60d0a722c0831c2d390e043820c8c7b1abc31e4cd1849a095c4054c7599a207f40fb8c7499a333440f88c969c8332c42638daa87e7038c1f94299866a0a6271fc0271bc209b41574e3d8936378c0138129034138ee34886158d6e18522c1c5850b06130a71cc5010a6507960e281e49bbf07146ef434f86720d3a1dcc49d017e0ee271bc58b07c6117271ac65f0d2b1a5c34a4e33864616b2718c0451bea009a717c581024e0baa716c5210bb138ae2a680e304e905e629f855a82ef05dc0c481789c53189c2fec6b10bf9389e29385389c4b132c6bf4e23808a059c07b4e218b12176270fc5f10b5538760e585131c371a743144e198d0a1b043054e178056032404d4e1589f61442709c4fd0a213846058815502ba0682707c6690d3b1a8c34e4e0d8ade04441574e0b802e003c03a4e098a96164c13b4e078ade044422046718ce21abc3004e0582860282701c1050ac2380608e85791bff184434b86aa9bfb107403e4dfb8a4a14e228bc18d0316091c2e882b081ff149c12340f9866a040c2b1829b0af2191436086a480fb03fc00880f880f701f4006807a8547136410082a300ba079a289c5170942144a6fccdf501ed37de27d85149beb035406981a0877314c41dc45b3867e09122d8c5b10b8216ca6eac1c91ba937ce24e83b89be31abc33846318d5e18c2002c005000213f410646838162007c07b45fb8bf61a0a6f7c6730d461a026f6c6710d5e1a6a6f5c4cb099a32c2120c33f048137a620d8de68c5f1abc3174de786ae0d9a6f2c0d9080a03f26f1c10b021e009a6f0c10d0212009a1a6c3390699377e03081e69bbb12641c483b89bb70c5c0dc834c8abf035c13a45598abe12ac2ac4a2d945a0b2415b82c512d128b66ed8a2d057225e26edc2bd059a259245ccddb1bba0b3c15e88b89bbb376c51682bb11a1376e16482b7058e22fa6eac0d70a8a09d20e5c1bd0395374e6e98dd5195209f46a24dd39ba609ec1438c929bb3344c1438c8a9baf17242e0812b05f537566af8dd399420a0469f4dd1858e0b243874dcf80b201740d04bc984a2096c40b4b57808a03f25aacb5716aa00ac0178bc896ab2d5c5b0803516a92d5e016803300722d5a6e6c1b70685) (q (ReplayFast.packedGroup 6 0x2a5414a833b067a0cfc19c827b15a2059c194822515922b2c11989f3059227e27a4c4d71ea53d0e13f8acc962f18bc0e94ac395860cec19e8f4315b92b0e1318ac309923d9a561cf731eee2b0c7a48b1707f63de45a04b179ef60cec19e828b162d383e1b08e0f0a213dee19e833905ba00f40f58f4e95873de45614f4f9e9e072a58bcf43162d3de619d833d1e853dde19d833d1dd93dd616082d511513d3e7a7862a9ee7098c7b34f6b810a114c1c24f5b9c3614426f4c6011be20ba2563c25304b622b254acac7067a0cfc0f18201152a37a45678f73156537a654a8ac7067a0cfc0f182011ed637a455c8285160137a61458f74965f132c20c8de6965714e42744a95867a2b1c19f84d903d2003454a8de916920064006842501f52a6615f87f2952b2a54563833d067e078c1008ad3161e2cac6ea827d16092a56563833d067e13640f48019001a078c1018b2f153203ec20e8a94966710742274b2f9eb62cbc1bc8b32965f0cf419f84d903d200640068f5b06f22cbc20e80fa9eeb09f47b58ab69ee709fc7b58acc9eaf0cec19e833f043a3d5c10d4f71928e093c4a44f6f820a03846ffcdff0231281e12d8253140d3db625c85569ed70cec19e833f04e609c42598f69803207a27b3c33b067a2cac7a18b049ecb02341114f638106026a7b0c4b103d13d7e2848095044538a671481ca9ebb1eac16087ae9eb70cf419f8f5989c601840f44f578962005c0f44f558c4a18ac3148df10c0e1a74174809b079214427a6c0851e993d4e21b8f5180ae0dd204fc085013d112621b84489e9f19b41b04f4d8c56181c04f4f4b8a8615527a4c33b067a038c2a682789e8f01246f4450f8d3a143a7a2ca59058628aa570c33b067e3ce2563cae1158d3d0e2a2827295cb020c04f4ae3803e03ea302c6050c512b865728ae104fa3d045714ebf80923afa7a0c33d06720b7a79fc4cd1bcd3cf62a18f3b8996156a79cc08d04353cde21b8f3589ae0dd2799c0d901f53cc6267841906cd2b9619d833d04e615145724f2f8b2a04ec1964f2d8092379a795c4cd06cd3ca618783309e4f0ccc2bf86209e4b191432c43eb89660dcc1f54f23838e071412143eb87d61112768c0271d123b420edc5b3048e084c0ed84c28ae315842b84f219cde39fc2bd4593826e164c22e4e978bc23a5a78fc1230afe0baa78ec56d05653c6e190834c829f11d40a74f198ca21b0a4c1c4751305037606e80269c6302340e38e3094df11bc2368a6e9c2306ac09284691c2239ba0eac2c30206158c0ea4f17828a051c5e849039206279423489089207119c23a89029e2b0444222487b88ce21ea789c1b1023903862b0857481bb038406e81a080f3010c03c4f1187ba10f2787c1af061e178c16383429e1b04ac17e4f0b8bea37ea784c48701560d941d34eb580d63ad2783c531017e0eea782c15f1be93c0e7768dd29e030f0c531461d879a0efc4224613864e3b92279c5450ab513c627884a709e5045e05d81df048d03161ee84408187048c19981a7018a052406180c70c3a091408b40c58c2e184c12285f9018a045a0dfc04d037d3b9e2988ee69dff141c1104efd8302045a77dc0eb034a053277cc253122d192e308864a8cab19540a64ef784ee38242a6845c9deb010403a4ef384ca38ba778c47103623a5a777cd1b17e6031c5d64565820e1592776c0d704e1193608884428acb1254199856504ca16fe14c864d0b7d3bae744824687230e441ee85cb08b93ba61ae835b08b53b9e05f82469dcb02bc1174e979cde3a5c348439187ba116c22083911bc53b8e1dc8e5b0d913b8602080751dbf006407b4edd871217042e28edb88be3b660ca8df29d8f0b641a785c30b8a3b1a76bc61b029d195630c86549dab091430e4ed3808a02c2768c2110b653b3e199864f0bf20bac0808ecd84c60aba765c19508bd3b26075810302313b0e23d85c50b8202fc1c48247077a11640ed81d91d853b1e0eb824703320ac2762c4e300c20dd2761c3dd06e91af618a86bc8d9302fc3644ebf89963afa760c0410d7e009a727c5871c9d3afe2128de69d7b035c07d4eb7842a3ada75dc0ed02953ae630c865e9d5317c471346bd8d7a083c1a68189031a3aa275bc269004d3a96091830b1d493ad6081811c825304a407981729d67182434f4eb18ace1762757c1b91d5b17d41a64eab80ae01d235ec20f0b82171417e81950d793aa635e8ea78b9a0bf2752c57f05d93a8e350865a9d4304b47274e9f9bc20ac274ec59308c13a6e2c6812f04de0bfa35ec20f0b65187e30a861e8c37186c35e4e99844608aa738c4d903c9395626b83b49c9f0e2422f4e479c361452721c389077138fe09b859308bd38b62a985aa9c2338ec0a74e05899613ba6e6c6110cbd334629385b28d9314c42d946c7899a135c27746c58bf619aa360c41700f91afe02880530341061e0c386be8d6f178423a8e6e8d6b149c12146b181c6153413b46af8a4e0894121423f867e08fa354c0451c211a8e19e8e3e83c307140f04697867e395224fc5e7093d1a360198e0481f30b0c07c45858b0a38b233ac25919a10cc61988e468cc70d44727451789fe390a1c3c5f50a710e0e0c7851684170704105420d8382083214dc353070d075619a829a837f06fc0ea41d3837e074a0e8c1bf03a10ba61a98382852f0cd414b42678666) (ReplayFast.packedGroup 6 0x4441585047882e3eb258bcb170c493fb67f69045803201d2821c29305bd41068209020800b001428a504187960f3c3ff503f8b9a171418f85ae8a1f143c31449cf89fa1444002c69b0d3e18c43168005039513464e783c31001013e268804e87830f3c1e087f8a07b18d431381caa0770c341a14f63806a18147b14ff3806a0274302c605039505ee5e08da506f236c20a9cb6d050a2e720a8c15102f6054a2efc5df0c2e186435386bb0ae739642dc857282fb00e40e5411f8af61aac308811b823e05f408d49a381e21a624a8c18102990a3e131828e928f251c4a888010496268a12bc25712a23fcc400503986e602ec1204fb3a04e01847d95037a06e0b3c15e87aaa06f208c15d87baa06b40d416782bd117940d651a82bb11cd40ce16788aca06301740f34b6f83fe07cc5b7502f8d620aca816c053088940ae24085aaa0532df41be8caca04f01840f24c7796fa07d463b46418c82191a6f5c4cb201237aa0eac5e9035e075255cc1af157110e602f843906e940961788276a04738b4227502193ce0f344004f13820626f478989e6937b158c30586110c8a1aac14c8265137a0c644f789b38bba15d24d4c0cb17ad061e2b18103030d0ade4d489b3056e27224a3c947049a09643f849478fb6094c4a3501f96fa32b41bc8cb29e4b018472f41d583aa3c941a1501d805a2de24d4c2bd059226a280dc369086938d668c8e3507ad40661648802a02f007c0585015890a16aa809d01304a609443fb50139336096c3f84897859e225a808c0ef1201403e3038f7ca01b1054227500b87ea113a804c37d170124ce2b1857881431a4c2b18932813b0284000809ca00f015c72f5005878e273a12bd0050fee095c3ed500584b2096c4a4500384b62012800c12b05f53ffe16b88969ffb296416788ce9ff7093c4d14ff98592357a7fbc9c9058e22927fac05706e53ece2988fd49ee70a747d98f729fe709544e34ff18d4a15d2714c02f1c513b467918ed083b714ac0ed46a3897a1a8a552cac315493e1e2ee8f869f0300ac7c0414f8356053a778c5e11de13ad60d68eb49fdf00d40e541d38676074a7e7c03706c137de2628df694df11a45374e2d890a38b224fc491093d03e62f380f89e3f17d41a74f15821a3f3a750c56f1e2938862678e209ca30c2c78f4e4f8902393a28bc4831d410d461a88e508383070428b43d78bde0f5a39ec73d077e1d12106c32b065e04ac17f4083810613f41064fed808203ea326c56f0c993fae2658e829fd3134c26a85d89e3706e478d4fe388fe3f8a7f3c56305313f9604680890b653f8e1ee8fe1825a117241fc83f079a0f0c52f483f90b20efc41f4c5d96d60dec62e4fdf977e0dec6d74fdd808601d27edc28b170136662e885cd0a9e3a025dac4b5095a13a2530ca6106fa0dec6cc4a61976a0ddc5d841718326062c0b843eb8032042c1f5484390863f6c1e183cf14c13f6e42188410782217a7ecc5010729210e1e683cb077e210a7ebc20500f53f5626d83729fa7175c2e8849b021e110c7e8c05b03413f3e0ee82b0948b0f0c5224fcd878628ba647cc8f019203345ef4c8f96b6032c5c94c31991e30c41408c0a991f0a341418c8e9f97353c1428c5e9c5307c47148070951f2a540f881ed151d3c5678a81110806110a382c7030e0a130a7e4c1a9036606bc3d146898d121a025cdcb7d17360a045d54fc784ca0a3a7e2c52909853f0e2e68df29f8315142aa4fbf811a08827dec5c50b9a16aa7ddc1ab02993ee616082bf11c53ede0b3808d044a3b4a498c5450aad24be49789309f07179c7084f6b88a63e0c7b54fb582ce3b4a7d9c01904e93ec6046821e9f5f015403c4fad82d601f27d5c1191b9b37341a14fa59f4a25127d4c01f01f93e9e14786430ca53e9653f846915053e8e06b80f69f4328e412989fc9f3f114c29e4f9d8a8a3e6e06b82769f331a9c3114f978362179c43dc87b1cdd3e560b685ac9f2713ec229837e9f2310041b34f8f812a14241ca4f8d85de0caa7a7c03d1e9d3c6615982de91bf012420d80fa90eb21d478c88dd08ea237a78cc46908de2392779c5811e323bca7c5c1b70bde15f4233830f1e523a8c2cd43f386ba0fca499c6a70af124be4998467125d3e2627d8e0f898a383a73fce7f1cdd3e1e2488471093e21ee73f857490eb21d443d88769c4310341b341d38be23882027c04f03a516fe2b185be9f0b19441754f83894a0f627aac08509f63d527c0c0c901413dfe2ca85129efb021404d4f7b825a1182174c08509f60ba27b9c29d03cd3d9e14e82749e8715bc78a4aa5954609f45524e37867a0ce40f582da8d8b1b141b04b0b83da072a552cf4115492c0e22a8e36957b00f42648360957717a455cc343153b2acc2ba42dd84f62b0c16e8b05050a2af216ecabb04f62b0c16e8aa3050a2a7255bc5f90cb10b7616e8ab9156e0ff45858b0316192ae61428f4104fa2ae2580c22515c10b76264803d16022adc1b0866f0c5a0b7229ec0d10a790b76264803d067a0ce40e5827d03d60b7455c4b01850a132401e833d06720d84337862d03960a2c0f582dd16012c0e19d833902da16a4196453d8a7a0f6255dc27b15863d0c581828515753d0e13d8ac31e853d4e561828116093d0e140828d156d2b2627e851495671984356427b958609ec7a08ace84f72b3454f8f431566))) (q (ReplayFast.packedGroup 6 0xa622b2c7f913ce14944e684971bfe1d143a38e810a4614842e88f15055e427c13589bb0186041485d89de829714bc4d083370ff2279c29288a10b8a146416c814b1c92376c83e414b85b226bc2b188a102060ad43fc89e70a4a273424b852f134202cc19b81ad120a03ac0a583010533030c4dd831913d617742ba414b9142040c2e685c5069a06240a5860b0231052e32285f90532048c1319086814302840a587f90aca22622dfc3df088115962e2834b06020d3c0dc81890346179c3fc8dff059e16fc2908523079a1f0436880eb0aca42d22dfc2cf0bce200448390b3019640144f78f831c9e278a2b2c46308d23b1a0a5c0a10296171474583011bb6392415a85e7092214bc2e685190b7e2244453889505b215fc44985650ac622747798fe3113d16fe2e28e8b0602376c72482b50bce124429785190d0a21b416c88fd0a4a23fc3f887f30fea0cdc2df48ff836203341e389ab0206158c82548fd8ff220044d880cd1e2521b60d8852f1bfe251c290852310da1fd4368857f090e3a5c23387fd025a1262436c52f128e149447e414b829621b244dc189069921b63fc889882971fe40a589070f8214941e388fe829706c415a85e701421fe407590b30d0a226c16c814b10da26f42928901879a41d20a5c1b11cde1a4c34882450c2a046c08c81810206052c06387f2913703ac15a852f1bfe17342e2894705c21484292852311360c0485a846311fa41fc36848fd878e41bc4a5489b8a46148407581b11bfe1734756818910da42d473783070d261a441228615023604640c0814b018e1fd47f886d090db17342318e4a8d0b1fe440289ef0a4a0f1c4e940a18b8a02847248e8b1bb60c0434289b511491a162e280a103720d3c15a8e8b0602376c72487f90a5e146434289e71342228483689eb0a4a0cdc16c907a8d0b1a143d3889b114e22540da84710afe3a5a342c5e7056a26b416c899f13822552050c7f90242028443688a113ae24140768684914711dc8464685859e01f4342486d81421fe4436889991461e9c29283c7113121b603e9011059e1a162278c3c81431fe4050812193da200c4f48525078e2742050d07305b20ad429785cd01421ffc4d088a1120a26bc0d680b3066e03ac34281030b6e177408c89eb0c1619142fc8fe70242048c13189bb06320bea050c07d056a179c050886d120223f40d890a88143179c15a89d91136224c0508e7c93b30ad42f387f901d627642928205089e41d40668b6a93b327644d881031d21267e835899e9123224443e50bd8bba06ac85950bb86e63d0a307c60f1cdd42e60c982fea0ff15442d5506381d60994325c1190c963f9a1f1c3e313e30e2422c49db8362040c2f280eb137f418c08c487b8362158c2f2847510f526e602280f6936b27a44ed89f1137e15fc77849ad836226b44ee90a9136926b624889c1135a41fc4dc468593ae241434289aea153040c85450b7838a072415650b3862642ca85ac1a51cde1a4c34882450c2a25464a88118a16711d42b9c5731cdd42c626984ea8cab394418581230ca942be7ea8f42a15b134c27450ab8d26419635385769d8f12643fe47f98ff212cc29a8ec68ff314bc6ff9065078a0f4485587f89f8b14b47e250ab8a5a14a436850a98ac642a280dc2bf13691a160818563034a42a2083c10720350da634283689f5706bc7d550a981de15d2853c35d06b21d047a187369f5703ac1868faaa14b09ac15950a3888210f40878372a1430d741ac843ca13f07241ae854d098514be293852f1d8f37fc274438385b23b1c0eb8382a13b1d2c3a684c2a1371d143a384c29fe309ac17d4e91836203b47488e7c8d0b15843428ff0a133131c0e545b587be113a2bdcde3088515de2bd85b50aed425e2d485588da31b4436784c2934b200c12789a4a107420c3ff50958182068283fc56320fd41b6836894e8ae71a4c34886a70d4215ca835c7fb049625324aad06b12a9424e048821ea12311840c98444a11f03bc478508d8b36186c0a642678afe099a845c64905313e1e2268f87089d42261878e34912f0b2444b508785f626ea842c40108893e1e1ee8f42938306c47c385b91de126764e0824f1339420e4e2824f134137fe82084e720e515d66ff8574a10327d413289fea0ff3c9c7f842978c8a0a5a83ec2cf13d641ee2ee89cd137626bc24b85bf8afe099408185be852f193c14b823304cd3dc67b8907b0fee09243f8507b8fb63dc67b882550496266a83cc111056541de2ee811ea0eb0efc3fc5073a082149c292907320ea1fe41df906ca0eb4104293852504960f0c4ce5073a0821494838c7db0786252a837c24b078e2672836c7ff04962682448c7a704962242835c8050496269a808c0eb20213bce19a8ef2a00b401440050699c7639ba0a9c153170126f64f689b1120e040c4de81a501d60462833c057076d41963ff825313413e662be8f98a0c718443558932a0c317842388e6ea0bf0b5415f8a349c3304141b48e190239417623a83111c690da60828368a0b7040c7f3443588be11640988e6286d30da42b084349f973f2c65a4ffba02620044e3cffb138d41662eb85d50ba20acc82bc2f70341415635280e09dab3b5408c4dcd835e03ac1868dcd0235414e06f81a0a0a3165c6c1504f889e0f74226504d86f236ca0e0c2330381412e2f38e00a093) (q (ReplayFast.packedGroup 6 0x9ae16f85c50bae17542e68fe90ba2071c281808d1ff2130c1358ffd03263c621b4c34f03160ac20e0d0590a4a38bc2268a6106ae430427385210a6a07ac050836906820c540e08e69045638e47af8ff91bce0e8c00f841f080e10846cc8b5504e20b6464790bb18ba098408a86271782131c5be41c186d241642928e2f089a29841ab90c109ce14d405085d1044a011c05383990382081c0e28e810d4626fc00c80f72176317408a828b16f907061a0844d03d60ad410082d9038218cc34d825d04c233740d6806b079a0f0c2898a631f9a268449a41c18c6218bc0e0837b171640545c341c199b636b40e08cf286d341642928e2f089a4304050836920d6424485d506b845639a42928e2f089a2984290906b00920d9471c831d05de156447e506b89ce0d5c74085d11bce1fd4196821520d50da682c85251c5e1134530835709ce02841128047014e379c1b48207038a3a043fa90bf06590da6530835709ce149415a82010b6a3a041b490c5879a0f0c3be43698dd21b8436c83690db916d63fa85b4a183416486080a0a18703345d250c18a4a38bc2268a6106ae139c2e685c5045e08a402381c7011a3a047fc90bf1d5a0d2c0c4818b031a080417d806304de009a85fce2f089a29841ab85d1212241ac85dcba5214b0dec6b5506b84020b7c6f090a48b6b0cb42da82dea0b3416422680a10bae17342ea85c51fd242b42998e99045e08ac8358315218141ae7af8ff9002e024483550599d32028482c90c30646134c112844d14c20dd4762800d0032081c85f80f7056a0b6485d90b8a18714cc856905909a61134860c1bb14c212ac1ba8ec50766017c103902505bd42fe1e583cf0a6e337440950bb879a01ac49f80eb16d542e685c8864a0b3113405085d70b9a17542e28fe9215a14cc1148a61011a3fe425585c506ea3b141d9801900be081c82c834d05b2062413a8ffca0b306ec82c82dea1731f5443389a1104142a65408a8708ea250a84cc86110d211d43eb4a1b90b229e41298a1aa1230b3c1638a49077e2952846c175082e05ba844c5cd0ba2424246bc8e3077e235a70cc2650ca924d64968e191269421e2ee8a56a0ff00d484c507d9bc60482829cd6106ee35aa812c5d70baa174415981a120a64092533d0bd14cd0a5e2bf82970d49414e2eb85d501b6414a83dc93f1506268451845718ac23c9c3528570a0e7024c7fc506f889e3892836c03d00723152835c375076d41a62f48342a0cb151413a500593be40127bac2511ee9247e48f8a58a0bf179c2f48a52a07709440d781a910dd254609189509ffb173411282fb1ff124ae4958ffca02b08cc027492b859224aa539cf1314e618e449f4f45a0be3d1255cc5e91571276602e89be923f276448f905d150d33de0db81ab036221c266eccdd046633da78cc2011e3140462eb85d51bf1401652d831312513fe628182229fe3132c8564e99899a42b271cc00f1d3117ae2f590b49c5f136c1b7492b858e232e46588e6924b296c494830b1471247e71c892a9197234412888b48d1f179c737868f0d22193c30a88cb123e38bc4924f8380c23f52789c8e1119a09444584ef38ba2428c221909f1faa018478c82068d473c54351457ba14215ea3bdcdd10ef60b3c37e4ed5889a04862e8844502420d747404ec781d6195275cc22b045e0c6c1114e91919a06944934639820a3eaa313c6390c6a181c31381cb17ae3df465b49bb8a8a26ea465c5e702a2384407588ca9cd3071c11549bd937a294a71cc91704a2250a299c5d70b9a17542e28fe9215a12a42994dff87ae2a76832865c93db0c3c7fc49e783520c344508eb90291277e4ef825113c70c34187891893bf0c341878944937f175c2e685d50b8a26fa4ecca8114aa094451049d38b9a171473a84150b5d022e045808903411f963f483bf0fc90bc606f82f104e1274602d8372938f20f47938826937f39a40f449bd94b642f449448d391a642f44384873a17a0efc4394429885210c42a185569377427c216492392460efc49349b588f611624d8c2cf217926b607684771357178485a490f877e243a44ac2d511292696855849e934303ac0d285dd10d922462be846f024a22424cfc5e70ae5252e09b894a933b11ec2c949558206158c0d880cd2095254623a9069029d252e23d84988243048422249478a86154422790a28d333a440c080ed0d31241e231842e91ff174478a8e0d02223f5484f84448caf195c32f41078ac6041a47ec15306f63f2a450c1a92075227e0e28206913b07ec5c3489988e2422231fc1031f8e099414b863e86d317a41b4489381d60c340d288930685225607681af062211dc19888938cba197c122861912a122460a6861b8c363962436c103137d1d061ae83591e861d023fcc48b1f791666188857f02463a942cc8149098e3d8a3fac5510fe317342e290148e8f1784075847521691b460828ed48d0b303c0f68c148b6b17342e8826b21720aca2b2c5cd07ba3d0c22c84db0a5f0e2471c41218b6a110a050c7f90a5e028484181210aca20022fcc2d5153a3c3a2b2c52520e904860508120853326944e441218a5e420c29787f9138e14941e3899c81431fe4050812082970c1c06140a18a5e02843ff88a120da052c2e2834f037224141a5830103161fe44f38525139a125c0d682cf01d615944d781030ac6) (ReplayFast.packedGroup 6 0x26e24f1c4ab1c4a296422782af1f361ac42178463133e0f2c433490f84a21f0a43dc0d7015e26e2330c0e307e116d65d483791acd16b606e85d10b5a3c542da852511fe1984499844d13c6430c16482cf0786231a330c4d301ba17442d68f150b6a14941b988ff12661984423c84710760b3c3d74847858e0b243dd4661889a42ea2dac533079a16d22f6c32d045116d629987f10142041c2da83cb107116d616783cb102a02bc529426b84d628aa2d6c5ad0bda149445c85b510f6277c2e685c50366093c48783010b5e118c2bb86ab0d2a184468c89f51d6a22c22dac5ed0a4a22e405080af0d5a14943308301108d16b62f68525117202842da887b0b5a277e1e68a448b5b093c05785ac90f717b429289e28b6b17b429288b90142271c05785b50f92206c3d789a1107917b645c80dd09a617b443d844e93b324a4486c2531219274e52d825314210b062b182c1157524ce01f807491ff134c27385210a4a23fa43dc533079a21ea48dc44d09a6139c292891b040e382c01f8ff500ea007400d907c923714940e28f8313b23b5243dc4d301421fc4299887b09d122f640d8cdb104121ee2e685c5015e38b443d481d903a3d7416a82c31035207641d87bb057e208a2f6c7f1020e13a47128f451eea0b0c40d826b84a627ca06ec2b501ba17b4273826b05b220742e280a11e3614942278933117a274c1e6891b117628cc075806b20ed274e05085c51e360f341e1892d11aa268453249338646274a45ec525079a3c0240ec2b50142149422789df117a20741df881e917b171478d8525117a179c49983bf0d561f2c3d88611034a3b2245ec8bd0fea29da4efc525138d09ae05080af04d5243e55d8dff0ac627d22d6c5ad1143243c48945ad8b5a158c4fa905d13f5211e4e38dff103e277c3e9482f861e0c343ec46618a4a271c33086ad905e0efc41b46618a4a17342e285e90b6a16bc23185770d561ab434a86611a3222843e945b58b6a1a3c4238ab98fa629361df87ca908f06a482e8abb0ac6207a347c847077e218a2dac68f077e16d24e3c61d10c116d63e58311108d09ae2f680dd014206ec227844d04d60894292852109ce080426985d105be293408889d10b6a409245ec6e30dca3a02135c5ed01ba0284114826b06b222f237ec6fd049e1bca135c4e704d522f6290844d09ce134c2e88a4c8af315e445e89348af3179c24888570ac215e455c89c70d49293616f81111e86427c78c49bf8bd2179441c487b820e26fc52688390f92206c43d883c93ef093c4fb4cdb84a2201a2f6c0a1015e17b25dac36d00c515c624a85708bdb134c2748ff101ba0ad404b80a10bda2b1c16c8a73176a0f34313907b04a62f2648989f51342288a5dac3cd150328841298a80958f0f3429945ed856a02842f682d914aa29cc52c8a7790c61edc40f89a10fa5296652c8c5c94e717342e28e3294b30f2c85c4a5590ca0f2c4304a5384a21f541868dfe8bdb14cc3f882b50b9a1714083844f1c5a17b452687c9217a20f2526ca1904a241743ea40dd814202bc06e4a199032094443349e393c6093c1e18a4893c70f0c50a45ad835216b24efc1a90ac616b22f6c80b102a1f0c2f680eb1f5606044f349bf901620543e18807103240ec2b183111575239e49a885790ae203a299c53311cd24d649a8253049e293245ec5e7036203347014533917a096c29949359412096c50c48e794ee217a42bc83304a2215a46bc8cd049e22c2469ca21049e2952467c8d1049e22d245eca53049e287a3f8c7f1117a29641278a24917b2f2473347f1937e219237fc8bd04a622a2343c8e7116a094c3dd4107820e2b1c3d782510f5118ce41c88a10fa914ce1298a0a820f233c3dc824f116503762998205056a134c05085d101ba0b6446984e70a4a029c056863314c2379c08390a30af6103449a4107873a02840568de70732149446b81070fe21edc0668bc2820f0d5c26985cd081a15dc22c86ab0d0e041c3fa88751fbd041e29285211d021c1437f81070de91fc629287f1079a21ce4398937877e211a49ac023039226e447e46338a4a17441b78373214618cc49a831514e5234e62e86279162238412987b681bb081426980dd09ce148429289370142134c10280dd09ce1494056853306de29841ab86271bcd232e52288368d1f1a3c12789e28d1f0c343e946278a4a139c10080a104d608a42da8e810e120efc37f45ad861a2aea06ec0a1014e02b42d681bb01b916b605080ad014e134c27484af1fe22ed429982b5012e17342e285d105be37844658f131e3233dc13186270b5a16ac2408301063a118c6ff868e8c4f3c4c46588d313be0f2c3134c5d87960f343dc4a779026094441b49bf979220ea319c5c504520d3404689348a67174431990a1040a134c05085c50a66139c29085252146427c05380ad137e0b6449a834d062a0c8c5398373018241f480884bf0aae23f2539c5d12142006c00c8fd31d020f9c09c49bf89a6081427385210a4a24da4decb7d06f632ca49bc2df02223bca299c633014214cc16c80a7015a037449ac5d10312062c1a28441045238ac7fe491f84520d3404681891ff914ce31980a10376029c05680dd8ba2428426985d70baa14cc27484af1bc615ec220836d07660372319c2050381189e48f89bd20be3f2455d8a730ac238d453b8475126d)))) (q (q (ReplayFast.packedGroup 6 0x2932186c525126d0a5e3588f42852306c42e280a1023e17443eb886921320c4c07589ab056a40dc1a5834f062a062c766830c823f04642928291052e235c08c852505220a5c46989f1051e117c49380eb059e01ac08f445f859e06b41278f0f1226197407582450196033477e89e6852f046429283cd052307ac4238297106e21843db89f110c61f4c7e4882f20d218e407588950cba197c32c865b10aa224442686430c32193c350885905220f742cc899d10510a5e4238cf7052e1f2441e90bd10750a5e41785ef0686197435385770c390a3e52b824f1445053e7af822a8233028408c81a30b8a028408c8f1b020e053c0d687f10a660f44406892b052e0a3c4e0899f08ce18fc40685cd08be294428b83c7148d117e12788ff143a3f8c49a428f861e0a3a14bc0a10232037418d822e829f028408c814f03470c9c2e685c5091616ba0a7c5c50142046478d88470fe2037429985c51e3615c408385cd0a3206c40d1822f06020c6c4e0899f0b5a119c0a78fe30af1053e0a78834834726fc41c85f91f1622642b0885b109e3f8c42b414f84a2204208cc0a10b9a17142e88119052e0b641a5834f06020c5419181a30312062c15782630d62117c29786870c4e032c0a7452f8a5e17ac3058253128a248449f857f1d2e118c233845d1275182e4898919059e267c231846708ba24422f5cef9128514be2f5860b01d614bc51e8a830caa2244231845d143514be06583c70a5d182e12982cf01d60f4451189ff1f4e39422f5ca8101d60f445208653150d117e22f87a30f5a1ef4313857f08ea3a5a22fc5eb061a117c433864110bd17ae3eb87d90fa60b3c4cf846308ce11743e8445f861a179416780eb08be118c22e85eb10c6224442c45eb8e8e11a442e4565905a1904414445fa16a218c32a8828861b20ac43490991d8d0a5e56387f1137e211c14b8a9d0c650a5e08c845f108e041c439829701d60c3430587f1137e14cc34c85eb1062118c23488350aca3dbc473460b88be0c3442387f11bfe14ca186c847052e0c3418087f1137e14cc3058831215639f2305c5cd0b8a12142d7445f820e1fc42b8860b0faa401422f460b852e0c4c22fc6410a650a5e48787c88307246c3e4830b104d04660508519117a0c0408c831506460a5c30581830dfe0cd42b182bd0c8e21e446288e904ca15fc2ee845e8c8f0f4431341838306191c48e8a370c8228c2323c253121627ec4fa8641859e1d1a0c1c519066a0b0c2b186410f56251449085dd04ca15fc82d86470c921944311818305d51eae16185bb12aa28f22ddc0eb02060b0c2dd46418586094c32089551225190612982c313b603ac16189ff21023f1c320905a8b770994091814b20b616ec7c286468c171a1c30589c71469182e0d6860b04a6250c5208a8701d60994329d0a90ca9182e08182bb1406245c514826501d639440a586530b7a422a14bc519206e182c14b87b90f561e8c3d687bd0bca0cd42b182650afe117e72886530ca2192436181851fcd0a5e3059037052e20843e2845f103d0a5e081860b0ac640dc41187c30fb21f1c4d98265052d208e4d081a50206418c416460b8d0e208c3eb882b10d2069407582652132195208cc8bd060202843f8810704d6285c503831d035a040c16189f713b203ac08c860b0c8a416c1328fa0940f285c08387f104d622f418081ad140e27dc4e94a17820e09ac3f888bd0602028450b831d10e6040c16189f70f92418c4134a1784d626fc2b88563058617e44d087c8940f17742b182c30bf226844ec49f78ac60b0c55d45ad8b5a20c245ec0a101ba08ba135c26b117927c62f49086816702d40598a1293c7234c43049518626224248dc30506221f1a47fc5dd03660b247948ab301c1236e503863f8c7e292a439c1af034a1f22406c9d3049e289a31fc24f142d185e0758e188bbf20c442785ad84a220322b8ca19107914be16785e701d638448598a67216a29fc23189f088bf06c42f390b313b62092147c309147109ae135825b13ed037605085c50a32134c06e85ad06960d3c18a8323031621cc14784e70a4a2544780845f0e12230c47285dd0ae2236c0908f831fea081a22fc5c5014216b478d80dd069621cc147852512a23c04191822508be0b3c5e4891b19d6430c119820319a5117e14780dd0b5a17140508f1b0ba23c5447f893303810a3e43985c501ba16b41a7818b0312068c050834b06460c541808f1b09a6025c2e889510c4e2a04167845f143e28f449f8a83024603ac2bf81490c7e185c5188643051e0aba22fc2cf0b9a094c48989ff144603ac09188910292286c2ef84630a5e117a0a7c3d110f22314474812308ea15fc30d814e938f094c4fc4951879a21ce2e280dd0b5a02841a58323062a3c6c28c89e30a4a271c43987b71052218c16785dd0ae229dc47f885490e7025c2e280a10b5a3c6c06e834b06460d3c0d189e30a4a271c18a83010ba2254452a8f1511fe24cc0e0887294ab025c2e280a10b5a3c6c06e834b06020c54191834f0346278c29289c712a20d040f5853504c218ec34f82251236326c6758d7d098e384a4f1c5c501ba16b41a7818b034602841a58323062a0c0478d89e292a3179c16787a30f7a25443d649e389a6174474c8ff109d229544f182cf14a731743db49e393c6189c3e980eb14ee310c1578a2b81ae) (q (ReplayFast.packedGroup 6 0x230e26a8567098523062f885388d17010c75544ff8092103c6f3429b808e379a043c4970926021c27f829a8d1304ec7f9467f8762274233cc16714550dfe24b849306fd102e2058b028cd707ac03d45fb82d21b0223cc08d004d0f56044808f1be50dfe0428380805b2304562802d165a00ec1be837715362d2c59a84d71ea210dc5a183fb07aa17ec335836109922b7a016c8c1158a125c33c8a9b06f600b459a8b4b099a135c1bf800d008e0dd4558843701922d0c23c83d507f22d441cb8b530ce22cf223cc4cd092e124433f867707a614d4274437f892612446f3837f07ea10042098479156119e64608ac5008619e45588b4b099a0dfe5a984970926379c1cc83f508022cf45a184fb06fe37bc1ea46799e562304562868b0cf2230a23ccb511686050c1ea868908f1230e5a9849709222312345c3f5092612442fd868b07aa2d0c2038b51028611e21eac493092a033c1ea48c191862302462c8c7118a0f4a463c53715fd23160658afe918723144618a9a918b01041bb8eab1669230e1be88c1965a3d1c5a547b189161ec245ec5f306950e1627d83849177132458548af9b9e07a2455c56b0885228617a8efe9133149c07f88919122090a44ac4b1095213ba2a4c06902a5151e2a485470bb1224605b822081cf039c03848799cbe135c4e8806101fd097681e825c90ef13640f348758a8214fc2ec487384023a0a1f1c58b07c521c658a8b13034119c67be867105d121be530885b808e3cfa1f8c4b109720fc400c837284a309444af87eb049e25da2efc8db0bbd215e7f484e890432084278414f829e0e92427cda7209a2f0a2dac5b51ae121161bc8d2284a3211412d82510fb921164ad82530fc520be76282470a6238ba411c35b06ae0e7a410c20710231364274480d896613a23fac4b313a1195632a8d3880ef01dc02880570775016e1b7837500b637ca3d8c3270b611eae088864d1c0e1a6481746ff8b9a170429c458389ca139c2c146fd840213c2361c1fb20fd051e0a181471845136e1ac84da8d670c144a246ad94f22a0c237893e8b7f159c2df43eb8ace0faa350c56f20911a66271902687233ba41c8468780ae40b2330c03b1f11137626e8fb28cbb015c02984450899136e26d84c289db134c26684ec85ef024c17b80df0271079602a81e48cb7064c22e46438c86303a32acc2d07fa348a329c4fb09fa33a216ac94910fa0b544a94651838e08a2325c1fd1705079626e81e48c93359c1fd8d788c8f2db45d983fb1779190e1fd8cba8c83190c3208b8e8c8719041bb8b908c830dec1be8d1c8c7f2e4c66481f1190d18e66928d1f06f22e4a319cf430899189e0268e288c3b2e4c1be8d1e8c17315408a8d608bdf153433045eb80722da22d6c4c51c8111f623e85ac8bd3113c842844c8b5b33dc7484599835e0b542bcc561157514ce09284691f7514be20b844e88fb33dc0d781a910ed117e22783e108990c36107831d04510bae5d480c717dd0a3e0c1883c8383326c1428d3c8347175c2ea8503044641cc04881a083033f9c0c082ea823f203412d89d2823311f42d5410188e23a5a059c0a10166068c05080b30b8a3c6c08c85250202047c29785ad079a233208fc1010142046405985c51e36149408f81c11489047e08f8101035a028405985c51e360b540e0828f153a3ca20e0c3cd0201047e05081190166171478d830c8203046429281c10b8a02840598f1b0232149435681190a4a171405080b31e36211c08f810101ba218a080c5c5014202cc78d88470232149449b80dd953a3c3a059c0dd014202cc0808121864608ba080c1210142037405981191cd2149429185210202233c29785330dfa15e422f85990246130c18385ad119a268c3fa88c88b5b093c1df88b0820316b41678119024214940808923049e2282080c119024216b42cc85250202277a2d6c119061b149408f41218232149409081c1861a1eda090c1190a4a2ae408c8525108e047c2cc86ad0203046405080dd016639a429285230b9a17142e885e91f563734449810100ca118c0e085ab128e04841ac8e808b33139c08c4579814202cc18e88bc823f278c1df811e8acb2acc4d9453390e2093c437452f915e093c463445f9182093c455429182062ada08fc845142a093c52440b38232149406e80a10b9a171408f829108be238c3db887711aa239445880b3034e0c4c24b83370a5e0c541a6818905f6032c273893117e514be4728877062617342e285190ba2230c091857f0a5e22ec16c834f1d9e06240c586b3055e3964358846308ba21d2297c57f0bba158c13286c30ca2394222fc291023214942978565059e117c1e1892c88bf028408c852f023e0a4429985250aca0f0c2ee81ad0b8a173407583131ede224452e8a5f134228bc16c834b069e383418a818904c61ac422f8a3a8acb1494780453381421494542894114ca0b3c24b853301d60b3c0d685cd0b8a28cc081814b147e0c541a6818905f6098c325453394ca125c4a085c501d6174416c8f1506960d3c18a818b147e0abc0a586b1020a42bc53a452f8522028408f886110c61f4c2ee82cf01d60c4c0d288911ede216442a8a77034a0c4c07585c50b9a0b641a5834f1c1a0c540c482630d62159422fc65508c61172148c291079a0464292830d877e1ec2148c3cd02321494148830d1362) (ReplayFast.packedGroup 6 0x2b5c3c68b1b000a2aac5808aeb152a2be404fc4c703da08cc29b89ce800b2be45a38ad7006a001454a833b067e07b483f86250c5618c4303808315d63d7c04f8b36800b2d1c19c878d16360cec09d832d0b2a2a543ca8ad7098e14545558b0115d62be411981ed0009145656b84c7101a0ce419d878d163604ec1968795168a16540cd819d031e065c19e81430a2a2afc34f8eed0c5a2c1c83f827d1c6e21c2406c3390f1a2c6c19d813b065a16a45a440838466020a3cac33b067e13f427d8aeb1ebe2cda3c6cb490f1a2afc1418f79160d1e3656b833b067a3bb41408b068f0b2fdc1bb8bf48937126c7584655896612ac277448f87ea01f432a445b8372123a1f2c13107ca116a3becdf501f51a0654a8a8903ea2b2a339c5f50695192e2c48e4a8c8b23641e687b28b8f0c8c45e45bd861206020f7c1ef03e22e322dbc64b198d166e3248c428a832a9454f44db896e12bc27444959a9a0a1462d420b896212a427441cf95ea2a5426d8a9303ea01345618b051652073c57484fd092a2b4c263802f03961894318862f041609940e844db8b362bd40e7849506760cfc2a0820509b625622a0cad315862c1413e8b0e89b7073c5618b0515ea125419e833f04ca255a0e7cad315ea136c5548541018e2a4c2cd81cf067e0cec7af8b2516522a5483f86250c5e37c402782e916420ea480345418a82166e57a8a9503da2b4a0e7caf5152a0cf419c859b049609240e7881a8b370cfc19d8f5f164a2ca426d8aa909f62bd42a0825315a615762638f5b20fd150626d8aa9067e0cec7af8b2516522b4c83f80350a53403c31544db95a62c047a98b18893b007c00780f6892b2a541198ae8828f06bc0d987b6828b051c5e5814517b910ee21d849d108510ee2ea85c70a710e4e1018fae872330cc1fd8d5485872c5c0e54181857a09942b1857f03021a944d941818c8a193c0c041938d3202fc792418588ea06ac74b413583160d3a043c135128900b60c28949092a124424b808714ba00b40c98393086e0b0c20a88d5092e124c2488a5f0b263c943bf877d200e135c2c584e908b221e44208a131ebe01ac5468a8b04662a42161c193089e0e4a0c9c087030a25240c98de7001a397a0c9c491010e125c4a4877f0efa125452e849314be00b420c841f07ba0d9449f83910ad6064c06241859292125c24880870efe1df424a8a5d0926297c0168185072624d41b38e21083e250c78841858922021c24b849514ba00b42de817f030a16dc46a8a63089e1064750843b058628ba247c3211d590e4e043891d200e248a1c0ced70b35021e4a4808707020e4c0168edd0b4611ec2ae4409899613a21d9c59b1d4641a21c9c4910726124c04385bd0b6e0ebc53d85f10bea29f452785f911b90ebe255880c872700b42a180870b8a17041c483b5123637ca1bfc8ff0775021e016808709b60e4c25585410a860dfc48583af1236231c6f943af805a12ac2de8493091e16dc2488a6b122e14a21bfc02d0726150c1bf84db010e16f4249848f0b6e12441c48a6b082a14a41d7891887270dfc26d8087005a124420483b3072610543c289491f8a0e2446b43939292136c20483b306fe021c247849111b60e4a1d9c35d06b60d6446943939f8a251c493858b09860e4c6f9819d07661762204c37f09b6021c0168493091e12443c78a6b0f1a102420a891906d625247e284c30ce6172c2e98dfb10ad19ce2208199033637cc28285d88a53154443a8a7d14f6237419c85f9149d0dfe1bf8381892612442de817f030a16dc53d88dd059e3804035885886ff136c043802d09220e2447188e506ba150c1ee836b0f0a0dfc76d858f07020e7a1bfc02d0a520dfa296c3891db5136e26d808709221254534849314e200b41c488e3081a0e7a26dc4950922021c534849308f629c221ac5410a863f82043c3f5005a15642498491092a021c538802d0902124c248849514e2161c1fa8389086a150c471446189ae3d42043c0870926124442c83cf1bf629e221dc37d06f62c8a1d9c5cb0876246a043c3b3010e0654727819d091e00b443a83f501a10ece2e8808703320ecc222904f08850b0e1618e008703133c6f3801309850dfe26584da81a3132c2aa4087a01600b424b8493092a118429685d10a5214c43ca853b0a8a150c48c8441075e064c59c8b3f161203441ed86810ce6021c1c0837f15da01fc5568ffd1f611e562e890a1005a1e542658fc48a5b1184016848f1be60eec296836b0f2a132c1ad89108f2b124c248878c88c311846ee452d90ea150c29f819b088111864a4802d08c2150c2e890a10a5214b43ca84c29293132c01644618ba2246422083af08c11e5629284910f2a0f3c3714947896612dc1b58926928b04c401349438ad624fe2c5892d09860e3c22c493596620dec54b492d87ce159c851492b871e26d2493cfc5076a0eec1c981991156130a491cb2706ee2cc248ecb2706fa2a5a230c19303323f0c230491b832a0ec42304919887e10f40cc85d10775245e2498491092e231c52f49118716130a485c3b5076e174447fc199088923a60ca846091cb0ed41db85cd1d95238e22c845b0b9a3b6209bc1371d39236e23d878491af0ed46f9843706d606542c5846091a742241da458b8b16163c26148cf8a4a37ca464d0ad09d2135c1dd48c78a4a42b2462c00f1f51))) (q (ReplayFast.packedGroup 6 0x1cc25684bd096a0d3c2ed83c50de242743a181b108ce0b3c2b94127895a008425d834100e604b425e8557096a0ad423f83170792427439987430e76177424985bd024e1cdc16c87411d0e158407086a50c9e3c9c1768235046e332a30bc35706ba05b44aa447f825a008425e84ad0aae0d6c1ae87431b22363c22984871b2d008618786db004212ec039821f06020c4c18487150e763c342e08dda82070efc0818782825b11fc09645e586b20d742b085630bc9067e1ad835d033d156e1858e848a9315842b190a689830d641ae872d1e861c9a132c35906ba15842b18264893f0d641ae8f6f10da1e247a1875e892f0ed438043c98afe15f43b743c5897a12b425d84b52136008425d83bd845e08ac18a8222866b1dd409b879082f700f426486c51f3d00760bd801d002a01d2199c4c91e9d09e61468c6a848b382422c417b86ae0d6c0bd8d9d096a369427d84ad09d214d44ad81eb176232b40c8c02f032108fe27d8191898e3d6c0e5417b86b20d5c25e823f06b62ee40c884ad096a05ec5e1423f86b20de425e835b1b5a00c41ab84ad096a36cc0bdc4e90ab614d41fa8f8902f50646018803d16f9061e63b81ed1139060626481ca829b369c63583fb1b7d04961ab835b090a0e7a081c35906b6251a05ac123061615fc45140738db602d40398103024a0a4c1e283bd06b60d740a686bd1c923c6c2e08f7b030e0ef40c0879d07a21e620c0c5bd0ee60f243b4414d897a0a4c01282751c921d443a685bd0e76052e18b8944824b0f141e6871e82070a4c1e283bd0206226c38d41038bea12ec0dc845b1bb63c7c44c8201098101ce05a86db10460f1403981030ddd047615281e682071bc41de845b0f021c2a039c07302063924390410380e60f140d6846306b20d740818f430706392438e8713059e0414034811d048a1a4c24f871e8207392438c4073878a0ef425e84ad0206155c03983830e6d01ce039812500d21c92092c35906b62eec5db83ab0e7d040e35e83bd078a040c1c1835906ba3d0c0d681250eda1ca43ba81050ac201a4165904b0ee1049625e84ad077a0f140818557070601cc09287210f421cbc19083091759049625e84ad004a1af413b83bd078a040c2ab8015070601cc1ac835d1e86052c39181250e6206e4190816902b203ec034908d1735052e1678463061215fc2ee8e590d721a9c0a580e10e39052e1908ca91dde05a43ca41038e32116c3c08760816b1b6c41183c508c612f401280150276069c0c8823f0d7a0604081827701ee049405a875b061203ac091857f029a186435d8e590ec902d625e81a7077a12b41ac835d1e860e0c0398557029601a4397872b0e521cb41678497016a0ccc09180eb0da1052e00a813b004a03dc25e827702a5049625e84ad0ece0e0c03987310aae1522081c181047e1af41e283bd004a12f414982790276040c3c1814b0eed040e0d384630c2e1da424b80b506260aec08181250ede11ec3b889ad0ed5040e08183350c3e3bea30bc1a708c6185a0c0c23f0d7a0f1423181810dee0e0c03986f902461c44185857f034e04ec25e8025095a005413b80f70e1e155c2ee81530702031c372c8411915060635e87110df20c2c0c0870e847f0f141de873f097a12b425d84b5078e426a0cfc707026e1be20c8c6db10461b9409d8191078a0ef439f83c90e91064601084bb03223c7c339818d063208846684191897a009425d8191070609d43bc895e832317cc01084bb06b60d740c8834d06321684110819f11d233420c8c527067e06340c8823f01fe176415284c08dcb1b6c2f983230b8e0d340c686e501fe08044ad46e58db61af441183c508c60ef43728097090a1e040d3877f0ee21c2c3c38497016a0ccc09186df0c3e3aea372c1210db51b7e1ac835d020604142f2c7611e861e2a1e2c6e5078a1b9c2c0c5f51c4d0f161de83c50dbd146e0d8899e830f1e7c3bb87830f261e8438887670a3617941998127092e02d42c081ad030d257e100889892b712b425a84ee8f030f1c1e8878091370f1c38f42658e323d0c38e423f804212ec2e68589044216ca0cfc025003a008425d84b51132088409c81e719a206340cf8199069e0a9411f414b892e09943918025002a1c4407b810301d60aec0a58c1e8ef317cc18c889b1cc91b6e3bc83cd0db525560b3842e914703c445143bd8a620d641ad80bf0779252605783a4928f14941da412d825a3ba24a2cdd71d15250e6ef8ee6927f17d41714935894a1442493ccb11ace0a2c62d49258f2a303c1418c9292473d7c1d2491d923a2632490c50705ea088a48ec7e904a6257248dc08b2129246643f82530f49236e46d834c922f0a1c6ca49119c6a1fa2485c2a720ad1ace2e0854e8caf249432b89210622290a32bc3030d650eb632b83ac91ff12a47b648e591420d1c2ec48e38faa093c48a48dd8642395a46cc2bb13f111e64b082530fd9015e0e3805706b200fc23c48398196050404e442388463eb2406c4b9101919d633a883911b1236e0c682469073092c124883891b3205412a8a0c91af149c05948d5845e023411448d391a61f6c03787a691a701b4035887c90e315bc83c48419a0a0a146164495892a32c22f7c4550bdd203610986968f2b1e54142828d1a891e56629828118651e360eb82468a2b14941b683ba852f0a5c7064005968e) (q (ReplayFast.packedGroup 6 0x10ec0a246cd8876246a365c43b11c91b1621d890a8d7f10ec3be46bd8876215a045c43b01151aee21d88748d7310ec45746a988763fa20e9c43b03a51a9621d8f048a2b10ec28a44c188761302351c43b0d7d1a5e21d86a88b0b10ec2c24695887637e2349c43b1be9176621d85d8834310ec0d04381824615fc1c046918492092c4194685887605546fc4681887617941b940098a6e1592001c0090006026a02ac055040639c232fce1b1c29194625984ab09d5187e19082e28c2f041c07785de8bf3003476f45799be219f47b54567845e08ac10b832c8acb07ec0c8454788ce23d225fc7d90fa2119c3e941b7836e15842b244af93ba119c4ea449788e211944f243bf94ca0f0c431435b909611c442e40dd859e03720d7c1af05810c9627382ab897a14e211bc3390bea151a0e3c24f04aa25720a5c6990c99042e2b3810b087d01ae265893080270aac25f84af0036004c11b82df00ea15e41ad806b0d960f34384406b80d608dc1df82ed0046071c009814b064a03dc36680eb183a08cc24b432586b20c5c192861e86b70efc0e4802300260d6a2bcc013003601d41df81c900461c3430b86e8897f12fc0e281c910e217e400d801300ea0efc1ac83010af21b6437486cb0b321b822bcc3590602194403586fb0e1a1c0c0d985788ca30d640e480230026054c5cb80f702ce032c5af44bf8036004c16c84be895f0efc0e480230036004c36a84af0dea01d430bc06b06b7054c1ad80f6895f0bb43b1875d049e0b7c25745f98036004c15a84be8b0f161c815414b86b20b6436a814b0c2e1bb20a5c3bf0392008c00985bd0dae322c0a585f88c3f1bb42de86d68c3321c416f44af9a260b2416786fa86b70d641928321062e0d6a1dfc3bf09b6149425744bf80ea227a257c4bf095e23042ab43bfa18a1b741df86e28c2f0c8c36745f981ee21021adc74f06b61cd22f2c05f1fa1178e04a8509043d178605e80268bab0bfc0d082391d2514a6063802f0a521b0a208c4111e79159e21e864d0ace09d22ddcbc106fa36922dccb8706fa335a2dbccad16fa00c465f8f89196d04de2c9839b026d162e14b8f250d41160e24f858509d1159616485651e51005600a8eea8afb00544064575802a162a2b9c0151185021e00a80868a9300542c14533802a3a7a295c0151d6d147600a8fc48a33005476841db802a076a28ac0151c61130e00a852a8983005476044bd802a3a0225dc0150d2d12de00a8e3c896b00546f044ad802a378a013c015004d127e00a84c2892f071460a43b387660e821e4c4ab079105ee1fb817a89270c0449241ef83da07ba248c4b3125904662c38118891300f445d43c5897e0f120c0c03d0301120e547868088ff02f428a4147836e051a1f1c47b07c5040e046810287af005411882ed1d110f4618385ba879312cc4dd43c58ad21a8a15fc3130e8d075615f81d487670e9c241839486bb01cc6388c8103ee2dca11bc1c5046e081a1adc74b0b7a1ce21acc65106b20f3436743598ca21d12176c2ed06af3c8c0e381c50b9a17542e286b5067e12bc42b434f838a071c35a433581d601a408d42ed8ea60f3436942ab895e12dc2774135855a0aac2e1813484cb1e54654425199aa32a40f88bac846f004c00d8074833f13641018e6a82ff10dc76241459dea382c02980510d5104b6236847708e629f2093c1451851049633a825082070894450407383de16da00ec589063a39d200ac015089e007200ac12500290096244842e802b00543cd810307961e7a010c30f05920f5a00ac0730042049c00a870f0e1608dc4d986a50bba0cdc1ac835b092242f4377812d0e0e15f431085190a3e125a00ac021024e12f4256855706ae0d740cf82ed0db60cd42ee817f036200540968487085e039424f84671e4100562ee802506ae00541ae80f704ca10bc4d984631cfd05fe0cf871f004201cc0cf82ed0db60cd42ee8127066e04b41d9851d069e05fc2f2878f1f3226ca1d9c1b906423ab43cb434f85da1b6c010819f066a177409384bd095a155c243835706ba10bc07285e50dbe15d219ac72103720c84756879d0f320f4437542ed833e008409384bd095a155c18783b3078a1c820cfc021024e12f42568557033e1b6c2f182ec833f12f42568557002a009409d80f70042049c189874701d601cc118819f1d0e1e646218015004a04ec07b80eb034a0b8414985dd185a3dbc34284c0833f0c4c3a380eb18860b643cc89a10ec1049e1ad835d056a1dec093870f11ba1e6439085e103620c4c23a80eb1cde1a4430a85330ab60cd2093c2b5059e1c2c46e86ef062606142bf857d033d01ce0938dd100e61bcc1678758824f12f42568557024e1c3c3ac80730bc60d3a1e2c12d0f221e642338e34824f008425e84ad0aae0f141d981270e150ece18785dd06ae0d6c2fc82ed035e16e413283b308c625221e2c0730eaa01cc37986db13621c5c0dc83211d5a0f2c3ab4127861e0d5c1ad8e3508c60e7a010c021024e1b6a1a7cf0f0cbe1a541768721025a1e643c884671a310bb60128357002a0d7409d889301ee241a11bc4bd095a12ec25a835906ba15842b187051e861bda093c5e3097a12b425d84b50de242742a485f8804312f425684bb096a0084378909d0e2a26c484d40218372049c1a48127095a00840dc812d097a155c30b84bb0682) (ReplayFast.packedGroup 6 0x11ac4f0474f989a350c1428ca48e9b260c478474b87de0532089c11303411d26239847111f5155635d8554858b0b2c16282cd11a1079629381e482f734246858d1119f634340bd8c8088cb119449e4747883215623a2cb8b06fa33b23a1c871089901de03b80788e8301246f3842107451cfe6d283771b611cf644282c911191cee44782cf132d1ce601d8c028e6f1b7c1574735918a3ed2399c64706fa191c1bd8d9a846f0ce411b86bb085d1cc61ff83a68e5f06e478f471f8e3e0b3c46c471f8e3e22d2285c50b093d1ca639482068b5b13242d68cc48e5b132c2cf86bc8c8b10b40a6864482a338ec0a8472b9f9612541bc81528e53136435c47279f4a11d4233893a8e071c0c5d347259b620dec5e047239ac20df45d2471d8b961c72390ccad06ee32ca38fc2bd11511c7628582f28227005c089471b81d6254238cce0d1d891c5e1c68df28e2b17c419741ff83fe07cc5c347139ed209d22b6c5a10ad91c4602c81e6854b0a942ec410b9c56042a2b5c3fd0da9126e24d856b093d1c366a5828518b11bc63788cc086b70d6c232846710a516460d887ae85ff3a6c17f8591093d1c2672d83a489033e3c24083a68adb169c2ec4569890a0e920b2c165037514166c183fd1acd0bce2b68569093d0bb628285d88227007c08942bf90d2218415f87d6844308c4176833f044212b417981a08e0f383422647058a9216ba381c37d1ac91bb65c4837d19cd030604880c08dcf1a8422644e188260e8a08ec4e102390fa61f4848c8a2b023428a8ed2826f02342848e5b026e0e5234bc0791dce1756101807a8a2b023434b815d00ba1452137c26f093d15d633984e889db035c01344998b2e346a1e1c05120cd0e4e1458c8a80f301e40e0c3c30381021e043845c870b029c1d18095045501e602184cd1e5601e42009007093208fe11f844c80f301e41c283931c4213b21c9c6e700f20ad41c984cd008601d400b801b00a21bb41cc82b100f6210c2728459107e15d446b8d330e0e34ba2bac07b09ca175222cc57508b11bb637383931e5613341d1822b01fe3e3c2698593048e3d7a373cf2b070a01e420f841309db0a2c66042b1802612d415884ed0dbf170c2e885388bab13a41c388b889db0f6424cc05300e90f6615884d509d10f164098249106d01e67eb8078878724041e189cc838341d43ff4079a00e07040f5807900a61bb422681c107261c0a11fc6e7088907061c983851e561334021823f07320e5c1e28b2f081a0f6427680ff04560704274873d093e1c142f88556838315140e040ff9f1e39b42c984991ebe13a40ca80fe89db139442143d99e5610341cb8399072601e400b805109da1b7c25883950b263d7c1159070878b32846c18d1317de361406583bf82860eae2638ff2847f0e14795823f083e0e746508d8517de35d401c84c71eaa41fa11fc043047e344c5978d0e847f010c11f8d75165e35ca11fc3851e560fd48038043047e0efc597840d075632646b48d6d17d600e406780850196026c2bc860087570eac5f684a119350efe6b88ca10e1a2fba11fc385200e3cac1af83c5075608fc1df8419080232846c28d790a6e131c38843bf877e38846bf423f8baa08fc6c043c5993235bc11fc0390a6e08fa1dfc3ab1aee35f47c985371be2326c263869b1c290e160218f2b00f608141c283bf18862cbc61e43bf883610946bf43858e1201ec79583bf08361084212840f07b20f146e381eb1b7e114c6e48537098e385434d869f000337c431683850002072a1e2cf2b077e103c212841b1b7e0f6479583bf084a106c384807b040607ac1fa8db719be0e645fe8dc9019641fc04f85370c4a18ac67c83c50ab90f6679583bf084a106c66043bf9e560efc20c840118ca3cac1df8419181e401c79583f500f607ac38483bf0832104c20083d90e251c361d584a18c0a1284386471398be31b43878c6f0a6e31841d587119c2a37b47c943d987320f6460743c58cfa181c04a800307890f66632870f17a600d41ec470f898e31ba1eccbd3039618ac30386250cfa032c04d800300fe0f1463785370ab90f1625284f507b211441ca43bf9e560efc20f8c6a877f319c03d820504061c246058043099a304c634809f1836131c0f5884309ca235c29c85f50be20efc2cb8c4d078a0f3448084751fe608945e84605819600d4302870a8e1b032c0428de90e1700d47be47099e56010c384870b083634da385cc2d0e132cbc2128c268e0f114c69543c59086004c03a8e0b00a61c1c15883c50b861c1424f470791963ee47e6881c8e0b148429c47039a1e326c0f68cd28ddb3cac26686ed09de100426a844489db03fc27682468e033d7c2c98f8e8df714141ca43bf877e0f3449b46f98496095450446f7990e309c1428d0087e71ac471f83f28deb0a3461646f38bb216ac19d832c8de331ac1428d56826704cc097802680ef1334377804300ed1bbe29290b08ddb22ac36f46eb8fca0f0c1e6897c8dd32eac1bc8d8c8dcf170c2e884d5165512461b784911f1d1b8e73683a08dc30f744954219843204cc75385b28dbf133427746dd85de1ac236dc05d00b2068236cc0e30a9a3d9a36bc15503411b566368c6507ee316a369c09303411b462bf830b03091b3e11d8ff88bab32741ce8c96887710ec2ea4237887608da2f2c43b0bc9160e21d8582828b))))) (q (q (q (ReplayFast.packedGroup 6 0x147605c851d1be52216694837b172d22065ca80c917c108ee0ec823a88d7076428c435b86b611aa319c4050c6521fe0af81570d4521f6008904490eb02e41dd4717804e02e438b48459a5221145cb45f7868e17da436c02f00e120be2258f588fbf1e044b1899504a61fba2b8c7df0fc216f43f7411f823e15c2225c6c908950dc641780bb017e0dc21b6c36d089d112e2258f25094e40e23a4cc8b199607c45cb42bb82ba0aea0d1cf5f03450f5e3a4874c84830f5c120423b8476146215fc2bf0f7511ae235884c90470964411446b90c611ac42c481f90c6207c2de88289047245412588f88feb09641258a1e806300c401d8b60815303d441140a3814602a401344bb85061e4c63f444b8d923c9425d87f50481111630c844a86db1134202836d08891f462a684268bc3119c3e840b9817217820b0c059077505660b081590341219e1468c5a90cb003c571454b9062214c18887cc896b3bb42af854b1e190ace25a82b290af371c261c4c31b4d1d363a6897e83f3170c0fc45cb928211ac49c41f98b9617440fc484b9b2e330c1408d58907f36546ab828119811f968198a0e8fb711dc47b42ff85fe38122f2c5e503421a0405c80268ec313f401d8e0e8e0b17c438246d381221b4a3abc011202d1d563aa875716f11d561bb837d16f50b061d387e5074106ce0d982c08e0b004c382472390ca14e2381c5491c3d1bb6453901b139507de0fb87a68d6b41446c241f795321fda087c10f0ec107be27d8564826b0ddc5db4067840e04d40338a2d0d4211340fb41358d6a019c33985f5062a081c0f781348d6b081c033879103df113435082b880cf1d54180885700ce394c1d3846303de081c43340678e461134350844f07ea1d5418087db10ae14d411280af03de081c35a884b08fa1c0c37684fd10ea20fc43680671c1d21d63f187ed05821f7a436c0cd1741219e48887e290cb37ec7ec4761817a2ed23aac2070e461bfc3b0884b0e061d545d083771746135c7028ba88eab0df43aa900d1acd1d56066837d0eaa35746b185970fdd21863f187bf06221fba282c50518851f6e10381ef129e0f343ed4067807a019c5ba48578bea37ec10381ef0dd5212e684837d1719210627e8e0e8dc30e9c3b983ff06fd191680c87f6857703cc0aa85e5004d0ae615c82ba8a8f11d42a3442d8aa2154c24f4369907e1e920fbc79110820b1433985f5062a04d474184cd0b021a6453041358caa1e4416285c71d2a0da40fb84d509de133415d86a1026a3e6c35886e10c8a10b41678980908338945d284ef09ae4292374c6e91b0d20fe442824f10fd0da6162836903ee0aea0ffc979049e25820fbc1ff03ed20ce056804a904703cc28c481d899a3cb2406c4fb03211f961c4848c8a1f143c0e5479b8f3635fa3d5cdd91a351e8643b807283ef343c5c981f719910d761dd80bd1ce101ce1ae81ef00e62dba3cfc6a9093d14b63a083a088f7003c6f342bd88f614b215dc2bb111a0af444042bb859e0aea3cec46f10b11e463c888d317491e463c882cb059a22923cdc91719810ae616582cd05711196096847108c91db63b68c548f2b0a146a0476d995a0a146a346438b261e52249c643196109962498264890312041d042ff8b3e1aa2097c12f05fd056e0b1815b03411c762e8871c81bf129c74640db81b6037a36acdc10eda1b523c5c22b0f1608ba3ccc76b06591e5e2a286f685730ae445f42bb85960aec4b44793851a1e4a3cacfe106591e4e1428cfc8f23254c167887c836306c4689478f9232222a39ec22b045e0c747af460f990230841428cfa8a03178c18a8f5e85db140417644558b8a3a2a1c9c45507d906c61c98c2c8237046c0d8860e858b0b1439e82c7059e25e23c5c20f0659068e1db83b51e0e06340cc81a28f131dac13b478792863c1a3c1cbf90282319a371c4b109521b8a261c3f71b7d11e626184788f031e04126825910311e06433824b144d130e261824d04b2205a261ca250496219223cc4791325091e26182468eff045c28c474b85e614ca370c3f50e951ade6468c090506328a29ec67d0a79124625984908a2b3d5c28a40159e4600522bec4a90af90d3e1a78548879312e41e441db86ae076a25dc357097506ae0d586b68b1f163c3704219816e0862365c3390d951b1619e86c48efb15bc3d5452b839214aa3bdc4031e951de64e1894d04aa1fea16ac28d18850b4616882d4842f04bc10b4777984a32141428cfe8eeb1dd46d2450b8026142a3baccad19ae027c67646e389721b8a3b9c3a1072a1dc623d83a68e37069438d42af855e42dc25a476f84561dac111476d87f215ac6d0476b84560bbc117445f889a117c7a14533a16e14ca3b4c8b920a50bf664a8d0703f62e7a10bc359042e0bf206fc0df03411d3e4b38991131e16f44b743eb84e20fac139426f98621d3a10bc21704de0bea3b3c4ad0881142e25e850a8127024c1114765895a10dc03147638a9217623b0c5f10b5e403473a4641912e3fda24dcf2509ae1a841b741f989361762010ca9d004107be0398c8116ea07d4639407380e607bc0fd81f9170918fe26e8640830f061c31f475f814214e2185c30b136d1d7635d8f3a8eb717342d7475997560dec6c6475786f632aa3aacc7517410b463aa89c905a222923aac2d31ffd1d4e43886991e85052e0a588708ea3) (q (ReplayFast.packedGroup 6 0x12cc00982f31e3a074c13b463381ea113a2f0c1770f81043e022810f0d0513062f087d8821f09ec0ae81550026029407a86db008a0aec20b81670252130420d8633082e09ec0ae81550026029407a86db02ce04a4260844d021e210a356c7270d59078666881e109ca07a2319c0670c663abc16f46cb88ea1e7224cc4991a7115ae0ca856a8d6b05a42d846279252096c3e4427b800a1b2c82386b5012e09ec561862700160a0458f46cb8c4e2bf43138b4f0d6a073c241809704f6189c54a84890c5619b402288c511560fd47998b40890707ac03d84828d6b3d1c0024627966600122fec6b51abd13767b08222899f106c03e4497892e1d444f544b59fe2132c2a184bc8123024447942f9825612d417c43b786e23c1a11ec3b5047a0eda239cbd516b207ec5ed443d81aa22021c8c39719790d4e075908e83f3025c11741619d8a3c1c0b041bd83f210f20c9c0a10029047626c80728207133c20c829a81d3135c20440e78832113a042c4f11d06019a005c085173a11cc3cf800a810b002c02080851a9a133404cc079118e3aac009804110fa21d2042c00b00820ddc7558d4e801704741fa800b173a3cac6a683911aae3d241bb8d4e801711cc0818ccd009a324c0f88c33032635440058d59073a2fa406480e6801730cc0c98d5106a6040c666804d192607c408e83f5007206f442d8be9019202140a180990c02180c00585fd01d221b20c9c103199a324c0f883990325047608e8d0483270e5c5f48d5b1ab203241df411d8206333464981ed023a0ccc6a6411d823a30cc3458c93173a064c6a88d5b09f60022073c353007206f4042870b0c02180c00585fd01cd064e0818ccd173a033464981ed07322fa46ad84c70c4e03ac7f9411d9926353c1bb8d4d18660dec5ce8077040a0a2c69f4115898e197c24441039a0a040c5f485d5022a2e72081c9050fca2c341bd8d4f00c23c9448382a30402047434c8ddf032613742d9815b1fca040c11286cb054a1c54278490786f6353c03084d906ea1f946498d3f1c1a20bc046822505163ed461949058baa2e723f2cd5b1a8a341464984c70fca35342ea839d173a356429b802f03f6165c70e47e58fca08046e947e58fca324c01e84c71a0a07ec0e5862909e21a7429a8e151aa20e6423941159ab6031c64981fb005e131c3618ff30c5618a409d85ff0c0e19b431b809b000e01c408a8d3f04022414118825f0a6a1bf208acc93005e0454619807d07ea198c3cf8d4c920b1a641bd8d4e8fcb01ec5ce479f903a106c6ab46a38bf20144006856b02ba1a8a37ac5f30be2095a1f5c6b11e860faa2d1cd1b0dea322a164c4cb082a168c06842978d421a6414b42c78fca0b2416388b48b47168c2ce86bb0f3d240e37f8e7490cf219c6c549019d0623ee03d80668a1f131c28748979a46225c69c48f98c82344a47ac0351e9a3fba479c8a1047a1762478cae51d662b22474c0411fd9239625584a71ee513860bb84e10f81155626585d90a92155246ccee710f118e60508fd50c711f0648283cd0f81234606f8408855b42dc1568545093d23362648d66919708ac46a8215065923160e7833304f5230e29783a6917f0b3c3ad48bb9a120ccc640475b9ac20ccc64d474d9a460ccc64545478b8a1d6a1ebc3d70e9911be2a388f7132226141ee846e8a8f151c23a8469130e0f744c5454791e623ec1ee8546915f3f5c30e48ab87ee2af2454d0ab20c121a6245817682c33d640b081e8904b0fd419941af8fee1fcc40181af0f4d0756412883d10d207543de42a59dce14c41524783891616c2359c5c30d651bee1de82de8a0f0c84117421b843e086c283900089c3138478b878289c331345f881431b2510c627083a082ff10c40bf842e8933126469d45878b0e1bec2d54175891605d2453c6511e7511de2638e4720fd11ce1be8d4c88e311dc23984711211115e22b839e8b5b16b472048a5838a0184013447793d611dc482489f9e6a2982449c795194516464818892828f051c2c84837828e227c0d6883688df11bc23a8988914725c44ac82530fc12276136849e8ac71fcc4018563113a1e9a44fc1470b22233241ac835106e119c41e489d8ffe3e5c40143e1803e0f843b3410b8c9a042a44dc281183d1e36050878d1ff522660eb8ee68b2306d42c8479398461e4c641489787ee34c2440c15701ed1f6e3fe87ff08ce20121ebc3d70fb62642416c24b141d203e02280fa842f007c10b82228d231a4440746858d0a34ca089c24f12ad024e11180930122044a342cbbf018e2fe22e5c82d110115f61438d668ad7065c342451b859e146a1abcf0305a9091e1ab8246825f15ac2e54023804604ba2b5c4630ad5140e1ab857c847b140c11e44ed839213b207fc4cb01fd1d9600687648443088410f443b867610ea396c5a50e5908de2fa82368d0b06243424021859200822e5c35f1b8115ae1af856a88cb24bc23285ca912727ac4f0846f120922364e5900313dd134616a8fa31ba50f061e084d088ab115443a40f581ea03cc013482d819a032c5ae46578e3e40d412990368a6702841218ffa847b08f48494117822e077c2e8853285ab0b54147c28f19520a2460742d59abe0b54650428f85160a1c62942799b2a09e466041838cae0f3c1478183105a0c0c3ec43f387e610aa445c54d01c6147212dc25b1219) (ReplayFast.packedGroup 6 0x1aea123c0050d7108f600286a8845b00143524227800a161210ec005096d085e0028694841b001434941f9800a17620d0c0050341031606283dd0cb507ce00280131c3e161421640d18caa0342096c46514de04b4536847514d5073e1fe8006835703c4003419d9f7e1c220cdc0050da6088a0c7c891048d049e093832c82df11ac00a415181d611d418981ab01960542093c0050be21d8a027c0050dbe004c27284cd033a013c20c841f0dfe3afc2a2855109c20834041c5f50105013e36f8419081a107c00983a3009e164c72d404f86ca0e8c04a8f8f0bc61d9c1b8804e822b049c2f040839bf6070202bc005099a379c3ae800f0a4e3fe2027cf070bc608f201ac5251e0e0d72001cc51180e00d40018c4909f617545b380091845000e0278c450732000a01acc111846013c622800318a2301c26381ed0a6e00d45b3802f039618a434e83991c2a312201ac04f188a000c6288537180e131c03c816f07520e741cc8c35189e312470a828f0d3638846f88f931895000e603804f188a31445e7800316ce01e403b83a9184608bc0f582030d2e41fc60886250c6237c404182e9031d000e6038c5100061b0c61140038c56181c6288e45182e301c26380351eaa312406480031f02189433e804f188a1334626837b188e135c736853b00ae0034597800680af013c6228f351e6e10cc625835507b611b41cb8c4e809f013c1be85d516cd013e1be8b671fae013c1bb8c46809f0df45b38c11184630d40f98c0709121894317804f18a2118403d84d70d42066c1198c17039e15d402b90130bc6045462441cf89ce195a0cdc71f1869015e6118c0706fa2d9c6288229045e235402b819b0a12312429b811483370d6424f82230b1a085a027cc1104623b9c0279007188d065e0338124831f305c2f18c4882eb149402d8946829f00d426388f081c30b3c07040058bae172429c8005029e066c2e984cd09d2135c2f4416f840a01da0a7c14f02de05d4208416f82de053c0e7833b067e2bcc5738f5f15ee05d4570821d15f62a8427a84c506760ce42418acb11ea11dc188830a82eb05d413d822e82eb07e416e416f82ea08b4104814f152a0cec0c78197067e0ce416e809702de089c3e08423046626644cd8303163905d61168209029e09ec1138afb04f62a5419d818f032e0cfc19c82331332266c58e8303060a1f040ba89a6845b053c10484bb04f608b40e78a9506760cfc24185410466266414a8ac3154e0b9c551429586760cfc54a823313320ce44cd84c5006e09ac14a8ad1060a23c22a0c1cf159609ac55044bb8412053c0e7818f032e08a416e809702de1f0414a842389762ad214aca9506760cfc19c82330106266c4cc8631060618942448ad0829f053c14a841105ba025c19d833f04563d7c16e80970741104619f83391ff6175c2e48538852b053c55a82951ef22bf214acaf1050a2b2a0a7c14f15f6073c0a78acb0992120c13d8aa1006e072c314869d06760cfc19c826b15ce3d7c57b88f51e5e37da135c4c9006e072c314869d0b323d8a0a7c27b0b9e0cec2e4833f067209ac14a84630b56053c195433d87ea23a214ac26b04f62abc0e7826b090609ec2d6829515ba0ade19983f51f590a562e7833b0bae17242e9833f06721bcc2d58ad902760cac47a822b1ebe2cea135cf7704f6073c54a833b067e108c2a0826b15b212243128631169a020c4918aee84d7073c2a08037090609ec19e833908220ccc56682df152a2b3c14a8acf039e0cec19e833f067209ac29a82b715b608ac7c48f5f15a910460e7833d06720fdc7a0841111722c422a0c54104f60b722ccc3cf1c25160e6228c4f18960fdc199453d86460b8a228c4510a79152e06480cd17c914a6428854b109220c42cc87b289c728444bd824b1079137e6d383fd1b8d12ee0a08af2894b15140e484cb033b160c2ab401b802e006a048c19d012111c613d86a2887f131470a43e180220f820a2c27b02890c6618c864a828f051c41b40b1808a02c419ac15d04f61b5a15dc04505750bfe2d282fe8037006c3b242e583d6208a148c2cb0669087e0e4888a83870c0425d405b89ae016a0c2c5710fd904fe088844c827b0acc16f412f888210fc26f837281371274276407f8f8211c44ee847513ad01c677384e31e0d001e003818518b5001e0978b6d099a001c27484d706f6317a003c12f16da001c1be8c5a800f04bc5b68c2d0e162f4c063802b18de14d45628ac1181e07ec38786c30c4a18ac314863d0bfe181c31b869d04c2097c118852918da15947b18ff30006026c28984a509ea307409e813f000e01fc0408223043e01c4172876b0016070c1488f0e8a5330b4637870b17a604bc5b68c0f0a520e5c630470b981e04bc5b68c2d03f61c3c01781cb0c521a7463785350e163854630470b830a0e6462d418586fa2db4097cc0f00f61c2c62d812f200e0ddc62f412f98de080c77383a90e16316c6168c15091218a434e862b0cf619b40f584c9007a14dc3318377022a384c289851118d6317c6308c1d09f23d242f1812f07362f4c11780cb06023fcc0c283d28e1701e403b81eb040608146078c2d1dce30546218c6f0e1e027c3858c1d1fde0b5413e8bd3001608941778f388e1718a434e8c2d181e131c29b809f1c2a144460e8c6109ea0e342f183990ede1a0e13e800a85e7))) (q (ReplayFast.packedGroup 6 0x3e600f84e710e61394009852f089e113420e8703015203e405781bb1172022e02281dd0222383404584ec81f31134009822f045603fc45c87991c1902a639786731e3e0c540c6849d0bf203e4054822a81f319e47db8e0d03c103d600f844f003e3d1c20b83a681ab043c044c75716ad007e09e801f09ce21cc101808901aa323c40187a707ea07ac45f40d58112139c1018873003e1d0402481cd0dbe323c3d388030ffe03e43f981dd02da0e3483a408989ce21cc00f822f045602243978315093a02a636783868113139c1018873003e022476290bb191e211a044c22b045e022406a80a9117242ea06ac0890e5e3c7c18a818b031a12742fc85bf03b61372054c0131d8a3c94030852501123d640548213041e15cc09340899c0e1b74706401f81ea17e40448ec501ea139c439820309ca007c06a813f8732298206aced3008a004c01381eb0a6a03540f4812f03c2063478f88b91afa2e9464d8653032104be11c8225025e083206ac0450026009c06a80d31da6075c0b685c30e3a37ec11282dd025f19cc0dd40d9977210fc5d8401f803e03d44dc4089808a139c43980890316063409f80d9011a023c0f0864d1c0e383410f849a81b30114009802701b204bc3b381f9119d04fe0228013002e018436f857a81130114273887309ca15ac022801305d204fc044808d011604440f0413f85d212b427680270342383406c8247017e04ba07ac15d02aa0ba400980a501ea04f6101881d0c3a235c00986df14c23b147928061027a0f54022876701b2009a09ec81d0406187453083a108463c942fa85f107120ec41d38463091a05640b58111045e22e4647856281ff055c0af80ff05d20cfc108813f03d103fe0ab815f05d218ca048cb330402139436f800503d6004c29a874305be17d47858539096a403422783f508320e7c211809101fe1ddc0618841066631e2055c6df0552019c27284cb1c9a00141d3839f0156089c47f40ab811e393436f8013093e150c15780ab02790abe19783290be2164c39142a98552113c00982af0be2154419242af8996113c20182af0aae14fc32e893286271a1c499427b84f639b2157c44f082a3cc41d342a99e623f5c265890082f7139418985d111ae05ec0028c8119f616a41408d0682f707ac00984cb11ae12f429284b519023444686854519f60aa442d817b1a12023c45583f71fb2114433242a99902131c68883a717b63fbc7a383670c56308472986070d190a86189855884b7096c48741ff83fe095441641f583f607d4600426d9cbe117a134c01f04d2088a105c2a10552081a0fcc573071604ba0e4c1f908da16942a281c90aa60aaa0fcc4cb09e6154c2d2859f051d070e00984bc8187340c6448285185500b601680c2833b00b4311418f805a18820a7c5a50b3e07e202bc61320820096460819d09160e9c0ce848b207e063c26986130142171401285950276070c1e08057089e338c6438d35029e2f7a0e1c5cd0ba207cc421419d8916134c01284cb0b9a17142e8819d03e60a3a0cec48b031e134c01284cb0b8a174400980a5033a0e7c1768fd9086a127a0cec4cb0535063e01284cb118d024604887391909024601e80391849011e3c981c31136300a012c7b1091600940238e4901223fec47c416d89da0aba0adc15f02ae0d7478a8338812302440098702808f122c0488047069e387a023c61309161e0c18f820b10861b24773819d099a2042012c025008e0c9c8204047874a009404880130ff20c143814025804a063c43440259c92114c3c1832702b612943c1831f096e1ac40ad816d1f7a114c0c78e49008e00942278d36808f1ac400980470732210c05e8717076a216c215836305be1134136836b0416127a25bc18f0dca056c3c1832708a63924252cffb017e0f020adc783064e114c0c780911c92056c16f829f0f1a1b92229c5f10122004c38185491f290e962458e76831f12943c1831f09161ec422980911c92063c1d28e5b1f7a004c100870304863fec457418f8916392425287b10f060c7c0488fbd0026080438184cd04160ebc0c78ffb1a6d12967a3848b08a60e9a241c0531de902de4698b96812312943c186131c92024437a82d11a2502463098e4905a23924309848308a60c7c0b58e770b5602447de807b0f2212dc7a38d131ee20e9436480b70b0d12de2d98f711a2502460b5815f1cb60244450820d002e39843c888df0749129672482e289131b9414e81b08907184c24186f51c921d7c12b44839c920b8c0d8445382ce1ad20e7cda709be073c633400189f6131c2b28511175e1a6c34f8453000111de265827b093d0c2e38c882e80bf017c00c804502aa057418541f1805e07c40e5446d8a8a3cea235c403089d11962388ef488c3101422441c7838e25d41258a0a882307ec0e5417388221562095c12b062e05ca211c8d70a71104645383138be20c4a1fecca107b7001c1b8c2850015001600284a483c300140f0435d800a21fa19fc0050da50b2600282c8837b00140de433b800a1552152c00505490ce600287288127001404942bb800a0aea0acc00502b10c4e002875c85ff001417f430b800a179206dc00501b5056e002815a85db00141764305800a15b2181c0050e590ba600286da85cf001434042dd800a1b3214ac0050d7d0a3e00286bc81170014045427b800a) (q (ReplayFast.packedGroup 6 0x31fc09b8c82815702a40298b7101562dda061c0c3026202a400084e703d602444128160818704c405480830542156446b87050392030a0b0cc9f181a09fc1448c91194e04de0e48930812302440544131966602a6000837d00a602a45c040cf8002014c041837d16fd02a605480008047402c1994001800200140118caf019e04c438640cf800a00046d54023800a00045998daa8003020c002805303d614d40d981370b5a05840118067089e10146588da917663364000802f032201340f88d9f094613f43128629058633c4317869d046206fc0678501208505860b08005026e16b4041805303d614d41cf83a702c60754314869d019e089472d82ef0929033e28980cf1b51058e00281371961058600281eb00a604dc2d6853502c2384c67841618d3e18b40ea8cb0826f020c00283a7036605842ac841d000a14d40f584e700a6058c09b81e112623234604800504fe024464b41e1898e0754314869d1c26144c60c859512620a1467241638106001402984e709ca07ac00985350e0a1dec2ac841d02c6131c0ea86290d3a144c28884f5093e15140f081f91a920a0c6c441f98b2e1e520f0c5830b2e315a0eac1cb02fa00bc5b4416392621ada09bc1b3026e05862f88422826f06cc46b88ff01571564273877b044a3edc0468083000a1394009849f1f6208dc197839f01563c240b1813703ae08e411081608367020c002805309ce13940f585351a4232145c784c7005e06cc6918191039613f43148ce10d3a144c2cb8d151f6e321426380130a6a18a434e81d50a1a1654498877683ab13d424f85450eed06ce00281af81060e9a0acc0130a6a165421684f50a1d04c6041806b03921c12067c5971b1502a622783f503d60cca041c005089e10540418cb10106113c20b800500a602a4058c02f0bd502a60418005089e10542d683ff082e0fd40f5853503961894314867d0d3a36ac0038da1019e1134219893506a9020e22783f503d60ccc227841500a6402200dcd9b06f62eca00bc37f089900162738017000a0e74209847b01610016041839902060014029801b1b95020e0418017836607540028053002e040c1cc801b978a34e429a8cc30aca13ec6dc40178dfe06cc0ea80051e8e014c27384e503d60e8c2e5801716fe2e545ae84c711ae108c7f981c10bea17c409d81311cbe0dbc4e88f25001a006400d80a8802f014c00281b307461bfc36f8f4709ce13940d78e5f06de274443c8f25001a005c00d8b2f02b106be37f81e111ae108c2f88131874607041c2822b1cda3e3c28481f9026210040d74131889e11741b2813102dd07e60e0876f0e8e23f20f0c37b1a4d077627d85651969076e2738013067617c47a541d5800a113c20c84131b9506ce209844e835f0f9c2234005889e00140d7841903aa06cc0668c8a83ab0e642a541b3883206bc00281b3019a34ea0d9c419035e00140f58535019a203469641af9e8e014c0f5853501ce06bc1cc8bc7000e2e045dd84c70cbe05f20d7c05301ce2d7c00280cb172d04f60b684be810706bc1d14005827a118c27384e50026001422784190e06020c0bc8423089e10647a381eb000e2f941df8c8a8107004c231844f08321c0c09e84e709ca05e42278365083204f42318f470746020c0d7c38d0161020e2fa85c50b82170c00984630e06139c27281af0106021c0b684bf02e208fa041c01700320554115816f010506be2e085c309ce139472f8879002e0566041822b0381001609e8005035e1064081815917c506be23184e709ca004c3818bff02f3118c009839908b205b425f80af0fb505b6365885d08d2218a010c0af100a1ff42339082800b118c7a384e709ca07ac0098535012e00140b687031a7605e400380cf0286027430086030af218d412f8261004208c41a0817702aa08ac18d8f5f1b7500863eb87d900421f4a0bcc3f9000d05b67a3841902b230ac0a183f90ab2015c3e6415991ae0a82002cf471972318c6e18419050a05e40028d52816302c409ec401089d02c66fd85f10bea014c27384e5027a02c4115815502b2080416f80130e86113c226843106ca11fc1c5889d004d05663208e5282ab200c3fb87ff0042201209ecdfb0be21d1a058cdfb0be217d42ed86ff0dbe3d1c02984e709ca02c47738899017e3c1c72183b9039a21cc21c8e6d072e153c13182091172394c09e817706020bbc0a381d51b0620d41a186590c9e099c4148021105504f617b81bb034102c627384e50dfe1b7c0418431089d020e2f18e6d0a121dbc2a740538dbe0aa4101820509ce004c7058053007e0ac4227844d062610141ef84bd070e22e471583fc80a7382c36f84e7089e113404180b10e620e842e2805304561b7c154820309ce139473685090d661dbc46c86e081633e443438fdc810737ec29c80790a421dca029c203040a1b9c15482051c16020c09e893300a6014405882d4827b081404182a905aa04be7a388c2824f010477a835d01ed020e1808083035e049c09781b3079a2712097c3cd13d1049e1e689ae81f30a2c00340f589ea383a054c22f045605bc46589210c863e3a011c01f004603d4045c10f089d008e00f8f4709ce21cc272801301f214bc227844d083a1c0c05480f507ea07ac05781bb0116029c45d88d7004603fe2fc81e8804702bc02281d90a3213b409780230bd9) (ReplayFast.packedGroup 6 0x1244392408d87461c9420390a306dd016e03c8c8f06ca1b7c0098535098e072c31586290c0e1a7470a851109ea127c04680c50746016c20381b2818b14d426381cb0c5218dc12f82310d3a384c3158607072e0314066868d1fe6306c0b6894b1ebd03365fe8bd9081a1c02062ccf506f612446d7408d97722dac5ad83970d1a2efa010c3650dbe14d41cc80d900f200841b78725098e016c70a84fb0d3e0644316817d16d5008603c839d07320d9436f86ff002614d40d980c5081a0f7c24f850b09ea02342bd887901da008407a80cd178103d60c881530dba09e2076cdc503222efa010c0210279036600980ec80670584029809f06ca1b7c46b8001002600cc1cc80d901db37cc0ba83e101710366000809f00660e7465e8161084617c402984e709ca01e45be80cd198210340bc40338002027c02984e709ca00cc0e08079045603647368491137903661d1841f198100ce0008c0b17ae00cc0b089a9197e027c21185f10dfe014c46b84e709ca004c1d482bd0ce232dc1cb838b071a03d424f81710b7e0edc75c804f1981027e0b084230bea014c1fa84e709ca000429a81eb013e1dc41d083a708c601fc06c89a917ae32b46058351006e19bc33388410c1218ec33b8c7b107209847c783a907a603764238e3481b30fd4009853506662fd42ae84f5093e0f243b6409f82c2108c2f8805309ce00040f583f50a6a027c1cd8428813f04c40ac809f1fae3154145875a813f0564656407f997e0ccc6d2405382c2235c27384e5000214d40f586df00a6027c14d807f1be605d40d780bd03b624cc2d690290b7641b40e586290d3a036470a837d1b3901fe0f5800109ca058446b86df084617c4029809f09ce0a6c03f80dd07360e241ad80ec81bb03743fd407f89ce027c14d805302c2108c2f886df11ae139400081eb00fe03741e689d681bb02bc05680dd07360e240968da3066632f203fc4e7013e0a6c0298161084617c436f88d709ca0004080807f015a03741cd8389025a03b206ec0131be60e7c0ba81af07d202e203fc101013e014c0b084230bea17c403f80dc8203027c0298161084617d42f886ff015e145c24b80dd81da0e6c1dc80dc81db139c04f829b02c21b7c46b800118ce368c0e783fb03b636f204fc05302c2108c2fa85f109ce000404f8c8f06ce382c10183a1074e3b9c1c4838b091a3ae406ec3cd2105027e0b084230bea17c404f87b310a2214c06e8830813f014c0b084230bea17c446b84e7000203b41d08df306ce027a076c14703d60e341c4838b06b603b4080836704060e9c773848d1d720a64841864511522012076c06501d904065ad8b7d17822efc2638689091903b61ad837d02c607246e28bf918ce131c0048ff309f203b40a087b702021ef20e4c397091a16ec5fa813b0755058e1c88cac813f00040b088d70dbe014c04f81c916aa0ea427384e50a6a07ac0cc867f0882076c0ea84f502c607745eb8cbf0ce232da0eec19117f612846da41d5a13e1bc20e4c3bb0332110a04fc05302c2108c2f884e709ca00040ba838d07120e2c1ad83b7013e29841cb8fde813f0dd4762800d0032379c1f683a7205216ec2dc814d091a027c3a28fc1212e3ae410d405382c2072436f88d700a6076c1f780010de1014e0ee816103d6000446b84e503920dbc03c89bd0e4a131c29a81d516aa072c314869d1c2a016c1cb84e71bce003c28884f5072a108c2fa85f10dfe190c02941dd89ca07241b7800114c213940e4836f03aa05841d383a1084617d42f884e7000207ac705887d1fae080c1c9836f20a61b7c29a87210f0a22e439f80cb0aba13d41d982ad029a14a20eac161084617d42738001053621bc7058fd7040600fc15887688393058421185f50dbe235c27384e50002004c0f590a303b6072414d81d5093e070405780a7015a06ec2bd83f105ce0e3c22b41c98dbe428c0e481d58a9a1bc20e4c0130a6a127c27a81c104561b8c73680791bce058c006837b06e636b40ee87248367004c8518767071a06be85184410332233a0bdc1bb027304e40d0416396b62df42ae8bc082c3000469b8535000234d40f584e509ce05840b18c8717be004c2ae84f50f2e127a0b1c29b073a1bfc36f81f31a6e24c437b41618002309c69a8d1f190e1324000853503d605f4199862907ea34dc34e8f7f0ab105661998cb7197e198460541318b6e0ccc6ce8da503de2ec207ac9a9027a32f2067c0130a6a0ccc5fa8da50aba13d423b8da680b705d402d80791b5a0dec5dc40c38ab216b409d80c31b4e2ff46e48cc104d623d467c85e31b6d030e117822b063605ac49140ab80261c5a054c32d0ed60cba041c0830123000400f8207115e3afc69b40838002139c1028c871a1e09f41438d371a0204dc68b40538002001611784e0800300140d78091000202ac01e80c3015213940f580830516014c0ac817a80a702ac041828b050a02a4000805309ce24c41be8b98810702ac054800103d6020c412855881070004055803d018604c4054808309ca07ac38281c9019e235c0ac82a0819f308413e8c1e8157030c09880a90002014c27384e5002614d4018809102c2235c15083f501ea02a427381310122058446b82a107ea014c00080310186131429a88ff019e0d8442086690d3a144c2cb837d015503d607a842c82c33204601827f0512)))) (q (q (ReplayFast.packedGroup 6 0x3cac002841b02ee3cc42d88389045e16446cb400582060e5c04c800482630aa4278412d87ca0912080c203020104ae2108f2c8133133402480988213132c410410387863f72080c01f1cf503de09d8e8e80ef03dc5d281011ac201dc03c81eb0002343c64d80c107320e5c6be8bed1af6131c0658ff31afe050c75f802a82030d7c71280f520a503de712837b1ad603d626b808081e7027c73840c58146027604e801910ee07ac26c819f018a03be2668080818b03145ba8333174103161be8d66813b0fd483780a307ea00ac0088de70139028e26c8090813b192407183fc80bb136404040218042017415384d90316066406d82750956031202ec09d00ba008204ec2a30042080c5d483fd01a613646bf88df0872359c1bc8d7080bb136426580c480430a8c01084d900ba079c1538feb07f9008604e8021054603cc650409d80420a8c04e80f71941027626c805d03ce0a9c73882a307fa05cc29388a68043027426c805d03ce0a9c08482a3038a01ec07a80f70056183c1428071173207ec07780a3004103be03d8b9917ce031c3f380ef0f4903de03e80570ab103d626c807b013a01740f382a702120a8c0cc818b1ba6344c1fe8ba91c460a5403e81fb009204ec46682eb1fe62fba04ec4d900ba079c15381091ce20a8c1fa8feb1a260ff4038809d1ace106c2668049013e42c43bf409d813a132401e84d91cf201740f382a70212044415180f31ba6344c7118ba9082218ac1bc866d1d8a3f3c5f540f380ba39c415184d9083a132c04f84ea813b136402e81e702120a8c407807d1cf204ec55e83330cde11cc3048e53013903c60ab815f034100c601e8030807700ec01c901c81db12c4254808081bb08f404040d98c2e001a067c0191cc5033614680068193125c25789d6818b000427440ab8026010c43e80aa81873c1c0d140b98732133436380b88183133474c8e5509d102e637783b480eb0f0c03a40ab899a01dc03c800101722322054c03f045d027e000807b1c4e17d41628ba5013e0df46b0409f9c4e00042fa82c500f61b1c85d409789963afc042402b80562f3404f8c37000e040c61e408189d20004277402b80562d946208097013e30dc03b8079180a30840f580010752131c06586970a6e41fc7f98801094218ac09d8c3b0cf60e5c1c4873d07a61c9c61f402b980a00ac2638c40805730840fd80c9005610441bd86050c5618a4303867b0c6e1a7462085371c2e3e04288851304c2020427b81a90622417419883ad07a5027e04f837d16c9027e1af866b013d029e26b8090813f30dc1bb8c3d1872135c7a48091180a166c199409188120004702408d837204aa041c2650d82212a038c4f100e217d43af40719ee2095c03886ff0dbe004c05084ef0382195403d84cd1e0e1e1c7718ee70d9202fc1dc83b700c2020c04682d105c641ba046c39b090e023470383e10816012c055408d8222105c0dd804b0d8a04cc21d40839ee2070405f86c91dce3c1c03884ef099a132c1d38515010605fc3bc408387ea1b5422481ce80e301c40e0407f80fe03e45d4407f96ea3f6c5b0405b83ea2d840f68b628037006c1be813480a7000415a872f0589013e00084cd11f500de0e383c50fd100ce1f786a11c55009674a84cb0be20aaa010c35310d603c4443401f80f6000602980330002008400f84e503d6013c012864100b6081445788d700fe0fd404185f1006d020e647815480ff000401080530066013c012801f0c82016c45788d7040a07ac03e82a100ae030c46c884e80b707ac103833d0eb50096019822b009e008427384e50106235c02d80250be201f424e8dfb0ad2121413d858680b70084019822f009e016c02fc16b074d016e0108033045e013c0298001003e17e40548ef5040e0b7c438889e809f014c019802100262074210842500921c0c04188d7009e08bc115805b02de083c079832c80b700cc027822b0026008440e8421084a1c0c2738049081e014c272805b0376159c2fc8fa3042e127c06086b31bf5016e019804f045e008411584e706363d7c296404f8042000440e80130842109438180490066014c0aa804f0b86323c43e8fd71dea1a5c3cd815b01ed00de29a807f0262033c656901f17ae00dc42088d90bc631ea019c03300a717d4027c0210846020a019c033015e0084027887d1371013e01980af014e00840228001003e004c10386df05be3e8c15940338042139400081eb028a024446b8033103a013c0448169073d013e0228013011e04fc769805f0cfe057410e83748067004c29a83f5006604c4047813f05763b4a019c04507321b7c06c81c080430584029809f06ca108c2fa85f111ae139c2728001002607ac019802100b6013c647887d0d1621d2027c033011a131c000816103d6139427388d700a6108c2f885f5013e008436f836500b603641cb800506020ea429a804f18ce05f431586290cf618dc1e980dd04c1013e019808d098e139c272801302c207ac00088d700a6108c2f8809f0bea008402d86df06ca03641c5849f071a0e5c37f82bd027a05b40b88ff30b7e0edc75c804f17f9023627384e5002605840f5800111ae014c21185f1013e00cc2fa802100b61b7c1b280d90716127c1c683970dfe0af45fd8dc5019604f40b885bf1b920edc75c804e80b71b7c03c8b5500b60704115808d1cda) (q (ReplayFast.packedGroup 6 0x4de1fa8abc8263035c45241198b8a173406e40c18182210a08ac05300ed00b60758307005903a6134878881bf0c5c17c405d899a0172068c78b065d02f600784ec816f132c09b40b380f61a640cb409b814a26e204bc097013500d60d88679006902b609b88bd126102a604a88d10b8e0c0c265808109b203b426d801700ee208446a80a90e9622e204ec01700ed025604e80950996020406f80ad013a009482040ad90e63b9c04084d309ae03b411788d5022a08a405683bb0b8217cc1118195017a0b7c29582fa812b0254421409d816e132c00082e3068e052c0814047801e085a00bc09109aa11ac023800101d2132c8568017108500ee01d8c08808f039c0238013012203b4278865509a60b2406f84d309aa074c1d38ea91ec90216476824b0f91011e04e8131099613c404280d105fe011a04ec131099610642788085012b04a4012406180c2039c03b4061974204241af8140809f1364077815300c23c941dc844b009e08941cd85b0809f013c03081d702a6112c79283b9012a14c410085c704060714059804b013a0052059c04f0402054c0308f25077214c42258095017e171c0e28613001e00540dd820c80c3054c762804f040200747ac8061063a3834358856f0b8e00741d78f9b036202cc18286d5085e177a030c2011d8a3d6470680611e4a08bc11480ed1eca14ac08c82d482a7013c101801a813b22e404e404f89e20076460804f0002136404881531d5219540f18e71021a006400e8a7304ee0b8c39b4153800201c402785f11d06133429c800103ca18fa027c8c1009e17342f8902301b9013e00086551182148c0e18091099a240c027807b0c3a14f4038404f9182000432a804f0385053e231831881eb133407a414782ce1cd2067c22b0a6502661cc83b4811b06e4046808b1cb901e64c683cd0fd5018e313825b11c5016e21b80cf1e6d011e1148046804b011c114822f028e03b47b286ff004a02940078078804b009400086551d2a051c03184d70d3201ec04085a305c617d46fd86eb00b609441468dea80c7009400086551d2a018c43988e504c9018e023822f028e0004031893f05c6026429c4063808e08a4117814701da3d9400080ad027a17d41a6807b05c2062c0c680630a55009600086550049045611781150451009600980251205045607680dd10e616247738f64808f054c0008071022a053c0238f4701aa230a08ac00100e2240c0738114829f00040a741539fae000403888d31725053e75782e2828f160409ec00105c5045608a81470be216bc04885890002132c43980ed0a8e0b8c2f8805711b60d341708f65031608a43ab813c828f17c4265814e822b132c0a385f1022a053e2ce80dc822b053c1178115166622ba0a7c5f10996052e2cf80dc828f3a5400086548287294c1e683cf11c1049e43e8126826703c42fc41298122037c26a84d3029d045e353819c814b022c057813281170b8c0b3808b06b2045c05282ba822f059c0ae8169011604a41ac804508aa059c75788428117022c0228ebd02ce015c2ac883e811702bc0454047808e01ac2d140278452059c1154015804e076400a40b786062342058c071016d00360068116805f00bc208403d807a02c209ec4a705e504e623783d682431be4348400b800e002c13f83fc813704f41e786ac812f004c4218389012e0d8c1cf409787120f941f1851d06ca0e7a02fc98f079a1fb2020c5f9001e026a014c32b00ae0ca2007c0490042011401480970082004400781eb040200041d7878900be11141fa874c80bf0114117800f03d601040248021012e411c283848f0e99003e01480ed008a08bc007805f05c5025e0148021009222ba020c103008a08bc01480570242167c2d2807d05c6154c000828e805304e40208097040e0114008800f0ed609c43c481d7005104e60208097040e13640108091006903ce0798066812f011401080410022025c32a8789006904660228011001e1e243b5876f0ca2226477640359a261a0c645402989721dba010c041008a00a401081350092003c006822f04560e9c371904702d600d416c805f868e0ef471384f0806b08ac11780350ed6083c02f889f040221c202fc14b113d00d637183a7065a088c24085a10b4e0a92014c029026a011400880350caa1e2201ac02909e2008470680490082019c7628029008a003c44a80350ee6050a014c0410042081c0eb84d9026a0124022800f012203b43b78e0d1d8a04fc2268683203d00860228049004204d408c820100be003c16f8507005201f202fc0ed026a0084022800f0df500a62818ee70ee5008600680410232081c26c81e9026a0114115820f0002017c1178021065a0d0402480910b5a08c40f58029074e210c1608417205216ec29b825c8043046409a80450242008208cc13500820114006811905c21e8411783150b8e0ae4729818482330b6c0068049008213c443b806680bf0124022805f026a011411740218042015c03e402180ae0034020820709b207a409a8049008a004400788b901220084186822b0472120409c811902f504e602b81bb1d8604e20a1c07d10ca0eca0a0c06709b202445d4413f889a01da09ac07102670004820410381be024204cc5c5123d01e62b58fa305f501d62bf861b0ab5010e2448cca800b01e40028043073201d2002c103072e) (ReplayFast.packedGroup 6 0x1a603380f506be017c03b801706f635c2012c0250bea37ec00f809500021bac2c0802d0e91009600082e105c61a84162813e803b000432a801d1d2a00d4000822f004a01c43d5403b9bf63c9201ac00100f601bc01a800105c200d4000806d05c600d4034803b012a00042c0802d091101b601a8001012a01b409e85f51bf61d24375406980d2160400082e3006901a60348001006a1a640168095110901be012803480d3000403481870dd501b6000802d0d5e01c2034c00101723b9c016861c806b01b4034806709b2024401a406d800200b403680010b020b12036c069000200b42938fe500da16d4038802d08960894107800c80d301a40008363010202e408e86ea80d3216c034844f0c3901b600b809e80d30004016844f013d00360068dd280c3057416f405f80be02746b3405f8156018202ac0a516ad014e00780fa806f235405e400d85aa0d5c010800d09d900b601b802d004a13c201bc02d00aa014c125825300f219cc1e6803680a700b4038805300be01bc1a0867311ba01b4034406f80a6017c01681250fc600740b6806f002e27b2037c125003a014c016807300de218403a80f50eb101d601680b30dd101ce00f812480df0454092405380aa0924039867500a6007441e405380e619d402a824900ea007c02987af022a005c0378ba880eb01cc01b807300aa09243d78085136220ea039c02d0ce613c2036c91d0f7e26c43c740698fde171c3f14055805a01d4034806d102e0234339880b05a619cc405801d10320c3c17e8c9500aa07b4667406d80ea01b4034802d004a007c039406d80d201d40168055010e07fc046806d059a01860308ba8811b00b40128068810f0094339406980ea01a43fa881280d300b403d808700ea0964459806902aa11e416b85e7024a02343c0805705ca03ac183811b029e2802046c02d00f6021c03a8259116601a40aa847905ae06d4092807113620c241728a0111ba023423189a4810f0f2c40a407592ba0f343ee402d80e200b4069807508b6015c18d80870492092c2718827107616f440d808f005a021c12480d300e201d422d824b10760b34171813e810f01c403a831b00ae034c22d802d010e034c038807508b600b418d803700ae202c40c8809102e06dc2de8121100e023e30f8296810f0b8c163825503fe138c4fe80870bba16f403481ad13e6380c14b812080eb034c00e802d00ea092c04783cd1225023e01680750496023c51488b502a22882047c075034e00b4125830100e2023c18a80b5116e281407581230522183430a80cb029102d601682cd217a02d41258611052222c2047c02d00ea0b3404780b58d5615da047c6110496095414888ac80eb038403a8817011e038c40c408f803a034a03ac0d300ea023c00e87bc811f034c016807501c20b2c075807b00de023c0158077099e0502047c2e3003a0d1c6fd868e80eb00b403a87bb0596165415f4075805a038416685dd00ea023c4d880eb034a3dbc42a408f805a0b341248071010e177418a87ad0f6a158482a857f066e193c0c782351d4901d601682cd01c201d485e87b680eb038403889b100ea0c5401b407581c2034c0388595065a0694075871b13621774180881f1052216414b877d022201d405a834508c621341ee858f011d0386069802d060201c43e187d7066e0924042801d0bea0c543d187d90f8e16f42bf87c50fa63bc428d87cd08c613046fd87cb0a3e03843e782970efa04441ee858f068a023e3a9812d0336023c1cc822a81c317742b0811701c1034e0168071024a0c8419187df01a6039c3e1824d0fa9039e23c80e3049a1ee44d8885e81c71ea44d8881281a711e412c824b05ca22cc4d887f4805b01c401680e3024a01e419080d281c700b403880e3020a015c18d80e6820b23ac476824f0f7d039e02f80e302da0b1417181390b7a04fc14b8965022615c2071c02d00e217d422d88f70f7e37ec1e388ee805b017c180807101c6039c09d801d062a058401681050bba22243a782cf01d63dbc14b8984820b017c0b085e7136211d43d28163110500b602f888f0fde1cec4b983d1005a25ac0828297130d04ee07380e30276017c038803700f60da416289b101d601dc0b6802b099e37f4027806681cf039c171416d92f6258c12787ee827325b44ac824f0fc1039e071801d01ce1fbc1e6899081cf01c418a805f01ce220c4d8896e81cf017c2ee81610602039c07587a50272058e0658380827311d444440e780be1774071816100e20c5400e82e1056a04ec180807508c611d44448f6f130a04e43be8753011e039c020800682c306940d387a481c701c40928323062a1f7c45186d11239034e47582530f7d022e36c80e30481021e3d7824b11590116052804080773d1c461803b0002022c03e8045007600040458de501aa03b47a3841701a60e1c2e68525070a0e7c1ca85f9010d034e09e803a807b0df46c5403b9e8e113c20b83a7089e000403d8f4700ce1364022810f015e26e47d185f901a61cdc0f34031806200f401d4015850230ba009c0130029057600982b282b7004c0de40878026021a0acc0130959016e1ff805a806b00d43d54155975a005c5d541538516000a044c0a50111023e226844f073e0e9c2c0808f02a610dc00b87530cf210ba0a9c5f5089a15bc1768f871bf60e520a5c2750015))) (q (ReplayFast.packedGroup 6 0x1eaa004c03d000a002400a82d50f5600842684015899602b2004c0050006005410384d903d600242a2871304163c5400c803700da01f41fa88bb050e0ccc68a4019806601da004c00503d60b5400487ab01ae0604010862b01fa19b409b4015802e0072004c57d1b1500160048005002a3bb417780888013001400a8eed05de006400480df05bd0066002801505e2157c00186550672057c00280150abe12cc00180ff040d005601e8005001a000c004805702d600541c1889903ae081c14f801f01e23e3405d863904850056002800902d6003400a809505b2006400fc095001a035c01287d100a50056002800902be05ac0b3815700ae000c105800d01ae081c78a82a7002a007c18b8f9d0d623bdc213885701921a143fd401f800a003405b801980da34da00ac0bd067e009a004c005008200ea002c0b70076011400c8005062a00f4038804a800b006401a8003000a20cc11280af00120ccc1fa801b0116112c04b4009800600c400c85ad039618943178035002a01a466c804d05be0a4c0e881bf0466128c0048cee8033249c001837d00fd001600c801f000a00f40f5802905b238ac0114029803e001400c8035007a07ac10080830dba008e0a683328033001401a803d00e2008c03880ed00d200f404182ef005209cc13b808d11320064136401f800a348c2d68015005e189431781fb007a01a4076807119b2013400f802385b209cc18a8134803f020c177802904e60a4c046823103a100560018bb2800b005402285ad000600c40e5862b0cda000c0028abc802b0054011860b003d008e0018bb0802b000c03f80f9036207ec00a8d66800b00141d3401580060ccc2da85050b36153402d400587ea0e842f7837d0c8d000e00184650071000e00a80590056008c00180051e6230c2011c01500b219ac011826e80b3016402e8dd5012a120c265810100dd017602c8095002a00cc04e4059805600e443d814480730054023402b802a3f5c16a4015815604a40938fd7007a16b433580f9005605f4315866d0072080c335806501f20054412805e80670a1c0a9401580ca002c07c80670066017c2cd86628007000c146889280070054001404980b201241e7881280b301641e6806280a3025441f4049879a0f2c031404583d600f200ec79b001a0b52008c2651c56027a007c077001a00aa000c03b0156003c04a8000801f03b40388045003a003c26680490de209dc13986b10022379c215839d090a121c11780d10119012607a801d001e1bc400e800f02161dac42d839d07320fca022c01d001e023c04a803d00e20b643788273062a09e200ec0ab00e600ec0438017001e1334055822b045e03d4022807501ba0bd400e404581ea00ec043822f0456005c00780ab063a007647e80c307d61132007c05d0076023c03880251e8e133427f80f501da056c07784d5023204ac0248051045e08ac022843d001e0e140ae400f85be0d1400e800f0125014604c801c808b08bc1158315042a0182012cf9b008a1daa006c00d026a0092006c00d1dea049c238822e804b14bc0288f47002e0094052889708c202a2028c0171fae01ec10184831dea1b9c0288d131dc20d7419a8e57093208bc02b86ec8153005c7a38844814b344c5cb8c8b03fa1d32033c0671b09027e24980cd1ce5025e7eb8732801f003c29880bf1dce083417485188123005c39040878732021a047c0ab00e71334039408d81d208aa044c6c9003900060008108810f00040604085800202a2041c001019d01e600080d880eb00042fb407380022082038c001075d01be00083d880db00047fd406980021bf2031c001102901660008a1e80970b6413940138432004a023c22f0075010e2d187ab004a34da01dc001208100d601a8d23036200f4102837d172d00d60558b9706f603d4694401f8002050a00ec0011085006e00080630356177a006c01f1e8e00d4006801d074d003600b8f47007a00d400682250076006c26b816700420e7c1c2867f0086011c1a281ba8087081c098830a8077411c006c5fb006a08a446a8f47002e00ec0768043041e003400b8035089e16c40254043889e16c446a822900423d94021804b814a011400080970105010e22784050b2611340ac834906960e7c0c485c30b820e541b684ed05f500ee01d803d800213c201dc035015e000400b85b10076047c01a802108fa00f437e84d0807b000408380e5040e0ad402287f10bba3dbc30c88e68077005c01a82291e8e083c01d8207014a00042d88183007a055201dc229004208ec11c820d015e06ea01ac001002e01c4810812f021e051c04480d5040e015c0b48e57111a3fec2fe81d7079e07da012cfd7003f005c5cb8f4706fa348a00ed047045d0006000801f003a195426c8091004a0b840f390310e220064099814a804b000400f84d9012201ec058801f0086077c293800109b2024402e865500f6007401a822b009e083c11c803b001e3e6c3bf822d041a00941a2870701e500ee021801f000200d41158239041e077c29384d90122017403d801d00961dfc01d80f30016113406d858b074e3c2c0b2403b8002007c26c809100ba01ec14e82e30e5617d401d40438002007c26c8091039a00740168e7103c6043402c81330085019e07c8cc4804b00d4068401f804a007c000806700d203bc29183870589) (q (ReplayFast.packedGroup 4 0xdf449340058362019c29b82d5001601c4000801f044a006418a86b1000e001400480170ec1006600085d505aa01c400f8225007e006405781b100ce14dc00d401990fa006200dc01b000e001400483f50ec1007e005887d0f11000e0018090803708c400d40198482012200bc0030925005600190288027000c6f5401180061d52007c003198100260018c7c800b32c4001c03d0006002410380a3000a1a0c1b8800e80130014004809504ca003402840098012003404a801100062f0a008c37d0022002404a8001040200346918fb70ee90046004800d012a000c5e181eb00020024006809500220adc6d34011801207ac000800d012a34dc01085ad1b4e2ff46e38333018e130c1fa80f71fe50026002809507b500160008013012a00f40098009046200140f582010022035c00a80430042064a00ac0d7013608ba008c5ad000600c406681cb02aa18943178cd5009a074413c829300220052009c03d000a0024001820703b2075c0098dd520ca00cc062401385aa1eac1ab80d7006e008405080128013005c0168009000a02540214017802e0fd400480050032035c02a8046803302541fa803500220b6403c40178012005c06b80050136011a00bc1eb0012001400a809504f1005600b833310cd0026004800500ae395c772806d00d6) (ReplayFast.packedGroup 2 0x7600f40428001000600340028fd70029001600e8007009e0012003c007000600340388103003a009441f4007800604a4006800e800b000c09382068007000400280a7000500160008005040a004426b801301010016000800500fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23112 : (runProg 6 (evenMask 217) (s23112,get4 s23112 0) p23112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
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
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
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
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h36 h40 h44 h58 h72 h76 h82 h88 h90 h100 h102 h112 h116 h118 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23112 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4796 u22 22) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u116 Z1005 116),Z5451,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2164,(R Z7037 u82 82),Z2164,Z2164⟩,Z3372⟩,⟨⟨(R u1 Z195 1),(R Z4924 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1293 26),(R (R Z5869 u112 112) u124 124),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u102 Z2382 102),(R (R Z7203 u82 82) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3701⟩,⟨⟨Z512,(R Z5081 u22 22),Z512,Z512⟩,⟨Z1500,Z6402,Z1500,Z1500⟩,⟨(R u113 Z2738 113),(R (R Z7496 u44 44) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,(R Z4092 u76 76)⟩,⟨⟨(R u15 Z731 15),(R Z5296 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1893 u38 38),(R (R Z6763 u58 58) u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3140 63),(R Z7683 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4640⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4835 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1074,(R (R Z5504 u112 112) u124 124),Z1074,Z1074⟩,⟨Z2180,(R Z7083 u88 88),Z2180,Z2180⟩,Z3463⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R Z4948 u22 22) u76 76) u112 112),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1371,(R Z6046 u88 88),Z1371,Z1371⟩,⟨(R u49 Z2510 49),(R (R Z7237 u58 58) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3823⟩,⟨⟨Z618,Z5135,Z618,Z618⟩,⟨Z1540,Z6534,Z1540,Z1540⟩,⟨(R u127 Z2834 127),(R Z7527 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R Z4184 u124 124)⟩,⟨⟨(R u79 Z757 79),(R (R Z5323 u22 22) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6819,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨Z3213,(R Z7758 u58 58),Z3213,Z3213⟩,(R Z4732 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4879 u72 72) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1176 u88 88),(R Z5705 u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2238,(R Z7116 u118 118),Z2238,Z2238⟩,Z3564⟩,⟨⟨(R Z349 u72 72),(R Z4991 u76 76),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1401,(R Z6165 u58 58),Z1401,Z1401⟩,⟨(R u113 Z2539 113),(R (R (R Z7286 u44 44) u58 58) u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3881⟩,⟨⟨Z688,(R Z5189 u112 112),Z688,Z688⟩,⟨Z1606,(R Z6670 u58 58),Z1606,Z1606⟩,⟨(R u113 Z2943 113),Z7578,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4292 u22 22)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5365 u22 22),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R u36 Z2036 36) 40),(R (R Z6876 u44 44) u118 118),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u127 Z3248 127),(R Z7839 u58 58),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4752 u22 22) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4899 u72 72) u112 112) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1208 u22 22),(R Z5832 u112 112),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2347,(R Z7151 u58 58),Z2347,Z2347⟩,Z3619⟩,⟨⟨(R u65 Z450 65),(R (R Z5051 u76 76) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z6242,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2635 113),(R Z7401 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,(R Z4026 u72 72)⟩,⟨⟨Z710,(R Z5220 u124 124),Z710,Z710⟩,⟨(R Z1737 u38 38),(R Z6731 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z3024 63),(R Z7647 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4456 u112 112)⟩,⟨⟨Z964,(R (R Z5408 u22 22) u112 112),Z964,Z964⟩,⟨Z2113,(R Z6955 u88 88),Z2113,Z2113⟩,(R u63 Z3267 63),(R Z4772 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4801 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,Z5458,Z1023,Z1023⟩,⟨Z2168,(R Z7043 u82 82),Z2168,Z2168⟩,Z3380⟩,⟨⟨(R u65 Z221 65),(R (R Z4933 u76 76) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1300 26),(R Z5962 u82 82),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2393,(R (R (R Z7213 u82 82) u88 88) u118 118),Z2393,Z2393⟩,Z3745⟩,⟨⟨(R u79 Z550 79),(R Z5087 u22 22),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1507 26),(R Z6431 u44 44),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2745 113),(R Z7502 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R (R Z4106 u76 76) u112 112)⟩,⟨⟨(R u79 Z742 79),(R Z5303 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1899 102),Z6781,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z3154 127),Z7693,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4676⟩⟩,⟨⟨⟨Z35,(R (R Z4845 u72 72) u112 112),Z35,Z35⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z5508 u124 124),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2184,(R Z7091 u88 88),Z2184,Z2184⟩,Z3491⟩,⟨⟨Z290,(R Z4953 u76 76),Z290,Z290⟩,⟨Z1382,Z6062,Z1382,Z1382⟩,⟨(R u113 Z2526 113),(R (R Z7247 u58 58) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3861⟩,⟨⟨(R u79 Z645 79),Z5145,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1547 u90 90),(R Z6562 u118 118),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u127 Z2846 127),(R (R Z7538 u58 58) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z4208⟩,⟨⟨(R u15 Z761 15),(R Z5341 u22 22),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,(R Z6828 u58 58),Z1977,Z1977⟩,⟨Z3222,(R Z7765 u58 58),Z3222,Z3222⟩,(R (R Z4736 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4883 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1187,(R Z5730 u124 124),Z1187,Z1187⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z7120,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3575⟩,⟨⟨(R u40 Z366 40),(R Z5005 u76 76),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u26 Z1407 26),(R Z6174 u82 82),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2551 49),(R (R Z7315 u44 44) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3886⟩,⟨⟨Z692,(R Z5197 u22 22),Z692,Z692⟩,⟨(R Z1653 u88 88),(R (R Z6686 u44 44) u58 58),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2955 113),Z7593,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4304 u22 22)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5371 u22 22) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z2040 40),(R Z6884 u82 82),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3252 127),(R (R (R Z7848 u44 44) u58 58) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4757 u72 72)⟩⟩,⟨⟨⟨Z158,(R (R Z4903 u72 72) u124 124),Z158,Z158⟩,⟨Z1273,(R Z5839 u112 112),Z1273,Z1273⟩,⟨Z2352,(R (R Z7165 u44 44) u118 118),Z2352,Z2352⟩,Z3635⟩,⟨⟨Z463,(R Z5055 u76 76),Z463,Z463⟩,⟨Z1469,Z6310,Z1469,Z1469⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),Z7426,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩,(R (R Z4042 u72 72) u124 124)⟩,⟨⟨Z715,(R Z5245 u124 124),Z715,Z715⟩,⟨(R u36 Z1770 36),Z6738,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z3057 127),Z7654,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4484⟩,⟨⟨Z969,(R (R (R Z5413 u22 22) u112 112) u124 124),Z969,Z969⟩,⟨Z2122,(R Z6970 u58 58),Z2122,Z2122⟩,(R u63 Z3271 63),(R (R Z4780 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4808 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1052,Z5463,Z1052,Z1052⟩,⟨Z2172,Z7057,Z2172,Z2172⟩,Z3437⟩,⟨⟨(R u65 Z232 65),(R (R Z4937 u22 22) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u26 Z1314 26) u58 58),(R Z5975 u88 88),(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7225 u82 82) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3759⟩,⟨⟨(R u79 Z557 79),Z5097,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1516,Z6470,Z1516,Z1516⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7508 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,(R Z4120 u76 76)⟩,⟨⟨(R u79 Z746 79),(R Z5309 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1906 102),(R Z6797 u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z3165 127),(R Z7722 u58 58),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4704 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4852 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,(R Z5647 u112 112),Z1129,Z1129⟩,⟨Z2188,(R Z7102 u44 44),Z2188,Z2188⟩,Z3517⟩,⟨⟨(R Z294 u72 72),(R (R Z4962 u76 76) u112 112),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1392,(R Z6099 u58 58),Z1392,Z1392⟩,⟨(R u113 Z2530 113),(R (R Z7256 u58 58) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3868⟩,⟨⟨(R u79 Z657 79),(R Z5174 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6583 u44 44),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2852 127),(R (R Z7556 u58 58) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4252⟩,⟨⟨(R u15 Z765 15),(R Z5349 u22 22),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2016,(R Z6843 u44 44),Z2016,Z2016⟩,⟨(R Z3228 u118 118),(R (R Z7789 u44 44) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩,(R (R Z4743 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4887 u72 72) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1191,Z5744,Z1191,Z1191⟩,⟨Z2295,(R Z7126 u118 118),Z2295,Z2295⟩,Z3591⟩,⟨⟨(R u1 Z426 1),(R (R Z5010 u76 76) u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1411,(R Z6190 u82 82),Z1411,Z1411⟩,⟨(R u49 Z2610 49),Z7333,(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R (R Z3988 u22 22) u72 72)⟩,⟨⟨Z696,(R Z5205 u22 22),Z696,Z696⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6699 u58 58),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2997,(R Z7611 u58 58),Z2997,Z2997⟩,(R Z4312 u22 22)⟩,⟨⟨Z938,(R (R Z5395 u22 22) u124 124),Z938,Z938⟩,⟨(R u40 Z2050 40),(R Z6896 u44 44),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u127 Z3257 127),(R Z4763 u72 72)⟩⟩,⟨⟨⟨Z162,(R Z4910 u76 76),Z162,Z162⟩,⟨(R Z1282 u90 90),(R Z5853 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2360,(R (R Z7174 u82 82) u88 88),Z2360,Z2360⟩,Z3661⟩,⟨⟨(R u26 Z478 26),Z5066,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1479,(R Z6350 u88 88),Z1479,Z1479⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),(R Z7452 u58 58),(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩,(R (R Z4060 u22 22) u76 76)⟩,⟨⟨Z719,Z5255,Z719,Z719⟩,⟨(R Z1813 u100 100),(R Z6749 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u58 58),(R Z7659 u58 58),(R (R (R Z3092 u44 44) u52 52) u58 58),(R (R (R Z3092 u44 44) u52 52) u58 58)⟩,(R Z4500 u112 112)⟩,⟨⟨Z973,(R (R Z5417 u22 22) u124 124),Z973,Z973⟩,⟨Z2134,(R Z6987 u44 44),Z2134,Z2134⟩,(R u127 Z3292 127),(R (R Z4784 u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4812 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1063,Z5496,Z1063,Z1063⟩,⟨Z2176,Z7072,Z2176,Z2176⟩,Z3456⟩,⟨⟨(R Z269 u38 38),(R (R Z4944 u22 22) u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1364,(R Z6026 u58 58),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7229 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3764⟩,⟨⟨(R Z588 u44 44),Z5101,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1530,Z6494,Z1530,Z1530⟩,⟨Z2806,(R Z7518 u88 88),Z2806,Z2806⟩,Z4140⟩,⟨⟨(R u79 Z751 79),(R Z5315 u22 22),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1957 102),Z6806,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z3199 u58 58),(R Z7736 u44 44),(R Z3199 u58 58),(R Z3199 u58 58)⟩,(R (R Z4716 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4856 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1167,Z5660,Z1167,Z1167⟩,⟨Z2224,Z7109,Z2224,Z2224⟩,Z3550⟩,⟨⟨(R u79 Z341 79),(R Z4980 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1396 26),Z6122,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2534 113),(R (R Z7281 u82 82) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3876⟩,⟨⟨Z669,(R Z5183 u112 112),Z669,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6611 u44 44),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R Z7563 u58 58) u88 88),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩,(R Z4266 u22 22)⟩,⟨⟨(R u79 Z787 79),(R Z5356 u22 22),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2027 u104 104),(R Z6858 u44 44),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3237 63),(R Z7814 u58 58),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R (R Z4748 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4894 u72 72) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,(R Z5750 u124 124),Z1201,Z1201⟩,⟨Z2342,(R Z7135 u118 118),Z2342,Z2342⟩,Z3614⟩,⟨⟨(R u65 Z441 65),(R (R Z5038 u76 76) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1425,(R Z6218 u82 82),Z1425,Z1425⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7361 u58 58),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,(R Z4006 u72 72)⟩,⟨⟨Z704,Z5210,Z704,Z704⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6719,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z7629 u58 58),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩,(R Z4364 u124 124)⟩,⟨⟨Z949,(R Z5400 u22 22),Z949,Z949⟩,⟨Z2108,(R Z6941 u44 44),Z2108,Z2108⟩,(R u127 Z3263 127),(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4918 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1287,(R Z5863 u112 112),Z1287,Z1287⟩,⟨(R Z2370 u38 38),(R (R Z7188 u82 82) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3692⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5070,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1494,(R (R Z6382 u44 44) u88 88),Z1494,Z1494⟩,⟨(R u49 Z2705 49),(R (R Z7482 u44 44) u58 58),(R u49 Z2705 49),(R u49 Z2705 49)⟩,(R Z4076 u76 76)⟩,⟨⟨Z723,(R Z5266 u124 124),Z723,Z723⟩,⟨(R u36 Z1822 36),(R Z6754 u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z7677 u58 58),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩,(R Z4540 u112 112)⟩,⟨⟨Z981,(R Z5441 u124 124),Z981,Z981⟩,⟨Z2143,(R Z7027 u44 44),Z2143,Z2143⟩,Z3317,(R (R Z4791 u22 22) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4797 u22 22) u72 72) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 Z1006 116),(R Z5452 u124 124),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2165,(R (R Z7039 u82 82) u88 88),Z2165,Z2165⟩,Z3373⟩,⟨⟨(R u1 Z200 1),(R Z4925 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1294 26),(R Z5870 u112 112),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u102 Z2383 102),(R (R Z7204 u82 82) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3703⟩,⟨⟨(R u15 Z518 15),(R Z5083 u22 22),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1503,Z6406,Z1503,Z1503⟩,⟨(R u113 Z2739 113),(R (R Z7499 u88 88) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,(R Z4098 u76 76)⟩,⟨⟨(R u15 Z734 15),Z5297,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1894 u38 38),(R Z6765 u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3151 127),(R Z7684 u58 58),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4648⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4836 u72 72) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1075,(R Z5505 u112 112),Z1075,Z1075⟩,⟨Z2181,(R Z7084 u88 88),Z2181,Z2181⟩,Z3465⟩,⟨⟨Z281,(R (R Z4949 u22 22) u76 76),Z281,Z281⟩,⟨Z1375,Z6050,Z1375,Z1375⟩,⟨(R u49 Z2514 49),(R Z7238 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3854⟩,⟨⟨(R u15 Z621 15),Z5140,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1541,Z6535,Z1541,Z1541⟩,⟨(R u127 Z2837 127),(R (R Z7530 u58 58) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z4188⟩,⟨⟨Z758,(R Z5324 u22 22),Z758,Z758⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6820,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨Z3215,(R Z7759 u44 44),Z3215,Z3215⟩,(R (R Z4733 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4880 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1177 u88 88),Z5706,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2240,(R Z7117 u58 58),Z2240,Z2240⟩,Z3566⟩,⟨⟨Z356,(R (R Z4998 u76 76) u112 112),Z356,Z356⟩,⟨Z1404,(R Z6166 u58 58),Z1404,Z1404⟩,⟨(R u113 Z2540 113),(R (R Z7289 u58 58) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3882⟩,⟨⟨Z689,(R Z5190 u124 124),Z689,Z689⟩,⟨Z1629,(R Z6671 u58 58),Z1629,Z1629⟩,⟨(R u113 Z2946 113),(R Z7583 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4296 u22 22)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5366 u22 22),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 (R u36 Z2037 36) 40),(R (R Z6877 u44 44) u58 58),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u127 Z3249 127),(R (R Z7842 u58 58) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4753 u72 72)⟩⟩,⟨⟨⟨Z139,(R (R Z4900 u72 72) u112 112),Z139,Z139⟩,⟨Z1235,(R (R Z5833 u112 112) u124 124),Z1235,Z1235⟩,⟨Z2348,(R Z7161 u118 118),Z2348,Z2348⟩,Z3620⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),Z6246,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2636 113),(R (R Z7406 u44 44) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,(R (R Z4034 u72 72) u112 112)⟩,⟨⟨Z711,Z5221,Z711,Z711⟩,⟨(R u102 Z1755 102),Z6732,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u63 Z3025 63),Z7648,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4462 u124 124)⟩,⟨⟨Z965,(R Z5409 u22 22),Z965,Z965⟩,⟨Z2115,(R (R Z6957 u88 88) u118 118),Z2115,Z2115⟩,(R u63 Z3268 63),(R Z4773 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4802 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1045 u22 22),(R Z5460 u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2169,(R (R Z7048 u44 44) u82 82),Z2169,Z2169⟩,Z3432⟩,⟨⟨(R u65 Z225 65),(R Z4934 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1302 26),Z5967,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u102 Z2394 102),(R (R (R Z7214 u58 58) u82 82) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3746⟩,⟨⟨(R u79 Z551 79),Z5089,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,Z6434,Z1510,Z1510⟩,⟨(R Z2750 u118 118),(R Z7504 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,(R (R Z4108 u76 76) u112 112)⟩,⟨⟨(R u79 Z743 79),Z5306,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1900 102),(R Z6788 u44 44),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z3162 127),(R Z7696 u58 58),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4680 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4847 u72 72) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z5605,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2185,(R (R Z7093 u88 88) u118 118),Z2185,Z2185⟩,Z3495⟩,⟨⟨(R u102 Z291 102),(R Z4954 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1388,(R Z6082 u44 44),Z1388,Z1388⟩,⟨(R u113 Z2527 113),(R Z7248 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3863⟩,⟨⟨(R u79 Z647 79),(R Z5146 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1548 u90 90),(R Z6566 u58 58),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u127 Z2847 127),(R (R Z7541 u44 44) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z4224⟩,⟨⟨(R u15 Z762 15),(R Z5344 u22 22),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 Z1978 40),(R Z6834 u44 44),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z3224 u118 118),(R (R Z7768 u58 58) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩,(R (R Z4738 u72 72) u76 76)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4884 u72 72),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1188,Z5735,Z1188,Z1188⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),Z7122,(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,Z3578⟩,⟨⟨(R u40 Z369 40),(R Z5007 u76 76),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R u26 Z1408 26),(R (R Z6178 u82 82) u88 88),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R Z7319 u58 58) u88 88),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,(R (R Z3974 u72 72) u76 76)⟩,⟨⟨Z693,(R Z5200 u22 22),Z693,Z693⟩,⟨(R Z1654 u88 88),(R (R Z6687 u44 44) u58 58),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2956 113),(R Z7595 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4306 u22 22) u124 124)⟩,⟨⟨(R Z887 u22 22),(R Z5372 u22 22),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z6887 u88 88),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u127 Z3253 127),(R (R Z7851 u58 58) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4760 u72 72)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4904 u76 76),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1274,(R Z5843 u112 112),Z1274,Z1274⟩,⟨Z2354,(R (R Z7166 u44 44) u58 58),Z2354,Z2354⟩,Z3637⟩,⟨⟨(R u26 Z471 26),Z5058,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1470,(R Z6330 u44 44),Z1470,Z1470⟩,⟨(R (R u116 Z2695 116) u124 124),(R Z7429 u44 44),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,(R (R Z4044 u72 72) u124 124)⟩,⟨⟨Z716,Z5246,Z716,Z716⟩,⟨Z1808,(R Z6743 u44 44),Z1808,Z1808⟩,⟨(R u127 Z3061 127),(R Z7655 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4488⟩,⟨⟨Z970,(R (R Z5414 u22 22) u112 112),Z970,Z970⟩,⟨Z2125,Z6973,Z2125,Z2125⟩,(R u63 Z3272 63),(R Z4781 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4809 u72 72) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1053,(R Z5484 u112 112),Z1053,Z1053⟩,⟨Z2173,(R Z7063 u44 44),Z2173,Z2173⟩,Z3451⟩,⟨⟨(R u65 Z237 65),(R (R Z4939 u22 22) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1341,Z5990,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7226 u58 58) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3760⟩,⟨⟨(R Z562 u76 76),(R Z5098 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u26 Z1519 26),(R Z6474 u44 44),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7511 u58 58) u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z4124⟩,⟨⟨(R u79 Z747 79),(R Z5310 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1911,(R (R Z6801 u44 44) u88 88),Z1911,Z1911⟩,⟨(R u127 Z3166 127),(R Z7723 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4708⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4853 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1130,(R Z5649 u112 112),Z1130,Z1130⟩,⟨Z2189,(R Z7106 u58 58),Z2189,Z2189⟩,Z3545⟩,⟨⟨(R u15 Z308 15),(R Z4963 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1393,(R Z6102 u82 82),Z1393,Z1393⟩,⟨(R u113 Z2531 113),(R (R Z7260 u44 44) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3873⟩,⟨⟨(R u79 Z658 79),Z5177,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6598 u58 58),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2855,(R (R Z7557 u44 44) u88 88),Z2855,Z2855⟩,(R Z4256 u22 22)⟩,⟨⟨(R u15 Z766 15),(R (R Z5350 u22 22) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2022,(R Z6847 u58 58),Z2022,Z2022⟩,⟨(R Z3229 u118 118),(R (R Z7790 u44 44) u58 58),(R Z3229 u118 118),(R Z3229 u118 118)⟩,(R (R Z4744 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4888 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1192,(R Z5747 u112 112),Z1192,Z1192⟩,⟨Z2300,(R Z7127 u58 58),Z2300,Z2300⟩,Z3593⟩,⟨⟨(R u65 Z434 65),(R Z5011 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,(R Z6194 u82 82),Z1412,Z1412⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7338 u44 44),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,(R Z3990 u72 72)⟩,⟨⟨Z697,(R (R Z5206 u22 22) u124 124),Z697,Z697⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6711 u58 58) u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z3008,(R Z7621 u118 118),Z3008,Z3008⟩,(R Z4354 u112 112)⟩,⟨⟨Z940,(R Z5396 u22 22),Z940,Z940⟩,⟨(R u40 (R Z2054 u38 38) 40),(R Z6900 u58 58),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,(R u127 Z3259 127),(R (R Z4764 u72 72) u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4913 u76 76),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1283 u90 90),(R Z5857 u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2361,(R Z7176 u82 82),Z2361,Z2361⟩,Z3665⟩,⟨⟨Z492,Z5067,Z492,Z492⟩,⟨Z1481,(R Z6358 u88 88),Z1481,Z1481⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),(R Z7456 u44 44),(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩,(R Z4064 u76 76)⟩,⟨⟨Z720,Z5257,Z720,Z720⟩,⟨(R Z1814 u100 100),(R (R Z6750 u82 82) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z3093 u52 52) u58 58),(R Z7662 u44 44),(R (R Z3093 u52 52) u58 58),(R (R Z3093 u52 52) u58 58)⟩,Z4504⟩,⟨⟨Z975,Z5432,Z975,Z975⟩,⟨Z2135,(R Z6991 u58 58),Z2135,Z2135⟩,(R u127 Z3294 127),(R (R Z4786 u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4827 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1070,(R Z5499 u112 112),Z1070,Z1070⟩,⟨Z2177,(R Z7077 u44 44),Z2177,Z2177⟩,Z3458⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4945 u22 22) u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1366,(R Z6027 u58 58),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7233 u44 44) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3810⟩,⟨⟨(R Z589 u44 44),(R Z5123 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1534,(R Z6514 u44 44),Z1534,Z1534⟩,⟨(R u63 Z2814 63),(R (R Z7521 u58 58) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4160⟩,⟨⟨(R u79 Z752 79),(R Z5316 u22 22),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1959 102),(R Z6813 u44 44),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z3200 u58 58),(R Z7740 u58 58),(R Z3200 u58 58),(R Z3200 u58 58)⟩,(R Z4720 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4857 u72 72) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1168,(R Z5683 u112 112),Z1168,Z1168⟩,⟨Z2229,Z7110,Z2229,Z2229⟩,Z3551⟩,⟨⟨(R u79 Z343 79),(R (R Z4987 u76 76) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1397 26),Z6126,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2535 113),(R (R Z7282 u58 58) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3878⟩,⟨⟨Z671,Z5184,Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6614,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2912,(R (R (R Z7566 u58 58) u88 88) u118 118),Z2912,Z2912⟩,(R Z4268 u22 22)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R (R Z5359 u22 22) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R Z2028 u104 104),(R Z6862 u58 58),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3239 63),(R (R Z7817 u58 58) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R (R (R Z4749 u72 72) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4895 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1202,Z5751,Z1202,Z1202⟩,⟨Z2343,(R Z7136 u58 58),Z2343,Z2343⟩,Z3615⟩,⟨⟨(R u65 Z446 65),(R (R Z5043 u76 76) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z6226 u82 82) u118 118),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2632 113),(R Z7365 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,(R Z4008 u72 72)⟩,⟨⟨Z705,Z5211,Z705,Z705⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6726 u44 44),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z3015 u90 90) u124 124),(R (R Z7632 u58 58) u118 118),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩,Z4424⟩,⟨⟨Z950,(R (R Z5401 u22 22) u124 124),Z950,Z950⟩,⟨Z2109,(R Z6947 u88 88),Z2109,Z2109⟩,Z3264,(R (R Z4768 u22 22) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z4920 u76 76),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u26 Z1289 26),(R (R Z5864 u112 112) u124 124),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u102 Z2379 102),(R (R Z7197 u44 44) u82 82),(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3694⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5072,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1496,(R (R Z6394 u88 88) u118 118),Z1496,Z1496⟩,⟨(R u49 Z2706 49),(R Z7489 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,(R Z4078 u76 76)⟩,⟨⟨(R u15 Z726 15),Z5267,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z6755 u82 82),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R (R (R Z3097 u44 44) u52 52) u58 58),(R Z7678 u44 44),(R (R (R Z3097 u44 44) u52 52) u58 58),(R (R (R Z3097 u44 44) u52 52) u58 58)⟩,(R Z4548 u124 124)⟩,⟨⟨Z982,Z5442,Z982,Z982⟩,⟨Z2145,(R (R Z7029 u44 44) u118 118),Z2145,Z2145⟩,Z3324,(R (R Z4792 u22 22) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4798 u22 22) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 Z1016 116),Z5453,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2166,(R Z7041 u82 82),Z2166,Z2166⟩,Z3375⟩,⟨⟨(R u1 Z201 1),(R Z4926 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1296 26),(R (R Z5871 u112 112) u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u102 Z2391 102),(R (R Z7205 u82 82) u88 88),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3716⟩,⟨⟨(R u15 Z519 15),(R (R Z5084 u22 22) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1504,Z6410,Z1504,Z1504⟩,⟨(R u113 Z2743 113),(R (R Z7500 u58 58) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,(R Z4100 u76 76)⟩,⟨⟨(R u15 Z737 15),(R Z5299 u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1896 u38 38),Z6767,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3152 127),(R (R Z7687 u58 58) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4658 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4837 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1110,(R Z5506 u124 124),Z1110,Z1110⟩,⟨Z2182,(R Z7085 u88 88),Z2182,Z2182⟩,Z3488⟩,⟨⟨(R u102 Z282 102),(R (R (R Z4950 u22 22) u76 76) u124 124),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1376,Z6054,Z1376,Z1376⟩,⟨(R u49 Z2518 49),(R (R Z7243 u44 44) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3858⟩,⟨⟨(R u15 Z622 15),Z5143,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1542,Z6538,Z1542,Z1542⟩,⟨(R u127 Z2840 127),(R (R Z7534 u44 44) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4192 u22 22)⟩,⟨⟨(R u15 Z759 15),(R (R Z5325 u22 22) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6824 u44 44),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z3216,(R (R Z7761 u44 44) u118 118),Z3216,Z3216⟩,(R (R Z4734 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4881 u72 72) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1179 u88 88),(R Z5728 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2241,Z7118,Z2241,Z2241⟩,Z3572⟩,⟨⟨Z359,(R Z4999 u76 76),Z359,Z359⟩,⟨(R u26 Z1405 26),(R Z6167 u58 58),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u49 Z2547 49),(R (R (R Z7292 u58 58) u82 82) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3883⟩,⟨⟨Z690,Z5191,Z690,Z690⟩,⟨Z1644,(R Z6674 u44 44),Z1644,Z1644⟩,⟨(R u113 Z2947 113),(R Z7587 u58 58),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4298 u22 22) u112 112)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5369 u22 22) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z2038 40),(R Z6880 u58 58),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z3250 127),(R (R Z7844 u44 44) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4755 u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4901 u72 72) u124 124),Z141,Z141⟩,⟨(R u26 Z1236 26),(R Z5834 u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2349,(R Z7162 u58 58),Z2349,Z2349⟩,Z3632⟩,⟨⟨Z459,(R (R Z5053 u76 76) u112 112),Z459,Z459⟩,⟨Z1447,(R Z6290 u58 58),Z1447,Z1447⟩,⟨(R u116 Z2680 116),Z7413,(R u116 Z2680 116),(R u116 Z2680 116)⟩,(R (R Z4036 u72 72) u112 112)⟩,⟨⟨Z713,Z5236,Z713,Z713⟩,⟨(R u102 Z1756 102),Z6736,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u63 Z3037 63),(R Z7650 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4464 u124 124)⟩,⟨⟨Z966,(R Z5411 u22 22),Z966,Z966⟩,⟨Z2116,(R (R Z6958 u58 58) u88 88),Z2116,Z2116⟩,(R u63 Z3269 63),(R Z4776 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4806 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1046 u22 22),Z5461,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2170,(R (R Z7051 u82 82) u118 118),Z2170,Z2170⟩,Z3433⟩,⟨⟨(R u65 Z226 65),(R (R Z4935 u76 76) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1305 26),Z5971,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2397 u112 112),(R Z7217 u82 82),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3756⟩,⟨⟨(R u79 Z555 79),Z5091,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1512 26),(R Z6446 u58 58),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2774 u38 38),(R Z7506 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,(R (R Z4114 u76 76) u124 124)⟩,⟨⟨(R u79 Z744 79),(R Z5307 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1901 102),(R Z6794 u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z3163 127),(R Z7700 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4694 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4848 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5606 u124 124),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2186,(R (R Z7094 u58 58) u88 88),Z2186,Z2186⟩,Z3496⟩,⟨⟨(R u102 Z292 102),(R Z4955 u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1389,(R Z6083 u44 44),Z1389,Z1389⟩,⟨(R u113 Z2528 113),(R (R Z7252 u44 44) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3864⟩,⟨⟨(R u79 Z648 79),(R Z5168 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1549 u90 90),(R Z6567 u58 58),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u127 Z2849 127),(R (R Z7545 u58 58) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z4232⟩,⟨⟨(R u15 Z763 15),(R Z5345 u22 22),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2003,(R Z6838 u58 58),Z2003,Z2003⟩,⟨(R Z3225 u118 118),(R Z7771 u44 44),(R Z3225 u118 118),(R Z3225 u118 118)⟩,(R (R Z4739 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4885 u72 72) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1189,Z5740,Z1189,Z1189⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R Z7123 u44 44),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124)⟩,Z3579⟩,⟨⟨(R u40 Z372 40),(R (R Z5008 u76 76) u112 112),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u26 Z1409 26),(R Z6182 u82 82),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z7331 u58 58),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,(R Z3978 u72 72)⟩,⟨⟨Z694,(R Z5201 u22 22),Z694,Z694⟩,⟨(R Z1656 u88 88),(R Z6694 u118 118),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2958 113),(R Z7596 u58 58),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4308 u22 22) u124 124)⟩,⟨⟨Z917,(R (R Z5393 u22 22) u112 112),Z917,Z917⟩,⟨(R u40 (R u36 Z2048 36) 40),Z6889,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,(R u127 Z3254 127),(R Z4761 u72 72)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4905 u22 22) u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1277,Z5846,Z1277,Z1277⟩,⟨Z2355,(R Z7169 u58 58),Z2355,Z2355⟩,Z3639⟩,⟨⟨Z472,Z5062,Z472,Z472⟩,⟨Z1471,(R Z6331 u44 44),Z1471,Z1471⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z7448 u44 44),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,(R Z4046 u72 72)⟩,⟨⟨Z717,Z5247,Z717,Z717⟩,⟨Z1809,(R Z6747 u58 58),Z1809,Z1809⟩,⟨(R u127 Z3062 127),Z7656,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4492⟩,⟨⟨Z971,(R (R Z5415 u22 22) u124 124),Z971,Z971⟩,⟨Z2131,(R Z6977 u44 44),Z2131,Z2131⟩,(R u63 Z3273 63),(R (R Z4782 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4810 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1057,(R Z5486 u124 124),Z1057,Z1057⟩,⟨Z2174,(R Z7067 u58 58),Z2174,Z2174⟩,Z3452⟩,⟨⟨(R u65 Z239 65),(R (R Z4940 u22 22) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,(R Z6010 u44 44),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7227 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3762⟩,⟨⟨Z579,Z5099,Z579,Z579⟩,⟨Z1528,(R Z6476 u44 44),Z1528,Z1528⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7512 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,(R Z4128 u22 22)⟩,⟨⟨(R u79 Z748 79),Z5311,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1923,(R Z6802 u88 88),Z1923,Z1923⟩,⟨Z3177,(R (R Z7726 u44 44) u58 58),Z3177,Z3177⟩,(R Z4710 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4854 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1133,(R Z5650 u124 124),Z1133,Z1133⟩,⟨(R Z2214 u44 44),Z7107,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3546⟩,⟨⟨(R u15 Z309 15),(R (R Z4964 u76 76) u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1394,(R Z6114 u88 88),Z1394,Z1394⟩,⟨(R u113 Z2532 113),(R (R Z7264 u58 58) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3874⟩,⟨⟨(R u79 Z659 79),(R Z5179 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6599 u58 58),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2859,(R (R (R Z7559 u44 44) u88 88) u118 118),Z2859,Z2859⟩,(R Z4262 u22 22)⟩,⟨⟨(R u15 Z767 15),(R Z5351 u22 22),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2024 u104 104),(R Z6851 u44 44),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3233 63),(R (R Z7810 u44 44) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R (R Z4745 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4890 u72 72) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1199,(R (R Z5748 u112 112) u124 124),Z1199,Z1199⟩,⟨Z2326,(R Z7132 u44 44),Z2326,Z2326⟩,Z3595⟩,⟨⟨(R u65 Z437 65),(R (R Z5032 u76 76) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1413,(R Z6202 u82 82),Z1413,Z1413⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7352 u58 58),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,(R Z3998 u72 72)⟩,⟨⟨Z702,(R Z5207 u22 22),Z702,Z702⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6713,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z3012 u124 124),(R Z7622 u58 58),(R Z3012 u124 124),(R Z3012 u124 124)⟩,(R Z4356 u112 112)⟩,⟨⟨Z941,(R Z5398 u22 22),Z941,Z941⟩,⟨Z2105,(R Z6905 u82 82),Z2105,Z2105⟩,(R u127 Z3260 127),(R Z4765 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4916 u76 76),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R Z1285 u90 90),(R Z5859 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2364,(R Z7178 u82 82),Z2364,Z2364⟩,Z3686⟩,⟨⟨Z503,Z5068,Z503,Z503⟩,⟨Z1482,(R Z6362 u88 88),Z1482,Z1482⟩,⟨Z2700,(R Z7479 u44 44),Z2700,Z2700⟩,(R Z4070 u76 76)⟩,⟨⟨Z721,(R Z5264 u112 112),Z721,Z721⟩,⟨(R Z1815 u100 100),(R Z6752 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z3094 u44 44) u58 58),(R Z7666 u58 58),(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩,(R Z4508 u124 124)⟩,⟨⟨Z976,(R Z5439 u112 112),Z976,Z976⟩,⟨Z2136,(R Z6996 u44 44),Z2136,Z2136⟩,(R u127 Z3299 127),(R (R Z4787 u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4830 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1071,Z5500,Z1071,Z1071⟩,⟨Z2178,(R Z7081 u58 58),Z2178,Z2178⟩,Z3460⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4946 u22 22) u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1369,Z6030,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7234 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3813⟩,⟨⟨(R Z590 u44 44),Z5124,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1535,(R Z6526 u118 118),Z1535,Z1535⟩,⟨(R u63 Z2815 63),(R Z7522 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4168⟩,⟨⟨(R u79 Z754 79),(R Z5319 u22 22),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1968 102),(R Z6817 u58 58),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3209,(R Z7743 u44 44),Z3209,Z3209⟩,(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4858 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1171,(R Z5702 u112 112),Z1171,Z1171⟩,⟨Z2236,(R Z7113 u44 44),Z2236,Z2236⟩,Z3553⟩,⟨⟨(R u79 Z344 79),(R Z4988 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1398 26),Z6130,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2537 113),(R (R Z7283 u44 44) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3879⟩,⟨⟨Z680,Z5186,Z680,Z680⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6627 u58 58),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2932 49),(R Z7573 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4282 u22 22)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5360 u22 22),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2029,(R Z6873 u58 58),Z2029,Z2029⟩,⟨(R u63 Z3242 63),(R Z7833 u44 44),(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R (R Z4750 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4897 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1204 u22 22),(R Z5824 u112 112),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2344,(R Z7140 u44 44),Z2344,Z2344⟩,Z3616⟩,⟨⟨(R u65 Z447 65),(R (R Z5047 u76 76) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R Z6230 u58 58) u82 82),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u113 Z2633 113),(R (R Z7390 u44 44) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,(R Z4018 u72 72)⟩,⟨⟨Z708,(R Z5218 u112 112),Z708,Z708⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6727,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z3016 u90 90),Z7633,(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z4426⟩,⟨⟨Z951,(R Z5402 u22 22),Z951,Z951⟩,⟨Z2110,(R Z6948 u88 88),Z2110,Z2110⟩,(R u63 Z3265 63),(R Z4769 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R (R Z4921 u22 22) u76 76),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u26 Z1290 26),(R Z5865 u112 112),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2380,(R (R Z7201 u58 58) u82 82),Z2380,Z2380⟩,Z3697⟩,⟨⟨(R Z510 u90 90),(R Z5075 u22 22),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1497,(R (R Z6398 u58 58) u88 88),Z1497,Z1497⟩,⟨(R u49 Z2707 49),(R Z7490 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,(R Z4080 u76 76)⟩,⟨⟨(R u15 Z727 15),(R Z5288 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R (R Z6759 u44 44) u82 82),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u63 Z3127 63),(R (R Z7680 u44 44) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4634 u112 112)⟩,⟨⟨Z984,Z5443,Z984,Z984⟩,⟨Z2154,(R (R Z7030 u44 44) u58 58),Z2154,Z2154⟩,Z3352,(R (R Z4794 u22 22) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4800 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5457,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2167,(R Z7042 u82 82),Z2167,Z2167⟩,Z3378⟩,⟨⟨(R u1 Z213 1),(R Z4930 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1299 26),(R Z5872 u124 124),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u102 Z2392 102),(R (R (R Z7210 u44 44) u82 82) u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3722⟩,⟨⟨(R u15 Z531 15),(R Z5085 u22 22),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1506 26),(R Z6430 u44 44),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2744 113),(R Z7501 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R Z4104 u76 76)⟩,⟨⟨(R u15 Z741 15),Z5302,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1897,(R Z6774 u44 44),Z1897,Z1897⟩,⟨(R u127 Z3153 127),(R Z7692 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4660 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4838 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5507,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2183,(R (R Z7090 u44 44) u88 88),Z2183,Z2183⟩,Z3489⟩,⟨⟨(R u102 Z283 102),(R (R Z4951 u22 22) u76 76),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1381,Z6058,Z1381,Z1381⟩,⟨(R u113 Z2525 113),(R (R Z7246 u82 82) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3860⟩,⟨⟨(R u15 Z634 15),(R Z5144 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1546,(R Z6551 u44 44),Z1546,Z1546⟩,⟨(R u127 Z2841 127),(R Z7535 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z4204⟩,⟨⟨(R u15 Z760 15),(R Z5326 u22 22),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z6827 u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨Z3219,(R (R Z7762 u44 44) u58 58),Z3219,Z3219⟩,(R (R (R Z4735 u22 22) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4882 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1180 u88 88),Z5729,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z7119,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3574⟩,⟨⟨Z365,(R Z5004 u76 76),Z365,Z365⟩,⟨(R u26 Z1406 26),(R Z6170 u82 82),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2548 49),(R Z7308 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3885⟩,⟨⟨Z691,(R Z5193 u22 22),Z691,Z691⟩,⟨Z1645,(R (R Z6682 u44 44) u118 118),Z1645,Z1645⟩,⟨(R u113 Z2952 113),(R Z7592 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4300 u22 22) u112 112)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5370 u22 22),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z2039 40),(R (R Z6883 u58 58) u118 118),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z3251 127),(R (R Z7845 u44 44) u58 58),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4756 u72 72)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4902 u72 72),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1261,Z5836,Z1261,Z1261⟩,⟨Z2351,(R Z7163 u44 44),Z2351,Z2351⟩,Z3633⟩,⟨⟨(R u26 Z462 26),(R (R Z5054 u76 76) u124 124),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1452,(R Z6294 u88 88),Z1452,Z1452⟩,⟨(R u116 Z2686 116),Z7424,(R u116 Z2686 116),(R u116 Z2686 116)⟩,(R Z4040 u72 72)⟩,⟨⟨Z714,(R Z5243 u112 112),Z714,Z714⟩,⟨(R Z1762 u100 100),Z6737,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 Z3056 127),(R Z7651 u58 58),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4468⟩,⟨⟨Z967,(R (R Z5412 u22 22) u112 112),Z967,Z967⟩,⟨Z2121,Z6959,Z2121,Z2121⟩,(R u63 Z3270 63),(R Z4777 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4807 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1051,(R Z5462 u124 124),Z1051,Z1051⟩,⟨Z2171,(R (R Z7052 u58 58) u82 82),Z2171,Z2171⟩,Z3434⟩,⟨⟨(R u65 Z227 65),(R Z4936 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z5974 u88 88),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2401,(R (R Z7222 u44 44) u82 82),Z2401,Z2401⟩,Z3758⟩,⟨⟨(R u79 Z556 79),Z5094,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1513 26),Z6454,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2775 u22 22),(R (R Z7507 u44 44) u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,(R (R Z4116 u76 76) u124 124)⟩,⟨⟨(R u79 Z745 79),(R (R Z5308 u112 112) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1905 102),(R Z6796 u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z3164 127),(R Z7711 u58 58),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4696 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4851 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R Z5628 u112 112),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2187,Z7097,Z2187,Z2187⟩,Z3498⟩,⟨⟨(R u102 Z293 102),(R Z4958 u76 76),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1390,(R Z6098 u58 58),Z1390,Z1390⟩,⟨(R u113 Z2529 113),(R (R Z7255 u82 82) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3866⟩,⟨⟨(R u79 Z656 79),Z5173,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1552 u90 90),(R Z6582 u44 44),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u127 Z2850 127),(R (R Z7552 u44 44) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z4248 u124 124)⟩,⟨⟨(R u15 Z764 15),(R (R Z5348 u22 22) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2015,Z6842,Z2015,Z2015⟩,⟨(R Z3227 u118 118),(R Z7787 u44 44),(R Z3227 u118 118),(R Z3227 u118 118)⟩,(R (R Z4740 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4886 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1190,(R Z5743 u112 112),Z1190,Z1190⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),Z7124,(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124)⟩,Z3589⟩,⟨⟨(R u1 Z415 1),(R Z5009 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1410 26),(R Z6186 u82 82),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2575 113),Z7332,(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R (R Z3986 u22 22) u72 72)⟩,⟨⟨Z695,(R (R Z5204 u22 22) u112 112),Z695,Z695⟩,⟨(R Z1657 u88 88),(R Z6698 u58 58),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2961,(R Z7604 u58 58),Z2961,Z2961⟩,(R Z4310 u22 22)⟩,⟨⟨Z922,(R Z5394 u22 22),Z922,Z922⟩,⟨(R u40 (R u36 Z2049 36) 40),Z6890,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,(R u127 Z3256 127),(R Z4762 u72 72)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4906 u76 76),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1280,(R Z5849 u112 112),Z1280,Z1280⟩,⟨Z2358,(R (R Z7172 u58 58) u118 118),Z2358,Z2358⟩,Z3641⟩,⟨⟨(R u26 Z475 26),Z5065,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1478,Z6334,Z1478,Z1478⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),(R Z7451 u118 118),(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩,(R Z4052 u76 76)⟩,⟨⟨Z718,(R Z5254 u112 112),Z718,Z718⟩,⟨(R Z1812 u100 100),(R Z6748 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z3063 127),(R Z7658 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4496⟩,⟨⟨Z972,(R Z5416 u22 22),Z972,Z972⟩,⟨Z2133,(R Z6981 u58 58),Z2133,Z2133⟩,(R u63 Z3274 63),(R Z4783 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4811 u72 72) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1058,Z5491,Z1058,Z1058⟩,⟨Z2175,Z7071,Z2175,Z2175⟩,Z3454⟩,⟨⟨Z247,(R (R Z4941 u22 22) u76 76),Z247,Z247⟩,⟨Z1362,(R Z6011 u44 44),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7228 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3763⟩,⟨⟨Z586,(R Z5100 u124 124),Z586,Z586⟩,⟨Z1529,(R Z6490 u58 58),Z1529,Z1529⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7517 u44 44) u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z4132⟩,⟨⟨(R u79 Z749 79),(R Z5312 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1955 102),(R (R Z6805 u58 58) u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3197,(R Z7729 u58 58),Z3197,Z3197⟩,(R Z4712 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4855 u72 72) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1142,Z5651,Z1142,Z1142⟩,⟨Z2217,Z7108,Z2217,Z2217⟩,Z3547⟩,⟨⟨(R u79 Z340 79),(R Z4965 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1395 26),Z6118,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2533 113),(R (R Z7267 u44 44) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3875⟩,⟨⟨(R u79 Z660 79),Z5180,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6610 u44 44),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u40 Z2875 40),(R (R (R Z7560 u44 44) u58 58) u88 88),(R u40 Z2875 40),(R u40 Z2875 40)⟩,(R Z4264 u22 22)⟩,⟨⟨(R u15 Z768 15),(R Z5352 u22 22),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2025 u104 104),(R Z6855 u58 58),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3235 63),(R (R Z7811 u44 44) u58 58),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R (R (R Z4747 u72 72) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4891 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,(R Z5749 u112 112),Z1200,Z1200⟩,⟨Z2328,Z7133,Z2328,Z2328⟩,Z3613⟩,⟨⟨(R u65 Z440 65),(R (R Z5034 u76 76) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,(R (R Z6214 u44 44) u82 82),Z1414,Z1414⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7357 u44 44),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,(R Z4002 u72 72)⟩,⟨⟨Z703,Z5209,Z703,Z703⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6714 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z7626 u44 44) u58 58),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,Z4360⟩,⟨⟨Z948,(R (R Z5399 u22 22) u112 112),Z948,Z948⟩,⟨Z2107,(R (R Z6912 u44 44) u82 82),Z2107,Z2107⟩,(R u127 Z3261 127),(R (R Z4766 u72 72) u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4917 u76 76) u112 112),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1286 u90 90),Z5861,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2367,(R (R Z7183 u44 44) u82 82),Z2367,Z2367⟩,Z3690⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5069 u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1490,(R Z6370 u88 88),Z1490,Z1490⟩,⟨(R u49 Z2701 49),(R (R Z7481 u44 44) u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,(R Z4072 u76 76)⟩,⟨⟨Z722,Z5265,Z722,Z722⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z6753 u82 82),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R (R (R Z3095 u44 44) u52 52) u58 58),(R Z7673 u44 44),(R (R (R Z3095 u44 44) u52 52) u58 58),(R (R (R Z3095 u44 44) u52 52) u58 58)⟩,Z4512⟩,⟨⟨Z978,Z5440,Z978,Z978⟩,⟨Z2141,(R Z7004 u44 44),Z2141,Z2141⟩,(R (R Z3316 u112 112) u124 124),(R (R Z4788 u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4834 u72 72) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1072,(R Z5503 u112 112),Z1072,Z1072⟩,⟨Z2179,(R Z7082 u88 88),Z2179,Z2179⟩,Z3462⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4947 u22 22) u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1370,(R Z6034 u82 82),Z1370,Z1370⟩,⟨(R Z2477 u44 44),(R (R Z7236 u82 82) u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3817⟩,⟨⟨(R Z591 u44 44),Z5127,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1536,(R Z6530 u58 58),Z1536,Z1536⟩,⟨(R u63 Z2826 63),(R (R Z7526 u44 44) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4176 u112 112)⟩,⟨⟨(R u79 Z755 79),(R Z5320 u22 22),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6818,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨Z3210,(R Z7747 u58 58),Z3210,Z3210⟩,Z4728⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4878 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1174,(R Z5704 u112 112),Z1174,Z1174⟩,⟨Z2237,Z7114,Z2237,Z2237⟩,Z3563⟩,⟨⟨(R u79 Z346 79),(R (R Z4989 u76 76) u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1400,(R Z6150 u44 44),Z1400,Z1400⟩,⟨(R u113 Z2538 113),(R (R (R Z7285 u44 44) u82 82) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3880⟩,⟨⟨Z686,(R Z5187 u112 112),Z686,Z686⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6655 u44 44),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2940 113),(R Z7577 u58 58),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4284 u22 22)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5361 u22 22) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z6874 u44 44),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u63 Z3247 63),(R (R Z7836 u44 44) u58 58),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4751 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4898 u72 72) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1205 u22 22),(R Z5828 u112 112),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2345,(R Z7144 u58 58),Z2345,Z2345⟩,Z3618⟩,⟨⟨(R u65 Z449 65),(R Z5050 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z6231 u58 58) u82 82),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2634 113),(R (R Z7391 u44 44) u58 58),(R u113 Z2634 113),(R u113 Z2634 113)⟩,(R Z4020 u72 72)⟩,⟨⟨Z709,Z5219,Z709,Z709⟩,⟨Z1712,(R Z6730 u58 58),Z1712,Z1712⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z7642 u58 58),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩,Z4452⟩,⟨⟨Z960,(R (R Z5404 u22 22) u112 112),Z960,Z960⟩,⟨Z2112,(R (R Z6954 u44 44) u88 88),Z2112,Z2112⟩,(R u63 Z3266 63),(R Z4771 u72 72)⟩⟩,⟨⟨⟨Z194,(R Z4922 u76 76),Z194,Z194⟩,⟨(R u26 Z1291 26),Z5867,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2381,(R (R Z7202 u82 82) u88 88),Z2381,Z2381⟩,Z3699⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5080 u22 22),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1499,(R (R Z6399 u58 58) u88 88),Z1499,Z1499⟩,⟨(R u49 Z2719 49),(R Z7491 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R Z4090 u76 76)⟩,⟨⟨(R u15 Z730 15),(R Z5294 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1892 u38 38),(R Z6760 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z3128 63),(R (R Z7681 u44 44) u58 58),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4636 u112 112)⟩,⟨⟨Z987,(R Z5450 u112 112),Z987,Z987⟩,⟨Z2163,(R (R Z7036 u58 58) u118 118),Z2163,Z2163⟩,Z3357,(R (R (R Z4795 u22 22) u72 72) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23112 ok23112)
