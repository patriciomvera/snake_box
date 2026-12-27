import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s35306 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 972886382303821862) (lf 57349)) (node (lf 1826971) (lf 136349106503696) (lf 1826971) (lf 1826971)) (node (lf 61028331806795) (lf 860280996443275272) (lf 61028331806795) (lf 61028331806795)) (node (lf 8389566565) (lf 666607514862911496) (lf 8389566565) (lf 8389566565))) (node (node (lf 92918464454789) (lf 1080953530431176720) (lf 129749620490288) (lf 92918464454789)) (node (lf 26941189349391) (lf 927843783054671896) (lf 26941189349391) (lf 26941189349391)) (node (lf 9076798002144061472918) (lf 1062954525352886292) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329235005) (lf 801717702841729036) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88520417976457) (lf 138551552704636) (lf 1062957271447371844) (lf 88520417976457)) (node (lf 16711688361) (lf 95668786593838) (lf 16711688361) (lf 16711688361)) (node (lf 1925283) (lf 1098983323848310826) (lf 1925283) (lf 1925283)) (node (lf 17249018097) (lf 7231970434992514236436) (lf 17249018097) (lf 17249018097))) (node (node (lf 1946378251) (lf 963883583041880142) (lf 1946378251) (lf 1946378251)) (node (lf 680003) (lf 136354072559706) (lf 680003) (lf 680003)) (node (lf 139104396091627) (lf 122608834707526) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424565) (lf 97861903990820) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597575) (lf 3375473) (lf 801734197529428010) (lf 1597575)) (node (lf 270353) (lf 7896071233846752313360) (lf 270353) (lf 270353)) (node (lf 5436465169) (lf 1098983321566609416) (lf 5436465169) (lf 5436465169)) (node (lf 7986667575) (lf 8707628889501600137224) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476885643) (lf 113254932439064) (lf 7231970451485188653106) (lf 11476885643)) (node (lf 62125695688721) (lf 11275567132) (lf 62125695688721) (lf 62125695688721)) (node (lf 8191345281055680184474) (lf 108864469516324) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224653501) (lf 8707745985290935238668) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10403094675) (lf 1597524) (lf 1062958370958999622) (lf 10403094675)) (node (lf 102816351084699) (lf 1080981569588297814) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443613413) (lf 129757338239024) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 891794095449096212) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 136352529055828) (lf 1286173) (lf 1286173)) (node (lf 12027736550504384708614) (lf 8855364992568851546158) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194343) (lf 1004423676739420234) (lf 16175194343) (lf 16175194343)) (node (lf 3547567) (lf 990899676335603748) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 1062947375842476080) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 8855419019271705673744) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1089990970954113218) (lf 909832137485139980) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1693423836756623464) (lf 118756383260680) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 10537279629) (lf 878297595318222876) (lf 1098997068280528946) (lf 10537279629)) (node (lf 1089973376418857106) (lf 7084333436405832597532) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16980353243) (lf 129757338239012) (lf 16980353243) (lf 16980353243)) (node (lf 974959) (lf 118757188206612) (lf 974959) (lf 974959))) (node (node (lf 46730922074117) (lf 963877534318641198) (lf 1098999263142838352) (lf 46730922074117)) (node (lf 8389140541) (lf 113261912113206) (lf 8389140541) (lf 8389140541)) (node (lf 66528037642343) (lf 105015306682418) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391773) (lf 1062968269248233492) (lf 3391773) (lf 3391773))) (node (node (lf 121506572230797) (lf 864770297587499024) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663051) (lf 981890277923520576) (lf 1663051) (lf 1663051)) (node (lf 70926084153425) (lf 134153237332048) (lf 70926084153425) (lf 70926084153425)) (node (lf 3342667) (lf 129749620490276) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10134560903) (lf 734172510832263184) (lf 990899676335603760) (lf 10134560903)) (node (lf 1400875) (lf 138549740404760) (lf 1400875) (lf 1400875)) (node (lf 12544308438262509879316) (lf 860285395295158292) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8255135803) (lf 8707529812508821061644) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892706439) (lf 95668787241006) (lf 972892980850081852) (lf 13892706439)) (node (lf 30239992635415) (lf 1134992876326518812) (lf 30239992635415) (lf 30239992635415)) (node (lf 876645) (lf 105014501376038) (lf 876645) (lf 876645)) (node (lf 1827007) (lf 909808493555744788) (lf 1827007) (lf 1827007))) (node (node (lf 3691175955) (lf 864793393975787578) (lf 3691175955) (lf 3691175955)) (node (lf 1581247) (lf 131954281152576) (lf 1581247) (lf 1581247)) (node (lf 16846266603) (lf 1004411581708681284) (lf 16846266603) (lf 16846266603)) (node (lf 3211559) (lf 118758664650788) (lf 3211559) (lf 3211559))) (node (node (lf 8117414155484147122316) (lf 11275468816) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624713357) (lf 1135024762163740756) (lf 13624713357) (lf 13624713357)) (node (lf 7718199347) (lf 1099000919389798492) (lf 7718199347) (lf 7718199347)) (node (lf 3408215) (lf 91264834207782) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 90119) (lf 3342691) (lf 1062940778772955174) (lf 90119)) (node (lf 1564815) (lf 7084333429808762830864) (lf 1564815) (lf 1564815)) (node (lf 12322920481182758518798) (lf 1004411577682149384) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 139104933028069) (lf 7748299118475156291592) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 756683911430455428) (lf 89620666875928) (lf 115455700910128) (lf 756683911430455428)) (node (lf 91277957943850287122137102) (lf 963883575726948376) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1794139) (lf 105014500835364) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 118756651433996) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87970662170764) (lf 12215148598) (lf 945863680867319876) (lf 87970662170764)) (node (lf 136352328237224) (lf 102265856360506) (lf 136352328237224) (lf 136352328237224)) (node (lf 8929278100447367282850) (lf 122608834625584) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 972880883537641492) (lf 3162371) (lf 3162371))) (node (node (lf 3959644171) (lf 1080977173353726030) (lf 3959644171) (lf 3959644171)) (node (lf 1728707) (lf 138555109113976) (lf 1728707) (lf 1728707)) (node (lf 16175177957) (lf 108864469794886) (lf 16175177957) (lf 16175177957)) (node (lf 3506487) (lf 1062947375842476068) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335443) (lf 3539313) (lf 882798992432857130) (lf 1335443)) (node (lf 12953329809) (lf 9298023783451228373008) (lf 12953329809) (lf 12953329809)) (node (lf 1728595) (lf 105012755988492) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 74772159791112) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155085) (lf 119859854393368) (lf 846774593460338738) (lf 1155085)) (node (lf 1369155862660497424) (lf 1134999475544096796) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1810525) (lf 5369225252) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 990910674673303564) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14161207443) (lf 14631329882) (lf 118760812445770) (lf 14161207443)) (node (lf 9224227824150620029098) (lf 1135043456814514296) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892455) (lf 1004406082942500914) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 9002920916466635718676) (lf 3326221) (lf 3326221))) (node (node (lf 51131384569877) (lf 1117010366271782998) (lf 51131384569877) (lf 51131384569877)) (node (lf 15503909063) (lf 9298239972726016966702) (lf 15503909063) (lf 15503909063)) (node (lf 16040943791) (lf 1098989367538040895) (lf 16040943791) (lf 16040943791)) (node (lf 3260741) (lf 108857020432420) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 909830483788398640) (lf 13221568645)) (node (lf 127005338443943) (lf 92369445945368) (lf 127005338443943) (lf 127005338443943)) (node (lf 8929206034056095482002) (lf 122610043158540) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130777) (lf 1098953083654373384) (lf 16712130777) (lf 16712130777))) (node (node (lf 3154255887) (lf 89620667334684) (lf 1098976173398753330) (lf 3154255887)) (node (lf 7852236851) (lf 9297996768450533867548) (lf 7852236851) (lf 7852236851)) (node (lf 138553297944732) (lf 122606686961702) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105583) (lf 1098959680723779604) (lf 2105583) (lf 2105583))) (node (node (lf 83418980732527781374738436) (lf 878304194132918326) (lf 1098997070428012626) (lf 83418980732527781374738436)) (node (lf 139101174472891) (lf 136351656640566) (lf 139101174472891) (lf 139101174472891)) (node (lf 1621357445551800420) (lf 1098983324385181746) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3359007) (lf 1098959680724336660) (lf 3359007) (lf 3359007))) (node (node (lf 121506840682645) (lf 1080943082922508304) (lf 121506840682645) (lf 121506840682645)) (node (lf 12175328519692063694914) (lf 8855419045659984740416) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 111225898279995991998988336) (lf 122609640210514) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3490127) (lf 1098993765584617508) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355835527) (lf 13087408144) (lf 108857020432432) (lf 13355835527)) (node (lf 10994736874783047434250) (lf 12885426200) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 47834326425623) (lf 882810540257738772) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980598971) (lf 846753699786424332) (lf 16980598971) (lf 16980598971))) (node (node (lf 26939175854093) (lf 102265857007674) (lf 1062968271932588092) (lf 26939175854093)) (node (lf 11437512784544503578646) (lf 11678318638) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 106994141370981130044981282) (lf 1099000915765919782) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 990873288056373268) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282159239) (lf 963877535123947578) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 119860592590926) (lf 1581121) (lf 1581121)) (node (lf 16040943787) (lf 945863686705791044) (lf 16040943787) (lf 16040943787)) (node (lf 3195179) (lf 107756703318052) (lf 3195179) (lf 3195179))) (node (node (lf 221207) (lf 92368641097744) (lf 221207) (lf 221207)) (node (lf 15906611397) (lf 1135039055815114836) (lf 15906611397) (lf 15906611397)) (node (lf 16443662515) (lf 134155384815720) (lf 16443662515) (lf 16443662515)) (node (lf 3359067) (lf 1098969576328527910) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 1098997067475222566) (lf 1106053)) (node (lf 2214830105) (lf 9150368766067990708240) (lf 2214830105) (lf 2214830105)) (node (lf 131405532717199) (lf 122604673957896) (lf 131405532717199) (lf 131405532717199)) (node (lf 136355885498596) (lf 74770012209160) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5033271307) (lf 1335320) (lf 129756868476976) (lf 5033271307)) (node (lf 131403384938639) (lf 119852807913496) (lf 131403384938639) (lf 131403384938639)) (node (lf 67626072694859) (lf 12818186276) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245789) (lf 8707664920497642422284) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1543675923) (lf 13087752250) (lf 990899677141106756) (lf 1543675923)) (node (lf 32439015923739) (lf 113260972638286) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258181) (lf 14965932080) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 9002857866071852417044) (lf 3227907) (lf 3227907))) (node (node (lf 12550643867) (lf 117658683621460) (lf 12550643867) (lf 12550643867)) (node (lf 11953940565910645915652) (lf 8855274920576303972398) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1957999) (lf 1098987168514752575) (lf 1957999) (lf 1957999)) (node (lf 3522875) (lf 118759872757796) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3375481) (lf 1098997067743658026) (lf 872488965)) (node (lf 352291) (lf 8855364976076177129488) (lf 352291) (lf 352291)) (node (lf 63228026216531) (lf 860280996711710732) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781943) (lf 1062924286098276360) (lf 16577781943) (lf 16577781943))) (node (node (lf 1206980094371930122) (lf 138549404860440) (lf 9002902918560800620594) (lf 1206980094371930122)) (node (lf 32439284424723) (lf 105563585773596) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725718605909) (lf 122609640030244) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345000124) (lf 9003074034455920082956) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7748434236364146507923) (lf 16107724912) (lf 9003002010946742485066) (lf 7748434236364146507923)) (node (lf 1548349) (lf 113261375242286) (lf 1548349) (lf 1548349)) (node (lf 7986798663) (lf 1004411580500721714) (lf 7986798663) (lf 7986798663)) (node (lf 3490065) (lf 81370840432660) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736280084) (lf 1135026965952036954) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13356277897) (lf 864793388674187322) (lf 13356277897) (lf 13356277897)) (node (lf 8855513644349823500462) (lf 14497079376) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3211591) (lf 118760812396580) (lf 3211591) (lf 3211591)))) (node (node (node (lf 882786900221427845) (lf 3441023) (lf 103361072824368) (lf 882786900221427845)) (node (lf 127005875364007) (lf 927827290380009496) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327135158341) (lf 1099000914021089292) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249018073) (lf 666609713080860684) (lf 17249018073) (lf 17249018073))) (node (node (lf 5301985295) (lf 981891931620196380) (lf 9002893916859104002108) (lf 5301985295)) (node (lf 4093943829) (lf 8855301932278463594524) (lf 4093943829) (lf 4093943829)) (node (lf 8657805393) (lf 1004406082137194534) (lf 8657805393) (lf 8657805393)) (node (lf 2056431) (lf 7748380189865518874644) (lf 2056431) (lf 2056431))) (node (node (lf 10000416900) (lf 107214598209590) (lf 120960775422044) (lf 10000416900)) (node (lf 138551351550138) (lf 119859250413626) (lf 138551351550138) (lf 138551351550138)) (node (lf 1925227) (lf 1004411581171810364) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 846767993437601828) (lf 3490079) (lf 3490079))) (node (node (lf 103914386137229) (lf 6420169578360718196752) (lf 103914386137229) (lf 103914386137229)) (node (lf 14698537163) (lf 1080977167783460942) (lf 14698537163) (lf 14698537163)) (node (lf 16175186156) (lf 122610312216668) (lf 16175186156) (lf 16175186156)) (node (lf 3293521) (lf 134154915053604) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1122313) (lf 837759150552727568) (lf 111056043720752) (lf 1122313)) (node (lf 129204361715851) (lf 14630469656) (lf 129204361715851) (lf 129204361715851)) (node (lf 1540295949585793046) (lf 122605479264276) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16846250171) (lf 1062926485121433612) (lf 16846250171) (lf 16846250171))) (node (node (lf 44531361882121) (lf 11275624532) (lf 891820483728162884) (lf 44531361882121)) (node (lf 16577388723) (lf 13825802318) (lf 16577388723) (lf 16577388723)) (node (lf 1876163) (lf 891817740988891178) (lf 1876163) (lf 1876163)) (node (lf 1056889) (lf 6936777493816350752788) (lf 1056889) (lf 1056889))) (node (node (lf 10330320810210796666888) (lf 1116994973108994106) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11806492703664705503264) (lf 14630469716) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 9224444023324234301610) (lf 107764958167108) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359023) (lf 14495907876) (lf 3359023) (lf 3359023))) (node (node (lf 1319067) (lf 100065222246416) (lf 1319067) (lf 1319067)) (node (lf 129757137682628) (lf 122609103093823) (lf 129757137682628) (lf 129757137682628)) (node (lf 16846315699) (lf 6272523563778688778248) (lf 16846315699) (lf 16846315699)) (node (lf 3318163) (lf 9002857875967457067046) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 93463857463338) (lf 1597573)) (node (lf 2214797329) (lf 7084387473004291375120) (lf 2214797329) (lf 2214797329)) (node (lf 1071978770998050958) (lf 105012488110088) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147495) (lf 990866690986508296) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403029131) (lf 107214597963800) (lf 1098999263142838320) (lf 10403029131)) (node (lf 1071961176664227982) (lf 1080983764853276696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12765696388745191309338) (lf 105015977410596) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 139105067049149) (lf 7453367388276404027404) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5570224147) (lf 13087801408) (lf 9003074065242245660740) (lf 5570224147)) (node (lf 103916399648923) (lf 117659019165780) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315693605) (lf 122610311200816) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 972885281584218132) (lf 3178761) (lf 3178761))) (node (node (lf 12550627467) (lf 119859854393428) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 8043645202929371578414) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 122609103142986) (lf 7584210991) (lf 7584210991)) (node (lf 3440961) (lf 1098981670956531748) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3539321) (lf 97861903990832) (lf 1409392645)) (node (lf 1466531) (lf 981863889644453904) (lf 1466531) (lf 1466531)) (node (lf 102158438020455122562727954) (lf 1004406080392364044) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528440393833) (lf 846751502105542664) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9731940491) (lf 10469269532) (lf 97863514849330) (lf 9731940491)) (node (lf 133603213598867) (lf 119857237147676) (lf 133603213598867) (lf 133603213598867)) (node (lf 6241820701) (lf 122610311200804) (lf 6241820701) (lf 6241820701)) (node (lf 1056891) (lf 882786895388770324) (lf 1056891) (lf 1056891))) (node (node (lf 5704425491) (lf 16913031292) (lf 120960775323728) (lf 5704425491)) (node (lf 4094124061) (lf 136351119769646) (lf 4094124061) (lf 4094124061)) (node (lf 16577781959) (lf 118760075051058) (lf 16577781959) (lf 16577781959)) (node (lf 3424537) (lf 8117513229723985657876) (lf 3424537) (lf 3424537))) (node (node (lf 86322065875085) (lf 702640708586242064) (lf 86322065875085) (lf 86322065875085)) (node (lf 118760544960648) (lf 9150666026733141884986) (lf 118760544960648) (lf 118760544960648)) (node (lf 62129856913457) (lf 12818645072) (lf 62129856913457) (lf 62129856913457)) (node (lf 3342663) (lf 115454224498724) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 1335363) (lf 909834881834975280) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 1376280) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132995510293) (lf 1004393986301149204) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615723) (lf 666609716033650700) (lf 8389615723) (lf 8389615723))) (node (node (lf 13892722831) (lf 1376291) (lf 990895278289190972) (lf 13892722831)) (node (lf 1387172460931465252) (lf 8855364982673246896156) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 193522637176864) (lf 1004413778718703654) (lf 193522637176864) (lf 193522637176864)) (node (lf 2023647) (lf 801722100888240148) (lf 2023647) (lf 2023647))) (node (node (lf 1677910035) (lf 1080971125167358006) (lf 1099008059235991656) (lf 1677910035)) (node (lf 532543) (lf 113262583201856) (lf 532543) (lf 532543)) (node (lf 7449960523) (lf 122610043551804) (lf 7449960523) (lf 7449960523)) (node (lf 3227941) (lf 93461709930532) (lf 3227941) (lf 3227941))) (node (node (lf 6936696433977169445004) (lf 702640712344371216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15772246155) (lf 9150666037728258162766) (lf 15772246155) (lf 15772246155)) (node (lf 1990771) (lf 134154915668084) (lf 1990771) (lf 1990771)) (node (lf 3391829) (lf 134148204068900) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1188963496369373188) (lf 927848735286345744) (lf 115454224498736) (lf 1188963496369373188)) (node (lf 1053944578863022218) (lf 864786790262095896) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 119311441649815) (lf 122610043224084) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732084797) (lf 972868788372684812) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 82209907356971112272592904) (lf 119859855032410) (lf 9002920942854914785348) (lf 82209907356971112272592904)) (node (lf 9076653868811560468630) (lf 16107503728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 1004423674591936554) (lf 1892547) (lf 1892547)) (node (lf 1056833) (lf 972875385979420692) (lf 1056833) (lf 1056833))) (node (node (lf 1261025489527685128) (lf 963875884313002048) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1597507) (lf 119861129461846) (lf 1597507) (lf 1597507)) (node (lf 1639371844329750628) (lf 1099000917779185732) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3211569) (lf 134148203610148) (lf 3211569) (lf 3211569))) (node (node (lf 1826977) (lf 9664364560) (lf 1826977) (lf 1826977)) (node (lf 1062970471896088716) (lf 1004384089891045384) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8389566579) (lf 8117197971152999383048) (lf 8389566579) (lf 8389566579)) (node (lf 3473761) (lf 8707745999584586399782) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 90117) (lf 3195235) (lf 8117459196424061763622) (lf 90117)) (node (lf 1237135) (lf 138548129792016) (lf 1237135) (lf 1237135)) (node (lf 61028331806791) (lf 105012487651336) (lf 61028331806791) (lf 61028331806791)) (node (lf 8389566549) (lf 6567707497755597504520) (lf 8389566549) (lf 8389566549))) (node (node (lf 9731907717) (lf 1080971122617221136) (lf 134148203872304) (lf 9731907717)) (node (lf 25841409253391) (lf 105558753935384) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798001593970114710) (lf 1062972117538930708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68726792364093) (lf 846753699786522636) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 720655664502898824) (lf 11678277678) (lf 1098986069003206724) (lf 720655664502898824)) (node (lf 12886393000) (lf 1080959579355742254) (lf 12886393000) (lf 12886393000)) (node (lf 1990851) (lf 107764957872176) (lf 1990851) (lf 1990851)) (node (lf 17249018049) (lf 7305757411287486660628) (lf 17249018049) (lf 17249018049))) (node (node (lf 3959660571) (lf 981897979403911246) (lf 3959660571) (lf 3959660571)) (node (lf 1614019) (lf 138553095848026) (lf 1614019) (lf 1614019)) (node (lf 16175177963) (lf 1004418178912763974) (lf 16175177963) (lf 16175177963)) (node (lf 3522869) (lf 118759201587236) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204363) (lf 3457393) (lf 9002857878166480322602) (lf 1204363)) (node (lf 532513) (lf 8043645186436697161744) (lf 532513) (lf 532513)) (node (lf 62127843434513) (lf 1099000913752653832) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130803) (lf 801715503818473480) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624369291) (lf 113260637044760) (lf 846774591849726002) (lf 13624369291)) (node (lf 62126769446929) (lf 819747501627588636) (lf 62126769446929) (lf 62126769446929)) (node (lf 9224371956933029675162) (lf 122608834625572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224522429) (lf 118756651696140) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12013707411) (lf 14362632278) (lf 9002956972751445442630) (lf 12013707411)) (node (lf 138001260109995) (lf 1080983768611553370) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676933) (lf 134153237332016) (lf 15906676933) (lf 15906676933)) (node (lf 3195149) (lf 7748524305053594992660) (lf 3195149) (lf 3195149))) (node (node (lf 51129505521677) (lf 138551552344148) (lf 51129505521677) (lf 51129505521677)) (node (lf 14430101703) (lf 1080959575597416494) (lf 14430101703) (lf 14430101703)) (node (lf 16175194319) (lf 111063493050442) (lf 16175194319) (lf 16175194319)) (node (lf 3178821) (lf 107759119400996) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 1098976173398310960) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 9298140877041540218896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981902380672499858) (lf 105012756348940) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1693423836756607080) (lf 990866690986868744) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 10537246853) (lf 878301993364799516) (lf 990889781536456754) (lf 10537246853)) (node (lf 8929061901273685835922) (lf 8855220867485170778140) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832853149) (lf 134153237332004) (lf 14832853149) (lf 14832853149)) (node (lf 14093889000144529899582) (lf 990873288056274964) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 5704458261) (lf 981891932828155950) (lf 129749620686928) (lf 5704458261)) (node (lf 68723839311901) (lf 12214501430) (lf 68723839311901) (lf 68723839311901)) (node (lf 66528037642341) (lf 122607492726834) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440925) (lf 1098997066267262996) (lf 3440925) (lf 3440925))) (node (node (lf 121508719730843) (lf 927820693310210064) (lf 121508719730843) (lf 121508719730843)) (node (lf 58829979639883) (lf 1080969471202066496) (lf 58829979639883) (lf 58829979639883)) (node (lf 70926084153393) (lf 134155384815696) (lf 70926084153393) (lf 70926084153393)) (node (lf 3359055) (lf 134148203872292) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208302727) (lf 878287698908119056) (lf 107759119401008) (lf 11208302727)) (node (lf 58827831894059) (lf 11677319192) (lf 58827831894059) (lf 58827831894059)) (node (lf 12544308438262509764628) (lf 1004400583371014164) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980599027) (lf 9002677717688710758412) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892968591) (lf 107214062026798) (lf 9002956967253887303740) (lf 13892968591)) (node (lf 65424633258023) (lf 8855419025868775440412) (lf 65424633258023) (lf 65424633258023)) (node (lf 876647) (lf 122606687420454) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 81369229557780) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838921751) (lf 927843788759089210) (lf 5838921751) (lf 5838921751)) (node (lf 1564859) (lf 136352327729216) (lf 1564859) (lf 1564859)) (node (lf 15906726091) (lf 1004413780731969604) (lf 15906726091) (lf 15906726091)) (node (lf 3227943) (lf 990885382684229668) (lf 3227943) (lf 3227943))) (node (node (lf 8117414157133615890572) (lf 783718703803252752) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15906611403) (lf 1117012562409111636) (lf 15906611403) (lf 15906611403)) (node (lf 16577896691) (lf 129755190755432) (lf 16577896691) (lf 16577896691)) (node (lf 3424599) (lf 945847186716229670) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155655) (lf 3178857) (lf 9002956955159259398182) (lf 155655)) (node (lf 1826959) (lf 783705505637187600) (lf 1826959) (lf 1826959)) (node (lf 12322920480632667160590) (lf 909832137216704520) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1135043461982863588) (lf 666607518621007880) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1138699) (lf 107212852920344) (lf 1098993765584617520) (lf 1138699)) (node (lf 96218744414351) (lf 981897974504865816) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398278219) (lf 122606686879780) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 990868890009862156) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 87970662170760) (lf 12214362166) (lf 9002956971651933814852) (lf 87970662170760)) (node (lf 16644571304) (lf 1080966176425508922) (lf 16644571304) (lf 16644571304)) (node (lf 1876069) (lf 111063492804656) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 8117414150532183326740) (lf 3187075) (lf 3187075))) (node (node (lf 6107389979) (lf 1117005968225271886) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 7084369475098456277038) (lf 1613893) (lf 1613893)) (node (lf 16980517101) (lf 122608834904134) (lf 16980517101) (lf 16980517101)) (node (lf 3522871) (lf 1098976173398310948) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3178869) (lf 8707746001783609655338) (lf 1597587)) (node (lf 105563922071696) (lf 927820693713305616) (lf 105563922071696) (lf 105563922071696)) (node (lf 50033618231379) (lf 122604942032908) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 945830694041813000) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944059559941) (lf 131952334995480) (lf 9002857882564526833714) (lf 15944059559941)) (node (lf 1369155863667154960) (lf 95667980976156) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 6241869909) (lf 12818448420) (lf 6241869909) (lf 6241869909)) (node (lf 139104127525053) (lf 118756651892748) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12013756563) (lf 16107044899) (lf 8117513259410799607882) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 100067235512366) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7986815079) (lf 882810542271004722) (lf 7986815079) (lf 7986815079)) (node (lf 3375377) (lf 945837291111841812) (lf 3375377) (lf 3375377))) (node (node (lf 51131384569869) (lf 1135024766928781398) (lf 51131384569869) (lf 51131384569869)) (node (lf 14430036103) (lf 864791189650931766) (lf 14430036103) (lf 14430036103)) (node (lf 16040911055) (lf 1099000918181838922) (lf 16040911055) (lf 16040911055)) (node (lf 3293509) (lf 990900775847247908) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 103359462211632) (lf 10000375941)) (node (lf 100616656707719) (lf 10469212184) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132995625029) (lf 1004423672578670604) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956283609) (lf 9002956938666584981512) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5301739535) (lf 107212853379100) (lf 9003074055346641010738) (lf 5301739535)) (node (lf 3422855189) (lf 7600923335263932383260) (lf 3422855189) (lf 3422855189)) (node (lf 1827035) (lf 860285396503117862) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 747678905225494548) (lf 2105567) (lf 2105567))) (node (node (lf 85771907383428) (lf 864791194952532022) (lf 990907373722501202) (lf 85771907383428)) (node (lf 139100906021021) (lf 138550679928886) (lf 139100906021021) (lf 139100906021021)) (node (lf 1621361843598311524) (lf 1099000916571226162) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3408159) (lf 9003074038853966594068) (lf 3408159) (lf 3408159))) (node (node (lf 103914654638221) (lf 1134986279256260624) (lf 103914654638221) (lf 103914654638221)) (node (lf 12175256455500754599946) (lf 9150666030031676768320) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 111225898279995991730552880) (lf 1062972121699680338) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3539279) (lf 120960775323684) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208417415) (lf 878297594512916496) (lf 118760543928368) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 13825064984) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1540295949585891398) (lf 1004410478975811604) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 16846315739) (lf 76971182948364) (lf 16846315739) (lf 16846315739))) (node (node (lf 26939175854089) (lf 105564391891008) (lf 1098997068951617596) (lf 26939175854089)) (node (lf 11437512784544503480342) (lf 12215189558) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1892581) (lf 122606955397162) (lf 1892581) (lf 1892581)) (node (lf 1056893) (lf 81370840170516) (lf 1056893) (lf 1056893))) (node (node (lf 14429642887) (lf 981891933633462330) (lf 14429642887) (lf 14429642887)) (node (lf 11806208975238779502624) (lf 131955220676686) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16846250187) (lf 1004418178778546244) (lf 16846250187) (lf 16846250187)) (node (lf 3244331) (lf 108856349163556) (lf 3244331) (lf 3244331))) (node (node (lf 221199) (lf 1080956279210246160) (lf 221199) (lf 221199)) (node (lf 14832672909) (lf 9298239996915272777818) (lf 14832672909) (lf 14832672909)) (node (lf 16577880275) (lf 1099008066416705644) (lf 16577880275) (lf 16577880275)) (node (lf 3391835) (lf 6936777503711955402790) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 801734195516145706) (lf 1138821)) (node (lf 2214830097) (lf 9297942718657935556624) (lf 2214830097) (lf 2214830097)) (node (lf 131405532684431) (lf 1004418174752014344) (lf 131405532684431) (lf 131405532684431)) (node (lf 138554908754148) (lf 801715503818375176) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 2885902347) (lf 1597464) (lf 134154915053616) (lf 2885902347)) (node (lf 855780147877691534) (lf 131948912214040) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 67626072629275) (lf 14965669924) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067245757) (lf 9002812825677532119052) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1812111379) (lf 12885426211) (lf 9003002007648207601732) (lf 1812111379)) (node (lf 67623924949035) (lf 1080977171541786702) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258149) (lf 122609640030256) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 7305793440084505690132) (lf 3285391) (lf 3285391))) (node (node (lf 14698127515) (lf 117660831105108) (lf 14698127515) (lf 14698127515)) (node (lf 11953940565910645915652) (lf 7600923345159537033262) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584211051) (lf 1098987173548294214) (lf 7584211051) (lf 7584211051)) (node (lf 3350935) (lf 990895278289027108) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 9003001993354556440618) (lf 1409359877)) (node (lf 417827) (lf 9150512881256066826256) (lf 417827) (lf 417827)) (node (lf 63228026183699) (lf 1004396184787566604) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577650871) (lf 1098953083654111240) (lf 16577650871) (lf 16577650871))) (node (node (lf 1206980094170578948) (lf 138551552344088) (lf 8707773027779420438578) (lf 1206980094170578948)) (node (lf 102816619585683) (lf 113260167282716) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398294557) (lf 14497079332) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513899808129212) (lf 81367081975828) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1220629) (lf 16644333688) (lf 9003074068540780544074) (lf 1220629)) (node (lf 4362575931) (lf 11677630510) (lf 4362575931) (lf 4362575931)) (node (lf 6912794663) (lf 909832140035276850) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 1062930883168305172) (lf 3522833) (lf 3522833))) (node (node (lf 85837127663781805736280076) (lf 1117024659922944112) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14564253833) (lf 8855301948771138011194) (lf 14564253833) (lf 14564253833)) (node (lf 1974385) (lf 14967046224) (lf 1974385) (lf 1974385)) (node (lf 3227975) (lf 990902974870536228) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 3473791) (lf 1062952873400696880) (lf 1105927)) (node (lf 6715398561535624495238) (lf 85767544340504) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 46734814781461) (lf 105013292859412) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315284696) (lf 666609713886167052) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 9731956875) (lf 1080953531236483100) (lf 972886383780216892) (lf 9731956875)) (node (lf 7852236837) (lf 9298023790048298139676) (lf 7852236837) (lf 7852236837)) (node (lf 6241787937) (lf 1004410480183771174) (lf 6241787937) (lf 6241787937)) (node (lf 2056415) (lf 9002758786880050085908) (lf 2056415) (lf 2056415))) (node (node (lf 85771907383428) (lf 963877534855512118) (lf 1098999269853921372) (lf 85771907383428)) (node (lf 1135012671898730652) (lf 131953878499386) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8255283307) (lf 1004413780195098684) (lf 8255283307) (lf 8255283307)) (node (lf 3522847) (lf 91264834125860) (lf 3522847) (lf 3522847))) (node (node (lf 121506572181645) (lf 6715317483540607893520) (lf 121506572181645) (lf 121506572181645)) (node (lf 15772278987) (lf 1135020364117213262) (lf 15772278987) (lf 15772278987)) (node (lf 140753663541484) (lf 14967046248) (lf 140753663541484) (lf 140753663541484)) (node (lf 3162451) (lf 120953259130916) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13745036271621) (lf 878304191582781456) (lf 118760812396592) (lf 13745036271621)) (node (lf 837765199679471754) (lf 16107044888) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119311441748167) (lf 945860935041040404) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 1098955282677268492) (lf 16846119099) (lf 16846119099))) (node (node (lf 44532435656717) (lf 13087604820) (lf 8117459212916736180292) (lf 44532435656717)) (node (lf 12282290327) (lf 1376340) (lf 12282290327) (lf 12282290327)) (node (lf 1876131) (lf 105014769614890) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 7231925398996240449556) (lf 8658034753) (lf 8658034753))) (node (node (lf 10330320810210796666888) (lf 1135014320964337722) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12953559201) (lf 16107044948) (lf 12953559201) (lf 12953559201)) (node (lf 1941613) (lf 122608700686404) (lf 1941613) (lf 1941613)) (node (lf 3506479) (lf 120952453464100) (lf 3506479) (lf 3506479))) (node (node (lf 1319063) (lf 102264245534736) (lf 1319063) (lf 1319063)) (node (lf 120959836651660) (lf 14965932095) (lf 120959836651660) (lf 120959836651660)) (node (lf 16309182643) (lf 6567671468958578475016) (lf 16309182643) (lf 16309182643)) (node (lf 3375457) (lf 882796791798988838) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 118758664699946) (lf 1138823)) (node (lf 4362346521) (lf 8855274904083629555728) (lf 4362346521) (lf 4362346521)) (node (lf 1071978770998018190) (lf 122604674154504) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147479) (lf 1098953083654012936) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476770955) (lf 102265520603160) (lf 129749620686896) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 1135026961187029016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510733439179) (lf 122608163455012) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719085) (lf 882782498147827724) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5570256915) (lf 13825761358) (lf 9002920943954426413126) (lf 5570256915)) (node (lf 138001394393267) (lf 131952670539860) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852564549) (lf 12818645040) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 8117450179329202356244) (lf 3211529) (lf 3211529))) (node (node (lf 14698111115) (lf 131952334995540) (lf 14698111115) (lf 14698111115)) (node (lf 56630687948871) (lf 8855301942174068244526) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449960495) (lf 1004418179181199434) (lf 7449960495) (lf 7449960495)) (node (lf 3473729) (lf 107757508788260) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 118759201587248) (lf 2483134469)) (node (lf 1315106069256880132) (lf 1080943082922999824) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 133605361377491) (lf 1004410478438940684) (lf 133605361377491) (lf 133605361377491)) (node (lf 70926621122665) (lf 882780299124572168) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537246859) (lf 10940022812) (lf 1062947375842721842) (lf 10537246859)) (node (lf 837769598262853778) (lf 131951865233436) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8389369885) (lf 12818645028) (lf 8389369885) (lf 8389369885)) (node (lf 1056887) (lf 891794094777729044) (lf 1056887) (lf 1056887))) (node (node (lf 1946361877) (lf 878301994572759086) (lf 14496366672) (lf 1946361877)) (node (lf 8389107771) (lf 138550143057966) (lf 8389107771) (lf 8389107771)) (node (lf 16577781927) (lf 122610043469874) (lf 16577781927) (lf 16577781927)) (node (lf 3490073) (lf 9002956945263654748180) (lf 3490073) (lf 3490073))) (node (node (lf 103914386186389) (lf 92368640606224) (lf 103914386186389) (lf 103914386186389)) (node (lf 13289160840) (lf 927847081992372288) (lf 13289160840) (lf 13289160840)) (node (lf 62129722695761) (lf 14966128720) (lf 62129722695761) (lf 62129722695761)) (node (lf 3162443) (lf 14496170020) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764803079) (lf 117660831105059) (lf 107757508788272) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 11274977304) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327672045589) (lf 860280997248581652) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615707) (lf 972858892767887372) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745222795) (lf 1376419) (lf 103361072988220) (lf 11745222795)) (node (lf 1387172460931465236) (lf 981870486714220572) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 1585337443753263136) (lf 1004418176765280294) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 2023615) (lf 846758097833033748) (lf 2023615) (lf 2023615))) (node (node (lf 1677910023) (lf 1116992774085738550) (lf 1677910023) (lf 1677910023)) (node (lf 516155) (lf 12885590080) (lf 516155) (lf 516155)) (node (lf 8255266891) (lf 122608163815484) (lf 8255266891) (lf 8255266891)) (node (lf 3309861) (lf 801734195516096548) (lf 3309861) (lf 3309861))) (node (node (lf 8117288054694580748428) (lf 8043483056850111528976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8634058124478159274122) (lf 9298239990318203011150) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 134155385634932) (lf 7852679251) (lf 7852679251)) (node (lf 3424597) (lf 1099008059235991588) (lf 3424597) (lf 3424597)))) (node (node (node (lf 92918464454791) (lf 107212048072720) (lf 14496170032) (lf 92918464454791)) (node (lf 8633913991695749628042) (lf 927837185984806936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9076798002144061571270) (lf 990896931314827284) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926889558109) (lf 7231889365801174908940) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 82209907429036952849072140) (lf 131952670957680) (lf 118760409792580) (lf 82209907429036952849072140)) (node (lf 12953510057) (lf 16644374648) (lf 12953510057) (lf 12953510057)) (node (lf 1892515) (lf 105014769811498) (lf 1892515) (lf 1892515)) (node (lf 17249050873) (lf 801722104512135188) (lf 17249050873) (lf 17249050873))) (node (node (lf 1261025489527668744) (lf 1080969474624847936) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 565315) (lf 131955757547606) (lf 565315) (lf 565315)) (node (lf 1639378441600868458) (lf 909835989198389318) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3244337) (lf 846774590507466788) (lf 3244337) (lf 3244337))) (node (node (lf 1269911) (lf 117657408552976) (lf 1269911) (lf 1269911)) (node (lf 129757137633420) (lf 105012487553032) (lf 129757137633420) (lf 129757137633420)) (node (lf 68727597867093) (lf 8707493781512778776584) (lf 68727597867093) (lf 68727597867093)) (node (lf 3490145) (lf 9002893904764476096550) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3228003) (lf 118758396526630) (lf 286725)) (node (lf 1564823) (lf 6715398548333900709904) (lf 1564823) (lf 1564823)) (node (lf 44535523106831) (lf 122604673695752) (lf 44535523106831) (lf 44535523106831)) (node (lf 112434676557187077582389332) (lf 6936642379230459625480) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11342520453) (lf 1116982327450206224) (lf 118761349333040) (lf 11342520453)) (node (lf 61026049810471) (lf 1080969471201902616) (lf 61026049810471) (lf 61026049810471)) (node (lf 16711885015) (lf 1098983322371915796) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658419804) (lf 882782497342357516) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 720655664502898824) (lf 13087653934) (lf 972892981386952772) (lf 720655664502898824)) (node (lf 16644571318) (lf 963870387090407478) (lf 16644571318) (lf 16644571318)) (node (lf 1990819) (lf 122608700391472) (lf 1990819) (lf 1990819)) (node (lf 17248952513) (lf 7453331363877431509012) (lf 17248952513) (lf 17248952513))) (node (node (lf 6107144219) (lf 981897981551394894) (lf 6107144219) (lf 6107144219)) (node (lf 1630403) (lf 136355548954736) (lf 1630403) (lf 1630403)) (node (lf 16980484331) (lf 122610043633734) (lf 16980484331) (lf 16980484331)) (node (lf 3359031) (lf 990889780730806308) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3482023) (lf 7453367404769078444074) (lf 1335435)) (node (lf 10805813393) (lf 8855301925681393827856) (lf 10805813393) (lf 10805813393)) (node (lf 7583965201) (lf 860268902083624972) (lf 7583965201) (lf 7583965201)) (node (lf 16712130791) (lf 846751500763267080) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624500363) (lf 113254932701208) (lf 972880885550907442) (lf 13624500363)) (node (lf 1369129474381430800) (lf 92369446404124) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 9224371956933029609626) (lf 111063492804644) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527069) (lf 990868890010124300) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14161191059) (lf 14362894422) (lf 118760544206918) (lf 14161191059)) (node (lf 138001260044443) (lf 1117024660258488432) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443547845) (lf 134155384815664) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 9002902902068126203924) (lf 3244301) (lf 3244301))) (node (node (lf 33537050976269) (lf 1080981569252753494) (lf 33537050976269) (lf 33537050976269)) (node (lf 15503843527) (lf 8855401021365870575662) (lf 15503843527) (lf 15503843527)) (node (lf 16175194287) (lf 122609103339594) (lf 16175194287) (lf 16175194287)) (node (lf 3195205) (lf 1062957271447273508) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 3441021) (lf 882808885621522480) (lf 9463472261)) (node (lf 100617059377319) (lf 9150666003643397701648) (lf 100617059377319) (lf 100617059377319)) (node (lf 1089988771729391762) (lf 1004418175020449804) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554777) (lf 74773770665992) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 702640716170477700) (lf 927831143905607708) (lf 9003001997752602951730) (lf 702640716170477700)) (node (lf 4094058533) (lf 819740899725983772) (lf 4094058533) (lf 4094058533)) (node (lf 139103053766813) (lf 134155384815652) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 81370840072212) (lf 2105595) (lf 2105595))) (node (node (lf 1946329093) (lf 1080971124630487086) (lf 1099008059235991632) (lf 1946329093)) (node (lf 8389107741) (lf 117659958689846) (lf 8389107741) (lf 8389107741)) (node (lf 13282196226605860044900) (lf 1062954527366152242) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490077) (lf 9003001981259928535060) (lf 3490077) (lf 3490077))) (node (node (lf 88521223348365) (lf 79170474541072) (lf 88521223348365) (lf 88521223348365)) (node (lf 50033081278475) (lf 1135012667535818816) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129454063665) (lf 122610043732050) (lf 62129454063665) (lf 62129454063665)) (node (lf 3440975) (lf 118761349333028) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13355786375) (lf 92369916657680) (lf 1062957271447273520) (lf 13355786375)) (node (lf 58827026554891) (lf 12214255640) (lf 58827026554891) (lf 58827026554891)) (node (lf 1761367) (lf 860290892853379092) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 76969035464716) (lf 16980599019) (lf 16980599019))) (node (node (lf 7600842263877932630150) (lf 100066833752118) (lf 990910677894529084) (lf 7600842263877932630150)) (node (lf 11437260579116744491030) (lf 9298140883638609985564) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 942183) (lf 1062972118746890278) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 945837291111579668) (lf 2105473) (lf 2105473))) (node (node (lf 12282159251) (lf 927848738104918074) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 138551351017536) (lf 1564855) (lf 1564855)) (node (lf 15906726059) (lf 107764957970500) (lf 15906726059) (lf 15906726059)) (node (lf 3309863) (lf 97859890708516) (lf 3309863) (lf 3309863))) (node (node (lf 270359) (lf 864783497096069136) (lf 270359) (lf 270359)) (node (lf 14832722061) (lf 1135026961187029076) (lf 14832722061) (lf 14832722061)) (node (lf 16846332147) (lf 129757338239080) (lf 16846332147) (lf 16846332147)) (node (lf 3490135) (lf 118758396264486) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155659) (lf 3211625) (lf 118758396723238) (lf 155659)) (node (lf 8191210140627507527822) (lf 7895990169053459496976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405532717255) (lf 1004413776705437704) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135043461982863588) (lf 8707529810309797806088) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1812045835) (lf 11275624472) (lf 120960775323696) (lf 1812045835)) (node (lf 131403384971431) (lf 1080977167783411736) (lf 131403384971431) (lf 131403384971431)) (node (lf 67626206978131) (lf 105014769303588) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792886373586534460) (lf 1062926485121531916) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 87970662154376) (lf 13087719478) (lf 118760409989188) (lf 87970662154376)) (node (lf 1531963) (lf 105564391243840) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 122609103093808) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 846758100785922068) (lf 3195139) (lf 3195139))) (node (node (lf 10537361555) (lf 1135020366734786638) (lf 10537361555) (lf 10537361555)) (node (lf 1459221260487139394) (lf 8855256906177794457646) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16980484325) (lf 1062958376529264710) (lf 16980484325) (lf 16980484325)) (node (lf 3359035) (lf 882808885621522468) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 118758664962090) (lf 7158066364012550996100)) (node (lf 303139) (lf 7896134284241535614992) (lf 303139) (lf 303139)) (node (lf 63227757764691) (lf 860278797688422412) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880247) (lf 118756382998536) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887580933094851559428) (lf 131954482479128) (lf 9002893911361545863218) (lf 9887580933094851559428)) (node (lf 1466419) (lf 100066027552796) (lf 1466419) (lf 1466419)) (node (lf 8389369947) (lf 14965932068) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345131228) (lf 1098997065730392076) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14161240211) (lf 16107462768) (lf 9002956974950468698186) (lf 14161240211)) (node (lf 9224227824150619963546) (lf 102266258800686) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047274567) (lf 1004410480989077554) (lf 7047274567) (lf 7047274567)) (node (lf 3440913) (lf 118757188567060) (lf 3440913) (lf 3440913))) (node (node (lf 85835946946058649289785356) (lf 1080983768276009050) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8486466157489704943750) (lf 8855301946572114755638) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911023) (lf 115461539381328) (lf 16040911023) (lf 16040911023)) (node (lf 3342661) (lf 1098987168514752548) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 118759872757808) (lf 13221601413)) (node (lf 127005875314855) (lf 783712100156669976) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327672045651) (lf 105012756545548) (lf 64327672045651) (lf 64327672045651)) (node (lf 17249018101) (lf 9003001974662858768392) (lf 17249018101) (lf 17249018101))) (node (node (lf 5301723147) (lf 963877533110681628) (lf 972885284268572732) (lf 5301723147)) (node (lf 7852154917) (lf 864776895999770652) (lf 7852154917) (lf 7852154917)) (node (lf 1827031) (lf 1004400584578973734) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 6936723450620822208532) (lf 2105535) (lf 2105535))) (node (node (lf 85771907383428) (lf 927841589735833654) (lf 9003002015344788996178) (lf 85771907383428)) (node (lf 139101174472861) (lf 105565599039546) (lf 139101174472861) (lf 139101174472861)) (node (lf 1621361844068098150) (lf 882810542942093372) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3440927) (lf 91262686642212) (lf 3440927) (lf 3440927))) (node (node (lf 121506840682637) (lf 756690508969115664) (lf 121506840682637) (lf 121506840682637)) (node (lf 12175328513094792527882) (lf 9298239982621621616704) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 140753663541484) (lf 1098993770618060882) (lf 140753663541484) (lf 140753663541484)) (node (lf 3211601) (lf 14496366628) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355901063) (lf 819744752043212816) (lf 990900775847247920) (lf 13355901063)) (node (lf 102816082649227) (lf 688152) (lf 102816082649227) (lf 102816082649227)) (node (lf 1540278906820018198) (lf 1004411578487455764) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16846315707) (lf 118756651335692) (lf 16846315707) (lf 16846315707))) (node (node (lf 18143082815497) (lf 113260973285454) (lf 9003002003250161090620) (lf 18143082815497)) (node (lf 12282388647) (lf 12483625018) (lf 12282388647) (lf 12282388647)) (node (lf 1925349) (lf 860285396771553322) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 1062930883168043028) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429905047) (lf 1080966176089964602) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601568) (lf 136353267253326) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250155) (lf 122610043617348) (lf 16846250155) (lf 16846250155)) (node (lf 3309867) (lf 111055640854564) (lf 3309867) (lf 3309867))) (node (node (lf 188431) (lf 1134999474738790416) (lf 188431) (lf 188431)) (node (lf 15906414733) (lf 122605479125012) (lf 15906414733) (lf 15906414733)) (node (lf 16577880243) (lf 5460866824533992112136) (lf 16577880243) (lf 16577880243)) (node (lf 3490139) (lf 801731998506172454) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 846770192460939306) (lf 1204357)) (node (lf 4362346525) (lf 7084369458605781860368) (lf 4362346525) (lf 4362346525)) (node (lf 1071978770998051014) (lf 122610043125768) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 138555110105316) (lf 846751500763168776) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5033517067) (lf 107214061027352) (lf 120953259130928) (lf 5033517067)) (node (lf 1071961176664260774) (lf 138546787287064) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12765561280206010400794) (lf 105015306240036) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 139105067180253) (lf 846753701128798220) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3422724115) (lf 12886237248) (lf 1062957271447568452) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 1117005968560816206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 14497079344) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 882786896194338836) (lf 3293443) (lf 3293443))) (node (node (lf 12550627475) (lf 119852807913507) (lf 12550627475) (lf 12550627475)) (node (lf 1876165) (lf 864786791604420654) (lf 1876165) (lf 1876165)) (node (lf 7584211047) (lf 1099000917913403462) (lf 7584211047) (lf 7584211047)) (node (lf 3375425) (lf 103361072824356) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 846774590507466800) (lf 2483101701)) (node (lf 1368227) (lf 9298086833846011674640) (lf 1368227) (lf 1368227)) (node (lf 102158438020456222141603906) (lf 105012756086796) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9150697582724241866934) (lf 8117369107938839773192) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1206980094371930116) (lf 92369916755996) (lf 9002920932959310135346) (lf 1206980094371930116)) (node (lf 133603213631667) (lf 10469670940) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605853) (lf 14967046180) (lf 68725718605853) (lf 68725718605853)) (node (lf 9335178535360133824700) (lf 801722100888141844) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 46730922074131) (lf 16644595832) (lf 990907372917112912) (lf 46730922074131)) (node (lf 35738222026781) (lf 117659421818926) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911047) (lf 105015306485810) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 1098959680724140052) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663780156267462668) (lf 1117024662070427760) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14564237449) (lf 9298023806540972556346) (lf 14564237449) (lf 14564237449)) (node (lf 62129856946225) (lf 120959097602128) (lf 62129856946225) (lf 62129856946225)) (node (lf 3260743) (lf 111057654333476) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1006706695) (lf 3506559) (lf 1098981670956531760) (lf 1006706695)) (node (lf 8486322024707362447522) (lf 1080949679992307736) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 64327135158293) (lf 122605478903828) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056315) (lf 6936642381429482881036) (lf 2056315) (lf 2056315))) (node (node (lf 9731956871) (lf 1116982328255512604) (lf 972888582803505212) (lf 9731956871)) (node (lf 7852236821) (lf 927827290783072284) (lf 7852236821) (lf 7852236821)) (node (lf 193522637176912) (lf 1004411579695415334) (lf 193522637176912) (lf 193522637176912)) (node (lf 2056383) (lf 765693303735009300) (lf 2056383) (lf 2056383))) (node (node (lf 10470203524) (lf 981891933365026870) (lf 129756868477032) (lf 10470203524)) (node (lf 138551150198940) (lf 136351925076026) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315742795) (lf 1004418178241675324) (lf 7315742795) (lf 7315742795)) (node (lf 3178789) (lf 118758396182564) (lf 3178789) (lf 3178789))) (node (node (lf 121508719730837) (lf 7084252365015470014480) (lf 121508719730837) (lf 121508719730837)) (node (lf 13893197963) (lf 8855419053356566134862) (lf 13893197963) (lf 13893197963)) (node (lf 17181843694) (lf 129756869156972) (lf 17181843694) (lf 17181843694)) (node (lf 3227987) (lf 1098999263142838308) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9739988966106397196292) (lf 864780748316999696) (lf 990902974870536240) (lf 9739988966106397196292)) (node (lf 1053944579064422562) (lf 16643981336) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 135804250415315) (lf 1004418175557320724) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298289549712696230074) (lf 7231871351402665394188) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 44533509398541) (lf 117659019796566) (lf 9002902928456405270596) (lf 44533509398541)) (node (lf 16577388711) (lf 14362673238) (lf 16577388711) (lf 16577388711)) (node (lf 1925351) (lf 118760074985514) (lf 1925351) (lf 1925351)) (node (lf 1056881) (lf 7305712375291212873748) (lf 1056881) (lf 1056881))) (node (node (lf 1261025489527685140) (lf 927847087293972544) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 17248559293) (lf 16643981396) (lf 17248559293) (lf 17248559293)) (node (lf 13429788193594314408036) (lf 1062972120760156228) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522863) (lf 6979715108) (lf 3522863) (lf 3522863))) (node (node (lf 1319055) (lf 105562780467216) (lf 1319055) (lf 1319055)) (node (lf 129755929673868) (lf 14966128703) (lf 129755929673868) (lf 129755929673868)) (node (lf 9224480056519836713138) (lf 6936606350433440595976) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3408225) (lf 7748515307749944885286) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1098971775351783466) (lf 1204359)) (node (lf 270361) (lf 7600923328666862616592) (lf 270361) (lf 270361)) (node (lf 8781650092016033906830) (lf 1062954524547579912) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 8707610875103090622472) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624254603) (lf 107214866432024) (lf 134148204068912) (lf 13624254603)) (node (lf 35737416622097) (lf 1117024657037197336) (lf 35737416622097) (lf 35737416622097)) (node (lf 138003542139083) (lf 107764957872164) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719037) (lf 972885281047347212) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5570453523) (lf 13826023502) (lf 118760544010310) (lf 5570453523)) (node (lf 103916399583387) (lf 136350717116500) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852564517) (lf 14966128688) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 8707745989688981749780) (lf 3293449) (lf 3293449))) (node (node (lf 14698373275) (lf 131954482479188) (lf 14698373275) (lf 14698373275)) (node (lf 47834057990151) (lf 9150449847353957941294) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449731119) (lf 118760813355082) (lf 7449731119) (lf 7449731119)) (node (lf 3506497) (lf 945863679390810148) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 990889780730806320) (lf 4630618117)) (node (lf 1368103) (lf 1134986279256752144) (lf 1368103) (lf 1368103)) (node (lf 120410953375891) (lf 891817738975625228) (lf 120410953375891) (lf 120410953375891)) (node (lf 1693423836756623476) (lf 7748515291257270468616) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 86321394720901) (lf 10469531676) (lf 1098976173398556722) (lf 86321394720901)) (node (lf 1089973376620322978) (lf 136349911810076) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718556701) (lf 14966128676) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 81369229459476) (lf 1007735) (lf 1007735))) (node (node (lf 46731190542357) (lf 927848737299611694) (lf 129756868477008) (lf 46731190542357)) (node (lf 68723570860061) (lf 102266795671606) (lf 68723570860061) (lf 68723570860061)) (node (lf 15503777959) (lf 990896933328093234) (lf 15503777959) (lf 15503777959)) (node (lf 3522841) (lf 990910675210174484) (lf 3522841) (lf 3522841))) (node (node (lf 121506572230805) (lf 9663873040) (lf 121506572230805) (lf 121506572230805)) (node (lf 14497136776) (lf 8855365002464456196160) (lf 14497136776) (lf 14497136776)) (node (lf 62129722695729) (lf 129755190755408) (lf 62129722695729) (lf 62129722695729)) (node (lf 3195211) (lf 120952453726244) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4765048839) (lf 89619861536784) (lf 945863679390810160) (lf 4765048839)) (node (lf 11342766217) (lf 131952670539800) (lf 11342766217) (lf 11342766217)) (node (lf 64327135043605) (lf 1004396185324437524) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615675) (lf 8117234002149041668108) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892706443) (lf 1376323) (lf 1062952873400860732) (lf 13892706443)) (node (lf 1387172460931350548) (lf 1080949679992766492) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 193522637078560) (lf 122610043371558) (lf 193522637078560) (lf 193522637078560)) (node (lf 1958111) (lf 882786895388868628) (lf 1958111) (lf 1958111))) (node (node (lf 3691192343) (lf 1116999922186387510) (lf 3691192343) (lf 3691192343)) (node (lf 516151) (lf 117660629778496) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 1099000917242314812) (lf 7181262891) (lf 7181262891)) (node (lf 3326245) (lf 846770192460890148) (lf 3326245) (lf 3326245))) (node (node (lf 8117414157133615939732) (lf 8855139796094808195088) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14832722117) (lf 981902372551442516) (lf 14832722117) (lf 14832722117)) (node (lf 7852679219) (lf 122610311299164) (lf 7852679219) (lf 7852679219)) (node (lf 3490133) (lf 846767993437683750) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9731907719) (lf 963877532305375248) (lf 120952453726256) (lf 9731907719)) (node (lf 1433647) (lf 1080959575597105176) (lf 1433647) (lf 1433647)) (node (lf 8191327264458147414166) (lf 1004423673115541524) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329366109) (lf 765688909446594572) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 82209907429036952849072136) (lf 131954482937968) (lf 990899676335702084) (lf 82209907429036952849072136)) (node (lf 16711688375) (lf 16912810108) (lf 16711688375) (lf 16711688375)) (node (lf 1990891) (lf 122606955855914) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 8707664924895688933396) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269787) (lf 1116998271643877440) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 136353804124246) (lf 581699) (lf 581699)) (node (lf 1639378441399517284) (lf 1004413780866187334) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3309873) (lf 882803388063301668) (lf 3309873) (lf 3309873))) (node (node (lf 1269903) (lf 119856431841296) (lf 1269903) (lf 1269903)) (node (lf 1695823) (lf 122604673597448) (lf 1695823) (lf 1695823)) (node (lf 8389599349) (lf 9002641686692668473352) (lf 8389599349) (lf 8389599349)) (node (lf 3514795) (lf 891803991053746214) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3309923) (lf 990883183661285414) (lf 548869)) (node (lf 1826967) (lf 6862972500923845558288) (lf 1826967) (lf 1826967)) (node (lf 12322920481182758551566) (lf 891817738707189768) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 139104933028083) (lf 7231790284410349322248) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11342585993) (lf 1135014318145765392) (lf 990907372917112880) (lf 11342585993)) (node (lf 91277957943850287122169870) (lf 113255335444504) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16644776150) (lf 1099000914557960212) (lf 16644776150) (lf 16644776150)) (node (lf 114852675792889672658419772) (lf 76971183046668) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 79724123619464) (lf 12214255651) (lf 8117513256112264724548) (lf 79724123619464)) (node (lf 16644489384) (lf 1080963977402253366) (lf 16644489384) (lf 16644489384)) (node (lf 1597603) (lf 108864469516336) (lf 1597603) (lf 1597603)) (node (lf 1157563659344281792) (lf 846758099175309332) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 3959644179) (lf 1080977171206242382) (lf 3959644179) (lf 3959644179)) (node (lf 1663171) (lf 138554572243056) (lf 1663171) (lf 1663171)) (node (lf 139104396091621) (lf 1004423676470984774) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424567) (lf 97863514603556) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3506545) (lf 882798990822244394) (lf 1597579)) (node (lf 12953329821) (lf 9150449830861283524624) (lf 12953329821) (lf 12953329821)) (node (lf 1513271052884099088) (lf 1004384090159480844) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130775) (lf 882780298319101960) (lf 16712130775) (lf 16712130775))) (node (node (lf 7453250302387237781643) (lf 113262784528408) (lf 8117414167024857743410) (lf 7453250302387237781643)) (node (lf 1369155863667154990) (lf 1080956280015552540) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 9224371956382669815962) (lf 122609103093796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527037) (lf 1098955282677628940) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12013723795) (lf 14631067738) (lf 9003002008747719229510) (lf 12013723795)) (node (lf 7010609527555859234970) (lf 1135039058768003184) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 134156258156740) (lf 860290894866645042) (lf 134156258156740) (lf 134156258156740)) (node (lf 3293453) (lf 7748542319452104507412) (lf 3293453) (lf 3293453))) (node (node (lf 51129237020685) (lf 1080981571400237142) (lf 51129237020685) (lf 51129237020685)) (node (lf 13893165191) (lf 9150666020136072118318) (lf 13893165191) (lf 13893165191)) (node (lf 16040943823) (lf 1062972121162809418) (lf 16040943823) (lf 16040943823)) (node (lf 3227973) (lf 1098986069003108388) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 3506557) (lf 891816085010481200) (lf 10000343173)) (node (lf 96218610196615) (lf 9298239956233342550032) (lf 96218610196615) (lf 96218610196615)) (node (lf 1089990970752647314) (lf 118760074739724) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130805) (lf 1062924286098538504) (lf 16712130805) (lf 16712130805))) (node (node (lf 1171471) (lf 927848736091652124) (lf 1062947375842918450) (lf 1171471)) (node (lf 4094058517) (lf 7084387479601361141788) (lf 4094058517) (lf 4094058517)) (node (lf 16980353181) (lf 860280998456541222) (lf 16980353181) (lf 16980353181)) (node (lf 2105591) (lf 1062930883167944724) (lf 2105591) (lf 2105591))) (node (node (lf 5704491029) (lf 1135014320159031342) (lf 990910679370924114) (lf 5704491029)) (node (lf 106115557187741) (lf 131953610063926) (lf 106115557187741) (lf 106115557187741)) (node (lf 13282196226605860044900) (lf 1062972119552196658) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522845) (lf 1062930883168501780) (lf 3522845) (lf 3522845))) (node (node (lf 103914654638229) (lf 981863889643962384) (lf 103914654638229) (lf 103914654638229)) (node (lf 58829174300683) (lf 8855401031261475225664) (lf 58829174300683) (lf 58829174300683)) (node (lf 111225898279995991999184976) (lf 1004423677276291154) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3457359) (lf 990907372917112868) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208351879) (lf 10939924496) (lf 1098986069003108400) (lf 11208351879)) (node (lf 10994736881380318601250) (lf 12482723864) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 65426781003847) (lf 1004406080929234964) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599003) (lf 801717702841630732) (lf 16980599003) (lf 16980599003))) (node (node (lf 1187857) (lf 107214598897718) (lf 118759873118268) (lf 1187857)) (node (lf 11437512784544503578662) (lf 9298239962830412316700) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 876579) (lf 1098983323579875366) (lf 876579) (lf 876579)) (node (lf 8658067577) (lf 118757188304916) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429642899) (lf 107214866645050) (lf 14429642899) (lf 14429642899)) (node (lf 1564847) (lf 13825114190) (lf 1564847) (lf 1564847)) (node (lf 16040943819) (lf 122608700489796) (lf 16040943819) (lf 16040943819)) (node (lf 3162411) (lf 103358119936036) (lf 3162411) (lf 3162411))) (node (node (lf 270351) (lf 927833891879370768) (lf 270351) (lf 270351)) (node (lf 15906463885) (lf 1117024657037197396) (lf 15906463885) (lf 15906463885)) (node (lf 16443662547) (lf 134153237332072) (lf 16443662547) (lf 16443662547)) (node (lf 3539287) (lf 990883183661023270) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 1062968270456193062) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 8855220860888101011472) (lf 1318945) (lf 1318945)) (node (lf 113813078204559) (lf 105012487913480) (lf 113813078204559) (lf 113813078204559)) (node (lf 138555110105330) (lf 9002677715489687502856) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 2885787659) (lf 13087604760) (lf 14496366640) (lf 2885787659)) (node (lf 131403384971407) (lf 1135020364117164056) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133398278171) (lf 122606955348004) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067245805) (lf 1098955282677366796) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1204243) (lf 12483584058) (lf 1098997069488488516) (lf 1204243)) (node (lf 33539064487979) (lf 1080969474960392256) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 12818448432) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 8707709960891962720276) (lf 3219847) (lf 3219847))) (node (node (lf 10537361547) (lf 1135020368882270286) (lf 10537361547) (lf 10537361547)) (node (lf 1459221259480481796) (lf 7084387489496965791790) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1135039063399416036) (lf 1062972120894373958) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3440955) (lf 103359462211620) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3252619) (lf 990885382684540970) (lf 1089541)) (node (lf 319523) (lf 8043708236831480463376) (lf 319523) (lf 319523)) (node (lf 63228026200147) (lf 1004393985764278284) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577781975) (lf 990866690986606600) (lf 16577781975) (lf 16577781975))) (node (node (lf 1206973497100812292) (lf 136350381572120) (lf 8117459203021131530290) (lf 1206973497100812292)) (node (lf 3959873587) (lf 102265050841116) (lf 3959873587) (lf 3959873587)) (node (lf 6241869853) (lf 115461539381284) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345131196) (lf 1062926485121990668) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14161436819) (lf 16107044931) (lf 1098997069891141706) (lf 14161436819)) (node (lf 9224227823600260169882) (lf 105564793733166) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274535) (lf 891817741525762098) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 990873288056635412) (lf 3457297) (lf 3457297))) (node (node (lf 85837127537679366701088780) (lf 1080983770423492698) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14564253893) (lf 9150666024534118629430) (lf 14564253893) (lf 14564253893)) (node (lf 16040714415) (lf 122609640030288) (lf 16040714415) (lf 16040714415)) (node (lf 3162439) (lf 111056043720740) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 990895278289027120) (lf 13221666949)) (node (lf 100617059360903) (lf 864776894657298456) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132995624981) (lf 122604942589964) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114393) (lf 1062924286098735112) (lf 16712114393) (lf 16712114393))) (node (node (lf 5301723143) (lf 981874339434151964) (lf 8117450201319434911804) (lf 5301723143)) (node (lf 7852154901) (lf 8043645193033766928412) (lf 7852154901) (lf 7852154901)) (node (lf 1827023) (lf 860290894061338662) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 7231871355800711905300) (lf 2056439) (lf 2056439))) (node (node (lf 10470203538) (lf 927848737836482614) (lf 1098993765584797778) (lf 10470203538)) (node (lf 105565801365660) (lf 12482936890) (lf 105565801365660) (lf 105565801365660)) (node (lf 1621361844068098148) (lf 1004410481660166204) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3473695) (lf 801731996492808228) (lf 3473695) (lf 3473695))) (node (node (lf 121508719763613) (lf 85771570872336) (lf 121508719763613) (lf 121508719763613)) (node (lf 12175328519691862294538) (lf 981897974504915022) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 140753663541484) (lf 1099000918718709842) (lf 140753663541484) (lf 140753663541484)) (node (lf 3244369) (lf 129756868476964) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13356032135) (lf 878301992559493136) (lf 1098987168514752560) (lf 13356032135)) (node (lf 129205167055019) (lf 14362001432) (lf 129205167055019) (lf 129205167055019)) (node (lf 1540295949585891350) (lf 1004413777510744084) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16846250203) (lf 990868890009763852) (lf 16846250203) (lf 16846250203))) (node (node (lf 26939175837705) (lf 113262785265742) (lf 1062952873401057340) (lf 26939175837705)) (node (lf 12282388631) (lf 12886278208) (lf 12282388631) (lf 12282388631)) (node (lf 1990885) (lf 882810541734133802) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 1098959680723877908) (lf 8658034801) (lf 8658034801))) (node (node (lf 963870385950048390) (lf 1080971125435793466) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 96718788228421268288176160) (lf 14362001492) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15772246187) (lf 1004423676336767044) (lf 15772246187) (lf 15772246187)) (node (lf 3326251) (lf 5369102372) (lf 3326251) (lf 3326251))) (node (node (lf 10551816850932691550222) (lf 95667175669776) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 15906611341) (lf 14965792804) (lf 15906611341) (lf 15906611341)) (node (lf 16846315731) (lf 630578717038575624) (lf 16846315731) (lf 16846315731)) (node (lf 3277149) (lf 972880884745601062) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 882798990016774186) (lf 1335429)) (node (lf 270365) (lf 8855256889685120040976) (lf 270365) (lf 270365)) (node (lf 999912930287337614) (lf 1004423672310235144) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023543) (lf 74772159692808) (lf 2023543) (lf 2023543))) (node (node (lf 9597722763) (lf 100066497314840) (lf 1062970465587003440) (lf 9597722763)) (node (lf 1071961176664260750) (lf 1080981565829988376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12765696388745191374874) (lf 122607492284452) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139105067180221) (lf 972880883000770572) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5570207763) (lf 12885450816) (lf 1098986069003403332) (lf 5570207763)) (node (lf 103916399648939) (lf 1135020367070330958) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693637) (lf 120959097602096) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 7748515297854340235284) (lf 3326211) (lf 3326211))) (node (node (lf 14698111123) (lf 119857706909780) (lf 14698111123) (lf 14698111123)) (node (lf 1613957) (lf 7896071250339426730030) (lf 1613957) (lf 1613957)) (node (lf 7584211023) (lf 111063492853834) (lf 7584211023) (lf 7584211023)) (node (lf 3408193) (lf 1062952873400696868) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 882803388063301680) (lf 4630585349)) (node (lf 1400995) (lf 963849490866536464) (lf 1400995) (lf 1400995)) (node (lf 102158438002440724053245970) (lf 860285394758287372) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2039929) (lf 9002812823478508863496) (lf 2039929) (lf 2039929))) (node (node (lf 86321394720907) (lf 107213659275292) (lf 118759201833010) (lf 86321394720907)) (node (lf 133602945163411) (lf 117658213859356) (lf 133602945163411) (lf 133602945163411)) (node (lf 8389369941) (lf 120959097602084) (lf 8389369941) (lf 8389369941)) (node (lf 9445872510601273245884) (lf 846758097832935444) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1946329107) (lf 16912769148) (lf 1098993765584617552) (lf 1946329107)) (node (lf 68723839311931) (lf 131953073193006) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911015) (lf 945860937054306354) (lf 16040911015) (lf 16040911015)) (node (lf 3375385) (lf 972892978165727252) (lf 3375385) (lf 3375385))) (node (node (lf 85837127663781805736230924) (lf 1135043458626453624) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14497136836) (lf 8855364999165921312826) (lf 14497136836) (lf 14497136836)) (node (lf 62129856913489) (lf 122610311200848) (lf 62129856913489) (lf 62129856913489)) (node (lf 3293511) (lf 1062960569982205988) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543577607) (lf 3539327) (lf 891820483057057840) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 1116978477548142616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327672045637) (lf 860278798225293332) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615731) (lf 7231790286609372577804) (lf 8389615731) (lf 8389615731))) (node (node (lf 11745239183) (lf 1135014318951071772) (lf 118759872921660) (lf 11745239183)) (node (lf 7852040213) (lf 8043708243428550230044) (lf 7852040213) (lf 7852040213)) (node (lf 193520221159456) (lf 909832139229970470) (lf 193520221159456) (lf 193520221159456)) (node (lf 2023663) (lf 6936741465019331723284) (lf 2023663) (lf 2023663))) (node (node (lf 1237015) (lf 1080963977066709046) (lf 1098999263142936668) (lf 1237015)) (node (lf 138551351550108) (lf 138550948364346) (lf 138551351550108) (lf 138551351550108)) (node (lf 7315742763) (lf 118760075132988) (lf 7315742763) (lf 7315742763)) (node (lf 3195173) (lf 1062940778772611108) (lf 3195173) (lf 3195173))) (node (node (lf 121508719730829) (lf 7600761199080276983824) (lf 121508719730829) (lf 121508719730829)) (node (lf 14698504331) (lf 9298140911126400680014) (lf 14698504331) (lf 14698504331)) (node (lf 17181843692) (lf 129757339123820) (lf 17181843692) (lf 17181843692)) (node (lf 3277139) (lf 129749620686884) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1188959098322862084) (lf 927831143100301328) (lf 1098989367538040880) (lf 1188959098322862084)) (node (lf 1053937981793255562) (lf 16912449560) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 135804250415303) (lf 118760074805268) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 747674509326467084) (lf 2072701) (lf 2072701))) (node (node (lf 44533509398537) (lf 117660831776854) (lf 8117477227315245695044) (lf 44533509398537)) (node (lf 135801968418983) (lf 14631108698) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990887) (lf 990896932791222314) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 801722102901522452) (lf 8657969217) (lf 8657969217))) (node (node (lf 1261021641035644936) (lf 105564055699520) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1153027620231151776) (lf 16912449620) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13429788193594314408036) (lf 1098986074036666436) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178801) (lf 129749620228132) (lf 3178801) (lf 3178801))) (node (node (lf 1564833) (lf 113259361976336) (lf 1564833) (lf 1564833)) (node (lf 129757137682572) (lf 1004379691844468744) (lf 129757137682572) (lf 129757137682572)) (node (lf 2007157) (lf 972854494452875272) (lf 2007157) (lf 2007157)) (node (lf 3440993) (lf 882796793409601574) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 6936777505910978658346) (lf 1335431)) (node (lf 4362346513) (lf 864770298930003984) (lf 4362346513) (lf 4362346513)) (node (lf 7583965263) (lf 1062972116733624328) (lf 7583965263) (lf 7583965263)) (node (lf 7986896951) (lf 765686710423339016) (lf 7986896951) (lf 7986896951))) (node (node (lf 11476787339) (lf 105564055535640) (lf 1099008059235991600) (lf 11476787339)) (node (lf 62126769446959) (lf 1135039055815114776) (lf 62126769446959) (lf 62126769446959)) (node (lf 9224371956933029675210) (lf 122608700391460) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224653533) (lf 882782499758440460) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10134659219) (lf 1335380) (lf 108858631127110) (lf 10134659219)) (node (lf 138001394393259) (lf 138549740404820) (lf 138001394393259) (lf 138001394393259)) (node (lf 6778560549) (lf 129755190755376) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 9002893894868871446548) (lf 3326217) (lf 3326217))) (node (node (lf 8043618171440365453450) (lf 136350381572180) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027736546106338197510) (lf 9298023799943902789678) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194347) (lf 122610043666506) (lf 16175194347) (lf 16175194347)) (node (lf 3522881) (lf 118760409694244) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3375485) (lf 97863514603568) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 8855401004873196158992) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 133605092909203) (lf 1004411577950584844) (lf 133605092909203) (lf 133605092909203)) (node (lf 1693419988264583272) (lf 9002893888271801679880) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 9731940485) (lf 13087506460) (lf 9002956961756329164850) (lf 9731940485)) (node (lf 1089971177395601554) (lf 138548935098396) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12839492372788973043740) (lf 129755190755364) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1007727) (lf 945837291111481364) (lf 1007727) (lf 1007727))) (node (node (lf 1677893637) (lf 107214061338670) (lf 134154915053648) (lf 1677893637)) (node (lf 4362575901) (lf 105565330604086) (lf 4362575901) (lf 4362575901)) (node (lf 1108016365720617126) (lf 1004423675128807474) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375389) (lf 118757188763668) (lf 3375389) (lf 3375389))) (node (node (lf 103914386186381) (lf 783705503086870544) (lf 103914386186381) (lf 103914386186381)) (node (lf 14497120392) (lf 963875879145603136) (lf 14497120392) (lf 14497120392)) (node (lf 62129722499121) (lf 129757338239056) (lf 62129722499121) (lf 62129722499121)) (node (lf 3244363) (lf 6979977252) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9597689991) (lf 107212047581200) (lf 118760409694256) (lf 9597689991)) (node (lf 11342758024) (lf 136350717116440) (lf 11342758024) (lf 11342758024)) (node (lf 12544308438262509879364) (lf 122605479002132) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8255266907) (lf 666609717644263436) (lf 8255266907) (lf 8255266907))) (node (node (lf 11745222791) (lf 1597608) (lf 1098981670956695612) (lf 11745222791)) (node (lf 1499191) (lf 1116978477548601372) (lf 1499191) (lf 1499191)) (node (lf 843877) (lf 1004423674323501094) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 891794094777827348) (lf 1958079) (lf 1958079))) (node (node (lf 5838675991) (lf 1135014320695902262) (lf 5838675991) (lf 5838675991)) (node (lf 516143) (lf 119859653066816) (lf 516143) (lf 516143)) (node (lf 16040960235) (lf 891820491177246788) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 93463857414180) (lf 3162407) (lf 3162407))) (node (node (lf 8117414157133615939724) (lf 9297861653864642740240) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15906463941) (lf 1080981565829988436) (lf 15906463941) (lf 15906463941)) (node (lf 8255332435) (lf 1062972122370768988) (lf 8255332435) (lf 8255332435)) (node (lf 3359063) (lf 882796790993518630) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11342520455) (lf 981891930814890000) (lf 6979977264) (lf 11342520455)) (node (lf 26941189349415) (lf 1080963973643681816) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798002144061571222) (lf 122605479460884) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329366077) (lf 8707628891700623392780) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 79724190736521) (lf 136350717468792) (lf 107759119499332) (lf 79724190736521)) (node (lf 16711606441) (lf 864786797241565230) (lf 16711606441) (lf 16711606441)) (node (lf 1925315) (lf 1062972119015325738) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 9002812830075578630164) (lf 17249050817) (lf 17249050817))) (node (node (lf 1946378259) (lf 113262784577614) (lf 1946378259) (lf 1946378259)) (node (lf 614467) (lf 131956025983066) (lf 614467) (lf 614467)) (node (lf 1639378441600868452) (lf 108864469598278) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3326257) (lf 891810587452260388) (lf 3326257) (lf 3326257))) (node (node (lf 1564827) (lf 131951059927056) (lf 1564827) (lf 1564827)) (node (lf 44535523139655) (lf 1004393985495842824) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121131093) (lf 666607514057605128) (lf 8121131093) (lf 8121131093)) (node (lf 3539297) (lf 7748524314949199642662) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p35306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b467688ed2a53b089c1bb529b8b02161c28452998dc60a44106529780de14f41d6529581be036c016439186f60e42949c4f90042095a948c6f909b14a3e774904f034a3a2a944c6f9097204f493791fd25114a3693a85cca20b441422a84511e31441679b845d22093fd633384c50d6111161c484449da34a34768845d1fe94a3622a84511d9d4a2e1b380d7233d4a2610a8335030606c2943c455220d4a16378927b08561fa43f5884d10861fcc3f084d903ca11ba941c6f1097249bc940c21724ff1ffc0d887478f421d1a933c22324cd49f64f082a315f149ee0c5866124f310ac24b52778cd20ca2923d2471f3a3ae42278fa0a4eb16842cf8508a4e7063401652718fee20ce41a8832a4df085c25c84d897932f0c5e3842b179149b603180470111402e7a2911308a645327fdc6c70d9e1ab2222c5f308893b4e769900b08a63fea935cc871b9e114c6bc50e39e22438c22990d0a4d3419c7778453211511160978444a4cf1be426c91e706dd12560c2842b092949961c3856f0a11498e27c802104b10cae1b1832aa4c3018c044476f8f261dba92fc125088d497600c80210111496e9269250a4b3007404452579f8a112c7cf5255899a121a929c2c3005a09b40cc832ca4a3018c12c524f89961334220524d8a7614dc3714b9d85422e72925c389024a1112924c6690655491e9238ebf08963b0a923c45908a63f1a8efc6fd23bd49161c48444a48714b402d854b00f24906408871d8fe21c728c7d06f20ee0ffc84150f5a1ea43e41ff91028ee3172c8c78770a47f0324144432d86c60cb291ec3630cd20cb291dc56f014a09e291cc6e70bfa1a2214cc367053148de288854aa46b0a54919c5ad0b521422918c231011e09aa917c511072148b63748688a45700f41c9522986c617942f48328a44f08c404a826a8727145c1c947678a2e155c1bd8231011e00f4135876707251eae3f887aaa44b1484353860ca2e71aa430747358f5a1e4c39a476b8a7a45ca397c1470361187e21282210dea16641af80c9061a1fcc3fc884d104a1d243b8884b0e5e208c911828901f603f42e485cb04c214bc02c808f0062155c286826b0eda1dac3f8882f0e2a20143b1800f09d209040b0861f03de1b0c0be86550659488e2cc835f05420324143522181ae042290fc34d243b1bfc1bb521b8dda0db290cc6f5084a136a90bc22906ed485604791c0a42747e437d86e2a4230e1426784cd0759043604a8268820f04340fa8106a233484428e8519223148467d285151f4d483e097844885d30d74174520d8e361e928f1c35923c5482e01b838ea4130e1403480e30759481e1769172a40b13348bc802d031a0832901c795240321343b851ff89b606bc8fec7f523f7210c3a051f98cca198c28451f7845247d606b810aa3e7159c2d84257846a095a8b9c23522e547c633384c50d6547be114810ca3db061424c5193899e038c8c94419870a0a6420c806f075947ae11191e323d3136c8f3c79d0ff71ff43fd51e58452042a8f1c22306e14786330818b062919c61b1867123bf167c37151dd8be604bc15f51db81ae08a408141e38bc61424312861083c307840f881e2a37b13a48de857ca3b314cc02e83a0a3af08ec8eac0770eae1c6e41e871aa3a716942e951d18246473e02591cd83a2052a8e5c7a310160e442ff854aa39319a437151c790321d628e2c7df109a1cda8e1c67d0af9470601880f1015d46fe27491bd902a20ec40051bb8b7a15e28dcc5bb0aaa15e28dbc5bd0a9146d606281b9038a08328d9c31d041946c61c7857d235f1e9c40cc82f103146b60e58101018946ae0df820c8ecf1d9c41d87a28f771eec41d8754a35317c433982c0a34f18cc0b6847ea34b057c30d81790c82468e39d87fd106d46862d185d2a33f169414c519d86ba057430e82eb0c821e14426883082ab199c251414f82aa00540a7457f813603122bdc57f09c215ea2ebd195029517462e886c90bad466e2aa857ca33314242d885e50dc5465e2718548a32b048408f820ca31314bc8c6854b0ebf46243af51938b5e106235bc367052d1ad635a86c50d6d45be11c916e8fab001c00187d4a323133c20c47b78fe21eda8c7c84d10411ebe41d87ba8e171c2c3d7518d800a0004297823ea3171ebc8c4c83b1015461e41d876690571ec43de47d7800a000c2ab826889cb202c41584e48e271c4c3eb5185800e0004406c52d073d1c3e387880c89cb152c27286048f631c3c3d847d58aaa0f323b4c7bf105e1f52149c36705251d863b0883d0ed1460e41d875ea30314bc2a5517f824a054a8bec7f922f72094397517982ce05ac016517782d20594016437786c20dda8bac6670326128a8b9c06f04b145c626583d1083118561a3822706ed0dbe1ac836e8103048c15f407b80f60204016460f8c2a13bc3074b51a2e20ccc5a884ab169d45c65ad84ab16bd45be09185e9057d45b60f981fb03bd45ae0fa81fd03bd45a61768304847708b411d51678d9a1b140c8832aa2c345844a2829d110545967b382cd2069281e14f82a3140d458e8b185bf0b7641428b1d0530b8a43ba863d1632082171486351638b7e16ec81f5161853e0a8c435515f80ce01ac1064a11853e0a8c508515d8096054a6f6d15d1bda00c401a8e509bdb45746ff803b1bd945760198039007e37ba8adc22306d9) (ReplayFast.packedGroup 6 0x8a490e535f8326077a3a7d17b0e9d4d760c8923ca6b713749acd2a702f54d5e2928610a6ab0e6420453538d8e1b3c35953518e5220729a7c62b0dc54d362ce84068bdb17b4371534b844e4d263828376a68f167414353458a964d0e3878756a6831e743fd84dca67f00f4059533d8ada09ea99dc17d0e2d20a6064859910510dbe1a186ed06dd4ce625d86eb09b5187e150861ea66f159413a53358e0a1752999c82d0f2d4b4e37e92d2a6631f24404532f81824c12996c70f0e454bc6333819325e14b2e96585c8a657003c3dc83a0a65313749538178a64f1c3c40b53258782101a991c23d04bd4c8614982990b5209e298fc58b0ba14bee26692faa63b1d743d6531ba2fa137298cc36d259205e298bc0d108114c5633984a6a627021c8fb417f82fe06c2988c621261f058c238530d884a0a8c8f452cf8b2e4b3a985c29d01924c261b792d901f50ae6336819505720cba983c74310931ce40ba474ba3f61d2a3a3c74710914c160438106a6070364085530180c6095a97fc10907ce464297ec5910ba54af695e84daa5f718cc37152f98326129297bc1fd02094bd632d8498a5e70ecc08552f187a21292977d1c70af94b6e060822525b54bb61ea80a6a5d70f448c952e981b24b9e0608108a5cb0f44971c19d0ce61292970c3a3082d4b7e10b84daa5bb1bdc1b752db81b2042296cc7310f394b5e06b86b6a5ab47f40d952d38b164682968c7fb0ee547a637c91e906dd4b3e0658406a59b199c25252cb904e1372964c73b0f394b1e0c2865b24f14b1626d88278ff6209a961c5a50d6d4b062d786b6a57f1674144484b905a212a95ec68b257720b43fa52b9a4324ade8be80fca56b1dbc3a952b3900a1fca958c7170fe54abe02f806104194a6638a8750a50b07bc404482981f617243998828a4b7168c20d5253808a031491fc01b011148d61d18480a45f032c07e521b8b461752905cf690a363de28ffc6eb097613628f5c4511db9477e2d282948f231e443ff51cb825e17cc16051c38152041a30fc3630c3d46d611c925288330d9c20c51b18a36472a8d6c3672531456e02591b490af0dec8d84297846a0a5a42ac61b2509214e1b3923490a308d492d484d842e47fa421c03523ad139628784e490831bc426c45158a2a470a41ec35923d520ee01b922e906b19948ef482f86be48fa412c35924350e4e1bd8392901b0dec905410d8aba04323fec37d10191fc602291ac8fdb144c11d437186b20dc2143c35f050d099e118826684d708c41354269846209a21d0c37d07410bae1ae82ea848308bc120423f845e08fa121c22f04850a261af8288879b0dfc1e642e786ba0b9a172c35d05c91e861ac915a86db0d641b6436b86b20daa1c7c37b071d0e361bd838c886f0e0421b439f86fa0e7a21ac38108691d363d0874c8f3f1e843cf47918f421e423c5c7a10f151e0e3d087828eeb1e843ba473d8f421cf2399c7a10e6507be3fe81ee8fbb1ff43ee47458ffa1d123e4c7fd0f911e4e3fe87ec8e631ff4398473b8ffa1cea007c793001d1dfe3c9877e8ebb1e4c3ae47298f261ca238fc7930e3d1c563f887148fa31fc43e847278fe21c9a411c82510451f1e41287c68fb720d43ed4781906a1e023f1c8350fc520b642188408fd7210c3f547d990861f62402c84d10091c5e42687168fd321343f447df909a1f7a3e1c84d0f851e36426878c8f0b21343c2481f903e20b23f7c81f0fdd1f3e41787ce8f7f20bc3df477b905e1dea392c82f0e491f3641e87cc8ef320f43bc480190762002384c83b0e111f4e41d87d28d87214c361484f90ae1b0a425c84f0d85202642a86c2900f2144361480590961b0a274c80509d1200e40184e8900320042744753901213a23a8c80709d107be3a881ee8e9f1d3c0f7474d8ea607ba3a4c74d03dd1c5e3a481ee801f1c5c00747158e2a003a388c711001d1c36386800e8e131c240074741842e136c3fa88430e82060c0d888410cba1a243f9884d0f1a0b3c18ac35b06290f2e1bf83ca879f0dfc1e743c986fe0f2221cc38108714a461119290a4ef0d8c93b415589960552928c23524a1499611b9264a4930d8c924525f8712497a903c53d240d48661109218a3c71be48f152278aba489a94bc2292441483e2f9920ea35308e48d451e186b647828ecc37d23b1467e1b3919ea2eb13148ba429586ce0a5214dc36705351076267841c84e708dc1394277846e09da13ac23704e9127e265849e87b70e1c1ed40818472020220bc4cf082d105626784148837133c20d42f986ca0be2220c38908810cbe1b1832e86530d8c194432786c60c9a12cc23504b1095611a825484b708d412d4279846e09e215dc23905750afe11c82be88930e2422444438712110a129c23504a5120e266848289031334240447f899a11fa30ac3630c290b0e11c82c2857b08e415e42c184720b0213dc23704f50eb61c283ac888f0e24223447b899a11ea23ec4cd08f9129e26584a68947132c25144a189961282252c4cb0949498e1c29296a49f0e24927523b846e48ea283c50724c5487e113921ea34f13348d351dd84724772956c5a50ba94aae085806704ad4aa60ba92a78fee1ce641a8738852f094c12c8537052d1d2e3a581eea54b01041c852a389ee1832950c04f02951f963fe87e48f0f20d43c3529f80ce0832769c19103b1)) (q (ReplayFast.packedGroup 6 0x16c03c4d3789fa18325fdd48f17f632746959493058a0b2c6bb8d4d18d21484353949a97f7523c1b283611a6e3254a3f8bfb006e4e5466185dd05923264a4486770d5632dc22b83910f52207ca2c8604a9130d8c1b08350a72b34dca328cb29b274e5462b4d3786c60d84a4a8d37058a364ca4b83512911526e1b283670c2613dc12d9499802200740a854978d4e5226a328d56a8ff0974a234d93808651dc6c98de70a5a51fc1c74d418d4e184a69bd48f28ee3524a448d41008608ec290875b0eae1eac387839128aa18dc308860f0bce1a9469b844b1a795256021948f28ee0b346978d410fda1d6c3ab87ab0e1e0e442ff9454a9273274a48c2cd1a55523e1b1836506ce523615e82bb09ee007412d548b86c60d946bb8cc71a5552261b183651a5e331c6c95487811e02baa42c70f0a91520e1b18367290315bc052827aa8ff0d941b087a50e1e51642a5547da6861522a3dc55d07991ed607780f11a1d1c4e38987b4a8f31b7c36685d50412106c6268c3d188230d41ff85c5146151de1b2836728eb14f4037825aa8e713d400d825aa8e30744358546f8eaa1d6c3ac87af0e4e20641e680af084615e2a34c09128d151b62dd8578a8d7024405954698eb61c9c059545b86c60d94673c12f0be60b0a670c8190aed335e39280ae999f0d8c1b3945a99130d8c1b39336985b30b46444ccb8a1a46ea663c5e90579315e04780b2985b339c66582cb058a315c6678ce10a26053c0e88c2d007608ec66387258e4a1d62663c36306ce06840e88c2d0166022c0478091198e335c2b7827aa8cf0d941b08304a8cb0d941b094638c9e0c12a30c75b28bf1eac1c7545d83a64572a2dc09b04e5516631b8304a8af14b402d83a0a8ab14b491b545388e6492aa28c047289f04940a84ce786c60d9415e93c50bd2315c16b8ce6a89b1a9c1a8544b8bce497aa24c36506c20c0aa23c36506ce094e0318252a79f16649e7544586b6197440253098dee087c1519308a63b010c1c6931d0475510e11b82350529510621f8482a87f1c042e745ed8be217b29a6c0d1269950f6256865b0dd6085c99c834527794f2e11080cb27961372a1dc0c1044a077aa1cc61b02be08740ba87370fbe11c41cc83baa86f067433984a2a77f1bac9df543581a6035401652d9a5b20dc2a19c63105f14dbe110842126dd50c6310816305d550be14c93210d921852a16c33d16a550ae0af861b08dd50a63c3878ea36320048d85427883e29aaa12c4bb163d508e28f8390a8434aec34646c18fee1fe441988230d8219023c8c79109b11b0636085c6a83f1374a0c878b0ffd507610b8185095e4b5696a84d8a8372d1ca0cc15d0c3a0baaa0bd417170612bc55f5417895a12ec55c541582da120a95ec65b2579504e10e8178a823186c31e540f82ba057c5a2540d82ba501aa05c18d03b104a60968129041950260af94078de24ca610e9328a80b086ca01c341104950061b1819104194ffe0c8832ca7f7091414d4bd9a7f62f629fec0c1020d2f6698f932f146728cc522842117b128ce212841f14654fee98f92db27e14fe62d780e308354fc69f88b84a5db063c06e92eca7ef0ec412f53af82c64eba9fac1c723294fce04d93eca7e31094500538da71a0e3a9f7c08702154fb62b28276a7d709dc04f809b02114d761a5935ca7d3088c1b552f189824bc29f3c4c70d654f960c89248a7c717a49ab53e18bd218428bed17d01f54f7e06f824f05311d3e3a780faa5630114062474382be4ac426e40eb83060d6c10980eb035a03a407787490e7205c2075c7430e7e1ce438b80eb02e14f369e6819705754f76290860ca7b7016412053b18b5e4ec29ecc29327af080c17c53cda3ba4f3415e53d58ada09e29e9c1b103d205c29e8c13b042206c2345c65b0d154f3e15085c8a60f4c1c0db53a1859a38ca3c1d3a10f062d8a9e6c5f1094548b625b922ca797101c9e4c7c70ff14f1e15682f88f071e0c50053c3855e47825f3c2af06292ee625b821d277d1e0e5dc83470c2a459c15686e517ce2dd43018a750442109425b81430f06136a5f3ca9d17ce088425b81430c0613643c1c2db0f061ffa5dccbb90dd24f0a9e2c12305754f060b68480a45b4f049164bb98dd62ee29e1cb7516aa180c25b865d0d124f0695d921897732ee45f382210cba12dc30193bf89b24ef695d8688a7770ba43c5884ea57b1bac95e53b98532091c1278306a76f4a5414c53b587120e1c25053b3855e40d29d8c0e305314ebe31082e8a75b464c91d92c0a757180c0a38f448e8f1d1c0d953a98e721d229d0cabd274228029d3c511071d4e869d08b84a74b0a8459c53a1884a19dc30793a116e94e8e02580c48e8312ec3a053a18c06051c9cfc14f1e694e760fe84a4a7371c3c40152c181c64b029ccc38f272f02bc9cac7290f594e4e3d6838ea72309ac02c87150ed905fe09b817ea71f1efc388538d8a964e2e38787a4a713011c957802ca70f011c9c2d2af01114e0e95d84d8a70307f4085537f8e721e641b8537d874e105a9acc217027a4d6493751e9844647a29bdc4ed09fa18429bcc7e30fed4dde8bb8306a6eb04f40d753738fd61fd29b8c7450f394dbe06580faa6db4c741c8536b80e20eea9b4c1f506ed4d9e3ef87f309b9485e3829216a6cb02dc902c0bd24094d8e0c6818f00594d860ca820ca43b) (q (ReplayFast.packedGroup 6 0xe443d58c2c905707440a74393985220ac6148c0b072630b41678cc2985b206c1b18361199e0d4464686770d4e32fc28b8c1d8aae15f21c9c04106c60d843d582cf19860d443538393197d302e60e8caf06c60d846058cb703ae0d4c3548cc308ba314c092915c983b114460cccb328ca330a605c4591057314c02581d122fd1dc63b8882b18511da61f783e7196e329404a855d091610e43b483ce9057516c1b1836506c24f1415e85e910560d446578c9d18a6114c36a83630dc21b341b0834f03ae45d465b86ad07ce32942458b709057330c62982d519311ed68c1823e8ee30ab43b8851f0a3a522a3b8c77110561ed460582d71802379a605d45b18e630046428451263930061b18365198d20ae1b1836527891ed61b18365278a1dc4a2d836306ca20ac63987b508a2331c64247b580861ed25fdc75d0fd920ae3b8804328b60d8c1b282d7057a17a46e684530f6b4db43f64771855a0d8c1b293c529161c8e16b8c688a2b155c28a41ff83fe30b43da87230ee2144c620882b006a08ec3aa875b0eae1c2c38e870f183120ae41581ff0e461dc42898c2d180200fc01d8c0b17f6523c1f68c36981707fc616836506ce351460e8c8100c6525427b825a98031dc44158c0b18821c8c289823b0eaa1d6c3ab87af0e4e1eac387838f1742340c68f83ed07be30d46009486988307fc616947718813066296805b0a9201dc211839e981730b40ff8c0b28e633b2605d48f185920ae0ff8c2d1832520c4158c0b0aae310a605c77103fe30b4a3b8c0b1881310ea478cec983307fc616947718323106a478d2e987b471c2bc4c1983fe1dc4616882b18161554a478d32905730b40ff87b5a91e34d20ffc7230ee2144c1168c2d28ee081436a81ff0db620ac60c87b507c20fac2528c3d06fa14b411d87550eb21d5c40c870f1882303c6cb8db50aaa466c40086770cfa17642f08dc11b5a1494220860b090a1202620c72310561dc4289823b0eae1c3c61e8c190f6a0fb41c58dbd174252ca61ecc190f6a0f841f6882b0e461dc42898c2d28ee36346bf8d7b0b761554618c579195620723dac82b0e461dc42898c2d28ee1ed411d8c310eb2341c40c8ccb0aae155467894831af530c63b8852d0f6a20ac391851304761d5c3878c0f236e343a607c52d180716ec2a447b58f6a30b4a3b8d8d10561c8c3b885131a3e08ec3ab870f1b7a2e862968c208f6b30643b88c2d28ee1b7c10486cd03ee0d9c1b083df083604242ea87b5187a310c6209479186a17141ff8bbd053a2e823dacc2d28fe1ed2600c08f185a51dc07a8d07181e342a3dac6df0d9a30642ea820903ee04241ef882b0e461dc42898c2d28ee0d8c1b38c030f6a08ec3ad8727290e02bc600808b2945300641587230ee2144c6169477186233c46008cf300b603c48eb4c4d8e9a1f9ca154c1990561c8c3b88513185a51dc60c8d5f0a5a340c11d87570e1e3594610c5c50a91306641587230ee2144c11d87230ee2144ca304c0f8aba0ffc1e6482b8e4600d46169477059a20ac6109465077920aea3f8c2c8ee330b4a3f8c2d28ee1dc44158de3180f0fb41dd482b98321dc4626882b1ae232843d6875d180e1c8a415c82b0ee2313461694771b123064391803507c236e46d183ff181e33ec04a83cd0e461f04655c75d04753136391949f0a320fb46f14771983231343b88de31956138465d4cab989a1dc46f18c19185a32ac2a88cd719f615746d183df17f5335e391803506c60d9c13d808b1a3603bc66b823a997730b4a3b8d8900b6137ca4f83df1b72368c1ff8091295a0e7a655c7711bc631343918c19006a08ec61694771b121d543ad87af0f5632846b883df1b72368c1ff8091079932863918035071d1dc66268c190ee2368c0488ca10eb61c9c8e08db899431c8c28c8c07806a08ea3b8c82b0e46313428c8c19006a520c67d823b011e1d543ad8759230e1c9c40c8269015e47042bc857d0b3203bc3748771105d20ae2ab855519f6520c6d1472399761c8c41585570aaa529a415cc2d0e4651dc6508c0b19551f561ff87d510564612391c723185a51dc65d8ca1197e14b460394b507ce14446528cab07fe32448c285c50e16202c2a44c078e4632fc6169477194232ec36f82090d9a07dc614803d29623272391d459180e1c8ca5acc9d07da32faa59cd0307da347a391cc0728b230b4a3b8cbb194232741f08cab194a1554605471b8e461c6c03b54858a5a1522603d4b30dbe1b341b38361197630a465f850d181e32342ab85cf192216f459b8b610af20a74603881a981f51cc6164817a90a205a605c50d0a5a16ec2a493270af1301e39394869807082436f841b180e300c6078c0b0b8a03d41ff8a30a967516461694770dbe082436681f71976328464e8c2929630f7c20d8cab194a0ffc64894af8baa04242e280f5146152b641583cc8edb1db43938c56a8b30e2c616949f19760e3c3d2870f28b129e615082a314f152ae33e8856a95300440a854a7991a520c65254a58bce1422a51c56504f55286a30823aa56b1edc3a852278aba4ad4913547386c60d941b3827528e609caa4fd49f0a26144464e549f9ae2147c65d549d8f0e1d22a4dcae9053a2bbaa4bc70f0a8d52561b1836502460b0aa49c15f282252268d18174972b0a8c1508b94a8b351dc650852d192215242e28caaa72b) (ReplayFast.packedGroup 6 0x1c42005c00b099a374c388c64f090d04d620184d1109d033e02e8533073d002e0058d73026a0fac6ee80cf1bd21b7436986cb099e36ec1f68de50d5a173433e8bd3083e2fa209ac00b1ae604d41da8dd2826b313c0058d73019e37a4369820b0d9607e460d81351b4a36ec08283dd07be03c46ee8de50d5a19f451e4135826a002c6b98a931b7510d626684cb0886493c00e84f7242104d60058d73019e306c627820b03f2133c6dd810501e228aa067c3831bd2033c26684cb086a31fc0a0845508b604d46e48dd31bba483c5f28d4307d60ebc1da8de504660f746278dbb1b16306c6d2837d00b602441ff87110f7e0f3221acde9041607e469e8dc9089a37746e983eb075e0ed46278dbb020a362c60d80f104860ffc1ee8da48487133426584cf145a10ac517400b9bd2294c00580431979002e6f48a870015046e10e86f109b20466938864080172a2c63f8de9086a176c08d851b07221e8c3e991830e160e2c6ad8ddd0916123c6d28d6519fa033c10e86f11bfe133406786f1043a2fd42678437001604640ba87370e761c5c41b86410c3218741d08d8b24c6338c14182429ab737a40a781d51ab60b4c65e4a8b98fe37a421a85db0236146c1c887a9103e1eb439486051b8237745458de50cfe356c6f1c1d5029d2a2e63f8ddd151606840a74a8b87de0f8c6278dbb1b4a024454580ac9b83132c267848b096a19f46d28de507ce158c1ed8c4f011602ca21acde9099a132c21a411b9bd21334265811b086b37241c4920f1a8634f46f1411b9bd2146c1c887a9103e1e8c3e985db086a10e408b811b2302181431b8dc0a303033c709c15f043a1bac701d2a909b1046e6f4851b07221e8c3e985db0872045c63f811b021e0034067843502be1ea440f87ad0e522fd426584cf179e374c10e92550c6e181425d8175029e054439b80c30e2e313c06580ac9bff469403894389bcf01949084de3859e31fa529c45d08a2294c63f4d8d81e20ffc5174adb815207e410084cb0266069c0ed848b089e2b6a5f2c45d07d235ca570c4cb15c212bc5f24d658996133c68ec0a50ade0f6a54cc123151f17a41604a8b81ea3472544c6a909912a1e16b8cbc939719dc26449c780360312067cdd31512082c0fc84cb1aca37240678c4f139636945458d8b076636ec0828c1b01e2271c21589c493972a246b28dc9150e363436e86cb09960f8c6dd85cd151e10ac4e54a8b951235946e48a8707fe36ea543c4cb099e2a2c2158a86819f35946e484cb1b1a033c33b84c907d6074c54c8d7308a631fa6b2d24f099a34f463f85e71bd211141678d429533363436e86cb07de36ec2e68a8e94a734f46e449cb883e2a62067c9cb1b1a1b7436584cf14a631fc06784c71b7617345478d651ae60f746d28a93028e2942549c3ff1526362a54fc3b102092a4e1d78dd2951f133c543841f1525033e4e58dbb099e2a3c36e86cb083e173454f40cd819a033c3844a9b90661902529ca89099634f46e48a53153610ac54a4a539b9a36324e5cd8d14a6272c6e6c4c7029d294e63f8d8d07d20fbc6b98c4f1396131c3558d651ab6069452949cb9b1a36ec1f7820b03f2133c54784210212272a6e0d2551ba536f626684cb1a4d36e618b834e9b6b013c0a84dad824605426d1c3770609365e2f486129b1b37746c4c4cb14e212ac5364d7f81a24d1a544cd491b7613342678a89083e2a5a6bdc82709b51cd62c585ce82931cd40a44d718dba1b2c2e74d6588ba114c6f48d351b91357e37a84252432209e41385ca9a931b7436585d49a3f312468f8c4e9a8b517c4084d3d899a132c6994d358bce493a699c1250885349e1c4920e985b152461680769a3f349c288838f0f4a1c3c68f8d2f899a18dc2434c3f987e498c6174d27808630aa68fc511099a133ca2a8c3f24c64604617468d8dd61a3268dc4ad15b5342e339819d0659341e25b85fb10823406938863c99f71bf48e44cf7a7161522679c1f125ed33c602e823e99db03d4057459b847e09042cd861d2775335e66b82cd059e37fa66bce0305ae384a661c0910aaa51ba65fc3ff145532ee18b923a996f46fca364caf8cce127a607c50d181e32ae9a1823a994b02440574ca18702046c0468708993314bc02c823e879b02441e64c958a5a016c1cf43cd8aaa0f32389c4390e261ff2646c557246132161768258990319a43574c7b8a5e4f6a639c52d0a95319617682be98c3028c052832c98b718cca0a4c53875a01941df47638ef61d8a61bc04328453096379836d183320e431e477186c60d84a26435387261dc41a98d2b059631a21a9cc1907261dc41a98c370596309242bc64f22e50d4e621885718c2116422e8d3d06a6352242bcc4318a60b2c42b8c7b059a0d4c642485788ae112c6428c7318ee179c28f80430c9e183c912867710ae3202629cccf18b6116422e8cf706a63402620c11d1881310e28f931c86a70d8c1b081d70d520d4a620c5e1087130661c987711832349c1658c64986b14843094c1987261dc460c4c2d854208fa614c51f00860e3a60cc2c505a23182605c64f0c1d20e63cf883890af155c42b43938ee20e4c64c8c95059230623b4d23710221eac1c643938ee2325464e8393195e04742f08c2918160d8c1b08ccf06a20d3c64681d103ae314c6168769197d30b60208c0b0daa1b342b985170d5a)))) (q (q (ReplayFast.packedGroup 6 0x3524272c38f09ca35aa2acc123029511a601d87ec800f01d40568469007a001c6a48d3d07d235ac00584e59a0a02a410581f91ace04242e280f50ab1001e018803d00161b7436585cf09ca001c6ba83b5183d001e69e803d0062002c36e86cb0b9e1394386855b000d1cf61da8bfc8ab700c4054820b03f20ed40848c0d0ab63042386cd6b076a304a272c031007a34f4272870d1b3635ac60983b11b061f546d7470d8152082c0fc80071b3e04242ad8db2800f143401e8007000600142668d631a0a2fd42aa85bd237620543d78801079e10c42178bde8ab700c43ea85bb0ab203d460283b11a11156626684cb0ab513966ba84e5183d11a62ac84691981197e1da83f488d301d405683e908d2327c649800b0a1e34f46588ca708a202441c8865f195919ee1ff80ce88d3324c03a85591982002c386867b08d236aa33dc67b0e1b0fa464f467b8122002c28884691b860e3c32fc0f5272d11a62888a9f08d115662ac8ca68c77525c3d243cda3720ffc40a87af07991566005850d195a46e42ac84e7102a206c3d787ab079a0e3c1ff8c9f0762328a31cc4cb0eb61d643938819016615f40d089ca8b37011c92c81508ab728ec520842b147d1566048850d23724d448e044e78a1a303460891b9102a206c3d78727079a108465244e5876a375a269cd8f24c63392268c1d509962a22247c56504f111a626586a5099206840598091194d10ce297852d080b322c9318ca287970e04228883a826b2bbc08ec2230df20dc48f39290815b31bc0568c7107fe31c4054800b0dba082c36581f9099e52bc62f40ad98de01d40058c6d015a0474635813507d2320a09ac4cf099a498c62c83b117f20164018843518ea08bc048837f046614342aa81351016300c63841358e1210cc400411d8016144401e838f0f4a1c3c119854b0c6e495463c40ad98da04d4635800b015a2fe41d98c78815b00f428884cf099a31b49318c59045e02441bf823317da0164056838f190e1e8c3d28d3523061ebc384870f18ea09041e78161023a152c2a4855b0dde166a09ac3b117f202a400586dd04161b2c0fc84cb07d231c40828c830b9a03c42dd8a40815b143c02c803101220e3c3d187ad0f4a460c3d7871f0e1e090411f83cf079601dc2a585490c3a03442cc855b01e218ec998840880eb002c26684cf09a201d463e8c6f17da321c1bf80910a1e04d4635803d08ae0e443d187ad0f4a460c3d7871f0e521c3c63c8233080a0f3c27385590ab611a46369263076631645fc8059015a1c2491b80790482058431c863b0e7a05d2234cc8718fa10140488c8718fa31ac22b850f007a0e443d187af07960ffc6384405899a132c2458c750712483c0d1c1a318c508ce26684cf0a5e14b462c926318d9068e1668c54826b002c63c813518ea122c63880a9041607e426584cf075e0ed46368bf9020a363209ac38301220dfc26684cb241e318c9278443046613dc087801d076a48445fc8c6d18e200c41ff805b0e1a1ec464a407589a202a410581f90996133c5eb87c11a7a01d409a81a3075e0ed408284051b5e360c60983ff01e228ac2558a2e880b13445eb87c100ea04d40d18405089a370c054820b03f20ebc1da8d95020a308c121c3ff01e2090a202c4d117ae1f0403a848b026a068c054800b041613340fc84cb099e2f745e7899515220ed41d7821d02be04140ba8a390e72108406587f71b8636045f98c110e9213741ce8031194219ec27241a39a7a1b2c36c86530996376c6e2844d17c504d65eb84d10f8201d469e8d2f1bb602a46e2844d09a501d603a81a31b5634f46cd844d17e202a410586cb099a07e436c84cb099e194c6cc83af076a35f4606810501e228ac4e28a39146e10140af865f091e119c09a41a3899a121c6cf40759b3e34f46cd8dab0bb6002c287844d070203b40d187510f6e1c746cc8bf10152082c26681f909960ed41d78c0d020a35f401880f1146e016c64a846908ce101403a8a39091e123409a41a3845a329a076c4cd099e14bc2968cd924c635f2056c03d034603b4056473d8e7a213a60dc7370fbe11c260ac4210196088498d80fc97eb1334267852f0a5a334c9318d6097d313342678cdd24c636125f2c4cd099e33a49318d9497c7122c5f14bd79a7a371c6d080a9041607e42678bd71ade36dc6e883b5075e04145f44bd781520e2c1f94bd399be498c6c344d189a21f0254fc72927252a4e2b2858e8f8302a41f944d181520fdc2688d9f1ba234d46e280a90996133c24584d31b661f040788c15076236141ff84b7084a2f5c2c58bd48f8336cc04880a9041607e454981050762361465a83ff00760f2c25c87c10e5202b2549c4b91525134e245820b03f2132c2678bcf1b660ffc2108d85153e28e2268c0a907ee34d410584cd03f2133c1da83af020a2f945f88d9b1b4236646068d7d17a603c4247848d095628ac51b84d109a6100c202846708d24a125f2c0a9041607e41da8105075e34d42678be51b8e36dc5f4cc17145a361a5f2c0a9041607e41da8105075e34d42678bd3091636bc6098d8301e20ffc2558a2a97a702a40fc820109962f945e981df15712f9626584b916e12f4e3538c0a952707e410084cb13b6077c25b86a714852a2e2458c40950f048c1604a5385da45ba09ac21d0e9a04d2516c0f107fe090c51547bf899a) (ReplayFast.packedGroup 6 0x335451b8ca30c720b441194639858a294c3b34529951234242e286cb0dba175466a8a370c7213d426586e1000e08cc2948d3d09a229043a98d871afa122c12e8b228dc32a2466a8ca300c618e427b86e104160b2c3b382ed04ba0af418b8296946f28dc544c3b317d128de6518be505ae335431c84f704660b343b382ed010118e651b86390ecd28de6f38cd504ba4c0465182cb08661b741058ca30a26342435b8d81040e35942a88d8f1afa203c40c91b88c73379c51b44338a5a14bc54f8be51512001c11985290866012c16682d30ece048c0a581d10c723542544c52d0a5e2a7c5448be48ecf13342678766953f14b42978a8b8f7e2fa2544c2d7086528de66a825d00c632124e5cce10f4d1d9e698926319991d4e26684cf19b6498c6c146d9899a133c604926317fd18e626684cf24c6473c6684207840e01d45f286390db22f9231cc4cd099e498c31c8ca28db3322c1668ccc8c730b346984529899a133c61f4207800e002c26684cf040e14bc2968c3f0016081c29780750a5a2f94294823302461b648e786d304020cb49e282ed0c711b66005852f0a5a2f942b286d9013609e418b8638840f08cc0918075000e081c3a98c50840f08cc09186dd0416081c1768081278a13dc3b383170d6e52a412d476784660bb49e28123000e1b4c0fc82010ece0cb2401c25d24a11d9e36c87671a3e30ec0ef92a08db30bb404084fd0db24fca3b7d1830e3118e61698cd0840f14a410382330246272c00580070c72200c3b749cb8466001c68f8db51875200e0918dbd0da6080402583e70296074419682c10bb20fb41698d550702144c1168d531a9e157402191b08edf30cc3a9c04b02a118e61198123000e07e4100856527e609d413b8767062e004c31c4529846601d4003800b0dba082c6158cc5086614a42b293f305321b6604d8279062e012c09182390d9607e4176808106ee140c0168247060510ce26684cf086514a61f38ca7191e1574118850f1b7a32c42ed838102461d4c3b791cf191e0f9c65386d304020cb49e282ed1916324c118827f021901d61198007001634f403a8cb118560f9c1f683ef194e327c65c851108960e343d187d31516325c54c85e922de14a4369820127e60cb435381d1244a0bf41ab4575813609da294d16f05da081e36e820b053101d6003857509d208cc3df800b0a26081c36584cd03f21b6426783b7077e0e149318c5300ca13ec294880305f201d44e5804306ee0c1431b938c9397353c1628d2c80eb13d429086dd0d961a9c03a480380961b4c1008123153200b404d91cd065915d600383ed0f7e3122274cd1f187508ce003800b184e08cc62a851309d2320c1f68c6b00860e3c3d2870f0aea31c23a8c2ed057915d662f85518a263082274c00b18aa144c0038c27146e154464384e918de0f841f28c6b18fa010ca5544e998aa08b42a8800b0a26001c6138c71146e08cc64389cb06fe13a440c88030e1e16ec2a285750ea219f463583eb18f9290626584cf013a0f6a51bc5550aae31bc6b28c5c8aa315442b98c55000e309c00586dd0d96132c2678a3718d60fac63e83e118de122c2e68c710b762f541ff8c6d075e31e251bc513145f010ca50475189d21d4440c87ab0aea17ec1c649cb899a132c2ed85dd18ea349c63149c598a60eda4cac80b0e1647623b3cd1f07d230ea39ec1750ab74b241b645478ab62b9a218d39b0a8d01d62ea858e800f001c6b2807508620f7c3b3873d191d1d9e01e8c9e8e7b32b41ef800b193e4e9c3d68729290e03d464945519a6a31d2218c07518aa10c403a8007196a002c6b28c8f132a32e42a88c9f0aae1434656946d10361c9c90a873c8aa3155c047850d06f600f42a88cc51a7a32c4225922b0ece1e8c3d687a7061a1f4c3948819153202cc2be8c97096a31024cacd65191e155c28683dd193e00f41c787a7103251b465647b1a71648da2a8c37b08ae14548d7922a89cb00c4921443180ea3302076c02302a501d6003800b01da139403a8c830aa210c469e8dca8aa31334267852f0a5a134a218c4cb099e08b428987b108621544427c3db0f83008c00981508f6300ec2898755047510c61c09187100248c42f085db061a351c54c8dea80eb01d42188c5e8e1b0164421443189ca03b403a800b0dba1b2c2e784311a7a344a218c22d0a26155c26684cf0e1a34249318cc90a5e10c2386c5570a5a10c66888381099a132c2dd8cb716f610c45bf463983be052a2adc4af17d513960038d6500ea33aa076c03b0016144c27287ad071e03b2272c4cb000e133c2b183db0046022c009807500761ca405981a10296317a076c00707be01d468240ada8fa08ea03ac03b0016144c00384cb099e11a43ad87270f5601d42b183df07b60e3c0458ced1acd01d600584690eb2206428980071aca01d462e80ad190501d66b286dd0d96173c00584690eb220643ad87270076144c03a80ed19fe18e4a4340ed899616f48dd857b16fe155c2568cf8815b155c8dd40758dba1b2c2e7800b1a7a0f74234875b0f5600ec28984e4800f002c03a80ad000e00ec2ad870d08d21d6c39380ed1b4e0244057863981ea36fa076c00b0a2600ec23487570e1e16f431c80ed0a911c3603a80ad000e156c01d800b0a26343469084690c73155404886388ab70fa401d800b0a2634f4234875b0f56)) (q (ReplayFast.packedGroup 6 0x1acc2638d670af62aec07b8d7d103936162e284ed0a163e346c28e1504ba021c7a889ff1ae603d413e827f1cd215d47ae4d85996e1e943d3870f1032300c665c4e3199535ce2978d729b03171436886c91b0214943578fdb16e6180c5c34d818b8a3e5c28586d10d92149c7d28d430d66131c6b3880d157603dc3d68d7d867e1dfc1554d719ae2205a6bacd431acf1b443648d670d6535ce2a4880b1022460c3d5918d071d35c62e28af89acf18242638d529ac700f467bccf7071d358629785489aa72dcc5c28abb0de235826a4c2250205351e57e8aa106862bba40bcd470da21b2440b8d491f8216f46a986af0d6618242638b73170a097c55d86f100e235869ac8a729aa73f042de8f8f1a871b245c38d4306820d145b086151575352612e81071c2e3f0473580ef0b7a27fa40bcf8f0a1602a46a48d531f8216f45c386831ea63ef429783e51f5e155440b8cca9ab720146aac8310c79350e5c38b531a860cdc616d29d16c11c7e02c87a30f5a1e948c1871f0e1e30b26a9c25d1f82385c2de8b870cfe1a0c7e18fbd0a4a0f947cd8faf196e15543d38819199531863688c6106520cac13b819d0b5e159a6a8c6d106520cac1468d4f814209da6a3cd4715f1352636886c90d5e1acc30484a9098e13047e085bd15762dfc5b98b85030a1bc40a3884c9a8f16f47e04d43957650b45c34d31818249f494e8aee8833482420c4d2f8a224e321bfc37f244d34b610e935a8e8708743a14d2181be4ee2414c2a11051320e3158c829813087c6044ae789562b9a68fc03b181d300e2868c029a2700f41c74d078dce341a688c50d236d343625692bc9a1310849e54bb98dd62ee2682c21f261533fe25e93aa8e830cec3a04851a88e214256fc21715bd2f5e1108bd699fb00ec11d4cfb8a224a92676c36319f533ae28b919a99d314348dc4ce584424c32671c4b3258d1256259849499c31bc48ce4cdf806a1fb266ec62b28810dbe10a836e99b7085c99c483b86f620ea086c23102191e8637c87a099b3036492d4cd5899645d2669c1f103fa0422668c52d0a5e3ff2666c5490a5a14bc7fe83b1071e3fca664c351197b0d5c0c8832e996f14444064ca18b7a2be2649c08f1917155c1344c838a0a140c8bc802d0756120263fc3d501ba105a63cc633278131be30e82e898c7026c04b86b698bf136c9e4840898bb174462cc3ed020d313e0c984a298831b5c36885f524e930ee3358c3a987f07ec0f981da9877064c21d84c30945159e2b383da9867130c2234c2f8dbe1b5c266816b0902309e034820c881703442ce840a983f307c610cc2101e203dc7444c219bee03d47164c1fa0f6304672080ef1d4530366068ef9058a3b02606c2d1058e3e0a604c29d06d6480c4174c0582a2076a5ffc52f047d2fee5fd82cb05ae42f25fdcf35059a3bda5fbcbf7059a0b2c7924bf79dea0b5c8584bf597ea432416b8efa97eb0b341658f4897e717b41604bf1899e03641064bed843605d25f5c235070a14f48fc4adf895e136252bca5702862b7a5f4c4b91e792a0e5f4814702762a0a5f4ca4f02862b325f2c42b09663ce25f1cf2f1f7a0b5c8a04bdf8b4e14225ebc2a1019210948be9218907b1be441e4bd58196108c2cb840897a3026c13c4bcf8d921b443564b238df6194a573d27b15b74dcc26b4a9f842e06c20d9c21703652a2e378941095131ffc3cf91e294831bc410e936728551f7616b82cf192d04e610381f904021efc3ee8d35148231246e28007026604e454481db000e37440d386dd0d96133c56d8ad51b3e0f7c6d985cd083e2b72544c6dd0d96133c1ee83e91b3e375c2e68db307fe16ec5e84a418fba0fac1f08d350f7e081c26584cf1b3e37446e2848b07da35c46eb8db30b760ffc5ea4a31808e05423eec7bf040e0e641db47679a760b2c65a4639906618f22acc5e90c19139e588841f1635134e378941c885b10b464b82d11a5110b616582c719350f365e8842114750f1e0e9814e848733741218007046630bc645804b0f7e33a416682d3199a1564668424399ba090c3df8ce884870b5c64541398272090c1e382d1079a1efc6b643cd9a6a11642298dc51b8e215c6aa43c7848604e41e382d71af10f1e121813902661334265845d24d60e249078a30848704e41218c9f08ba3312121c2431a6a32c2121c13908a6327a09cc20702720ed431c83e907d60f7465a85131b3e31246d983cd1bad04e61c58133040e082c0fc84cf0ece0fac1ee8ded048634d41f48d71020a0f1c09c8c2b194e33042698cac878f2ff416b8c22848704cc6f683dd04862fdc1f484e7183d090e0998ded07ba0e2c10581f9027230ac6538cb1020a090c656413980b612a41be8433045a144c0a1939524861c6438f86370e16204c64a83a10a92186c37782d705a204e431e8709106e1f7422f842d10020f1c6d591731aa51d9e3b386390f7e29046f084551b8d290622d844f1b9d1d9e1c184cd0996483c69a876708b628de6628a318596352a3b3ccb91bc20b3469f46d98f6e1d6a31cc6391a6a374422d8dda8c733744294c44f1b89134e07883ff0b7628c2103c207080b13342678404840f14a436c84330c722a2c5f2875309a60b5c1034753806a144c8db86e197f6204a269c4cd099e134a31cc4cd099e34249318cc88ab307442ac45299512360454485291aa2) (q (ReplayFast.packedGroup 6 0x18242548afb15e6486462f94930fee0e6457a87db090610a423042db868a1d0466d8aed0fee0cac3c082ad05b536960758dc915f2487c57e86c90c2a2bb432e89e1253a0cc491640eb81d62be23c1c2cd1d2103ae3c1941b154248ac2d793b914b204ec0758afb1bba4e7a075caa114b204ec91585af277227846e4833105fa2bac0ae80eb15da0d2457e8da5273d1e0e57c941b1b920d1c1a68331245616bc2778af127722bf457686e9283a07540dd8a870cba29644f08369285a1e0c2fe93c0a85b0bf457582af1b4a42f2a0ecdc928360d3457e8a59245616bc9dc834706620da4277941d0f0617f479a8a592847050c579541d95da0bf457582bd15e60abc30181431dfd506e91585af1b921b443648377253a1abc10789e115f24ee452c8aa115fa1bd409d8345036e03bc69654158da21b7436486d7246246b29e5c83f0d0d48b62fb922d15e547f63c38c6e836f12ec66d91fd036d4f0610c86d10b2234249df83c1095a129457b53bb82760b729dcc9e108462bc2915d22b15f137266e48af8a7571bac3a04b27964e2a9c67f8b1aa633498c9048292a377065403d457f8dbe1b748eb804523764abc2d784f109da1b44149809b0afe4eac01681d707b604a42515261814a0f6a8bec3730dbe1b74930808923ae4aba7d6c4ed09d64a5c8be81089eff086c98c4ebb9f5a3aec1678f7ea4a3026492853aba562075c1f853a788220fc29cdd1cb05f14e560308482a7271304356538d833a0cba9c5c06f04ad4db6327830aa46301ac9185367848a0c129adc0591b81470606d91c08ebf1d7c2a44e1b99ae386a9a3d4630a4d4d061b688390c814ce62fe8d0109b94cc62ff8f34a3af07f48eb8292a63b06740c98354a6370c64160530d843a18740ae86f109ba1fdc95ec7390f0e20cc6378175059e18f238cc71900ed205e2de910085bb205c16e4f47a27616f489e48178b8a16fc7a342dd9e6616f479842d9828617fc16e41899b1e205c0c48071257a0b6417d830114e62d1c5c2930b82ba4c2c8ce8176a617187439b873b0f0a20dc17482af16a60d245c393078dce17f431e42d984ba01c4198850b0dae2d849838b850de6021c4ff8a73043e0db43cc87390f020c1416f82d91f9a3d540bc852f02b615243af824085b301c41da81790a4e055c2fb82f9055a0b62983c07105fe2d1c539815d043605e439c87990f414bde07a8e6ca57b363c57c52a5876a3e2632785269eb7018c03082f88313363c40b92a506e60da457c82fb0602097c5398b47170a08f4a0c87891c2a0622645c6f1043a13720c4cb4702ba0d7427784eb0dbe1b744ff821903122cdc12d80c900d6019c106817d03dd06265a3835d0da209f42d78291051a0a9c5b591c70eee032c8c381ef02fa0cbc5a982af03123e246458f5a938f00444e352a5902e363c95e825f254a302611e8b61066213b427586d10b220c148b482450b622cdc60489ff01b2041c085857503e20894197834ea54b0cc45b08a73254a17dc3048b8716e650140a187990f020b72963c3e1082d4af618592a50a4a193c1df52a5872a149a950c2cf1f0149ee1678f889e9f0b3c7a75251837e03126fbc04b1bed493e3b0823ea4871d943db91d88ec708fc3b182a4a48309fc574523185e60962915c9e105422ba2913c22322dd363e6c785bf244d363e6c78fd6a44f16f47df5215937a0a84531520f96560a844f8520d94d20a7c531520396c60a7c59c51d7863a028499051cf863a09e28e6c21b22dd472614f8b32a38f1b7c36e82bf057a0c64093820ca383026c14951bf828646028ddc1f5039615fc14951b9827646de95484dca36329a415189bca35f050c0ba51a589ba34460a192a8925f2bbc14f8ae8925708f4122941a8aa71bcc1ac85bd125624bc2c8829d043e2cdc1b685af048a1e743ca8b6b168e1f2430e85531009195e0ba81e90359154e2a980cb0b7a03dc204852d1a22202c40788011032195c2bb519d82862dca8cdc6df0dba07442eb518193f20a8c5ad517d81b216c28bad29122e7479c3d0516f8df24d043d04ffda48201da7e0c0f501ee37ea697c52f1a5d3ebe5b18f978546280277ac661256539a609d94389c834e945004e1786d20cc45008a7516921e0c0ae834d06922af46e98b548f071e0c5c44e1589da13ac8fb93030b6137fe5bb85fd16e937de0e8814b1bd7008c0624de98276084498349ef93de0a8414f89f493df2cbc15189ee9bcb0a8c5014ddd8bfe2bca6e9c13b01d536963018af2902f205c6e98da48233046426e4dd38d92374c6ee8b61253a2aec5b9814f028e3b126eecf950da21b241a08b870d660cfc2638aba9baf050c55a4a9b8e4e329205ac61d0c8102c630e8a9a800702d400180b09ba716fc7df4dc1806e37026e8c42116d5372e9ac8b729b9327841518aee9b8301dc906880c9b7f49c426e4dbb83220caa6d3c0d70525369640b8fd68b8f1fe441185c69b3f0d045c34d99853a2cda6c7c5c51f81363614685b096af36341a0833316ad36365a6833b16c9362e06b82250215361627784ed09d61b446a882ed057e00740ca825b051a0cb2616cc2d16a53606555829f156135f630185ff1711326609382be985b0ce41998c2d15751dbe01b805919321dbc03b4d71844a07626b3c15f2651205e40b8d71072a36042e286d10d92149c6c28d430cee) (ReplayFast.packedGroup 6 0x14ae02d8ffd29090b968ca816e8313012c8cd410d9a5a4ca40ae8143175503ae37a85c709b9014e8d58a7309e6043407580872356062412f823d043a014c18082ff16c214ac5a386f906da05743cc87390f0e0b941658bec80a713cc08680eb010e46ac12f805306d20c141b4808709da13ac36886c9048a14ac60485b122ea0364254810b0d6608945c384bb1575014e279810d01d646ac5c286c916c2014c11482fb06ee4c2c5a347c586d20c123dac24514c51de626e87f70fe61e1c3e184090f6a2db23a9c2fb14d1015e1d185b080a713cc0c4810d01d6021c12f80e709da142c27586d1006a08ec3ad87590e3a1dec03b82a500a6015402b827d06be16c412d80d905f60bb4083810b0aea083c0f88225065e2ac45a686c38276060c9d481748ab7086c09d833f0ab605da2bbc12b041914ae19886c91b0a30b2133c19d032a111a11fc03519be016c8ea410d81d6062411f942d13fe0434539821904ce03d4295829d16c229cc03882fb06022d1c5c2815d0c3a15dc29383b516e617fc7564577970a17dc2a9c6f102f2468c31e452b966e16bc6e8426794e6099c2d78b37053a2d8417d830105cf2d1c9868b8484cf13b427585b104fa2dac539821904ba01c4285859128b2099c01d8cfd0eb61d5c3d5870f1999099e06580f91cee1cac29787c30a921024405918319e104360c480eb285a27fc275825f021a16bc59b829d16c20bec12d83a7072a0eea086c50b031203ac11f942d13fe097c11e84ed09d616c45b5828d048a2d1c086827d04ce33f407787550eb21d5c8c388190e1e324c70f854909c615e2133c18901d608fca16850b04be08f427684eb0b6209f4122826716c227fc5b5828d168e0434a208df11cfa337c3a987590eae138c40c870f0aee153c33b8d430aa5099e1b4830128bd0436065827d0b221de411d87550eb21d5c8c3877b0e1e0a9c7e0810d01de393c70e8549011e138c134410d86ba39fc757810d0a92153c20384e30a561bcc3e287c704ce1e1c361831305cd1ed6a0c8b408eff1ed43aa4779806a00ec6fd457f96b20a8c4fb423f81d60624278857f2356388403f92731c4227fc11f84ed0aea01c453982fb06022d1c5c2815d26161b44364929d065a2aec5a98c2d1ba508fe1b4850b04fa0a9c1ca87770efe1de45179183102620743ab823b00025184a1c857909c6152411f9029051a3fdaa30d115231a09747fc4e2186d2142c275825f05f60c0411e8e2104b609f4a2fca7313fe2d1c5c282a7043250640ae87790f121d5c39d823b006a00fc0b851aba85a0622710c6df0dba1b24008801b00ce01ac062929d044e46aa70ece21051a3872a2dc2af13e54d1e36886c91aeb0d2c359457f81d606249a3942d16c227fc14e945b13fe2cdc2d78b6b0196087c03880a90a160e5451785272872097437c842101f2409c8bd828f0f3615fc6ba836ca8b727fc14e8b370b5e2dac4ff850b072a28bc2109100a85b50b42df85bd28b3142c1ca8a2f21fd50b62858395145e44042e29114a68f03ac0c4825f285a2d844ff829d166e09149a34d438662350a9a3c395268e0efaa20c50b2873155c2bc8815103a461c3ae87d7047550b6a1c942d0a161714727803504761d6c3d5880d072a4452a1cc50b0b7e16f4722803504761d6c3d58395101a43faa16c50b1c8e450c01a87ed0eb61eac1ca880d220149ce022809924e64ac2678c53319e14f060eb8bce82f72cfc15189f081d703ac0bd93c104523eb2a0ec12b2635506e3bc87570475505610a834310494f4e9ac8b5aa78303ac0bd892f01ae2be408380710dea0424112937794b245ce550935915e524be4978af8a18f00ec6d294869d2300ec0018da58e4a08ea127c6c904520ddc05b81bf049d1d1e0c287470d15335e09d81708f77335c70782cb1c6d1d0698e84a4849f08a406b9415285d06d625c8b7283671eec1e7417b81d602a40bd818915f2030455086c904520ddc198836901ce13b42758217036a0d2457681830e8216c406c8da515f6093c0d991fb0fea21026d2c6c906ee0d2457681830dea13bc17e860915d6471c52c8bcf055e04ec25490c710991d0610b86f50a1609f42d782a515e21de43a087570fea08ec8fd803f035906d60548aa10d9208a41bb833106d22be407384f109de13b428584eb0dbe1b5c1aa8afd1b4a16c42ba80d9036a02e405f810b26ee4c045f8831905f20c1a0dacafd0976085c37a86c906ee0cc436882fd238e2964197813b02fa4c740da81b715ee1d142df88470d15369610b827d0b5e0a945788779083e1d5c0db818d807e08ea0bdcaf901d62bbc49786f70b5e2bc40bd8331031a2a8410a836d0f3a1fec3a0c41f09b6093e25c8af2831b035c2788225016e02f40c6830282f72be457786f7049e2a8410a833f06da1e743fd8aef1542085449785af15e21bdc36886c9083e05ec26d84a90d65093e3648d30831b1b7c36e917728020834990818d049e00b20bdcaa115de2bf46a3917319b505de0bd81e502ed03ae57c8da501d648ac2d78dc915e24ee44f08aa11d221d029cfc183245b051c9414e919542296409d833113c23a4457e83490c122bb457d8af303064a0a748c2130976336c0db87f70fea03bc39c91fb27a537760f481b08e83032c10985f70da21b242c886d706ee07c40f986f514b204ec16d8afd0d66))))) (q (q (q (ReplayFast.packedGroup 6 0x527e2d285a900a6163c2428afb2937487c52c89e122fa2a82582caf9160a2962a4bca01053a2ce2a4ac0e5041920de26084a483cf1bc430e863d106e20c43fd87c90f0a13740f381e5081233c417546398fee17fc31c4d558c3a3552a47c5ff0bfa2c7aa45c5ff1bfd48e63fb87f5106620b431e86bd247152261a586ae922f120448b847aa8ff027c13b547d843a05748ce46398c3a18e2a3cc15f1efd1a2e425868a9c3b021c2428e1d04bd51be419882d24e717f4939546d82762a92a30c34122e9517e22f842918b5516613b809f0205510637593289f5b050c7d652aba6024aaaa16caf32847087468385fb0d7a2ee2a10c4c525f14f2e35e8684a7532d6414e8b30a7072cec14e8b64a6ab298c14e8a689aab51146aa532ba91218f2973c31704e94a0609d8d84a38f1bc426e519da552135a8bec4b904321bc48be80ef26b145f609d86f11f8246da70dc5890ba1375ea4d89e0964f05b417c405380a62c9c2e84d85868a06da593c58900a506269c1868c80a706240298a72821b058c237405380a6375c0868b270312014c1808a750dde26f41508a630b5e0bec5358a65084618742b98d850b1a29da6c2c6c90b2217f46f88a4b253a18541988d8514cd37c625d8cdb068a50826ebc58d0d920434114837700a6148427792e723392c9e0c48a5885cf04ec0a18adc85b704ec6eb41898312043402982db164e48ac180922b1c362e14173821d13fe2d1c07b815d0c3a154c2fe8df09c37483c720930d1ba61714038932319c12c9e59385af05b6062470d80529f5b12dc7094e1b843a2d1c6e8815d16e6050c8db86eb1be12c9e2d78b269b0b1974a2293ca964f04343648d8500a62c9c18082db031215cc70bc6f506ee0cc470b824f167b087498684dd13e21fd44168e1b155a185490f8b3d169617f432e86869c37087426e87f523f604ec8db8d2d03d203bc0d64e15a502136a6c2c6f5164e06246c2824f884a093a6c2c10d044e083c18082db03120dcc6c28b49157a05748dc4d85a61a27c455684dd02761fdc3fa8d2d0e7247ec03880ef02ea097c0f48d85035a0ce459e4b2785b6014c29086c90dae0c1c3298485160b0874a118af10dea107c26e87f70e7205d40ae815f16090b6e0c4810d05b60bec91542db821a0bf42d78b2705f62be4086805315f62bc420f858d044e2a8409d81f10da20dcc37a8afd0bfa0b6a593c189021a014c291852109de0bec5938af89ba337444ff4b2785f60bf42d7859115f61bbc10e8af1083e13743fb87f30e721f0c59392a1026634b40ba807103da4d541dd4b278d920bec1bb86df0dba164417682ef23ae0834063840907320eec038917d02ee005409d82c10c2a2a82127c41f13ed062608682292656043411486c900a6148427684eb0dae386c1838653031216c406c8e151f5a0ecc1f384168313471c02985210d920434114837709d6035c7d68189049e16341f78b269c37043470d8052a6cb1bc459251c7821a08a48e3932b810e3852562d30d15894c2e9868b42a38f043498582fd0d920434114837700a61484277919d89da13ac8e385b101b246728e3c6c9021a08a41bb80530a4213bc06b919da38e1b2411483771f5a0624710d2a10b8a2fd65fa8e21233a3f62950cbfb1f864a8475e530b821a014c1838e1b8b1a4b9a3ddc7bb1c354b9e364822906ee13cc27886df0dba38547d6807d010603fc05c80c122ee00b49b08354a4e71a1c35e863ca38b4f245ea51ab80ca105a8cec2cf05ae3e1a8b9d24319e1374e0ae86ef281a504c2e2873b8e7620dc05a4a578276295a3dac22525cd04363da810d15f1359e37584b709b12cde215846e8f6b04343da8b61010e27fc14e8b37010e27fc53980710b5e2dac21086f9233a34b2616d1c502f1301625d834322e904363da807100a6148436486d7021a24bc2d78c2d0dee2bc452c8c0515f6194c2428af5083e359a602cc2d021a1ed46e4892f0b5e2bc437b80d714b201f403886df083e501c0af8af5180a45ca616c10d15dd30161128dd3021103ae10e80ea922f059c223413f8046063c602410d8f6a014c2908573185a27bc2d7857f027e0432489c1431a5904fe20f91b10dee01c48e68d2d05a20b547e1410da36227bc2d7857f00e216444fa86f5084a04fc7d782ff021904fe4fa80cb0442109437a8917122603ac73b8d090a821fcc3fc87c322f62f5407c8091280e34b40af815902b604fc9954c2d810e1ed63da8c2d15f13f060f4884c8f6b3f0461687b50b5e2bc46e480d700a6148c8cd51a382ba31ba8cdc41f0446164408583bb14b208941cc8aa11cee1fdc3f987390f8610240f68af3027a2fb27e0cc2d15dd3aee252849f032e4912757c6f11cf93ab69648bec9cff186c2384e7d843a507a73bc6f509b939a637a84d49c432fd47624bf797ee3aea616c7b5185a014a70fc5ff0c7930b62d7825f0a46148436486d7185a37ea70ed263077537ee9b3825e9be316345c34dd389e613c49b24d9986662cf2666c33f155930b632983bb090a498a3dac92f0f6a30264f789ff175736645b047b589da13ac2d880530a46097c06c810b044a1ed45398abb07760e9c1d1825b16f60bfc7348b848f6b0eec1d383a304b60bfc9018bab14d20a7c3da4bab97560a7c5558e6916692eae5588e6916b920765348a63053e29ca3e3d1d70419) (ReplayFast.packedGroup 6 0x4ec19f873c80ef021c122816d1b4e0be415a8bd1020d015602a81ed00a601dc0bd857f073a29a42d485ad296229bc17f8a65044639dc3fb87ff0f3e124c954457f82f601dc37a80550b5216b402986c90dae0e74a588a69044615fc242879d0ca61fec30384db14da12dc53b457f8d921b5c24286530927181ca018a76873b16bca13417b80ee16bca13805500ee46c40f686f514d2088c73b87f70fe620cc1ac8a75010e1b443648591244e0cc41ce8a650c3a201431e85f70cf2124c53b407780aa01dc3bc8763281e1bd40f685af00a605ec06b857f083e021c08582250eed15fe10e86f51cee1fdc3c38739295615fc919940f043a1b448db8a6b244e0cc43be8b412552050c5b7477d82862d0a2bfd40f1232249448692270efa2fb20bdc779281e05ec10e85af0afe107c73b87f70f0e1bd48db8a6b0546489c4fd877d858e4eba3b1c1ed00aa01dc3bc80530efa1d8c2df85c5090a021c1df8c5922a91df62d7857f083e1df23b1d4ab043a1bd42d485ad0ec605748db86d10d921b5c242865314d6489c1988b3d0a122d062f4860716ae36ec16d4b3d87120e1423d4a6b82862d6a3b1cb3f244e021c3b1477d8ef2087437a817b02ba46fc8db477985fe07b23bbcab30c862d9a3b1c3312956035c36886dd121a33346cc822528024ffc1368103017a45e203bc05500ee0c12249c6af0d620e6e1f7810680ef07b402a807707360e7612282a48737087437a85af1f5e15fc20f839b0546489c69889fa8737087473b87f710661bd45ae94af230101de0f682450b5216b42d780530dae05b417c8077054b021c12f41e784720e242f9850880ef08742bf841f1cee1fcc3e1807713ea526c91382b5066627ca03bc23905462f5448c83990a1217cc62d405583da0c045a085af03da385c17d836904fa164437a805516fa29d45b68b4902be08741ae862109ba1fdc3f987e30f0e2014237847108520e741cd80770ec650c203bc6d10b22032c68487170782124c0be84a71701015637a8b410b5e07b470b82fb06d216a42d6827d00a6164459e80e7054a1ddc3be91830e3a01545358a65296229bc0f385f70bfa4aa453b87f7243e39dc10b8a4a80ab0874a079329236e00cc03b805500b601643bc4b3d8dea2d042d781ed1c2e0bec59e86d10b2229ac53289bd14de0d740b1861d0442032c26e8d090fee1fcc1e087e3100a1c5c237849302fa10a42538a70967b2d042d781ed1c2e07b417d86c9261a1bd410e940f236e13743fb8833168a186ca08864105aa16f459e4b4183da0c045a081ed05f616bc70b8a7516921bd40ae8b7522fb08748d24b418b5e07b470b86371681385e20f8425262627da5a0ce1703da0bec2d793130dde2d045358a6d137a4714a504b418dde087426e87f30f864c344f88bd51681385e232827d22e61bbc0f682fb08ca0da42d7827d0b22385c07382a50eee1c2c8c1917d14d6299453685ff03cd45f673e821d238e2d0c3fb85ff028620cc31f94571a59385e0f682fb0d9216942d786ef1c2e2994536861d294234062ff8d009c2f1bbc73e821d13e22d0c8e385ff22fa1fdc5568833044e18fc2de8e16a96322444498508a94f24cc49a8508a83f246c48e8508923f247c4908508a55318840b186d10dae1f8c3c394a6a3370b547e84d51859e3e0a698d1c70fee20cc0af941105aa46da321c21d027a4aa493741ed8b4a190c2d7859115f229645778af115e61bdc10d841f1cee1fcc3e18d511a622bac8cd8399081207b48d24d318b4a2be42d78af1083e190c577821b0dee372406b86c902ba45bc99491b7066201c409e8aa1044a34c4081519b95de086ca0f8c792335507e577821b090a466e57a815f234935462d28af90b5e2bc420f8af314b2190c577821b1cee1fcc3f487c30fee20cc37b8053283e16a42c886d715f6473419894b1233652bc57a8c79234e05b41cc84290be610ec20482f915ee07ac6a884ab092e198457654af82be2904a088455236d466e32185a515f22bbc5798a590b5e2bc420f821b1cee2beca5891cd0662014c3f987e9283e372406b85a9090e52bc1d783b3233552c652c930d15d552be36b816d18b610a42f9843b05f22bdc6a884ab15da19840c58496a95708dc11a8da6a9530b6c53681471495529e23793af08520ab42fa54a38bce1842a50ce771cd249bc10e84b71496487c53b4b05a43e053a321cb050b4a16bc57c8a5915e22bcc37a841f028634b403891f68c7f190c35d863ea93f2e1c90f8abaa93721a44338508a83f236c46f9232960b1694a4f8a59160a487ca0f82db029e3d046508f3ea83f2c14a508af315f616bc2d293b929352c162d28a5915e616bc9dc80530d921b5ca51941f0ca60bf430985e7160a11fc0ab821d15f21bd48d2541f94b2507c57d8a59043a2bd457e861b1a0d507e2d785a515f609f4a0f54a3a946528624285a50b5e5282a51c5a514b22bcc2d7827d090e2beca0fc21d2772471c3f987c30fee1f6c378846515f22bc44f08afd17aa12dc2fd839922e6507c5758c5b0852050c230549f8b4a16bca4f93b9a7723742a4fc5a515e616bca4f94a72942528c57d54a78b4a16a4029858f0b5a1b2436b94a315f6194c353860705fa0ddc0f981f509020e143b58509046e0a4aa51c5a50b52014ca4d858ea93f16942d78af3293e121ca50c2fd1609)) (q (ReplayFast.packedGroup 6 0x46fc2d092ab0b3e4fac1bb8331238a487c30791d5090e522c808d031248240428eac5a10b3e1b5c0b682f90472079c62d847f070a4bcc93a83ab0766034c15b802d017a041a8e2c6f1263e3d028dfc6c904520ddc60cc3310de22dcca11857f293d1b66a0285fd183118e602a863918761b648d2d355137930eea4b8b628db3015431c807700a61b644ff89f518760c12698cc05140530ee433886924ea1bc410e89f9028617fca4989fb1b76273c6989175095630ec4fe4d3186620ccc69889f29b770cfc2bf46d98c721b641824d5b96b6356c59f46d980aa36ec8d2805500ee2eac2d193a90842014c2c886d9237e0cc469851bf80aa01dc5d585a30de208743688591238e1fdc3f987db10661f0c36c8b57165e0a740648b5b16b2050c2ff94af1a1210245ae83c10732316ca10842916a21182597cb2d06662cba36cc21d238e1fcc3e187f710661e0437891cd165e2d6c5ac80c9028617fca5782d9081234b431f8cdf0db2515a698c59f0da206449ff832b046e09dc15a8d309b77015403b8dbb17554696558829d155536ee378821d1b764c7c9c1518180e205c26c0c1f106ed34c601392748c731b2431c921f253a18541988d31230229d2698c6c90c724a741988615243e164469889bd14da29dc5338221096e19742ff93be9a631bc46aa82fb15e6508c57e46399a620bec03b8639170a280453a8b75157a2d242d18221027612e40ae8b6d0842467231ccd3105f61bc431c8a4b156a2ab43bec21d0ef918e63788d8114da299431c926e9b0324ac37880771b024c7c5b98d5b168d36065a58b771ab705743214d3180aa2bec9158aa112564c7c57e492b8dce34c203bc05500ee24ac906407792561b248d2859100ee487c30a91bf05f629945368a7714ea299c37a835d0c3a17fc32e8d5a80ef01dc49586c9234a08a41bb83311b020d245368a4b14ea4e7c53351bf925629628d2c30114b136065258a7714ea1bd4698c2171b7529ae36886c927cd24ae02a8a6b0b6624bc698805514d636044958b409b33060c19c872e92571bd402a85b314d624bc495864302ba0bfc8d24a6b92560c0417e8aeb02ba1bd4535921f15fa2bcc6a1c21d028612dc7014c61a54e1362535c92b06021bd417e8aeb02ba29ac5504b3583f60cba535c64315e524ae02a85b314d613dc27e85b100ee4b6c02a892b2406350c8d28d810dde01dc53584f70b6613f42d880d9168215fc6d3833106722cd46cc83a3056a318420b492b80aa29ac27b85b309fa16c403b822925d224ac57d82fb16922af40ae86f50c862dd26e9c3a308f524ae03b805514d613dc2d984fd0b6208a497486c900ee0154377822906ee0cc44958dd30afe46e639d8b429f5f08746834a6b80aa29ac7d79203234a350e02a85b3125e350c39dc21d02ba1bbc986813b0b8a1cec0ba51a596560a7c59f516f8abe163a6e9caad1ba64c34038841f021603645594faf8d9201dc1148377066229ac2c88faf243e18548b7918196ea2e245aa86030cba2ee28b7c6ef1aab08746aa8b770efa2d2a6aac5fd28462d0c6aa8b4e9f5f1b2403b822906ee0cc47d78b75157a1bd42bf4faf8dde1b2403b822906ee0cc453582db029e08747a08faf156a1df45564faf8d9201dc114837706920af437783310afe2d0c5a7930b055e171477d4f419e822ddc2bf8abe9e830874a118dbb156939f62b485749c8349c431f4dbb868a36ea70bc21109b21fdc3fa873923f637766ee81749b7712ec2fe923909b1369e37781430bfe0874a494b35966a0a7c5ae492b85f624aa6cccb4d053e2cb2535c07700aa1b2449582fb14d6350e6c08d31a65e01da5efc29f15552df601a91d519bd29ae37a80550d9201dc49582fb168249bc3fb88332406014c3088a6b0bfe171431f4b4196660a7c5ad4a6b8342053c09d8a6b067e4cc45ad4a6ba44e15fc5ad492b8dea16cc497822906ee0cc4579857f12562bea4f7c10b01b22bc2495d42315fa487c550457f843a04ec32184b924de07a493f41ed8b562f7a03bc0550b6648ac4f7830100aa485402a8e4100ee1bbc10e81ed0efa483a0f6c0550b6648ac17d89ee80ef2ccc15089f880ab07b402a857f00ee16945b980d705fe29cc5a3815d06022d8453986f90c862aec11293ee80ef169402a807714e616945c28b7316f6057c30d821d0de219e203bc5a500aa29cc2d2805516e607b42bf8053125a24c491985a90dae2e14378821d00ee2d1c3bec15d0c3a19e23bcc6e70bf618f22bfc0550b4a1de402981ed0afe27fc11085af1ba224b449892330d921b5c32983010c0e350c8b78b608ef301542d28a7300a607b402a857f0b4a27fc11085af1ba22dcc3bc8b7b02be050c1808b610df246da3bcc05303da0154242857e82e712e409e84d7254e05ca2bfc5a516e624b449892330ef229cc2d785a516d637444ff80cb0b222e1411086f109ba1fcc3e184090fee20cc36b857f295e2dea2bfcb850de2374413e84650afe2d1c8b98e7c8ef316bc2d28b6b1ba227fc0658591170a088437884dd0fe61f0c20487f70f0e24b449892330dae29cc1cc8b8504fa24ac243846522e650645a3849382da124c62d4777868a2ac23b1cf410b7a3cfa39ec6c90b22185490f8a67288a29da0bdc21b02f519e60a185ff265515fe122816d234e124e2f982f8873b057410e91b882f7) (q (ReplayFast.packedGroup 6 0x26fe5428a7913820a7c4df4a85950a272414e8a7c944f2844513476184d21d846784c1198423042670c5c519c11d1e1a18746a3771b7c36e86d705f2083498d85778dbe1b740938576833306648dd52f384ba0be22a9c21d0aa54ba685e82c51f854af67c790a3059a437a954c473077549ee29a83aca1b743742de90da9d8f0bb412f4e4fa4f63b1a722ce450b8a16f47234e459c8a16fc72752838bd20afa93fc0d9082d3bf61668efca2ab1bcc9a0409980d602627a3cf470b8a16fc8aa4a4f8446085c10e8a4ea4e345a412f520d8dea385a2d8c4eb0b612b26199833f06822b22808c1f3202140062979000836f085c0db45b189da16c20d6c215067e3d049b881ac81331b7c36886dd0d92483204bc099012e0832920c04d01891f1e36f86dd051a0a3c3e351b38dbe1b746ad947f236548e60958319057548b62b48276a42b0abc9d7520f81420832906d24d04b5361610b8d84a3fb07c49c041e782da079c17c51c583fa0cba8dfc1f3237d467625c919c9f5b055c17c4ef59dea2b7a70ec0d927dd36ee1c494371361356e2b482749a9f057c30d86789a831b9c108813d0bf618e2425c65b10952d661da83f096ab1b4436486af07de1ac2321c64303d204f4941491f82ba187495e490590721e82361c237046a08e49ec457f870a0e0c1db415b820e01de1f683be80ab056c03b857f00aa168c04385d1020e0fb470e83be80ab01540ad857f060246945b6857f02b6015417f86c302ba356c59f46c380aa01dc6a1931f16a915fe52c857f0d860c0c36180770b3e015490b822927d6015403b85a302b6247c10e85d100a61b4436486d7120a2d646a08af5090a194c3038af31a862bf26a0caf3043a050c0ba87370f0a0d7c5788aeb01a24cec6a74b5982ba2baa48fc5d116662cac0ae858b1a862cea482c5a10b46167c36886c90dae247c8e2941f06ba05740a181750e6e1e1448280d10e2e05f46a78b59090a35043294d4fa75e0ab4157832f15d92d66492892324e92416482890324e91b0e03b815b0b42167c02986c90dae2bcc6dd86c30ca6179c30391a715fa3eb457a46c380a6015403b859f0b42056c17e8dbb15e6193c2428af502be1b0c11292ab27d62cd402a8ae9043a050c0ba87370e721e645ac87a106662bb25acc35f00ee08942d18b59169a034438b817d03162d7c39e80c109860d440ef46c39a9e2bca2bfca59241a2bcc03b815b15d6057410e857f0b461b2436b814302ea1cdc39c87850fbe1fdc361865323fa181c3758afc8d8701dc2bf85050a06056c029864f090a2bd431093af0d8611ba906c0551bae0bf40ad4bab8f921e7203bc07714e62dcc5d58077241a2d8402a892f010e1be490a8b4702ba483a90ac15b00aa483417f892ea41f190c9fe8abaa41b01dc0ad920386022be25d5c07702b6015491589ff06022eaa8fecaf11aaa2782818c12328b93d0610a833f06d937761f685d09b77237c46d85089ab72cac14e89f09aab088421084dc9a9f2a8457784b9067e45d2620c4b728c11cfe39f87e923d92cc60648b30983313dc27e85b08e8b04ec19f82110e8a0db25bec29d12092db65ad8b33053a27e25aad38314051d163cc879d0e721d146ee457f91be15fa31cc15d0c3a4caa2bfc05311b649d20adc0770afe056c5398a7514da18e498f8a768c7329a411184b710821ffc3cf940282b715fc31c815b15f62d549978abc96ab2d8c5ba8aaf8df236ea361c429055a31020adc6390afe1b0c0ad931f155d2ce61c4838518b62492557c055265e24ba3c0c5e924911cf6263858b179d056e361857f0c721cf43c086f1043a1b4436482db02b60cc4666815d0c3a05d499587390bee1fdc35884a909b11e063788d5b15611cf602a80770de215fc0298b3916aa167c31c86d102b60cc439e82d9867e0ccc557415b85b6087407387a10f321e7439c878110661d140ba817703d2056c0388107015206b455a85ff05b22df431f4b5595760cfc0da917496731b445b0891512322ac42cf927502762ce470b84b916b52ce61988339169a0ad41948d4f06551b0e2bf86c306091d4e0cc82768d8701dc2bf86c30b3e18e402a86d129161d4c9978639044a35523a9c6f106ae3d045ab873d8616021c083857504be0bb419446c396c22e1c5b98341284515fe31c86c904520ddc198857f14ea1b0c90f83491496299c0c1922d14d91b0e2bf8a7514ee1b0c532861d14ea1bc45368d070ef2085c418873d14951b0e2bf8a7514ee18e42fe83690ea601dc539822912563554525457f8d9218e4114837700ee015460c8b39170a0d7c2d1821d16da03442bf8b4902ba40c45c4921f06922af43618b54a06330642bf8b4902ba2dd46a1c6eb1a8515fe02a8c19167201dc5c285a316da03442d086c90c7208a41bb83310dae0bec818921f06922af45aa8183043a2ce41af8b750afe12e435c8d9925561cfc3c68717062a055c9e351d58dd604ec25d8e16a06330645c486eb0d9218e417d8077170a08a41bb833116ea180c2bf8d5515791d268fe8748a023080c0854d5580aa18e42d092ab0b3e4fac029860f23aa121c8084c198d9218e4114837700ee40c460c931f0d9208a41bb83310de21b242c88d551e814716486890924e9355630a8d54a37f080c0844b358da21b5c15a8b3505f140c631c822900aa1b2417d805300ee) (ReplayFast.packedGroup 6 0x1e345d147eb8976085c9df47e1a99a479c9a046bb8c4e11ea237c6bb0d7210ac23784970fd61f822d6c3670b5a1b8a6f7cdf31bfa0b346f754fba4ea17529f7c22927dd4b5610b92d4832f066c0cb409d808a0272a77c487074653bc20d54f98bca179c62754f7833a19cc19552358c4e121491a54f58a421732a79c38729e51f361c385210f9908169de85e70bc6081423f4197832e00b2a79c3d30a1153c620a84170dae53be1018482a9db07f4253539d8cce129a98ac415082e1b449ce466f833a4c5224fc4c1093d19ae335866f0a1153ae2d19190a9d3036420d54e78dae10342415379802e00a40a640ed802603b23e7c6fd0ba51f362b185088f671f3c3d947bd8f9a1ef26bdc4730881027604e802c84d7026c0164187824a00b2049d187012609ac0c38708879f15541e747498b2e12e420f8d7a822739dc9bc84708223044c08881150e91356e6ad9481232138761148e1ca9cb181c30481eca7ab0d9431486e285d7185c36b82eb047a0a628afc5a529693bce8af825a9d733ae416b82cd1de53df618f93d49d733ae41678f7ca9c716948cf941ba8360a524dbc5ed057926864d089a30bfe26da4d0c6030bfa268206fc2950d6e037c12c54e18036036c12c919ea9ab17bc2f586e29f3b11347ce4fc788a23f1aa15c70525590a9e23487590ef60a9aa0dc0db04f1501ea0d82a6a77b17942f186e2a6ff19a419746858cb612c434252bf865604c4339866d08811c4e37584b70c0619749de84d48bbf034495f448d8df2088c1b887991066186c320879d0ff61374a6a815f26fe186c37c822306b2107c2e285b7023a0dc43cc87950e721f8c4028bed1cfe50ac2ef848d022e016c389537f8df2088ca0394130b8a4dfaa6fc7990f3a1f8c3fd8e7f1aaa52148c587fca9bb18943118508a9b7165c21185c8a5b3087c96c54d98c361902a6bc627074648d4101841aa5b34b6407e534185464d02a6ac15f0c361bcc1b887990e721f8c4198bed2856115431e4e7f82be39faa69c6670cc61b3c2428b230c12245c1d491f8a99b1bd4a6654d18df61ab2a67c3a327f15336110842509b9399e72882cf1ccd2e563038b229607189c24049e593ca2c0c4f5829d161d282e5ca8a0aa91f158c1ed4b298a721b8a57fd48f165127964f282a3053e278a4f2caff054227928a7c44b08ae453aa65d443005a4a54031829896532c743018b28a99308d414d47258e4a315a69bc5211a6e163aa63c387070613fc278858f07e1531682d907d08b23b8aa61c9f916b60a8c5b954c196b60ccc5a753a9a752417aa30d46120c2426422e8ee8a97f116482e54bd89d613d42c75089a112418c2298eeaa977418484384531dd152e62b0858e862b1e643ca87870f1a0c54174539b82da31e48d3938b273552de8b1904a827304e400554b58e0217526bdc6f5042e35eaa50c1a703563b6aa49c38529252b3e25c84ab159d527e25c84ab15c5526e2888d1290ab12ac42a4d8d8ad23632725c51f1c95124e3198492a62f167498b54978a3233f2a10c66728414e2e29e938a99bb059c66e53e586964f929cac0652729524e29a8508935f269c4d7842b1339079e0f391a6a6ab3eec751902d26aa44eaa45cacd095e2f02a3dcf7121260b5c77353ff82f24f1e964836aa73f018c71e5269a7fe2be2910d2211c793afe75f93c71d913afe228845d1d7d47ae9cf91eb24d15186a308eef08ae3b72a30c45b08b2419aa2bc53704a94b1637a92c50b91171e37a85c709b5507e62d84869b1b14dc6c6541982ba467610b813d23394ffe20f8af0a7d711cc09853e7812a51ea9eccab5066a2d3a94cc05d25314f2e5b9841f16cd1dbe13f876e96032c04586829f1635482e28d8fd89faf0fac3564e4b8a2e14447eb4e3f8a26146428f91149c7b14dc12b4e09a416147428f90669c0f38f47038e0908a2383a71ece3d08ba114c7254e3d9c7e115471e53c788a63f229d4d09308ba3b9a9cfd26908aa117482e53839f3a3ae422a8fa6a7031bd46bd522d851a48b28f9c40d23e52e762f98b9c9f6b3ed41ff8fbe9d2f434c86b90e721d23a5c68f8f909e373ce42288f1aa6eb06142578a9ea6e33a248478f7120364d5628990c6a6831bdc1b8533ba0be285c7b851eba3d63b92965c6f525952fa609e8be8a67308449ba533184461be426e91e727d14c6e1e88416a53f015c2434753a4ee1d4c92443b9870a0e0c1dc4dbf824a17d2678c5210ab1015e29a805698df1bc499c4c218de236fc5454ba398de0c560f48314950b2e8c1518a84979b17ec25b93be907320e49834bc7a396316a5e1c05d0481289e1d18482940b289c5024ad386720cec5694bad8bfa2ea69e59306974f0bcc12f4ba58b8a16fc8ac4b9f85a23cd25cacb95173e2f0a5d1ca85053a2ea25cfc29d174528a611184dc9427284c5144a79905a1a12513ca790546289a04cc6df0dba026494f825a82331bc430d811893a30a7c4e84b9d825e111a53cca7917592e361508ac0950b2f341508b9e942f147c5174a05942a281450b4a7985422e2a522c6eb18bd28fe440829f10e9289e14e8b8c940b0a7c5024657842204ec32b4a1394260a7c5234a0d947e289c5064a3f947e0a8414e8bc6947f2e5c1518ba49417282c50f829f1475289e510829f147d28465138a1117960a745d34a1194222e72513ca271489)))) (q (q (ReplayFast.packedGroup 6 0xa40564d1382ce4a62665ce3f1c963e942868fa29987181c30485089903363c40bce3f145e16fe2df85c5102d16fe87f85bf222931de21293aa98372d8c7cb8b84976b0a8c5864bab8746469c1fd83f509364982407c34517691e9e36492d684d704a413581088817458c86d4179983605e21bdc6270c660c1a154c6ff1901001605683b10766102c7cf80050f4e344a002cf9f05520e3c020880f1f9e0104002837b1eaa39b4760852f024a048c2a48fc51f06202c2f088010aaa0f947d8480f9d823f2c09292568f4f1e9c3d28f570e1e3582205c5d116e50aa63d2870f0a9214bc7aa40ad87663d1c154840b0a22203c7e7900f008614bc056480f8a220ecc51787a71eaa39b46b9827f04d63d823d3c5bd0a221e9c68947d78a72189c1d6477b8a220e32205c2a90762102c7fc91010a5e1dec815826b1d423e943e8c551268611a23bdc2a90762102c7fc852f220209fc7d28e3f0aa215ee405881323061d748c6823a84d708dc0328385008a09aa205c40b07620ecc7cf440b855216f4286840b055608ea205c38500ca0ec4154840b008a16f428685d10af63fcc297892d0a9200b4405809b230e409c13f87d68af700fc1c2806507620aa420580450b7a17442bd8ecf125a00b405d814a8af716f42e883b10a5e1544405880f230620648c68ce904fe24b40228065070a0274016809b2049102e286840b08d208ec73a8e9b005e14bc2a8880b101e460c40c918d19d209fc74c934f1cf5102e2de850d05571d64665875685530ec41cc93af1c7e31dc51790ff222a3a7c07a85bf0076525c748875b0eb2330c3e8877b1032109c15482ab0af6102c5d5941498ef0ec49d78065070a01147fb802d046e31da7fbc09b18ef4f1487f8ff7222a31dc81453c59c7e28ba9d7c3b31f994e5e02a82989d573aac89d534f846e02940165345875a13d41ed53258c520be294cc62708fd493e38094faa41f0a648cf920b80a645ba8e3c66f099137862b28de09d8b3b141638f86a2b307d414c50cf870a0ea40b3847f087e1422855c5110a5e33da788c6fd0ba93bfe2f387cc9de344ec6b090048f4f1e943d38ccb8e1e206466585489d5703d47554e7f8d8e1b5c2ea4de1891e09d404f82989bbf318ca654dd99f7617147e64dd588422a326e3c15f185a39fa6dbc5a324f536c606b82989b430364a754d9d8aca2f426c3c221238d35de2c58d6f8dfa474a6b4c0550b9d2c9e3198b26996f410c1658eee8f631ec465b451b8a363e9a3b6c76d1919356e1d194e89aaf0cec15793c328524eba54dca9b24c534e69a284689a2b0b3416982d71de133d667a82cb05a242aa67acf11058a3bfa667c245053132ce876845d219d324e0ae949d2345311e13980dd1ab5300627684fd0c251f263e48dd5196630046238ccf19ea07fc6d88d1518ef146413f85bf2871300668a87c91baa32cc01d8c9303fe0d8c1b394970eaa1d6c8c3872718ee33d4a40946b1b391f266598c011aae0d8c1b0944d0f923762649cc011aae0d8c1b081a1069d31de13f8c92980335a46b78c77058e300469c4ac795922b4c5634d699ade35a463b4d6f99660d8c1b293c5058a34e26b4c2d51bb11f261b1836505ae0b3463b93c51a711cc63ce87c90846165c06593250196108c3ce879b0e62208c07d94db015215cc1fb4d4d899a4d3a69fc0d70f6934ae2f682c29a33053ca304d0382da18cc17c8245061533e68ca815099df4f94195866d0c25061e023818699cf0d740ae874c8fb3136423187d90fe9126626d9373093132e61678f78993b0d241bb4c7d80aa1752634c4eb09ee184a625c33b174530f6139809f241d209e15085990dea53342128826982f2e7462d42e585ca08325e9c3f3291e0fea28dceb9215a0b2c78f45178a2e144428d9158965f14449054b2d846e532254dd1a70ed51e5e28c8c3d292d1dc601d8a9b0eb51c8e39183630ee248ec66783f48ee3340c1b1836506ce1e5c5968b2b0ee24f14597477186ca0d9c5958363165a31a43b88b2f855e34aa3b8c36306ca0d9c6738c011ad235dc22a8b328e47340c1b1836706c21c8c6448797165d1c8e6a68c9d0ee235dc391836306ca4f14a48479783fe09fc677477fa32a28c238dc79910661f8c39c82230fc21bc473f815f29b22a2ca09850f00b6537a38ad4a11ca606a4741457981520fea09cc22f2531045665c8db70016285c6b781391b0e0ec460b8cdf0eb2206408a83e11b4233a43cb41398016045450b8d6f07c236841f68ddf1b6e1f54607411598962f4c6b781151b420f7c6ef94970eb220646b28cf90aae14642bc8db70b7e346208ac1150a26002a08acc4b01221c6c60b8bd31ade00ec116823b000e1dfc3ad83b11b0e0df400381150e2a017409c4bd3989600ec28f823b0eb61eac1c88bd31bc234d46e38453000d2f4e22e845118fa34f46e3480da72e203238dcc4b007634640778d3f1b4202440578bd30e3534fe6b28cf9218e147c28c8d6f07be377a5e9c4cd099e016402d8bd2904b0ffc4fb479787da377a3bfc2d71bc1045608b81151a7e36f46e344e18dda20943cc946f0f2d0626375818884d3023c3bf84e109be493c134477f84761dfc3aa84e3230e09a2983c51319be4d0c639477f8efe08ea8f3c50d0b7a501a6fec03f01592e8e32e82af1746187441893069be71c142e74ba38f0a) (ReplayFast.packedGroup 6 0x3852051c0a307b509ae75c851a800b23ec470829f11d5000620c80010e0231f2000c005125e00142af841900020ecc032922b045248743538b230dae2a9c3eb40058832157c37d800500020ecc032838527621f5c5918b950a421a3c353826b243a0ddc04481f503f2005c2d6854884d700041d9841900ca00149d88dc901ae09ac14c455f800a2a5c5088b071b9109ae36b86c90abe49ec329852104d60c0a583c00101ae483a54ec5210ca52a5e4978a118832001400083b306c21c0c54b8a9d14212b0e1c283a9294a4a62508d22b297a483c5089208953b2a740004a9780022a5c54ed4bd1bcd2a5e0328001045210643818a9715860d843da8a9c95871b5c29c83ad154f036497f4a9d800210641d987030ca614842c74a97800210641b083b30e061334508c6270ca614842c787b58abe158437144198766001454e8a110f6a020c54b8071154e10644974aa794ba087459288fb07320e141148109060e50d46e38e7516411ed6000858b15f62a741d9800100aa4cd452c821d0baa1b1c2c18e1b010601c41cc838511b6371c0568af50f6a433ca1a4a9d952e284400283b107662a9c02a93351bae09f44f08eab0af2144c54e80f51d3a35cc73c4aa793d649f4915827d27622c4c2108eab0af20a9c7514a9d9d563a8c87d8511007a35147784a9b812e525254bc065008a022400280ff272e0114032838500aa2a5c49785d50d961b3437e88db015a014c1844a97942229f602a933515f128ee1a291d494230ec41d98dd9142e43ec2e2910c941b0a6414a81f5193a378240bd15906ed10666e4826d80aa36c2135c3a903cf18cc0f34005800a4e2c1368d771b924e2c1368d7700ca0014044804524da000429e92110ed651dc90f82ed0832388413544198dfe1a3c17a80550dc509b69c5826d0b4a175438085b3083109b60328005011201149368001271609f41d883b31b920da440b8a7316e6050c13641898c06062240bd38b0732278457e8425102e158c1f1858f15e6148425b8be2902f109411086f523260fcc57884a90b2e032c62f478b9e863b041668ef88ebf13245e9457b85164d842474579a5ee3eea2a4d2330a12159435b4419a7160c2ca158af8831312dc0c4426b800a3724002926d271609f41d9836904d609b4155c2e7028e2952136ce5b1e7e0a9c760426b800a49b41d98a3b14da2b7409d8f2d01ea396a07ccb1b14ba2fa45534053a6c608941068109016e45da002c001010e4e2c06b876b00ca14f49089477046a0ecc903923105ea0014011805525ae123c0ca820d0452089407c8419029e04c477f805306ae4afa07cc0650a7a484404392312716035ca3b80050002008c1d9817900aa4b5c2478195041a08940808229076203e20bcc55f0aca4b5a07cc02307461dac8d3843d291e0bd411a90cf0a42014c26483f280a72c8c1854005810e4e2c04180650a7a484411a8385005a015496b8c63014a106494b83b3010e1dac8d3938b070a01940418235005a14f406b921128ee01c496b826d04d60894029800522be0c2a056caef1542301457e405380a61bdc9bb4053956229a437a93d2800b29cc5a98abb16c24a245b9400187620ecc03283851c7e03e40008083015a0014000808701f20ecc029853d240e48c40bc878b026105e6029853d00ca48440bc80f90002035c1b385d100e204a4114822514e62d8455d86f91b95014e07c800101ae014a056c0ad005a14f440185792422015496b8c63014a2eac20c400581f2000406b808701060d9c71f83b300ca0e140a7815126c60894092811f17e22a6c0294001876232042a480f90ba201940008047011209749d88dd080031744000825d15f1000607c83b119960ecc00080051f99000613e8a2f221a28bc2bd82ab0476000401f8ecf0a5e1d7c5ff457b9ff215ec78e45498762205c12e8c810a9115ee2978dfc8a9303e413e83b1199628345178ff321fe14bc2bd8548941b0ec466580051f7d20c67df90b905963cc240bc065011200bc07c827d0ba20ecc6e48369227a3eec8f3913a8fcf3df41ba86e28f1706549d68a9a8af309c42d492d680a703e471f83b300ca02b49d882990dae49ec2d48053219d03e607c81799b1e0ec440b40f98ba203e452e821d14222c1c1cc807102f21e2c59041799cda174407c8a11015a0ec466583b314ba05e45928d13024a1f9c58d41798c6e0c1a07cc5d107620e64038808702f220c454b8a7d137e27241d180c906022a3454e859d08420884378840918be1f2c25487330af203e2418c831060205e40438a110ba201c45c28b7b074627fc5b58b4708425032418c3b30ba2021c0bc8a111cda02b41d88ccb141a20c41824a7f93ba0a7456148319a26049450587e782863b045178f1882f3021c50885d1073201c40bc8301137e281410e878b8c42057c616930e82f3284473683b1199617441cc807102f22a7453f861b02c64c3c37887e70fbe1e2c41882e90c7a1904166800482f3057c10e8dc7175e18840bc4a119cda02b42e883b3073201c473a8b0b010e0bec17f8a0d142226fc6e3821b04322892585c3b31cda02b473a85d1073201c452e8b21043a2c2c6e38b249ceb2c9c09791a6961705943148b0b05f2057c09791a716412c2e0b2807105fa18a458782f90df20acc7bf8333161539b612e938a9c971aa41fd4e3f846a)) (q (ReplayFast.packedGroup 6 0x23042ce88050fe6222c42045c98de24a443f992fd100910be2558935042e10bc56f40b1926202c44944597842e12e4937842f8fea47ec6cc437988560432058c9b5126a0de421788bf0b92165c2cc897f127a2154255819f129e4a4408e87f70b7202c22e4c5c9124121ae30d861d164917264da8379085e172420f88bf0cc20d6c49a84ab09aa1fcc3fa880523f6237c46682171b31216e1c183851221172645f835b126a25fc42a894f0c3a3bd446f88c6885f19841ad8935070a0e1c1c4887b10aa21f4437861d085e20143f98b21083e53c443c442f8b2e166443c841d10d50de60c5866106b624d41108425299a1fcc1bc861b15ce10ba1bcd4cd0fe624d41c2838906f2264c62d89510c3a10be40285970b3239b44bf4379a99a1fcc3f48425044219dc2558499092e10bc49d8e7510b60de430e88050b2e16644c0841d12810de6a6687f910461fcc21283791e2620142e48d5f0c3215542a191bc927753343ff87f304420e141c48eff1e26201430b848302ae1d3406480cb12753c4e2cb85991277253c20e893a9dff53343f982210c3a20142cb85991dfe1f840cf4eff870a0e1c1c494f1127925162cb859d12893bc61ff8ef09df33cd42288f149de30e0c1c28f2508a23c4a767c385070e0e247938f2b07fe3c8a75cc13b26e93ad65448a289d5708748db4adf8de22b7a750c85f117e229a73dc3850712186c73d4e9f868e384a74ec3410f412416482941097db057c5f64e9981ae333a33ac387071219d24a7c3850712253c62d898090df0e141c4886e98670e141c4815f02ba30ca31ec6f1070a0e2431e8a8b1cf71874619493b870a0e2449d8c5b128123361c283890c3618744664a7994f21fd23f5c7eb277e222e10e888a8e8f085437b87468b8f107c2cb85c69ceb0a8c1508e749cf31c0c94e4e75833e2502736c41d127d396e4d3921710f926262cc89889c7f067c49f4e1383220c9a6f4c2d305a23d0a134c03b04d130c601a8519186137662568e129b970b348494bc38a662f0a6c0c3830712355e882910f1e86114c8a44ce38d9e1aba619c95f18b626aa59cc383070e2ce449c858b167b131c1f84b39804e0e0c00c8387018a0fd42c5893891bf127c0138383098e03045e948bf870a0e1c93f4869870e0e249ce47a78976085c3758ce326e61362283c385070e30b20cfc8690a0e067c48c931309f2035c3d382990042096417e8803870a0e2462d84870afd1e9e06b822900321b741b386c906ee1e9c2eb87c70dae0154015802110060bf40b784851679200e278850307060e2430691eb12411e9e1c483870f4e19bc06b829311be02a4364822909f222fc49c8929096a2ce4401810a967308a41bb83311672224c0af8de891bf035c14991db04ba237a3d3c229004e13fc1aa82790f4e0dda0cfc8690a0e246424f921d0692009c27f827925ae1b7406b932104520d9c01584f9033e0834918825d0215244604383ba90d334fc283c9190a0e21a445f850305be00ac15f88df243e0c0449c8935189624445b5c34716d5257668a8cf490d3141c48c8869112522de17a8258913b140c27884ff09f252c2434c869113a0bec90f88b6913b487c461486990d2227449c895d05f624324aec90d0dce08641c2838918b623dc6a788f2913b237c17d830112b9141e48c850711391d2e0ae835d0e964f42454c6d7052922760d080270032031427884ff07060e1ca15858f07e919d6454866f1139141e48c867510d20684283841d0a0613c427f84f9123a24c421188df05f60c0448694a7261a52c2283c6ff0a0600ac01384ff0a0e0bec15f8ccb04f2474c96186ab26d1141e37f802709fe0e1c1c4850706ee0d2434c82791b9653b496145078b4a0d9c0fa81f91bb2467c37182f50a0d21be4378c5b10f92c86645885e90c712e42558863175e21fa33ac9190cea30ca4dac6f10dea26d233ace6d175e089c2818021004e13fc27c921f16421694382861504f219d4a7192310d6e09640fe820b1b012c866ab921f1cda2ebc281802b004213c427c80191642096417e860b1cb52c86013942f09e213fc90f858f1aae2ebc2818383070e184c5908e3f03a20fe2590c1fd044e00ac00c8b209aaf17dc90f8e6d175e00ac01384ff070600641c2838913421c0c17e861502a2141c13c942f052a080c36b848300aa51844b3899912a2268c6ab89929cdb487c18089a10a0613c490f83010c162ebc01580191cb7054471fc383071224848058939096224a2710c421084a2622466c8c318b623326fed03d21320b347b94de79d1e3a041668e649bb3009c27f86d10cd209e435b4dcb8056008401384ff09f2538c13c819f04b24b0c0fa820b0406360617a91ac995f0e1c1c48cae9ae7165c9654d45855e324a665c6ff069236049244c9d897612dc4654c81890a189c59e4c33804e0e0c00c8387018a0fca24fc3870712199c24f441d8b5e0e141c380e3083930b62d18414975f064c9da4b7d96fa21a25d5c385071205740af8b2496d7459c94e4b2592a2316c4c94b2182a20772589c2d31f052c2e0a881e0960f2a3c8e5812b02a92a9e27584f725192a5e2f7844094231dac9d848eb866e2f32470cc3303b51f5e3eb82d319e91f5e3eb8ec905923ad23ebc2c705aa3e2a34ac69f0d2a1b8a2afd4d5088d146e87d913f08ba3cb220cc217095e) (q (ReplayFast.packedGroup 6 0xbfc1dc864f00560e0c00c838902a2381c479449f8df23ad2217c99d02863ab48f1440390c621ea0f2c507043e1be459c81e5023a12dc4bf4401897236621acc383070a0eea161c0270c6e0e1c5e1876523061edc40580cf28aa3ed213dcc81004d07960658421256e35520a6c6d10d6102c637584d8804f0e241c380270cde09ec449821d126a1bc405888cb119a0794680884081632484013814d27ca140c01584f100320e141c4861102a20afca0f8d80804f224c10e8935029a009c4b380b1093e25ac2558d11108102c6449802702ba057c058427b924224d4378889307060e149b5935883cb12ac25c88d0833f1094210899d0a0e25fa0a6c935029a067c13d84b703ca1ffc3cf87f710662684013850300560e1c1c48e9d12320b0c15f833d129219bc4aa943d16d6230a19ec61d0ef10b0e1c2838918b6067c28184f10c1600ac00c848702a2360213dc9a1033e05340138935070e0e244b9866f136212ac0f287f7106618f20cfc027126a0e1c1c4842f12ce268c33786e71332196c13d819f118225fa0cfc27b13460e241c3802712ce19bc4cc865b126a1b9c217814d095a07943f987ff0f3e20142ce893f1d3a067a13dc35906be38fa0a6c9210586100c229833d0962100413d850309e2182c013802b00320e141c38389099219bc33a896507fe05347924403867a12c4200827b0a0613c43058027070a0e1c1c4912307fe132433789650a0e49fc201433d880224d42fd88d707120e1c01389730cde26c40c282c308ba11440158019067a0534767433d91ae0e141c3833d131e26ac20e927f082e251c44380c706be084c4598c33189912c620082c30a0613c4305802b070600641c484b10d0a112c0a6900a8d0b00ac00c8389229a11640a68f3a896300ac00c838908ae114422e814d1e711006200868513422ebc13d850309e2182c49a8385071212dc893914d07fe12c4403842b13091a161c1838707e6030444394c70842141c4c74401934209ec28184f10c1624d41c28387071210048a4912307fe121c23294f1100d100626182c304f6140c278860b126a114c200880308561faa200c4a907060e141c383ff1b223c940e981d507ea15cc4948401092210ac3428e7b0de24acc4354685870a0e243738685108e20fc3fd88050c3a108420f929110de246490b8e5b18b62562161c2c30f26130c4d0850309e2182c1c1838922160e1c1c290f5100610ac49a87eb8fd6141c40347eb926a1fac403c98f129e13fc45347eb870a0e1c1c488bf29e21fac43e4803870a0e1c1c48985117e141ca78887f0fd710944d74793858609ec28184f10c160e0c1c2838707122ebc4d0911321ea442c24589850963141ca6342c384f6140c278860b126a0e0c1c2838707120b0c3c984b10fd617ec46b8dbb0966441c879842b07fe26aca78898e8fd70e0c1c491132216122c46884bd1b7512c628184f10c16009c49a838312e625ac2fd84b122251e4e28184f10c16009c49a8383070a0e1c1c4866f262a25cc4b285fb21e90b0e28184f10c1624d4015838300320e24161910b0bf6235c0a688b3027a3c5a161c50309e2182c0138383070a0e1c1c482c321ea132433789650ceb22fc283840390e610944b7433d870a0e1c1c4846529e2253c4c788c71a82229a161c27b0a0613c43058027126a00ac00c8385070e0e242fd845512e619bc4d8842b135653c44c7814d1de109ee28184f10c160e0c1c3827b134243e213dc50309e2182c1c3838905862684896844b04f6130c28184f10c160e1c4d082c3071244b4225827b08a63ca40e98385223636a4897838307ea15cc49a8385070e0e242438c5b29e20cf449a86e7080622644aa821d0d0a4aec4204403926a1b9c013861d09fe229c33a840310961a1227fc61d1f5d0cf6459895f0de2087431c42c3805600641c383890586114422e814d1e4d0b0e28184f10c1600ac00c8387071244b4229814d1e5109ee1c18387071243dc89584512261079637884d481630e141c4896918b62522013c8790cba0cf449a8027119632742fd833b0fd5009e0f28879126a009c4018c4b12a1009e49a88790a0613c4058860b061a00ac01384ff07060e1c1c485fb096e21548058803033e0b0c13d90c520660c3c87681d107e50796254893510f21b9c32e835b03ca10bc3c988c1033e25fc49f859d10121fec26c821d14d9079625484c303ca200c49a8879100e18744864807908a1b9c32e835b11be201a422c855033e0e141c38389108a53c44a289891279211642a8919044e12a432e884506624d22422c5fb0dce1a2442288df90661de242ac65d044623aa3c9c33722e9079643c89351006079442a8c4b12a5079649a88790dce19741ad842f1332264c460818b12fe07943ce88090b3a24fc0cf83370f4107963fd87e50f26136426a92f503ca0ffc23848c1883a22fc283893f10f62674a6685992565215643c89350676215430d85fb0dce19745e686890442088c41f887f033e511445f89430b3a2612445c2230de252ba43cc0b1127121ae420821d11650cf6058893912420e0c19e89350bf6140c27880b10c160e2401581a100320534871830d06a902c624f80b08b93086c9a0442f926a0e141c4886a816324a405889210b160e0c1c38b3d095624d437885070b16198437e835b085e233446385c9033e) (ReplayFast.packedGroup 6 0xd7c14e88db122a0bec1808909083a2242107c239046e0cdc93b80c706be0cd437f921d06ee219c1078891121e22ec064818311b60bec1808909083b35144994335847208dc19b9277122a0cd480f8f5d0052005c165814b0e610cde20e8239046e1c5449b86c3066e0d0c193819111751b0e46d8715126e1d2c28284f30c1a1d84361474b846a0bfc484889102ba0d04a02821b0d0a1d2c3cc82cb0e72460412f474b818e08d411b874b1ecd1b0e0638235046e1b0a3b0c685018e08e411a823722ca0b343a5cf5d04fe3d42398c0c7046a08dc76d8ed704fe3b3238ac41d12291b0e82a8ff104fe408a342c0c7047208d411b901f206a09fc7f546758446087444f4337866e2452325c6171f59107646d841d045208e411b82fb06020ddc36283290aff242449b89331896243a20ec41d09f3236c17d8908883b236c18084f30a0a183411c8029046e005c20e87d702963a7c27c441d91b624dc18084f30a0a183432580c70afe0a8411c8237083a3a7c33a85fd20a919d611c93b312e1107611c8029002e052c20e85fd1a2a2354457813b1d6d15fe11c8029046e005c2bf8885174617f4438841d1d3e052a325c64b1102031c0648239046e192c45589b30432312c4b680eb1d3e0c9c4d688d302fa12d41a2874a8c9708e401480172696052c3eb841d0bfa24ca305c22726bd15fe11c823706760d144388e9f10c1140e4878339117513e649b833b121d0c3e3649368818f240c06394ab0afe1c54210864b1101031e48180c72956219a063c903047208d411b944305261b5c36881fd0d860cbc06388e909f22392063c903018e0c3ca2186d70d8608dc11a859123be140c4ab894b0dea0c0444b895b19161fcc68487c317aa182c33a8505047200a42798235002e45cc7a9861102a22fea33acc8b0fee20cc545815f059e3aaa305c239046a08dc8108fed012a15743b045039206031c11c94430da208dc11a829303fa0cbc2818961055e3fb47c0889f261a42e4289852f0a96462465545038472510c3688237046a0a4c0fe832f060208e428184f912e1140e11c930d113613e6157805520710c3ea2186d70d8613e44ba88ed129a0c04451930d1315031e11080e7120613e411a82370df2140c39882a3061e182c9f4868528860a4c36b8591018e1b0c33a894c861f240c2818731054608e411b9039061e4062398c64b1259140e4818503047208d411b944323be0a4c36891c512d91c5627c8235046e477c4c345038df2088427c82390546140c8f493e90d0a258c0758983095e12b446293e513191a1625482a30e61140e1988503121d19d61ae8239046a08dc15186f7043e40e480c8fe106220b8e18982e105c64a12325c235046e477a322d37f069d18f630b82f88aff240c27c84250afd182e67291e90aff107c43b45078a0e233c25588c88a0f12bc25c8996866f0cdc487433591760cd44874503847208dc193832903fa1b4459644f981c616bc59644f19dda3ddc1659040885f43b47c982cd214d107611c8cf51f3103ae0ce80ea88070acc19740b58de202d21dcc32b064e15b42ba438980321c0494643878c8a192c371438589c6272a1c1c52f0a26152a1bcc51f0a223dd20a4c04102910d6636b86c90ca509ee8418ee305ae3dba135c1f503fa0f741f081da829305241c841e5a2ca41520cfc715251d058e74a90d9034e3c1a075c239046e19cc197402b8b4652d2013caa5161a301458f402196362ed44f440198afe00ac00c827b01d612a40a8889d0042264c0b18143004d008644e815f0041009e013838307123cac3278ef88043227413d80eb095200840b1819f254e39a20cfc383070a4daca09416380420e141c3841f084a3a840cf816310f649fc4bf419f930222fc43e416380421bd410e815f0286380a075c27b01d60e241c38caf175e0e1498a866f0042140c01584f10032054c3098163083e25fc4638cff131d058e28184f10c260064015815305824a82075c26b03ca247420e838707060fcc05483f10ae6008437a8163043a03ac43d893f033e20a2075c38707060fc42b983f30152079448e841d02c60e1420a8591003200ac0a8838901d6491a0b1c0210dea217c44a8221084a20a2075c0210712050c075842510fa21fc431842b1e7103ae01080270c6e0e140b180eb260e3c820f2c1e5004109ae0108385070e49fc48e81e5883e008437a89251242224c0af917c82c7008437a93291a5a050c5d5402186b2009c13d802104d607944ac89a7115a058c21783b883cb0d6401080270772216c1c18385023a12a41dd807103ca100a1acc35906f2457c013437986f2008442d8b7c86f3009c1dc802086b3009c010899d115a0d641bc83b9860224621bcc88304d6256413d89a702c6458437c841d1c4245f21acc85b0043008413584f904b20ee447e88e706f249741ac437986ba0e1466c928b11de238c068827b11ee223c0af86212826087447987370e721f7c38b87f706f205f46b388f910d22402258d2d109ad09ae13583b980e20d62135c02704d6193c2bf42c38e02194a135c02705fe0ee492e88bf070a0e2462d850300560e1c13582c10cde00640158151111e23dc47788f311f2050c2158ece84d712c400c802b004e0bfc0a882df07060e141c488f317ee09ac7688a17058512c601382ff2526457c47e43b9804e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8e40148025002e052c5fa80f3018a05c2079c029002e052c07981451112234c46a815d0b82187433c88c8828b0514448454d83160d341a3857e8a6308e427dd03921060b347b7431185be007c18241718472379a00fc8990622031c064815309f601c4298801f1156227c37b92d8803f14c400f801702a6226418884fb01120bfc03880c70192062c198821901fa1cb48bd87390f360dac4a5815d02e2050c4bb4531803e005c0a98899062213ec04482ff00e2062c1988507043210944ab897b02ba0dac3cc873902e2050c4cd4507884a22aa27dc235083213ec12f888c89f7062c11c8029046e005c11d8f791eca0b3c3ce423b8476054465b423b80e60b3416b851d20263b640a581d103423a04392823a883308e420c4153818e054c2988867083b0a84496415381d6054c2d1841d005603aa0f7c705243603aa0a9c8db0a0a13cc30984fb03161aa40758029046a005c0a981ef04be141c2a683d107624c522a6c18b0d4e1aa407583d107e107be11c8ee903de3dca27dc4fb03160d3419880c7046a219c12f8675019201c407e917b0ff21e6c1b594cd12f503ee11080fa89f703ac27d854d0a0a13cc2cc861103160cc411a82ff04be255c455830100e205743b0897a8b33153411a825f00e2166417f8301084a062c198885d10da21d40ae87608b33141427986108a9b14c447d842510c914c607584fb8b4652d420ec18b0a0a13cc91287cf0c19106670893a11c4503ae43380eb0842246a03cc22101920a8437a85990f961f0c3ba87331042488c14480fd01f64f3c2e580590062155c286857d102a206c8c391830e3a1c9c6468c7b00f2315c0c18ce6878b16649654145847204ec09cceef1db20b34759413782ba057c2a640eb90ce107427d8137117603ac0c58331018e12bc48a829d23d104de27d8867083a22ec09b80eb921e03ac49341378442031c064818b06620d7c0c284af121e246c42c83490b3a24dc66d86eb1a1a196c522943d0fe6126420c8555100a18042fc8765078a051409b85310271107627d880911b6219c063835f047208d4064829d117624541098183060224cc44886f119161d0c20e480989f622ec01480170296224409d8ee289f7062c449834d126e224c433818b069a0d1c487891b0cba1bac063835f047208d42ce8897101213ec4918b270afe226618088da89f71414279850109f6186c31094a705fa242244bc6eb0ff63552449c893122a062c44ac3312661224e063889310ce0a7448a489383160d1c1a688db06020bec2bf488f80da309a195c6f525bd06760ce8673286e1114195485390a6076a443c86903b515be052856f04ed22167cc82cf1ef5220e070802c910308845e64499830a085c24c487f884a088495c487d8a2600d402d80f71ffa2e82315c47b18f218ac15f439fa56a0e7a21cc11708710f96a1b83e50cdd21ee0a1815f1d5a0daa2a7c04f289d15369218bc289bf153c26f854c8a6b14d459448399072500a00cc019249d152600c854880a7006402948798032330a43bc019154d21ce00c93b6830f00640c3409d80320272335c0190cd5065e00c819690e30064a7d486f8032532a435c019240921a600c936290c70064a6948618032537242fc01929c9066600c819883db00640f6485b803250d242ac0192465214e00c93889097006494d4847803249d2422c019236920fe00c8852906f006490941e38032078a414c01923f1201e00c9198900700648bb47eb803245e203dc01900f500b600c802c8a130064284468d86865054999868c8fc30cec9e147df9cce39ca3ebc0190106377c08447c782be1be4994479d82a23aca3c9ccb91ec91de6165903e8ecb08e411a82d71e9d1d8610d93fe8e9f128c5e9474b8da21752141c239046a4c9210fc21f0505100610b84008e630cc43eb4205899a0812395c2230fc11c5e24294d6866f1f1c19b4403832a100a38ac6f914511b662d28cce8d87199c41b46858a3e2cba311c6231729192e04d8f7c8c87006413e80c7252918f6373927286ff085c70a4173842205ca19bc56923650cd6378864286271bb436c42e384224a02170c6eb1be10a16118837e85030ccc56940998a6e0262107d2c1263107be165903c83170b8c107828103de0cdc063835f047208d4263858b050a4d4c0c5863d10ce03241108335062602a4325891b0b3a10849b7874f0e56055c900878d05f220bc8f082e11211192e17192d3066d0b8e171863d83de0304189c1ef066e00a400b84c716150b8e0f78337243e0b8a188c0c706220a74150897a862328fc06342e385021a1410780c706be08e411a823710ce24b448a80c90b320a8410f86f725ba40547ee879506220c4c38b82e3100a055c31e89088a07334ca1d441d92461ffc5938ce712110dc606c9190853f08e411a815d02be239459388f4850b0cdc37e81ef0b1647c44934283853a0dc2140c1ef066e487c11c8237066e49dc48783331229083e19b8239046e49dc48741ef841e08e411b833724ee031c11a8281121e22ec0c18217053e1a147ee8313050a0a0c157890903de245417d88da853f08e411b833724ee140a0f7c0c706be08e411a86f927d21e743ca81ef0c962012140c0c7041e0a0411c8237066e49dc48788bb00aa060c10b833510ce487448a829f1e2224b219ac239046e0cdc93b890f018e) (ReplayFast.packedGroup 6 0x4fd221bc007280104a60038128886b001c9c34433800e4aba20ec00723591066003915a880b001c41a4381800e4932132c00710a1090e00388368467001c338422f800e201a106c0070bad082e0039194840f001c37141f9800e08320d1c13d0c71045600382350d1e1a6c2c2924d0a11041627b85eb05f24bcc980408b8eae1c3ca42407589ee1842005ca73261a2d1a003c00700ea04546f1857f0346001c198841d0116081c6628c55045e002c20c863708aa01d408a820b03f2133c1198c9f07d60ed41ee8c2b17fa32b4082854d194d08ce219811708aa2fbc21a8cfb0f461ea43d287d3103e1c3c21c84370c0a15142338cad0dd2196c03a85b70b761a2a117d2550afd081e10382d70465081e0d18075022a081c2bf83dd1b560fac628808b083a082c0fc84cf076a167426881051459081e0d185990a5249ac621408b8afe14a40d184cd099e022c2e092630766090c00582330b3a10cc20c82d7007e0ebc2cc926b10761c7c692408b834610741c0857f198a10d4651840518aa0ecc22a811700162ff420c82070066022c3d1883b075e327a045c22f0e12022c219822f230620043848bff09f2099413e8cc127da323a2e0c1a318da0b5c6ca459d8346308c16b8bf88b33068c6bc82d718d513462688c708aff001c03a81151bc615fc11944d1834613422bfc1a31bb60b5c65a44d19b860b5c65641a3800e01d408a8857196a001c03a811510ae13446b6800700ea045442b86a90346149430985e91a751346268800700ea045442b8d351b8a114c62144cb8a42132a268c00700ea04542688232800f15fc0d18075022a16642ce800704661efc69d9031189116762bf84cd05a21c446ac45998afe13343888cb48aff15fc6628d5d05a2068c6a58c87024601d408a945d000e31422bfc57f034634a464d82d718ce048c03a8115000e517461c457f834601d408a82d305aa325c62a8123000e51746154531824636d2294c4291a6a34f420e442d804609e20d1c1a3058e0b1403a81150466001c1e38c2a83470ab4294842d0a5204cc1568075022a068c42b87668a5314a429882328a9b03c465f453180ea378c08a452998ce01d408a8007078e30e20a5c0470295141e27a930089971594353858e883b132c26681a31a4e107463a44358bb6177421a8cb089f315542ab8ca71aca323a21acdbd192d08064ef84ad13b501d628382330402362421a84f900ea1b747888db3099e04ec173841f15a9141e03a814e840349543278200886b10d42278075029e08ca21ac2011a6a01d421a8d6b08b2141a21ac2011a6a01d421a8507829e31d221ac20100ea15fc69a8529076a304c6d78435188a0f846cd83ff075e360a21ac20b03f2132c05481a701e2041425589da840313e425486d30d96133426584cf0d5a10d4a4783df0046110c28382011b9e112c6bc4201889a080227cc0750a6213e457045318956132c25c84b715c910d603a85070a62153421a857f8afe12cc2cc454d9b5611342a645998996133c25c8ad6886b0ffc21a844d089636546ed83af1af115366cd8d3d0a9910d621a84570a9a34f46e28d83075e35aa21acdcf086a36522bfc4cb099e12ac56b45318a6236bc69e8dc30a9b116c1194531889a370a283c075156a132c2578b7089f301d426584bb1a35080622b8d6a80eb080403a84cb096e12ac28384f917060d345af4507899a132c5bc44f984021be425580750662132c27c8507170217fc48245078996133c5b486dd244e107c5bf858b287d13e610084ab096e132c5c14201899608045b843158446186c41c4201895a2ddc03a83310952082c26681f90402133c1a5834d169e2d9c5b78b5b0cc2088c37c8315168613e40ed80a9018227e421080cb261234145b98b330db22bca27cc07506620d345ad8133099a2dbc3d087990e722fb45364075899601d4274c4e916ee12b45b844e9896e12ac5c1436d947212dc5214075840212a40fc81dd03be1b4c36586b307da01d218ac621055e0c541b640758da61b2c099800700ea51c427444bd82be3aaa20ecdcf05ae32c20d1c41d0346321a20ec7dd146d081e02c805b040d1066287851319890dae22385e70cc61ac2188c603097a1a22086c621021908ee72782d71df907be2c185890a11079e2c2858d10c1055e009923e82a701149c2414583ce4e2c63c40eb8c56059c23e402ba3ba19ba00fc8db003e03ac015815301d6007c0a2830482a703ac00f85a303160cc411c8235164e054c90d85d104be1b9436386fd0ae601c4979867502ae080c20d839903de25f47bf88ae83df07bc4bc8dc7113d07be0c583311efe1384458415383de007a0a2c705243503ce3339392804b1094610401f90ce007c012814512b603cc17d88fe81e7007c0a28235047200944ad8b27135222bc10c80f303160cc44be887b133d051600f8239046a05140a98171964e0c120a9c0f302a6062c11c8029046e005c188836b083208ec7bc8f65059e3acc0a581d102e203c4298436b862203cc0a2818b066201c41b5897b134a1bcca3c436b8dde08641b589791a9e25da1b5c18b06620dac3cc873903160cc4a3c817702862642188c0f3028a0c4406380c9046a22ac44f86ef04be01c428392d88623051400f830a828b009427c40f3883a031a012c0c7083a007c16f8153062214c42a6801f02a6)) (q (ReplayFast.packedGroup 6 0x50b2144c5d105fa0bfc2c58263a5162ba438085d50b462bc406880550b22296446e88db11b22bbc31b85d10e9616cc57e940506821e5490082891afe098424b85d911e62cd47b3905115da144c2978263086125e60438a5915d6057403885d1043a2bcca0987390fee359c2c58afc92ef1694a2b492390c2248c347820692eb0c6c15e497380d6095a05ec0b7017a00b23d0c7a11f1d25c662e83ba86870d0c53446f386ae1bcc1a8496f82d621aa4b6c669091d1cd637e80550e6925ae37885ff1c8249ba4b4c667040d111e36886b2820b2e740828446868729dc1a18a4a92cf0d0419f8abe8c8b19141ab4965a86e111448d496383fe0e024b0cb272716316a3b0d40f0ec121ee10d887a8ddb1bb434393332809257e80a904b1fba411c04a904892bb0ad418148b787520eac45b495b832e12824accacf2915255ea128aa492ab11146ab49478ce6251a4a9c365100600b40fc812b05f1254616b909c929f05746a1494d977e29b45e28dd91781252e54884ad1529252625c84b7155118ee288863b0719237e31788de928f4914253494582be1d824a1c5a5273d25068418ee3059e40e249fcf6920ce0b3481b493d86c607e249dc18b10f21aba49cc00711d51ef602190aa8f6713ac951451f8a3e4d6a213c3ff084e1ef49f343c9884e1ef41e442339fca41ac839867b07fe1eca04ac55d012a0ffca56867a828b18cc0a2823327351c7e38f85d0906b174417f915f106924de7b3905505ae3b6a49ac5110a1a4192499d1f7060924c60208eb280f7040403d49198ade0fca3f8c045247e1fc2050c0a1239d1fc63f8891884df09bc18b892d917e0be2494c7bb01ee4a82493cc83219e337203dc0ff041601ea2a3c547097612b45714353830e0d4c0944925979e090a48ec6cf1239248e4308652924317ac2c7486b816e21aa48ec571117d246e339938c923301149288152922b16342c288be8a031404279858e92230f548c8490f87da23aa3a5c6c50e952436a3a825e9213121c1de49058a5218442758634918b11cc0a788c49207097ca3a83ba92030e0427c46a38d321a8a47dd47303ea23ea47ecebb088123eea3f84f509f123e62c086fd0b0e1a5c47bc8bf040d23ce1a882b50e3909661b382950d6e019c12c40dfa97a482c06f4011803600422e0c3730b8123be2e280f713d523ae1dd83bf090a49ea474c6fb09a1239e2d2827d018e0d9c3808861040d09661c0825881d7477407548e588b21a2a471c68b08ba402a42ec6cf153a158433685088023004442e478b9a9a18bc28447338f161ccc6a88fd091bf0ea429f4189843a0622440c22111021af468348d7863e0d4221fc43f090d23569d6926286db0db425584ad1479234e10e89c091a317a466448cf85720cbc3398440919b48ec1fc48cb883e28aa464cd1d09820fea463c12924891a8e3518206918b404409848c3839e08aa460d3f91a3922fe318862d0a1122de3358197094922ce23b926291631bec13e80c70c8e166443c48af9efa223a456c669111d22ae323864d040d229e6f082949147159428448218a5a208244fc27d018e0d9c2b2828d10a1227607a80f71bdd05be23381c7037605ba18ec31d069d226e18e80a1091d22660fe82030c864fac904489799c23aba173c2e7055629b2449c6970d42081a448c305111f192432882069113439422c8f088333062c0cc832c910b14fc4144479877611e41df487599e635c2436ce9501ea03bc71c48678a7622da428c8510b1d219637d86ae90bb0074437485983fa07d40ee485387ce464c8fb91fd202202e405f83bb077e01bc931802d08e612148b481308f671ecc213416f82de07e23d0c7a121bd2146430824290771a6c29448398a52142241bc51119ed20d6a3a8c06904314446b141098452042240fc2ed28e9201e1c0825a8d07048c01644978b120062236c67d0d064152235c7f70fe61f8c3f4846b08da1af40f484968f27201c3c9481b80be46aa40ac8290d59128e0cb84a288930074224480983ee0824084480785ae32da3e5c0f5007636943e547e78fd611f23eec56525cd1f2e01d8ca48f7f02e401641b38aaa06ca3dacfbb227e0b3485b47a185ae3c1a3cec2d721d51e6e26682be8eff0b4c16290be8ad715ac1ed4325864a09e23bac66b09491d9e7b88ee7059640ea3b2c2d105a63bba399c78b05ae0b2c860472d9f7a069c735416582ca04c2392c603096e454a38fc3e71b41066e011819b2352129a38eccbd06511bde5448c8a8de7089421b46e392ba3ada36ec95d110a3ada369d2650aca0fd2035c06b00ce07e2365c06100fa017c20c416788fe059c0a84695808e0832345c68b0d2a3cec22b8f168d2b112c2268f1e8d173c6c7a246898cd20d2435846758b4646448c9947e8ce3038c92d45c186c20bd417985c10cb702840fc4215842a335a315c22703220d1c0ec460d83f221a41064007800e223a302c0072709054e00381528a6b001c29a4601800e214a1c3c007070d17e600389b68af7001c2bd45ed800e2a6a2f5c0070f69157e003855e8baf001c34a45c1800e1f9a029c00700a50b9600382e48b6f001c67c45ad800e30f22cec0071a55166600385ac8aff001c3bf454d800e2fca04bc007012d151600394d48a53001c9de44f9800e3bca268c00727a9133e0038cec899b001c2f64467800e) (q (ReplayFast.packedGroup 6 0x13244a3819b298207923dcc4fd11cd09fe002830b0b360ecc24280110c92193c18183f3095209ec9dc8417082a4fe4101939f05f211148f58941161a1cac58d426981ce02ba002c0050022263c4ed400f91d20c0a002c9af0f720ec4008800f000905e69348178801f4a5c08480d327da49fc073926926a900163dc852313b6003c4d78809002200120bcd0051f763a8c88e902d00ba09fc1344005800a015449792d702f223b4549467ba0f641cc7f2908f1ee241ac33d918b070527767b88dcb2075276e3dc89af076249fc008926920f523b6311885512451ee63c989af01ce3a24839809120be3a2401e908f0a224e623b8c6090485003e4d780e70022003c000927f24d244ec7dd8ea322521dc4234410f942e43ea007c9af26760ec4024927f13b641ec7b88e8920d641cc7f2822d007602441be83ff00ba19ec18588ed0f72266c087800e93b726bc99d83b124fe00441ca907b20d641cc1ff830b252e4c0427b86112126139c2ff8b14939308e459349af8022055c21a89af1392012443749c98f2626ba4e1c9c9083e270a4d7c9af0092004404489cb9036259a4d7c9af07e927062b68569115526de93d85a7292526be4d783b6936b3b8c16b908293673b7c770867b1d9526764ce89f8935f0fcc00889af0a421a944d8cc010b1d26be0328089008e51ea4d6c011277126ae1d193b892a3254477549a986ca18a42f549a7a0b6285c7b7413984c604e24d2cacb269a2b024cfc043133d0c962b6832493471bec35848f786ca23da0d2d0d91d4a069479749a194224fe22aec0430ab91b4e27a84ed0da521be02a886f2455267e01d803f1cad26762128b729337216c08449999d124244847906b20f6347c7b849978dae1b442fa81ec932727842128af8931f3d1c57c4983884a27c24bfcecb1fbe114c7f14005931200124bed09320be115c84649238df6248a4b3d3b920f525961e684251283047450f48e789de163a3bccad908422772300c1ed0835177642a82988bb33a1401c8edc8abb00f4732443b888a47aa14bd44700c6094c06b8296886b005492c42858bba0a120e6d38b0a7a083a0a2c14505a20b1477d4145a1520b2c78640ad9dd61de47ba409592ce06ec21a401995f62964a048af4802303540ab801f0ba2162c4bf809507c600649f694830b4a467c008933503fa07d404480150c0202b200cc0d50ba225fc04a83e307be051400f858900321c042ea81cd02ae160c3a58e7f0b46523c21d83b7090a25948ef89910c9e166c9e69461128227e42108b668877168c38080d5003e01941d98db70ca610ec4c281fb0e9d07360a285d10b160bf41c041458ba202541ef874b0b1603540ab8145076e157418493350b42168ca4781cd07be0f8c4c1874e8abb03542e8809507be05141db897f0b12007c1858705131e21c20e6c1f1263a4d220a2c97f23be26442e8809507be073204ac74b0ba2160c2c480d502ae02549f685a511ce25f204ac97f23be264404a83b1076a25c204ac97f23be26442e8858901aa007c0a280190bb2264c1db88e50aba010c1bc838f0f461ebc2cd89971dc63b8476a8ecb012a3b7a4cbc2d70c9e25ea4c9c97f23be26440e6c5b30399264606a8055266a375a0a2c145060d1576116906320ae41647ef901720b6144c1be852d07fe01742ae839e839b0ecc0e6414592fe477c2e8858901aa007c1858705266a21c40a2898f076d05162d185a100ca0ecc0a2927a931f124c2434983a91e260c0f746e38e621b8a365c01b0d95068e10881a2822b163408a4499895e1262188c345062125d610e91ae8a9326242a448fb851623ea03cc42500f121cea218872907f262441f45f18be225d24c5c21723fd1a2637f868883df262c0f7498d88464b3a4c5c0d5003d2626a55801e930f021403f8087003e00b24b1c23d12c526165618b02901b00dc40646c18dde1b021aec35d192508c60c88cee812708c4049411186ba04423a3c4b50e8d1c4e19d8712930710ec2434981a3264e2a4bfc9430baa1c044bed335061525ee83b918f27ce40720e6d08f1ee2417c3de8fe4838318548e34153839a07040a94979908e14fa4b8d06b203641ec83980951fc9259e0a581210869243e5888b1d163e310c2fe90f491e703940fc48e59ed63db47a68f6f012a3d62471cedd1ed20b2c81b46d389fa1b4a462d0671ed20b5c76e487785a60b247c2484b889e23948854835908e1342407c12b03f11e4e00083b685030a04407459f8dfa21dc2e7859f10f20d623c5c029219d1dde80588e3250e1a2a38fc5870dfa212c4148d4c87032bbc57e8c4115e50a263c5820681ab035411e81ff05121c14114838104ba0bec95691fd0e9624021c0c2290e0a0354956823d03fe4aac3a583808513035411a828904ba041c8fe877722d20c14125932f0e3e31744b880b9017e0efc93188c500591dde06a825d106a041a144c0d506161c048af85d527164e7c4b8426382661e4a06ad31f0512097c52c828901aa1ddc550813b15fa041c80885d11cfe0be4131830b15f633c490b93350bfa474402a8eee84c7035417e82628eef0a249fe40d58512097c181822901a913864b3877716c9035608580d52606174408383070e02243c2ea443194d229dc6028a4a851317442c589790512021c218449786821382218ca5915f62bf418592170662) (ReplayFast.packedGroup 6 0x4b8c8e5408da50617a4041c12b024e24f415e401185a200361659034800b3d9c6219044800703a4046800307620014008800d252e052c2b783b50106094c0bc4083801a000c07483b5011a0bf4084400d80060ed400880830006023407491bf001a0ec40388f47061629745878b030f8e2bd2074c08d025e000a046c97b076a000a006c00307be0012001c1c10006020c008800d0b7e2be2006c001142e3efc7358d8f10423ea2001c00304d2001494b80e70106023487f8f9b1d36144c863800c811b4a5c0738a171f7e39ac288803d071e1eb439494870ade3d7a006c56f204d000e0e0826901060014008922b000210d40ab8369078209f49fc948f14620f8c244800321fe43c47cd8e9b21fa3c5428982a708d2267c0d38e910b8616e43aa875b0e161c9c05980091a121ff2001c001142e3efc6548e6b1f523af47de8511007a14b43968459071e1e8c3d687a90e161ca43f78003016612fc0748009001a023437583a10e860522087c10f1f7509a60e0800101060c2c31b826b0c9e0ccc7cd8fbf1cd63ea4342803d04d20e3a199c0010106285c87f90f11d36144c2968d3884d71e4c0e042698f4a14b438792368383020c4d3412f809200440ab843510dd033e37f89688107020c0e08361237e334c1148bf107ad025660c852881070704041809505fa00444d689a12455025621a81c101060bf40028011135a0ff44d0825312f6193c1da83b3090a02541e8844323d629b424e8e090272231415d838f0c561e8c385810502763b7c0678eca820b2b7421289d881070704183810504d20014000808306c246fc669822917e204bc2438109821200040028011076e0f7c1ee8f4704d6053c90f860f16e61c945c3426b84d603e2134c105000200444d693f9245504160e08333020a052e06c8108820b10d4199826907660c1c00283d1090e05b43198104812b10d41b0804702960224113805f012a106c364929c866709a41d983070382001400893b90106121c097c10901a64a5c8df8633090604bc4cd8235139104be21e812f07b6141c5934269800a1f3413441c180220704000833307ae0154a7443d7802249a2199c00113ca4fe49dc41c186160c0c314800500e2166c8df807d01060a0c0e092db07aa48d4016897b0c9e0ed41d994e927f2053c9cf82f9025e0acc8f58b09161a296c58c833312890706185859b0606001400881c10c9e0ed424284e70936008c1eb8a31088647aa24dc3b50c9e19448df828300fa158c24d814f030e130c66a8503286e0d4224dc49b28c10706185859b0606039c002890f0c9a261400281c104d30edc1ef908f1d123dc48358d1f212107068df8283010601f401680050ac6263c1b280110762070413483fa931f10f494c490f86060c2c2cd91bf0506020c03e80e7000a243c0168985814a4dc2487c3030616166c8df80050022261448783b124c6314ca19812f0246355c273498596064a641d881252752139a2cdc30b000a004421a93b907a225ec32783b5090a166c22191eb0f5d25ee00287cd121f0edc1ef89988f9b0ec499d47af963610944f4465f856e0be22ecc05525ae24ba2b1c56b0ace1342082d3f9020a120a24dc49b23d512762ec8041007a394a134c2830c520d942b18521130a09a417c85e90f9a524c29a8923297109a629e92630f9a103429441c1876e4d144e2849d0a69066e2dd9090800b197c0cd81c1000a0ed40088269000201c41fa83f30f5e15cc57c927f14b22bf4487944105fa1214a07465f802209a4000865f0381257e88b8a171fb11ebe355921c838309a400087af038125060a1946c8383250421a801f000a0ed4008819b04d200041b0807107ea0fcc2cd8af912be1c0c324864f05fa175c0e092a092bf15cc1838947121d25468818a171f85243e25486f51cd21fdc3fa8833105a243a4a3c9150bad243e254890f14be2eb4530490f8c1e34b40a18aff121e3f0a4a0c01104d200049dc87af80aa1052134c005076a1ebc83f8e8720b641c4288803d071e02443d6872904d200141da905b1d0e00f483f8511071e1e8c8c183b320d22504183864f0b3609ea4a0cf6f05be25045e18fe0928349b41768ee311cb0b2c81c481b9bc60fca3d7c7af000a0ecc008865e8f5f00141da83f502ae00141da83b3033600449dc8417103610549fc83f303ea0224364939f0b360ddc017885727da382447288c5071e1e8c38587af12f60b5c4d9427f85aa3de20e0d1dd03820aea0cdc27f000a0ed40cd48ed85920b4c7c048e782ee0874630419b8616001418183650c92066c1f983810baf01542eb465fa4fe49a20cdc19b04ff197c0024263a3d6111409c419b800a0ed40cd827f0616098c00291bf101201f4518814f02460894324830305f248842eb88930a051b8e4a88f7484c709fc00283b324fe0c2c242819b0022193c371946123d61aac22282628dc7139c13d426384c61b8a218c5211361066e13f830b0606066c0028047237e0a0c3248809002201f4518814f0246014c17c80d7297a4c020cdc27f0616001424288090ca2193c1d983030c9217ac008858f07e613bc0cd91eb088a1104261835708620b6c371419b9012194432485eb0b1e13bc1f98083090a01f48df82830c9e334c0cd802311ce04c417682b3091e0d44a60895e91cf04bc09c419b805a216c92280530de6)))) (q (q (ReplayFast.packedGroup 6 0x536364814c832b310c0ca48f1883e275a476c71308fd1f363e692bc91cb121c59388c98f8e316a45ac3a3090d223605387ea91133e3485082cd21a1221640182f88d0b11cc3424877857a0592437c667152d1f5e7cc8a1721a117be2f787d710dd203e8a7880e90df3e747d3480fa212113488b45ef9faa3f1c7d04451a2ae4444228914a80fb253403e91e325922fb2194c6c7101d099e6858b9d06520c9c2f7826690db32cc785486783261282425c6690bf1208624f8b0c901f1b3c36b82888f8f1f1c5ce47fd9fa2285c88747c79a16472a217c7c7085d1dfe162877f05a6112c85647f1858a0b4c3f7ca1721591f5e22b844b1f911f3647692e88f8f21dc7ea82c521891e863d087c705922c4a3e3d0c1058a3f423d0d0eb214a0b347c847138d9e1b5c36d82888107020c15f466b8a6a142215ac7a1056a3f0c16a8ebc8b3b2bb457e871315e510b62b68323085a1672253c66b094d1efe0ea8ffa8f6321b407a80f71be91ea6741904b01e2389232dc09f0cb51e8e00a8dea8a9b048c2a64793923615bc33747838dd629e40584777a45e2cc407e4755893e2bba3a4c9cf08422aca3a1c9ed14762732398d05520a619f482744d394ea292c2698a708e5b394c0788ee28e4b0c8c10346dd88422bc2365c669069d1a5620783f0870b0e3c1c288368d17088410b89b88d0b1514220467b92c625ca325c3eb077d184e19282be8c1b2be45788aa10e922bca302d42714e5170e05f87be8b7f081c29a86348b374f7c01645538b0a1422283c98124c5140e29787b089e707b41b844bf81ae51fa245c12b065911a619282c0888750dc8ee94f6883307b420a43d7911243321e4d0a305963c1a15ac2d3173d0a7e75f9382852f11a420f8425146909b602381c9037a1812135cbcf110909a675887831ce10996431820684a7121458141cf9f7211447e141c1883e35ca0cac2d3058a42b20b2c7310db9054e0a28f94825323241fa40ff8b5e49ea044c3a529e501f65f084ad17b901968c9926280bf073c0e181f880a7270c2128dd48033477409c4003831607449bc40018002014c02f8089000601f41b0815301aa296406083ed08850006029800100be0064044807d06c20edc327800302a603fc08080d5008a296405c80c111b600b4094844315e60fbc0bc405380a6017c00c80890006040403e836102a603fc0228165090a193c1b08065017200b4192813882cb000c02f807d00320404044836102a61c0c1bb80ff008a02e40608165005a13cc28288f12752184c44688b50d522fa20b2c361064a1d9a0a5c0d504da24ba029c3b50762006400180530c6e052a0a9c0ff02020f5a044c01900be000c07f810100fa014c02283030c52030405c8953046e08e40c58283069e0d5c0fd937e80cb141447888c723d501860e581bf03f1017e00c819502ca0ed402983030c92193c00180450112017c0ca825302ae4ac4030806506ca0be420c87f102a624dca3094c1056a09a458687af093d06560ab800325620d8438182270fe20dda0b2c003008a022402f805304a6019400c8637076e052e1f0867a80a70064001804500c6022408080530e060bf41bb82650c960a5a029c003008a018c04480ff0202035400c8053125e01543eb8195000601140318089020203fca2383250252082c06a892f00aa318c0a5816506050656001804500c6022406a8053125e015400083b701fe04043eb8019288e04a4192820b10ce0c0c35b8c63046a09440b28195072a09e41218c010e65014e00c81c100a508ce549889324910706001804500c6022407f8101288e193c18182ed038204e2029c003008a018c04480ff0202511c18182ed03821d9a00cc307053e0ed41d88c79000609ac07f80d500e2014c02a8019083649a2029c29f00a60ed4001826b01ce0ec4119419ba0f6066c847405387920a7c1da830b06c2000c13580ff00fa01140388307046a035402983ed1e8e354a1e4c30b06c2000c13580ff020201f414f83b5076201141e4830684670f841f6907b211e42442dd8232879308d4179809703f200b409680e707c20fac1f6907b211e42448359073210a42342dd855507fe122c1e4426b8a06000c022808900be018c21a815704d612fa281c003008a022402f806304a612fe14f83b50006011404483ed0ba20f844e5449d8dae247214fc29f060d126e60b848688d3291c2108bda87fb3b8c16a908287433b8c82582d11edd09fe13f8eb286a723947b7429f91b60d94001830b053e0ff407f810100fa00041db80a90742008c1a982a7090d110e55093bb15f10ff6001804502ae10d43f892b1269621ba14fc30b06ca000c1fe807d020203fc14f83d784161a540e8818b01790a7e03883d7046a08e4593813911fe223414f88f50bee186c2a943d786160ff403e800301fe0d9408080a907ae008c1a98325054e121c3b343d786160ff403e83d687fb000c1b28045003e055c21a80890fe24ac4401805f0d964a7411384370d8e3d6c54791cb272a121ca3d43d780060e8602287be86671fac23f83b309050c96093880e854f469c1d98c5a84d70114958886f285e2642134c5d11cfe07bc2d0853e84a737248cf8dd6838308d4179860c82f31ddc345845b1095052e02a888f064a1ada0a4c5210bd61a3c2c7412f922a1a3c02a820682133b742258ee481d3) (ReplayFast.packedGroup 6 0x6f46678918837b06849fd8c09039238240de80048393302447985ff17b22b0a0decc0912d2276c4cf8f69071a15746c940a5805602940a7410597124c345a540e9803e0c141b2880301d2121c6d6944f0c662b1c4b940e9860a09146d68170814b00ac05280bb00961ee400f810505f602043e68487289e1fac07483a311fe1fc46e888f30b8a0b22082c1c50372012c1828dad289e2b22052c7b90056041405282fb01021f045b5848e814b04143dc802b060a06f41f9923b014a15bc0c88245090e25cca678123064628c4954874e837b130c24387c124be4fb415388a8820b1ee40158105090e06f40e4916b22da0fcc3058bd324be0e8ca73841a83931ee401581bd05f602041138105090e0f8c261925f03920d8403f83b304ba15fca78829301c907263f887cd05920eec1d188ff129637420dec02b020a121c0de83f303920eec12e88c883931ee41d19453291e50dc4448b5711fe1f5a0dec3050f7206f40e484c324be2b241538ec6820b1f0401540e989061b1c94e402b80560fa41d783df020a05340b280e9060a0d8437f86890bf1041601584870a461ee48b794b91526041417d8165057e122c15e41058e0e0c141b292fa8057126c1b082fb005604140a686ff0d1217e40b241d983c2030c0ee886907560eea082c7b90056126c17d82b5034a05948ee817916ee2dd44958104834b0d8411381dd03fa064423481648057121c24d82fb06c2007c0d2802b0b0a163434f87130bae0ff40b291dd23d629b4082813b1dde3b6c1698eb280570bec0d283e30f7200aa0d2c3ef07c60d8426381d9044e18ac3dc92e10c260b3c14b8a331ba2260c62589ab13e5058e0b181a48937126c182872507ce059407491690766097a392c1e10e4a306ca61872b0bfe051c25c8f448e4b07840cf872a89370c14243863306ca007c24d80551812251c68182450e0e0a5439288a68937121c18283fd12ca04e449b84e10982126c571496587fa0fbc1f184a9098e0764970896511e52b8e395833f121f243c5b04ae182ca03a6074848695bf03dc07a8df895bb047c241472b95622aec39589ce95b301544538c088ea715943a9933695af09741df4ad5885a081a569c055052a30220d4c1a91fd11a2e10e868a82570afc15e812b24792b3e5368b431d5e2dd2147c28f28fd2b0e5618a0095930d943d0848712e6340c319816d158f289c0354ac395861cac5b14ac585422862561c49f17952b0636387128937121c1d1849a917f22fc28481ed049a0e9429f4aa9864a0aea3cec79d1bd2466c760447b875211ea14dd20924c60a6a553cf0b1f260b5c8764aa5834e04122d5c3a50b561052551c18f014d2a761b282f10bd51e76784879d1f212a6e16b8e1094bf297c22d844d1e552a561518b8c91df1eec5fa88ef25412a46773909308b64232547c5f1247224024c8d19327162642545c883151307b48c841a99d960b5c7a641638352058a542ca5f226a11547974a799c5e03c47454a61a10e3ba422a909894bf3cd489b844f2281297679e915308aa451a4c2cd33032626124dfce331c5e113471549b9941626e40c489be94b712dc3ec4a57a10641f42269078801b3b6c0068f66948f09749cf496592ca0a5c2fd8a32948b14bc3b4494b8b8a23ca03ec07d12951da62888768947f011c518944f024617d24e4c5ef142e272251ec30512e62f1c243431b85e20c6c1034a399106106a253c13b158a295a0cbc197094d24460168883122124c661b8931072128de0438000946b0dd43834a13918a020449f440d881a0fca4dcca8514251ec64dc81e0861f23dc182429385260c3c14a47a98f621ea2472c8e5060d00ae264816500560af2516c1f3090528ae51581cf942e073a515ce3b1f363a6c881851d01de3a424bec60f0f41124e2438493060913364be8de3275106ae1b284cd27ae46420d4c1a903563962514d04b21060b4c7b743c987920b441628ef69423285c76449eb86c20bec4efc4f904bd26ae2128421176d255e1df83bb1356121a4a7caa3154a2aa44a78a488e871d0c4dd49499292255a074cc5b01d2126a321ccdd05750b563218292859f0b5478390df059e428a486c2fb12190b267c38f9505923f624edd01718863d624ecd07d1d4a03bc72149d7a4120a624e6d06b211e4c1c7164019803247aa133c26723d5272e0a7816493934174833844d20c1019603283ba938752ec22794be9373054409081de901b002440649b385923de24d8c25f05fe51d24d7c7f10bdd26b682f8c431ee10b1e176948c80230b1c0088f64933f0b4c62190669193121c0b888c90609266e5d883391599266617a83049323105c20a80e11c79263e0778e72930b492c69984f70ee92606239844491e73de450b906680d701ac17988f292f711cc93142d592f63bdc16a90bc92f70b1c1648f3492e70bfc0b84503a0b641fc71485031fc105c60b8848692d339946218e8492a70c2c454c24504bd0ff61fe904a84af096c17f825683b307f40fa81d88cbf22a432f494d84be0bfc27c494584be0c2a49ec295107e0a4c36b86d10c86048c6df491d9ee6285c830491b8f820544401812305f1197e41f82930406197c3214281958e2b24140490f883e109450e48ff852e17f4519488381ba220a47ac2211ae5222615a8a870f990656621819511111fc63f88a171111)) (q (ReplayFast.packedGroup 6 0x19412f43a786a221da1c0cb5b16ba29a44fa8b6316ca186c0af82190dce19e20e1c22111a5064e02f81930776457c4d8419380be064c12f41bb96ee2dd424b8b5a8327017c1dd853d03de0efc3bc874b1cfe162c30788b507760efc4bd91690be906264f88a011d5e26f20b4c99d04f501a62f5866a80bf017c034864f074d02963118b230c4a163444840698002017c0349449077e0eec2428649014a0c0c0c49449029e05a43558893038e37dc0dd840d0b2505a6579858b1b92131c0b4418995e605bc222886f02720154474416fa3d6175c0bc40a580d22c1402f83bf0c9201a4a24921f014a1aac44980551a322bca052c58b13260ad2034c0010702017c1df8651090a0eec31b82fd014a053c113876b28924a740dd800702de1fc4034840f0e9d029602f82fd077e194424283bb0c6e02943b5818900d2268491594610f5e140a0c4d3350b460154a3089e91622108413d40a585fa1dac31b8573014a0cc41b983ef0312064c03489a12456140c42e843b0f5d01a6a5e93b9075a140c034920f2455064e99a85a31b6e164c00d931d03861d7a052d29d07de1d0c3d480a5129d05a6a3086fb13463fd43318669152e2a1c097c5ef085e1dfc0f2405f8002064c02f8b050615017e1dd816903261a6c353805f077e148400f830b060e0d849f08487074604bc1e4c24f07923dba0c9c05f1a6e05a6000805f03260eec02a8169077e01dc18586ab069a346424383a3029e0cde1e6827a832705a402f801f00ee0c2c18386a10d2e0d840c941698b3a015402f83bb02d20e8c9dc888882d3017c03b830b06e60c1c2ce86d707761ee4a5e833708260be40b480ff23e621a43a7cdf71035104e36f82ef283a46ec003841324f50cde91883370399167602f83bb077e01dc185874f029e0d1c24383a3049e16723a7c05f00ee0cc41dd94bd077e15cc3a7848708e60e8c8f5818927722c4447a8b1a8e9f0c2c1ba8361060e48ac3a7886908ee0bb4103831f914e0c7c14a474fa45634844eb8c8510d1065e1dd848708e60e8c8f583cd09f5064e48a820680bf007c02f85210326169442385e900020eec9c583070dae2c9c17c81691b6d064e02f8f110c1d017e2c5805e81471bf4036cdb70ba9017e00083bb077e0c2c1b08705032e089c4518e7f0e964cd42f585a300aa017c6db847315e647ac6f18df703761f043a7405f80da01a4003805f00c2064c05183f291470c2c9a58197829e0efc1dd8197090e11cc44cc17915e5065e1df83bb003e0fbc028858907c6065c24343ab9132017a0cbc3a9075611cc0cb489d93f2273c4f88a03140235044de45458a8a16fa448c01f0aa51e6e167879b0775223670c8e4d059a38d2444caff210506264f689bb031227a2434c8ef027121867248ea701de420a42ec139113a4a822ccc87910c2166212dc96304b51da682d876920fd214e60f836d211921164e68f708fe336dc99a47d781de39623d0c9d9032b2b7c53c4005832a3d944d980048f37083c4814779a66a1694486472582a2513c56e47138f82513c1994197832e1322376c3a50c0117764c485dc825b1114096469f81c24df2317c0bb25d911ee317847a819f0d8406742a986920aa2341c1fd11f50a3e2b4828e8c2708e4341460b846e228a2cac3ed10a5164e36f89388aff1b1c482439f89de249a1bec37d073d15ee362885c84df08dc13745778df624ea2aec3410dd904b609688ce8987164c2ca880080ef00ac0c7800100ee063c0158001183e2782245d191049d0e9e00083be871b29b45b98ab523722dd20efc9f916e60a84599418f831e00ac0ef418f831e0fb41d381e100560e5c0d2c15102461e820c7c18f005606943d1915d0f3906960c783e700560e3490f87b905f6069404087a0834b00ac1d3818f07ce0e3490f87b90349063e015818f03bf053c3ce418f874e00ac8b581e109860d8411381df0416063c24544c380562b5c99d836b86d64ec460443cd879a1094465449b8b5e0a4e14989108917261c1df4105820a29da20dc98509de492a1d3c02b074e0fa41b0933b0f3a1e8402a82fb02461e6c040869f0f710ff65b28de5170d0e9e1f483e300560e3699d836b232630221b5c24f021d03a61d980e8859f0eec29e825e85930d9c56a86d1051e15dc4224293874e28e2127c24f1ba1077659d8a0305422e1a0ecc1fb040622320e4c14d22dd06f63bc842511e21de2061c299114e07f492440a5868a2bf2015c487014a06f43d1915d0056494c1f683bb07464ee415a40a5837a0f9c0158307014a0d8400f80c30176089c40184870c6607240dc8dad123605444c8806b0af6384c90f87b9277222220e4c48701860fb41f781dd032221a46ce83ab11ca018c0ec41bd852606f40a7802b060e07241d783df15c10a4e01581bd07d207260a781c9056909b619c8aec839300044ab41bd80560c1c0528361044e121c0b68633037a07848b5860b0f82082c6da81c9144e2f4a0e4d25f0f721bfc1b541bd8c6605b40d0836107d2131c26187b9037a497c1368a27277228a45158af2837b089c315940b05820592052c30b005700ac05283e907da0ebc6da854f090e053c8b681210906316c0ef86cf0dae1b6c1138890814b00ac052814e81d3097429f40a5814a487c01581bd038a02ec0dc804b01d106f6052921f014a131c8b5814d060a) (q (ReplayFast.packedGroup 6 0xedc1d484310b0a21e203fc5211a6e4f8430886a70d361032015c01901d6010c03e805f000a021400f802b0c4e0d6438b871327520cda015c01901d6010c03e805f000a021400f8077099a01fc1d183cd20f50066021807d00be001412e83b3090a028c03e8485000a0ecc075804300be021412e802b0102006451e8171060a124c18c8dad054e0acca3086ab07de230c470835680330bec00c944f1bc62722040c99d010103ae021807d00be001412e801f00aa237c07580ff02420c04313864d15b215ec2c9412181fe1484075805f000a097403e805511be010c00f8d370d3608142a940ff81d60154021807d00be0014042825d003e03fc17f83010c4e30249d88873049e344c38991dd254103fe02f8005008603ac03e8085076e0e8c07f824f0a3636b43da410f970a29cca068b4681d7010c03e805f000a09741d9848501d6028e2908d3727c21844353869b02e2178c05140eb80be0014021807d090a01c407f83b304ba00ac075810f27e217142ff895e821f017c002825d008601f4242802b024201c41d980eb01fe119408790f122063fcc8b985ff05422802090c05518122b640b883170529043e04282fb021e513c0e7410fa542477450b829e81ff530c536899d16ea0bec98540eb86622e1453989ff16e61bc49ac888115762e1c1a5921f1479010e03e805f000a021412e801f0b6639fc0758713008603fc290810f02421c0443885e70bd242247b8897f0f7a238a090c52127c21d9a087c05f000a0974075807d003e39fc0428713008603fc29085b3021e18dc38088710bd202b426f88110f561dec471410f8b16183a07fc10f0b664ea4462816f10221eac4984043821e16cc232825d0766121407f80430a42183c9f086110dfa1a9c0b880a38bce125a021c0a3008606a40b7880b10221c2c3d591d9072241bc22e8ede821f0de47b4851320c5028e0518f7481ff415c7ef91d90f6e2044a42906281d7017c002805504ba01f446f9335296a0c141538b270be607ba051cf6b1e9a2654a42407f80fe04e43e0944f0fcd01fe63c80ea80fb017c002808504ba028c180812f00fa0edc1b5801f00fe188c37d80a50a42191c34787c900d101fe3dc8c3501fd01f6097805f01460c0417f8637000a021403f825d0766193c0c9807d01022674131814f1b5a513c263810f127d02067b784fb1b5a26d203ec05f000a097403f808501460bfc180812f0326193c1d986370f72284c0908351010206ec9fc8c7f130e4fb4096807d23d6378c087407d83ca04cc6f18dad25ca01f46fe41e58352291437141bb8376243c620829681033dbc27d8081136906ee1e6907f19a21da2090c7b9010a28a412793f918fe261c9f6899d037636b4090832716ae07920ddc267074d064e32786510c92015423a8c0915b2064c2b0866d27620a6414a824f03ea0b243e6412f8146017c002807f063e0edc32794b500aa39fc3a585b305fe18dc12e801f025e28fc09c88c503521b8c8ee852f23d618ea087c3830bdd028e051800506c60ecc02f8085021e3dc40dd80ff0a421a9c9f0904d058a40ea0ddcd3701fd043e02f800504ba0d8c1d980a30f92007c02a836b05f6043c90f86ff071a053c0dd85210d1e14a42bf8068837701dc6ab86970a89043e02a94bd1a6e275c08740a3800a0d8c1d9805f010a01fc12e80a30c1e028c73f87f10ae6007c182891b07021ccc111895503750d8e24383b6863f1c04036410f83ba043c3fe85fd27e1064e02a8c09063e164a0b7c1a91ac21b8a097c58903de211c07440ff9ee2424c4ee82d71b5a3b9a002c05f02de0014032c3bf090a0eec17f825f136251dc1d5806f01fe22b2002c16f00be0c04002835106c60efc24283bb05fe097c4d880650f36498c1ea828d115d00160c9805f02de0eec1df84850c92194432782ff0602097c4d880650f3651dc037926301fe0f8c1e88ad50d0a10840978004884326bca61440d89fa179c59388ed03e6368a0b7c16f077d0f261628ed882df05bc0c98d370d1e1a6c290801f090e18449f084fd0bc6179c1e483050a06340c02b88f68793064c0b78521090e18442f385e327c234dc34d86a706c220ec02a921f092e053c1d183c8832f01546678c08831f380454d8e3282df0efc0c98197031e1a840b78305090e18cc1b285eb1126017c1dd88a900ad05be0cb819300be0bec90f80770692121c0a7816f081a04e432182bc881b1aac1b08055081a0e320b7d21f06c211dc23983a302de29b41e6838d094e3b8a1d5c3bb11aa240a0cbc197077d0dce2228a00832f0dcc0c783510662064c383805f0ae6121c182842109da0eec12f88a908e60e8c8b489b90f26065c427874e831f064c0c7805e86e70dcc02f819305f601dc24383bb04be11cc1d1823d075605e40a78df7034211441278a5688a3093c51543ab879a2b3a1b9c05f03260bec03b8a3506e6121c6f183bb08f2240c12f8477075617c491c841c870730a43d2870f08a2203c225838328aa3ffa228c451070651548014421832634dc549858f297210822c9c05518120d9c10345038926121c18282f30905125e1bb8a2d090d11d602a8c0906ce223a222d3a5170910ee44383568843064c02f818f060a2a74664441387461062206c17908ea224a1d5c367297a0fbc2068051075510361f1835509924aa433740659206) (ReplayFast.packedGroup 6 0x1cc043809315621c543ff879f0df2273c01888bb00b22af4059821f155502ce1b3943f0b02161c491888f244e19a416c405980e6021c55a809315621c543ff879f0fee20cc37c89cf006222ec445821f156e2aac1b38d6f0b02161c38f832904920162049c031266a2a8455d835f00e6273c55a94cd0fee1ce4047c15d12e9021e4e78031084a3c4455d407381aa2aec37a8ab5043a00c404784dd0ffe1e7c0398ab11542021c8f182671b6208f41228426810f087406a8abb0dea13745588aa10df61fdc3c380311176127c133836701ae36c417f823d155a0574a1882eb04ca2ada039cab500e6021c55e408f81aa2aec018841f156611ac06c84ab22e22ae2043c301154101ce06a8abb006201cc55b8d5b1566107c250407381aa369c55d4059899e538a018ca4b006201cc55e403180aa00c455d811d094d00c602a8087139e533421287f9006245ec088936e8063292c10c8ab30b5e2aac06485a3157601542c888bd1172322c96588270fe61fe42a0920122f6488c41780fb01fa023c2ab803100b202cc3b6872123061c24049824105620d72088c055044204b4917803101961bc42c888bd1172361c68487f301221f0c204805b14961bdc55880b30e421c240ac848d02223aaa246caa106bf0bec556412da2f61fe46458a4a80e7133431b811d00e62aea08ec0d50b461d22039c073139e021e550812d01aa2aec02a841f1566036470e8ab1010e2af4246811d156e0e8c98d8492810f035455d841f15663874558808700aa1b7c45d8ab500ca047442f8262825b01541af812d15790d7e02a86f702c311e45584073843a1bd402a8591117a22e421294cd25961fcc3fc87ff24021f0c8bd88230b9614340b08aab0b5e2acc60a8d0917aa4dbc039809118e64cb405941618a1a109410e835f019220bc91180fb01fa016429785570062023c2a5880b23061c2404993db02c21d32266caa100aa04b6180812c894f1bdc55884a188f22a82235c4a107a22ae424b8abb0dea10944e794e91ab6292c1cc8ab7043a1364235842b156912861b889cf084a2aec24bca4b01aa1d2425083a3092e2ada250c5a3266a2ac478880d5139e105433883d11556505c14e84e124cd125e06a87490b464cd455889cf04420e64a5a8abd0e36371c07b91e289272ae42558ab488f30bec525930d155911d637886eb17110f1e982845c80530004083882b005208a41b085b703fa0f1ca1d814e88db000408544658dea4d9222ec001020d0f1e1e3800123dd00a60258047020d005e00b802902a1114602a8850888f1b242234443868e110a224c25d000111162fd8e411acd103610382f10bf1102e26381e083930fa40e4435986b24004892404383fa010a1d5d4e1091d0ea65258aad1d5e2af212ac2f504a90e0626386b486ab489c5b041658de20592196c0c1029d019698280c1029e019218fc20705ea201a0b2c6f51709034e401830481031bec18c884b10c9019608380c101020594069831f00c90596069816501010c7e1f683eb0d69059612f921d22d20592069c0d301020c041a786690df601940ddc3ed1fad034e04080d323fa097c350869712c606ec1a7830522d24dfc12293f2837747f411491f713d5034e12f91fd0662020406a80d305f60bb412282f5069e1914334809b245a15bc10386a3259a1b94950813906c6088c1d5838081a740448fe825f01020354073830504520dd41a491f701a62fc42d68097121a240434c86670ad64a8409c87bb17ea2fdc1c685c510fa0eac0dd408181020c7c1aa822905f60ddc8fb91e504be47f4362948d0d060cb21aac31f0f3a0d54324865105fe0c7c04083a91206097c123840d0b5e23aa1d4d1fd23ba138406a83ed07c20fac14f84a10a8e2a9a1aad27101010c7e040835704be034e176822923ee0ea2040c08102ca03541ab94bd04520bec8fb831e8103059404082fb06ad02061aa8357061a08a41ba91f70216097c8fe890d1202034c06c86830ce615ac48183eb01aa039c950813908160202213c0d515762af45568897149510863258106881b2b5496b440b87564f2a1eaca5f15090eaea4f82dd08b62e92041c2ed01050ea61ba8a8e81032fd40518080874f1b0ca5e877484cf099c558411b85b2046a1c8d2a9090d0c9e06a8326870703543024381870245d4558438182761d1416e8b6086f31a04236909e86d7425c33f909886c7035440e43598a5a14cc806426b8d5a3fec135433788920eb2193c05516b62dcc6d891c881e703cc2b586ac863f47f44ef43198d921b4435742c98a324bbca4b429f881652da142c5250c9a270441c426d81aa1762133cbdf1575098e25c84b7157d088e5a08b72840b08ec8658fdb05963d2a0f2c4e71041073e11a806f0059070e1368aa083773d8c7d584271f65064e35686cb0d6901d6275807482df199c75d4153831620a44d14149a6622d6a0a2c517223104be3a98a92825b127c5584121828a3b140a9411b969a0ce455840ff8d9e1b140a440a38a26143c2868fda8103020405140eba2663edc16690b281032234040852d047e3e147b18fd5050a3eca051cfd322ae0b348614081a15e3eac166912680ff088c0e1407d89762bf2021c2030262220a00cc9f11402187400c89bc80572bdc2568afc8033046c5004005803e017c002825d00fa010c00c802b00fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1414287ca3718b1141627a8edb1e163c1c2828e0507623c0c02a83ed07be3954782841501ea2092282c0f707da078401884b913f113d678084df942e3ada23eca370762001213bc1f704ed045e8408e871ede406401d8519022d11e628c851321350d869ab83ba8413089c18141ff94da051c52441f783ee07fc11e944908fa097a0fbc1f7041232420fbc1f70daa1b3436d836108f2137a275c3391431137e40485928593155c164441188220fda266c883082d132e43080f101ee3a3a262ca5d08b6113c8a444c3a47615bca7b88c0897f2cec14e8a0286fb0ffc2aa837c896b107c64544b385fe17c444744738a1220a42f586b2837713145ce407b837601ea1b3c4fd06cd047608e92aa836714640d940b3896602ca159c6c5056510b651b83be851b12dc146436585fe0002097c0d5025d01ae1b2806a870b14341c241ab8c5a06aa00bc01712350e7e112886a86cf14141cf401186620042159c6d108590a3610e80b084ef196c13b4251809e45fa0f8c953060904be51b84cb03e2159425f91e5021607cc379858d044a0d3c0978251051a09ba097c565097e479409741f186ce48742b284bf03e204be644812f0467019418141f186ce042c0f88233020d094614c8251048a227c1854233846e24542c68c89025e4fcc6ce809b017e2d5411982b30b350d9e1b3842315250d9e2618a3708e612d41b3812f020e47dc02a8d9d0cd20194447830a898704bc25a836708e628dc032805e88e708dc25a8367078e367404d83ed146e47f426683e7017e464c239828d0776165403788b30c2608ca239c4b5078e04bc23984c31b3a36c40a78b55062e04e2266c58d08e72a4c2918473099a13661f783c6899b42548308f7318521eb43ae8a3719be38ba239c4b506ce130c0978a3700ca252219bc473066d132e9f98106898734fc25ad3f3078d04be51b85211526132c11b812f020e4fcc6ce91fd0f022152097c4cb0a422a4c097869b0d1e32242b282371076081c144860b0a722422131c0d70bb904be11b85210df61594347859927e604bc13b802325060bfc22e421584360cfc9e38214818b00c413184bb16ed00be01780c51bd9129e9d8853d27f112861e684b7052d0f0e1e18a111e3d127e28884a68787127c1e18e0e83670244a4b81b30aaa067c25a82c8893f3bbc7a484a11cc60fb47a58f351d92337c3ac881919d2127a250cf49015203bc03884a11e6a041c2e289fe894f20346e044a1894228447318f1f1dde3d2476485131e6a17443e583df1e5112865088ddd1e3d125e28985bb232e1e5a1e1ceef092e202c3858f4914223c7c1d88f250a5a3cd476487d10786398c8c283ff093f0f8479444979e92284478f83b11e4a14b479a8ec90aa23bba249c0f1108505660f0815882c7058c018448d83fa07d40ed448183c200c21bcc58912f207ba096c6d1189e159a003c02d000e1fac617812c86d71cc41bc836a8897417c225908488b3074c35a439395a22a544ea4209942e1c8a0ddc1bb03ef1c8c0548a17072506ee24081bb041207dc23641bb88f20d9c1b0848113ca11641f08d2307161b5436f82090d9a06ec1f594b31a1e464468b867d052d1206a3384590d9a1b6c32983b5264607fa23ec3b50f9111e636f86cd0ba911ae1f6800488b351943e444399dce11648464427a3d2287a147c415051e105a211c523077d095636786c712c609521e1c6e10aa10ea67c590c90a2610e41e190cb084e410c85e80f507510f0e2138f8b208643242358423216242f407a8c0f1d261f541e14423884611ae3f78f8a887328bc85644279f161fbc2138e37076a4302213cf8b219208fc8588423875e4302045c513011606321e1c3e121690ea61f68e9284ff1bfc37e8dc880fb24dc3b2827e80bf01f402f8dc880fb15cc06f80010062041c05483e707de01f42b293f317a247dc9718afd15f22bbc3a38af680fb0004083807d04d90e1e25b8af281bf030422e405f80be015499a405f95fa2be43dc805f070e278491592c101be2bc417e842315f64f742fe800110c20fb44a8438780be0004083807d94b2000402a92d70452039ca5e8af90ae603041f383ed07de00c4955837100fa084457892690b8e401c87e902f0ede390a02fc05f045200048fb856527e6516202fd4bd0f72182c291805e86bf081c1c3937b03c50d760488ceb26a24cfa194c3190f9d0bae7208c8a85b31b1c67142b18cd235d2139cc090271099627a84ed26f62052050cbd10142076a120d44b24be198c356421f84f209cc27a856906ce090a10cc18b12de45b20cfc03b28d233f20b0c64f27c1045e62b93511839033608b80330a5a1c2c3e984c31002325421c83c3019a101a0acc19f006104b6240847d0d8e1b3c252855e82231ad47be94d08167061493c409380aa50fc6044087847a07fc11a877080b308f49d840319496021c55d8031139e109402c809315620a8c059883c81272a8404983011579024e0438abb0062273c2128aa119161ffc3cf85c902c100c6550811101262af423c811101262af4550808700622ac437b82671b6208f412283a881272a841808092823b035c2364111810e2aec02c8031083e2acc23580d922e2505a043c031010e52d455e40b384c62ad2043c087092e024e558805909c24732043c497094101ce1cc94e880b301cc0498aa10e56) (ReplayFast.packedGroup 6 0x8c233811f03aa03cc1fb41d58a9e2f3ca1f80e3012626c40a48483051e379c27d80f113ea26f443d89fa81d30494591801f03aa2f3c074857a824b1efc16c40e184160384152804f07d2162c1f683df0482049403b89a30f8225b2120c04f054a487c0d0858f04b204940a6848a824b071c2c040e18416148c1f4804f02a60a9400f921f0b1616141f683df22d60d2c350869708b2090431780e10b56220c3098125132e14e4187424188b2148c027824084b3420c7b78e8720e214740cf424183ea007c3e08497127a097414882490a7237ea105c2a50009054e152824108d6090415280050482054c263916b0d2e1a8412c820303ea07f4152801f243e013c1818dad122a107417c415384820a9490f833504820a9490f8303061618a4157820b0a960c2c4d18663003e162c2c681530dda093c3aa420b8416053222cc09f091d107620e855e841709640e38241054a082c221cdb500090906152921f09462bcc12c838103aa2f3c1a582a5243e090418586fb29a215343338dfd095627f2120c25900020e040ea828f06960b7c90f830b179e1bec120854d1bce03c452b43ab85da04e213fcee91ee60b5c84c425988860d2c152801f243e11646e48dd700aa09fc6b486970ad6152c45382590a760eaa251cdc904fe35a222cc45908860d2c25191cb0271128e263844c88b3487c5ad844306624fa43ca878d02720d2c5a78331055a472c8f08cd516e1110e1c0807d054a487c19ac58b1b910c4e152846a8213270c08494ba85bf074422c41b187be17320bbc6c50dfa332202cc6f1137a08740ae861d00b205dc3fb8841095206c4501921f006204ec0ba932b0e6e17dc3c2868928b6468a0d8c84109520b7c4c584ad006227f42218c4b13e505de378821d123d01664fa817714061bc410e891f0f321fdc8f187150e6a01620bbc61d062501664ff8c09049e016444b414b8946137c108813d0296467425c84d703d21fd48fd81b102ee0cfc4fa417785f627820a5c4df027a128c0d080d502960bf42758331027a12e419a920d1709052e06a84df027a084425184b909ae2abc3fb87f516c205ac39c91fb241a02a40bb807119e6068409e833109d613845578401169a4924176825f029513ae17e921d029e183c6be83c289bf128c4de84df05f6296226fc05506c63a6452c44a38946137c108813d233a12e40f4815d09ae27c43fa91fb03620cc451d8aaf1696487459f44df94ca12e44de80d514e61bd419587f70ffe20cc3cf8f4114d20c0453a861d1c3d128e52c941915d505ae37a8fc1233902f61f680d50009000e092804b22fe000c0dc81c5017a216c0b581f8887b148434d85850a6a1422193c4eb13a90086580802104fa044a157c3e900090a9651b93fc850b00b421e84a282272bcc08980c7166616b4152805525ae0da419382451686092411e8a6d01aa2dcc1578897050a2dd2157c2a506d20c9c1228b43047a29b406a8b73112e13f45ba42a5854a0abc26f439f873e352226fc4df09fb193c21644df848a1f12157c2a50492149415784df10aa1424142937a855f1494152824504920da415792d7050a0c12157c5e90bca13f4152824506d2035436485af1b1a0c142cc859b19921c7481a8b4f055e2d0a2d6ca3700c916762638bce8b370d045bb4595867e00c22a1d011125911ce054845c8227044c59941038b02011c025810282272d6c066c229146e47d2019c21d02be186c3778e7702264ca43fb87f300b620cc3e1815f0c3608740898a410dde504408c84bd2652176c2a18033019a1c62126c24d049620a418f445ba6a614fc239425b92c6096c28488550ae11136530845b1dca11341e1458f80aa1adc60444f5849213d2135c01f04be0ec413545879dda3ddc16b909e898b131452e83c3089a3cda22dca61089e116c845428f851e38ba119c14f007907de0fb8232896707dc259447383ee11ca003c1f7000d16060fb85b68aff07dc32d435f83ee0d7a10cc1f7043111460fb845080cb07dc032408183ee0202206c1f708190c7e0fb831e8af707dc492428583ee0a122b7c1f715510c6e0fb831a80d307dc034456b83ee23e22b4c1f715a915860fb894c8a9b07dc2a642b383ee0aca2afc1f70cf5156e0fb85be88d307dc234432583ee0c922abc1f712410e7e0fb839e81ff07dc07f455383ee27022a8c1f7118d01860fb8060812b07dc04a454b83ee224a144c1f70511151e0fb86a28a8b07dc455454183ee223a29cc1f710a114d60fb85348a6707dc2fc452f83ee17b2296c1f70bd50b960fb82e4812f07dc04b452983ee14a227cc1f709f1146e0fb8bf088cf07dc233443383ee10ca202c1f70809090e0fb8242845f07dc117420d83ee0832105c1f70415081e0fb820683f307dc0fc451797a22332288c33900791416095927689eb506c2ee411583ee04520a4c99d0291138e291800489bf215496b449783ee526407285b680f701ec00041ad81da09e20bdc13b02f6156c0f48071238606b2147c4a91c6626fc22d84571c02153c71342418d5a199c120408981122a22048d3f90ade0a3a01ecf0d1e0e3adc0488e0519be024401e8f0f1c0a3adc2dd87570e1e300c2718c3087c7125c9a194968123137c78083b51e1100f67838edb09ea0fbc1f183e91caa3c14780803d01ea024405787290f5a526c78644f589ea)) (q (ReplayFast.packedGroup 6 0x25c2f3860729f2028604c848709060ebc002409781260054347869b040e015429686a70d4a0784042935d153245b429082a5003e487c284853704be50cc182864f28a2335404c40858126005435386a503c20a9404281230885021600a856527ca1f0413c407586260052035c69d0d26081a00ac0150f9e131c00a80930bee0a9490f806b010a01d404b833106961a7410380610c2e01c4050840d04ba05c43b340a180fe530c60d86f1184a27d45b08a69084a244a04bc085243e01ac26382a510b2025c0cb8304812f021403584c7002a003442c81e101264dec152921f22d24f8414c85250aea4d743e3809680eb487c049937b00ea0a9400f86930cd220a40f088590a4a2f442c7800d2396025e08494c10291021603584c7002a024c152801f243e1bec3048607056202143498665105213d460482ff0a660032042c093002a1512035c093002a0a9490f806b04ba02141828dfb05ea0bcc60480a10a4a4cec1c88097090d0286152921f012601ac12e8015010a37ec604830505e60bd452993e5098e007c308824d0bce53e434e80a10132121c1d78097944e025a050c6110bce140c04cd08d16a24132042c25d003e18dc30486470a8a193c1218beb04923024422406b8f82526404984c7002a0a9400f921f04be02140c389871b5a047c9f2806b0c12191c121821f0a7e0a541d883a51812025a035c01f26f60c140b88279125a0a542928c09135a112c846406184be15144cc401580d6018400a84c7088e0fec6da841108cd0056030809300d6015400a809901421aa400640a181260a9400f85e703da14941fd409983764d1c8e54015854a007c049806b10be487c04c916901260a9400f806b013217a40f6852500c2169c42f85af04be0054973840a802b024c2f480550dae0a9400f935d058200540118333090e4cea04cc093054a007c03585a710be16bc2d18055243e026405081ec8133149400683310d5204240a4406180d6024c05284ef0a4a038404c806103a2034a030c0e10132072c0eb82a5003e024c42f921f274e01842a8816d060903862d78e7d26ba0b0409384c7088e4e9c03040d3854a007c049885f00aa1b5c90f83050ece121c0b68a26814b0a9400f80930b5e169c42f85a3243e07b42f4809903a217a4050c0550ece179c36b929f0a05026602a844703a6003204bc24f134d01ae152806b0ba2093a035c4c7268e01ac02a867703420fdc91d811680d7131c02a86d10dae024c152801f243e111c9a381d1039601ac2d480a111620c146fd8245008a470432f88850a4a472c1538109090e26b2035c447039606fc152809704be01ac04c40978ba2306422381cb054a39f40df8093243e097402284330a5e025c182864f04060a9422381bf039610cc0228055003e02ec3f5927b0aa204b44b84097803e0bfc052406b84be2e9c04b806a801b003400883c91d65030e9ae87c127d9024e07580f301a6030c04980e102a6487c2638bcf022207d49b382988223076c9b391d681d7131c08880d30126487c18280eb01e60d2c06181531ff62f3c152921f1812007c33b81a107f60fdc91d8117049e0f4c1ca8397052622fc21f94ee82230a9407580d3243e3024079834b0186038433b81a1098e2a441fb923b133a045a079c0d306960384350869701e61b5c206813901a603ac1a5809302a60a9490f8ad926ce3022079c0d301d6163434b82a5243e1a842c9854b01c21aac1a58093000a0f7ca10827b07be03cc1e68139173a1132079c397003e07b49d68c470c5e1a7c0168305056e04e2075c58b0e7a1f3a069c0c301c2102a061c0e1054a487c06180d30696075c07580f32396044460480e3049e0f54a61411181a60d2c07981d70186038415291cb089a05a2079c0e1027203ac06180e1054a487c60480e3024903ae06980c3012603840a982a5243e018418282ef032e04e2069c3130701030e2c586fd06524f042e740a58176034a049c0930b16487c152809302a6029417f801f1812015437d85850b1a079c228854b040e13dc12480c3056604aa074c0550df6007c2ea8c09049e16142c684a708a10296070813901c2131c0a982ff23ba113407480930b16029432482a500fa0d2c2a5820b076a097ca4685af079903a6070827a814b024c15280a48127054c15280e90c92024c08880eb098e1bec00f81d504d503ae0a982ff0df603cc27782bd07020cc4276850b022235bc07082a5243e04e40d08bf504822f4491d80eb275a093a075c3550b7a09a411d80eb033e3f6a120d2c1024b093c95041118b3a487c0a980e1287e0a9437d80f305fe14cc139409381d2192437d80f302a60a9400f921f1f12044404980550a82090c331866509e904460748f890c92054c152801f024a131c08881d5849215ea092c0e90c921bec079815305fe0384152801f243e049415d8081058e472c00a80230662097c8f58071066629b43b08b5a824b038409c4111979e0a5414c80db022103ce334948881d32c8c2638ffa81c3038409280e91646038426382df07f60384263921f060a03a45e7812502a60a94027801704ba0c143e7825f1bf6302417689dc81d3487c074830501e6153c24383af18b503ce07084c705be0fea074c0e10702054c15280f3254a03a2079c15301c2131c5e7838109660a9437d8331024a0b7c90f83fb1b6a) (q (ReplayFast.packedGroup 6 0x44e2006c07d0ab20032039c32304f1017e0a783c28057040c05280b50206029452c870300aa01cc57a8627040e00ac30a8669018100ae52c805f15ee087408886f515da00ac00a8031038604ec2578e1680572bdc57e802b0f221f82039c0550222040c0528a59043a057431080730f121c0c90a82e915da0ab430a8ccb0181017e08180a514b20874381811100aa017c57a815f05fa2bac31080730f1248541748aed055a1854a7b8349018300c451d8afc80e71bd42d987fb0fca533426e847113c201cc93440b585fa2baa02fc1110b66015408180a50c4e033c02f84851e8d029608885b3014a48ac0818055016a2bb406c8afd0cd2030206cc0d9022202944f094cd0fee20cc2d9822115f617f431f8ca1070e1e0a06cc0b515da04442d980a513c210941108afb2456040c02a86bd0caa03046378afc81831bfc6658349040e205c17b8306816b044405289e1299a1fd48fd80b50cba2bf400a803108022bca05ac0b506b6044405289e1299a1fcc2128afb0dde20142da85b90d8102d608885b3014a2bec35e861713c253343fa882d0fee20cc377810300aa02d400a8afd0bfa0cec3438ca10c7d02d618687f523f600c40e18c7715fa033c52c8eb915ed029608180a515f600a4081921d15fa00044958031018221d2052c0550206045c0528255271608f40888a59045216cc57d8029112e2bac176811d29d249a4950806b0f65029608880550206045c52c85b308ca2bec57481030452029406c846c814b04442d98af124d212d43f987c3262e0e643fb8833043a0cc400081110b66040c02a845d202202a40528ca10fea20b48fd87f710661ce432b863d0062005457e40a586ea046405a864115ea2bac30b8b27014a120a08bcdb125ae035c2e08306822329f4081410b8b2e2dca081c10301aa24bc13e811314b22bbc08180d5000224bc6c58aaf0061042609e8109097251f45a34109897205aa081cdc900aa52d418541018c8e01ac303860910a903e60af8b3681ef04bc96b40f380d6235c2a240eb829e089408140e581aa036406b822e81c31aec2f3891681a725040ff40c78872417a061c977266a0c2202cc05913e1025e2bc80971f95029618d91ca81371cb407b87d6812f080425d84af148502364c78f788107026c958404d952a2742022c01d243a01143048082808b007402685e90cd21d4413182c100464cf415e8a99243a0114041ca3700d1013604b804d003a1acc51b8161084101a68b48944809b013400e85e904721a6c347812f02560bc41768069243a0f1c080825f26da0ef2026c5e9003a0134046846905de19a40fc8321010606640004083821601362f481fd003a020c91e8a99009a04aa041c2030bd2020c13b855327c1020e13180d70105025e37d93e0809b1844022d21d002a193c17f94a904da3b9a00ec6a90d4e00740268a37008a0fea026c01d012e0efa00ec0970bd21aa434e86a70d2614940268611002a029464c82bf23ba4a6400e8a370a4a17a411c8545136e0ef2052c14f01aa17a430884d100aa0bf405280f9211e42442dd8754814b0bfc30840978d261a74052809709a201ac3198486812f1aa404b82a50186053c06a8a3702c213b430483bb0722121c02b827d0226015408440c38a4a058204bc6a7012d0296663834928c5026623b855a812f01340228e4a809b011435485e90472149402682c1057a2c1c011861101320fda026c04d0bd2149411c88470d3a174a026c04d02460c5c292869d0d26005411c809700d60d7c0f1857107a6093ca548f2c812f17a4026801d00460d242928015047221540f680e504560c92026c5e90a4a0114354869d04720fdc02688470361013635480450bd20afc1fb804d0a4a507400a8239014a01540f6809702aa094406140a58d5217a415f85250d3a1a4c11c84d104ca23da026c525008a17a4354869d0d2608e405289630099029618b8525008a1a7434985e90472029429a86310a7e015442381ed0cee093c74390811ede0b2480c40a58bd2149402286a90472013628483d907ed01162f480150f460afc34e86930472011402686091069013602285e91c361842022c015014a1e8c4e38349062e1aa411c915d009a011496092e518122e7408480c715e6034c12f40c7802a1e8c2f48c64808b031c00a80a50f4617a415f82ed0089034e04e83f0808b18243d185e9057e0d2418b869d06361e8c2d882d5008a2512063c04d0bd200543d182bf138e1aa434e869304721844268885f07e20274475404d802a02943d1915d0bd20afc1a483170d3a1a4c11c852507c2013424e8a8b0b26030ea54824f1dc5029600a85e90f460b0204cc69d0d26134442f8562812f17a411c83fb0ace14940f6402596ba2d8c4fa802516c1024e06a801f108d021613e80c710a901d6009813e802b487c00a830b012601d433480a50a8901d690f8015010a0c2c37d8075012e47c41528093003e167c6e48647014a081c3488098814b025c03a8a6a812f0054152921f010a0c2c0498075003e167c6e4864700d6217c4b34085a43e024c00a936c80eb024c353868f0d361a9400a82a5003e487c18981e122da0c0c18588e9135222c443c9499018638f454c9432802b01d41528093002a021490f801f0c8e245418240858126005435386a5010a4d748b6868f0d360a9490f820700aa) (ReplayFast.packedGroup 6 0x540158df3049e01dc36980838106097a03bc02b04be0ed43da40238dfe01545068033000a148c00986ff0056262402a8249089220a40118349081a001400a83ed00560bec18080310b1603ac028c14f10b9008e019802b00260c042c5807680271bfc01580550a52004c353852106ee205c0fa82490a91004e02a802b06021bfc17d8015006601441bb881703ea112435b801318c61e8c9418ccb26f609e2009c0550dfe14a40198015006237cc07593570026026407a80ef2952053c07b40138066005401880eb0cee2624009802301da126c6f6824f295203cc07780f7821e382c2de8e0c81e7397c7308e570b7a0e1204cc369002a00cc13e94a9029e397c7308e51005e479a028c6a900aa0d2437f852900560c04028935726f6145a028c01500aa1bfc29486930d5237cc1988031006600ac1808d2105f6262435b92c1052a07f4127823d00a21b0c12d8395159e0fe4054810909a501460158055052a112437f85290d2601ac1808d2105f601441f0809915ad014602a806b00560a5412486350d6e036c96080150d521a4c4c4814f0c224dec1ca83db00a20a12075ca01137a27fc39d89f0806700ac02a8e991b6200cc22489328067015496b802b1b6209244c48033146e0194066c55310f100ce0159313006600ac02a8e99060900ce0668a7704fa044c25b802b060229a406a8a730dd200cc02a8a371b16041c0188343015203ac53787a725224b5453887f703061f8c533810d08520f92075c0eb0e2e0e0a075c031295206da066c0d701d609f4089805501ee28dc6c58031027a00ac18082dd01aa2d846028b86806728dc02a802b1d3236c406b92d7049200cc5a4802b06022cfc06a8b4714ca015403285f70c9a191c2a280f301d615a4043865502422d2c2de855c8067033451b805500563a645328b3f01aa2d1c3778db1048e035c4c48033168a0e7c0bd8030806701540158e9914ca2cfc10d80d5168e241c48580e70c3600cc2e28d8b199a4552019c6ef097a00cc6108455148104ce59f82a3168d04b60c18be6825735f46ff4127875606a2092c1330952069c2404123882a13340918996823f00ac081411d83c2058a045c40b10b24b1a02ec05d029e0174a54803c80bb112400a811d00ba0fb403681e080bb0ed41d8829f00ba00f486990e701163e4202ec3b1076a01246d6945121ae434c8738f91214a43a474b8fef06b2438411685130bc201741be83e121a904761da83b107d20fac74b4119802a25f208bc1bd027a014a088c015029d040e008907a81ff0054128404f8a4a528a008c0a500223dbc1d089b51dc6040c42b94c480233dbc05280d921060044027905b08ae41f46f182d3209502960528ee301fe013c008d44f002102967b78111014a04cc08189b4814b02941dd411186a62604008c0111ede26d40528e291ede00d483f87ed20fe00448419079014a38a43ad87ab02220f2c82d4111802214c427d4011822241e406c8ee308a6113c82d907d0a4a215c0b080112095044608880d91dc5044607f81038a4a3dbc1658161207103fe82d8c431edd03660a78015181502961da89a68143518492f89c880df163400f80a100de1062050d3f9014a302404886a70d4a181c2f185e7245201bc20b931504060282052c6a70d360ddc0fa841700df0f7c002406d81b200140278dad00da0364002852307be007c08187b9083252e48b78a9301fe013c0a7944f08621f044338111076a150403b81c71992125c1ba883f00de155c052823d05ea062427487a08223036400f8005009e01b40818523029e513c1ef88670f821ee420c8a9301fe04440e38497107e11241de41118f6245ac11384e90b1e4232081c0d9000a013c1ef852300da040c6d68e7f003e11241bc83b50e96513c3e085f50c1e52d48af805527da25c2081c04f0a620ef473f874b003e1c940378487108e193ca2785f480df1504243406d81b200141d7847d01fe148c1ef806d15261ee4a5e916f2972040c75d820f0222097c48689b100de1c1c18f41118056214a081c0d9000a0ebc1ef801f0a4601b4549804f01fe07643dc88b724be11fc36392991a6e469c23e814f06f6068412f823d014a0964608818880db036400283af009e148c2c18e7f00da52643f8878b02a101b62c180d9000a0ebc23e80ff009e148c1ef810304be01bc088926300da53ac8c9867503ea207c0bb87b1029d044600f825f0a7a142473f87c106cd040e06c8005075e11f407f804f0a460f7c00f802b0206141c45b88528207036401580050e960ebc23e80ff07be025c97c885281ff11ac06cc32d078d026604c83ba819f3ddc1669040818b187ca6640c18056056205ac0ff0d3614a421e400f801e0c2a052c0a507da0efc1dd84770aad029611a8107000a1ee41ef8413049d025e00283e907da01f42d989491d1642547b98fe70a263584409875d19f901f6015800507d20fb4062807d014a025c17d83010f42227203ec005018a00c402a802b07d20fb403e82fb029e4cd41808431071a33fc0ee407d800a0fa403e40a5800a0fb405289f9012e1e82052c00507be464c01880550ae6025c3d089f51406052c346824f0bf652d4500409780aa00141ef83b5089211f445392e32272025c8a88ea906b21f4203ec07d014a03d40ca83b51d51029669889f480fb2db40a587a1076a)))) (q (q (ReplayFast.packedGroup 6 0xa426080370152012c22e89e080972bf401882170056109436e8af907a201cc2d58c2d0b460e641d18af501621fdc3ff87e30f3e4c441b78aeb15de1c140d581ef234100de57e8af30062085c52c813d00c20a32014c017005612a40148aef23d213046a34029802e130401489e1002e1224018821711b2237401584a915fa1bac66d87f30fea1fe490087c323f620b48bd8345275605fc57983110c06051c39786bf0cb20b846c281eb030202ac07e803715d2012c9758af08097101c62f83cf00b64e3a01bc82f27220a1a014c031045200a457e80d515f21bd40738a590062085c254834505c604ec1bf80a903d205f48df851b15e602043018173093e296a014c4a901aa2be419587f523f62964579803703d2467200bc03109522bdc00b89e114b200a45794037a7a20cc490e402981aa2be437a818524de1fd48fd84732671005e00b8af9084a047a012c0b30d7a03e200bc02b0952005c57792670b2a2bba00bc4c90b161bf400b91a10db9005e01884c915e6051c2c585b315ee061410b802b0952005c0128a5909ae1fcc3fa87f924021fa48fd917b01662a7c57a833100522bec378805d00960c642d185a50bee2bc43bb8ae912d61f6401b85de80bb18cc16c8aeb0bee068a025c58b0dfa081c348832880530cc431381c3080a19a426785a10aed00960a382170d72198424884db15da1fdc15487db0bee118200bc1470b161bf40c2821711b6005c054802509b612641bf87f70fe6195435f83310fb61fa435784950bee2bd4684846315e20e2c2d194f507ea0f4c1444025842e1ae456d91ec802f061410b884d035e1ae439f4003804a000c0e88e78800700a40e2805d00020094001804b002a31a4323944f0b0252641818167002e095c14581cd07790176012800303a60714025944f0b021f040a88d1300520054634807b00fe11ac02e83b70d2a271202ec04b1b5a0744292805d04622d5a03fc025038a012c2c08029002a31a4001944f02a2344c03f9209077901fe01281c50052005463481b90ac101ee0e8818b0372071403d80d70ac100a6001804b03a20692012c003009636b40e881188007036c001848703a2074c0dc943b000602ec014864f05be012c6d681d10316074c0e2802507c20ebc1ca841b0246125c0098103094210ba012c02903a60fc432782df0ca2012c6d681d1038a0ddc03f944f0b02526401283b30892130c569836b13922dda012c3bb059e103c012407f838a074401481d307e2193c16f804b005600041b5801107760a5c2078580805307440e981b9287611aa001c0d903a2062c0e981b9038a012c6d6809f00fe000c05b807b03f2019406b802912c207da04fc485013d036e05e85d0813f074402580db038a027c05d83770d8e062c3f5944f144e125a04fc1d10372012c6d680db077200540c581d3038a02eca279499013e125c1e8895a81b7012c6d68485019a11ac00a80d903a2074c0e2934900260daca678297020503366818304814710dc2b7409f96ae183c09584e921d9002e17d800a81330ce4096408d81520492043c2370199020e04191a4806f00dc855407f83e601fa041c03306c50206015860c804300840f2407f8406086203bc179022501ce1e8899080c31fdc3fa873923f605d40f481ae80bf0d4400a834e80a30fa4036403f80c201aa011c023181100ee00a81f100d204ac8d28b6d18760ea401d89f516ca1b9ca1184b711ce0b14046403b802a310425f403986e6002c02c82a114c64c34595402f805e00fc01d8e5c805f39bc01c8ec2804b12141d64019a952017a005c00b1709004e01580230026015418082fb0066183c0958019049e01448c993b101c645c4243825d09d20efc1ee9152803300940958105003211d425b84d50fee1fd439c8833105a12dc017808f067a29d2017cb47169216f45d4402596ea26745a1930d14d9008e019802b004a306c01182ff005e057400983fd1a86530a012c033004a004c1fe402f826627c2012c6370cee1c1c019802f00490146a67824e805f00cc0158055060a065c1228d030c66036c14a82070ada01ca012c6370bfa009418a89fb05462dea012c9f504420092011d1b114e50066095801916ea0bac536401988ea00ac01182fb020a12dc26a80190fee088439c844514ea023c5a4402387fa306c03f8444802700cc02a801300460a549d88d772986005401884b9049e051c0158083005e04a4015825f076a053c796402f800a0fa40a78f2e804700ac12489890066008c2718829048a004c2c583052986005400283ed00560974018805501d21504608814a804700cc009802b00aa09741228249048e005411583050df6008c0c9802f05b2189c32480510d0636e418e82e50e650146960829b077900be2a380811395008e3238086802700540188033131200ac02a836906020bec37f801300460aa42998077049211246f980eb005e149c40a805118c64e8c4944051828a09f46e68ded17ea1eec04c8204805f00ac18082fb00ee01540118df30066005401880eb08921bfc00982a90a660da402886b701b649040a7803304fa00bc04f4051889201542998015006609f40288bd1035a37b404fcbf50f760814051809981de16f4a0387de80a30054138924100a101de01582fb00aa004c0118033052a0a649d8809f055209e437f80550a66) (ReplayFast.packedGroup 6 0xc1436c824503ea080c45391df00a20fb41378ed2802350ac003400fa2be001a006c01b001e00341808018801b001c00894b5000a003c02880d50a4601f41ab800c80230014007805107da01541f48036801f162c003c01b001e001c0088103002a008c18080568023001c00283df0a4652e4218805107d20ad43a084e917c5001e002800f07be148c00f801b000e012c1f4839700221ee4a5c843100a223f426283cd005a464c02e8043103e4fda008c00f049e003c002804d00de0042026c005001e0fa4235804b00a6008c00a814f0099014e23e800507be464c486801a809700141d7800f009600b4127404b8e22001e002800f07be012c00383af29e2093a003c04b000a003c291801f000e019c1e683e9072e131403681670b0a2b02003c00f0096001c0028523003e4dec0f18dd3049d001e0258005001e0f7c291801f090a344c35d929908f60e8c0fd81f304060f341f4839707da001c03a820d014e13140438a928097001400783df0a46153c1f483ed00a610c42f386a70095014e0028053090a006c00783e90602008c03380610799014e002854f001e013c0338a33079a17fc1e1814300a501860028a9101fe0182033c3a30059012e00f8413049e0472017c13928c61d9a00dc11f000a00bc04083ed07d2162c02881e1009600bc00283ed07d202042c58051091a0f7c033800f03c21d2c61f85830a46007c1858701296a21c42d0801b27da0d440c8895d065d006e0028523001e007c00d8aa30afe095c3ee892d041100be0078993000a162c028802f07d20fb4060402f800a0fa41ef800f07da019c01583310102162c02889491ee6425483a802f0a2602249c5807f20da52d41ff8afb13222c444f38881162d0226007858b012d01fe2d9938b128641b471787a10a55019e040807f001e00ac002801f1aee0fb4028839707d202240ac92c323be07d4033843a811302046bb800500a21694a5a802b0a4600340408d77000a0fb41f480510b4a52d403f860f11360d5c01581db03ea467c1d580c28103003c4c9407f801e50ac4c9405980b2280203dc11b0cd2138203bc103031e026c07884cb05ae3992039c09d16b10186002805108622a4200cc60f0031013600a804d15223b9c744908d0d4e023202bc02b0026018c01882fb01d6109401c404d809a004c0ef404d82063b9c7448aa521190066095801880970d1c52c8af315fa2bb4301865d06762ee2024c393009a29fa013ca0717220a7450d4005801e0012010c5bd00c5003e0078229009628dc0248065005603541e383ef07da34648fe810320220182007ca370736009c02b8a370092019406a814d078e0f9c1f68371001e00ac33386630142008202bc04b004e1a5c3508a3700920194097830b06060d3c00789a90b1a40448fe810705064dfc1f6895d29260eea025c015004f28dc024806501be28dc02483c707da0efc1dd83e700ca13640368027009600ac073807300ae09f49c590611ee638bc28f8fe680e7035428087b9297a13cc19b889880af035403687b9009228dc2918423077635ec03b4027946e0e6c06a8a370092140402b83bf00960194015806d078e0f9c9718027045240448fe9461014a018628d84e6804f01941ab828110da009a02bc0d50a460fb41ef83e919e60e9a025ca37009201944a4404980c2193c02580490d4e062c022868f0d36148451b80d50b0a143c1dd8535087a02d42f1848701ca015c9f780cc80c328dc0ad404b946e056c0248045146e193c02581150bce0c2c183848723ee2582025c049146e193c353818b008a14842c28543060d012606a8430801729cc0058b7b043a01243788d4f16e501260058b7b14e6057c5c280490e06012c0188061170e01cc5a9834900f612a42608b7316fe0614237926f0fee1fcc3f187e9004901ee334803114e6002c5bd86b10c0e2dcc16d814f033a11045f28b7e80e7012c018800b16f629cc10e815f027621245c2804b006201cc35c80490f1e026417e8b4680e7012c08580308097012c5c3806194e6002c5bd815f1a862dca025d21f0093012c024806116c1012e5b0806324ce012400a804b170d012601881b516c2018c024926680bb0224300400b801629ca025c4b716e5002e005807f049e0e8c5b9807300f60174038804b077501ee25b84ab170e4bc45bf404b80fe002c1cb838b049e0e8c039804b16c2089c03d8b87098e0d3404580030f6101ee03d8b85043a002c03f824f07462dcc42087f70fb613fc2fd945f168d0176039805d00fe002c12783a300f605945c2821d09fe341c25b8d670bf611145a3861911ce1fdc62d81410fb610a441b845e80172be403d8b8500c61bdc0058b6080ff0a94039407b96e601cc00a8b87096e0a3402587f716c21ce417e808f168d01ce0188b73155e2d84901803116e62abc5b0813b04222e140b285ff0c722d1c17d8af880c700ac5b9806300e60c040258b6080e72dcc031802b170a05940258b6105f629cc3be8b4680c712e425b805d0061012e8ba804b1b3d01861a0805d802a2e1a025d175002a1652024c59516c100de1ab8158805b0014008c01f0a460f7c34f8417082a024420c80dd00aa00dc8b7839707d200b466e82b9002200540a78a9102d100462438015069e0c044c98010806f001429181c8805310d40ab804900c600b200bc4a9002e)) (q (ReplayFast.packedGroup 6 0x19a42998015029e1a4c003800d181a0f5a003c6070c12004400386a50d52003400a814f007a0a7c1554007800e005401840078c0e1824022809300c601ac022800f00aa001c00c8015010600340a186070c12024c2c884a90bee18dc00d84d70fee1f6c010846280370054041800d0c0e182404284a909ae1fdc39c808f05fa2caa007c00700320054041800d0286181c30480450126021403185910d5212a42fb86370cee007c19f833900ee135c3fb87f30e721f8c3ed87c30fd2023c23184610852003c5cd8b8f17162e4c00d8bd507820e643378c5b173200945cb400f8852135c3f987c3029e032401082a1001e01945de8409269a0e641e08c5b0cde2f22010c0c909ae1fe48bd87f3240220bc07d80ab1a5e4e04005401f810601b4133814309ae1fdc3f987f90fb61f0c8bd8463107a2b2c568802d134a0d749b740078032181c30480450126021403185910952003400a85f7000e007c01a806d04ce20f200fc08302860cfc01f807700fe015c02486f509ae0e7406887f70fe600dc62f87db0f860e64230840708520f043378c5b0042007a003c6070c120114031804f0032005400686070c12011404980630952001c02d8339004d001e00a80830c0e18240228093010a018c254804b060201ac0034027810601b426b87f70e72023c17e8032800f0984015805d000e009a02ec02b04c201746bf805e80bb1dcc3fd8e6880971aa430382fd0a09006602e86070c120114049808500c6164425480150c6e18140338a55149a294411086f500322f5c41380c90542012a033c6070c120114049808500c61aa419c80671142229453d8a81018a2a32033c6070c120114049800b0c0e1824022808514c612a43038609008a024c03186050b2218dc15080cb04261bd46af801917ae012e9658c5f0a1a1392022c6910a89003602585450c12181c031800500961bec03d84a90d660034042809304464f2c44a86070c12024c005807b095200340428b3300c6001400a8677008a25645dd8079131a2f541e0839900ce05ba03dc00d0c0e182404280930446002c59980630b22005431b86770116293c9e591e900f601e46af92c5177626345ea850d0aaa31cc993857c8117003400a808b0b2a2b32045c33f0115022630386090021012e00680150cd21a4c04493d90d1e1b44788804a8113053c0444011800a0042045c00d16b50086215802080cf189c1298067090a07eca6884a501c101f6223807c81132a0c4cd803c802f11e40c64011802e0e22007c00f0021021e007811680b3003c02c4083801e1a2a039c01700e5008e00780228053003c00b80288073003c01c4081802e040203fc00f064d01f600b845a80f7003c2134077801e243a03ac00f0f4501be00789c680db003c0de406b801e093a034c00f1811019e00b886280cb003c5024063802e07b2030c0171051017e00789e280bb003c4de405b801e27ca02bc00f1411013e00789f68093003c50e4045801e287a01fc00f144900de0078a14806b003c4ea4033801e274a013c00f141d00860078a20803f003c5114017803e003e1528017146e003c03283c700420d5c3498045017247f412f8645245a00fa010ca3700ca03548fb83011c3a0dd4486809506c1005e0a78a37001e019400b822923ee0c0417d921d23fa097c3d984f8802f0f1c51b800f00ca001401083eb0066193400b829f004d00ce51b806900420f1c51b800f04be47f4808818b00ca013c18281310496170a010c3c7146e003c12f91fd202202e405f8065006610b40e7864f004201a40984021946e003c032842d0c9e0e4200bc4e100f61aca007c049004203549348017146e404401a8005029e0c0c18580d3050618a437d8037001e064a01ac949006a012611480d515f2008420f8a3713dd00d60158134806728dc1dd402781aa0b9c11940118092282c00881470a21002601a80f10012124a010c021000a009c02b402180ba14641e3800500ae28dc06a80e7065a017c08180331c8a0084421805b223e207c418405f946e040c12f802a80bb001402e805f2011017600283c7065a3ccc16890dd05ae451416590bb008a450c51b8e4701ce017411f912080bf00148a18513146e391c073870c80bb28dc40f91f71b160d5a02bc0d50015014e2dd80518086002a026c04d000a43ba026c5730086414414f806280970a7c0054043800a174201dc5bb001500de359807b007900be3b18ee6805b0f140e08b92804f363c081401b931a4f2490c401981920a8443f4011804e2e3c56280271765000e001814e80130024057400f90be01aa006c30115e5001e2588d7e800b0034016800507da0044003801507d201442468aa303c2003c3078c3f00361d2c00c82fb0e0a089c63e80a302710066182805f1992100c4c38068801f0064007802d87be001200cc3e90009003e00380bd07e6001c00d800f04be162406a801f0e0221c418080bd1cfe1d2c008800d002a01b41da81e111a20b0a007c007296a015400d874b05fe02f4006800f002a035412e9475077a00141ef805118160fa497c827f00ee0db2008c00f000e160c13a93f3001a162400a80d5003639fc002805107d218ac0f087dd00220bfca5a8055005d004661f8015003e183c182892d25e608f4093808316da050c01d400f800a003c29180070b4a003400a801b0022) (q (ReplayFast.packedGroup 4 0x2a000c009000a0004081800300a63dd2001c00700063bac168804d015a1b8c00e8c0a801701447a3819a8013010c015800b0026008c18082fb00b2109401c4007800a0004021803b0205000e0028003000e17dc16980091bce3a0c2988de31d0a3a2c22b8c428013001c1668001001a14c4004903e801b001c00094970eb2206416985f7142e24fc8228de3123a14540d9901719764162003c001000e036484e800987c6040a003c0d91d1d00068488001000e036484f4007801238c40008047000d00260068e8d1eee11e484d8cdf0eb61c9c0048102801b000c00040079b5a033a000c4f1000e161c9f180070b0e14940008d9709e1001e0038f771dda1eb43ae8016800f41947768041213624d41c740018c9e02240008609000e0184006802b077a0e949348102801b1824003800104be2fac1de40078002001c00689b10779003601580050222022400a800d01a600ba003c007000a1bec04086b2801b0b9c7734001802a001c0008005076a0fec03a806f00e50006003800f0c0e18240498085001a00540a78001002201a406340118c0e18240428a47002a053c049806300e200341d8806902061814043806d00ee3b2c76f8137042900061808000801f001400386070c121bec2a28693001e0ec403e825d0051003e37d83650a8a) (ReplayFast.packedGroup 0 0x1000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35306 : (runProg 6 (evenMask 217) (s35306,get4 s35306 0) p35306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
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
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h26 h44 h48 h76 h82 h86 h88 h90 h92 h100 h102 h104 h106 h112 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35306 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R Z7365 u44 44),(R u1 Z3 1)⟩,⟨(R u79 Z750 79),(R (R Z4797 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1980,Z5970,Z1980,Z1980⟩,⟨(R u26 Z2983 26),(R Z6734 u88 88),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z179,Z4038,(R (R Z7550 u88 88) u104 104),Z179⟩,⟨Z1132,(R Z4994 u76 76),Z1132,Z1132⟩,⟨Z2240,Z6162,Z2240,Z2240⟩,⟨Z3196,(R Z6946 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z390,(R Z4252 u20 20),(R Z7752 u104 104),Z390⟩,⟨(R u92 Z1438 92),(R (R Z5215 u20 20) u106 106),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u113 Z2536 113),Z6346,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3295 127),Z7118,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4628,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5410 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2781,(R Z6576 u104 104),Z2781,Z2781⟩,⟨Z3566,(R (R Z7220 u82 82) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3826,(R Z7416 u104 104),(R u65 Z27 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4853,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u48 Z2039 48),Z6026,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u63 Z3037 63),Z6791,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4089 u76 76),Z7578,(R u65 Z237 65)⟩,⟨Z1192,(R (R (R Z5057 u20 20) u22 22) u86 86),Z1192,Z1192⟩,⟨Z2343,(R Z6198 u82 82),Z2343,Z2343⟩,⟨Z3218,Z6999,Z3218,Z3218⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4288 u22 22) u86 86) u106 106),(R Z7780 u104 104),(R u65 Z437 65)⟩,⟨Z1490,(R Z5300 u20 20),Z1490,Z1490⟩,⟨(R u113 Z2572 113),(R Z6396 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3372,(R Z7138 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z671,(R Z4668 u106 106),Z671,Z671⟩,⟨(R Z1789 u36 36),Z5485,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2837 127),Z6616,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3620,(R Z7253 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R Z7499 u88 88),(R u1 Z44 1)⟩,⟨(R Z941 u20 20),Z4895,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2130 u106 106),Z6070,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z6864 u44 44) u104 104),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u102 Z288 102),Z4132,(R Z7626 u44 44),(R u102 Z288 102)⟩,⟨(R Z1286 u90 90),Z5091,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u102 Z2382 102),(R Z6228 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3241 63),(R (R Z7048 u44 44) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z474,Z4348,(R Z7829 u104 104),Z474⟩,⟨(R u26 Z1513 26),(R (R Z5344 u22 22) u86 86),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2652,(R Z6438 u116 116),Z2652,Z2652⟩,⟨Z3452,(R Z7165 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z706,(R Z4740 u76 76),Z706,Z706⟩,⟨Z1871,(R Z5733 u106 106),Z1871,Z1871⟩,⟨Z2876,(R Z6650 u104 104),Z2876,Z2876⟩,⟨Z3670,(R (R Z7276 u82 82) u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3978,(R Z7527 u88 88),(R u65 Z116 65)⟩,⟨Z1023,(R (R Z4936 u20 20) u76 76),Z1023,Z1023⟩,⟨(R Z2159 u44 44),Z6118,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3140 63),Z6899,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4194 u20 20),(R Z7718 u44 44),(R u79 Z344 79)⟩,⟨Z1355,(R Z5177 u106 106),Z1355,Z1355⟩,⟨(R u49 Z2510 49),(R Z6282 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3262 127),(R Z7087 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4470,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5370 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2731 113),Z6536,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3500,(R (R Z7197 u44 44) u82 82),Z3500,Z3500⟩⟩,⟨⟨Z722,(R (R (R Z4768 u20 20) u22 22) u86 86),Z722,Z722⟩,⟨(R u102 Z1957 102),(R Z5842 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2932 49),Z6700,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3718,(R (R Z7313 u88 88) u104 104),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3774,(R Z7381 u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z754 79),Z4802,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2002 u47 47),Z5996,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3002,Z6742,Z3002,Z3002⟩⟩,⟨⟨(R Z188 u76 76),(R Z4050 u76 76),(R (R Z7554 u88 88) u116 116),(R Z188 u76 76)⟩,⟨Z1154,(R Z5030 u76 76),Z1154,Z1154⟩,⟨Z2295,(R Z6170 u82 82),Z2295,Z2295⟩,⟨Z3200,(R (R Z6954 u44 44) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4262 u22 22) u86 86),(R Z7756 u116 116),(R (R Z403 u88 88) u104 104)⟩,⟨(R u92 (R Z1445 u76 76) 92),(R (R Z5251 u20 20) u106 106),(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨(R u113 Z2540 113),(R Z6368 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,(R Z7123 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z632 15),Z4640,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5417 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2791 102),(R Z6590 u116 116),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3578,(R Z7225 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,(R Z7450 u116 116),(R u65 Z31 65)⟩,⟨(R u79 Z792 79),Z4858,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2083,(R Z6034 u82 82),Z2083,Z2083⟩,⟨(R u127 Z3051 127),(R (R Z6799 u88 88) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z247,(R Z4104 u76 76),(R Z7585 u116 116),Z247⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5072 u20 20),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2348,(R (R Z6205 u82 82) u104 104),Z2348,Z2348⟩,⟨Z3222,(R Z7027 u44 44),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4296 u22 22) u86 86),(R (R Z7798 u44 44) u104 104),(R u65 Z447 65)⟩,⟨Z1495,(R Z5312 u20 20),Z1495,Z1495⟩,⟨Z2594,Z6408,Z2594,Z2594⟩,⟨Z3380,Z7151,Z3380,Z3380⟩⟩,⟨⟨Z690,Z4686,Z690,Z690⟩,⟨(R u100 Z1799 100),Z5507,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2847 127),Z6625,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3637,(R (R Z7258 u82 82) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R Z7514 u88 88),(R u65 Z65 65)⟩,⟨Z950,(R (R Z4904 u20 20) u76 76),Z950,Z950⟩,⟨Z2135,(R Z6084 u44 44),Z2135,Z2135⟩,⟨(R u92 Z3107 92),(R Z6868 u104 104),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4162 u106 106),(R Z7631 u116 116),(R u15 Z308 15)⟩,⟨(R u26 Z1295 26),Z5137,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6240 u88 88),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3250 127),(R Z7052 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z481,Z4424,(R Z7836 u44 44),Z481⟩,⟨Z1530,(R (R Z5350 u22 22) u86 86),Z1530,Z1530⟩,⟨(R (R Z2670 u20 20) u36 36),Z6446,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3460,(R Z7171 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z710,(R Z4748 u76 76),Z710,Z710⟩,⟨(R Z1892 u38 38),Z5744,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2883,(R Z6664 u116 116),Z2883,Z2883⟩,⟨Z3686,(R Z7282 u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3988 u22 22) u86 86),(R (R Z7532 u88 88) u104 104),(R u65 Z127 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z4941 u22 22) u76 76) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2204,Z6130,Z2204,Z2204⟩,⟨(R u127 Z3154 127),(R Z6906 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z356,(R Z4206 u20 20),(R Z7725 u44 44),Z356⟩,⟨(R Z1364 u28 28),(R (R (R Z5193 u20 20) u22 22) u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2524 49),Z6292,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),(R Z7091 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4492,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1606,(R (R Z5392 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u113 Z2739 113),Z6546,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3519,(R (R Z7205 u82 82) u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4777 u20 20) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1967 102),(R Z5851 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2947 113),(R Z6708 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3733,(R Z7319 u88 88),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R Z7391 u44 44),(R u65 Z19 65)⟩,⟨(R u15 Z759 15),Z4811,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2019,(R Z6004 u104 104),Z2019,Z2019⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z6750 u82 82) u88 88),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4058 u22 22) u76 76) u86 86),(R (R Z7559 u44 44) u88 88),(R u1 Z201 1)⟩,⟨Z1174,(R (R Z5037 u76 76) u106 106),Z1174,Z1174⟩,⟨Z2312,(R (R Z6178 u82 82) u88 88),Z2312,Z2312⟩,⟨Z3209,Z6969,Z3209,Z3209⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4268 u22 22) u86 86),(R Z7763 u116 116),(R u1 Z408 1)⟩,⟨Z1464,(R (R Z5285 u20 20) u106 106),Z1464,Z1464⟩,⟨(R u49 Z2544 49),(R (R Z6376 u88 88) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3321,Z7127,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z647 79),(R Z4650 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1736 u36 36),Z5451,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2806,Z6597,Z2806,Z2806⟩,⟨Z3596,(R (R Z7243 u44 44) u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R Z7482 u44 44),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4880,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2095,Z6042,Z2095,Z2095⟩,⟨(R u127 Z3062 127),(R Z6804 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4118 u76 76),Z7604,(R (R Z271 u22 22) u38 38)⟩,⟨Z1247,(R (R Z5077 u22 22) u86 86),Z1247,Z1247⟩,⟨Z2354,(R Z6212 u82 82),Z2354,Z2354⟩,⟨Z3226,Z7036,Z3226,Z3226⟩⟩,⟨⟨Z455,(R (R Z4304 u22 22) u86 86),Z7814,Z455⟩,⟨Z1500,(R (R Z5319 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u49 Z2608 49),Z6416,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3397,(R (R Z7155 u104 104) u116 116),Z3397,Z3397⟩⟩,⟨⟨Z694,Z4708,Z694,Z694⟩,⟨(R u100 Z1848 100),(R Z5656 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2855,(R (R Z6634 u44 44) u104 104),Z2855,Z2855⟩,⟨Z3644,(R (R Z7267 u44 44) u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3883,(R (R Z7519 u88 88) u116 116),(R Z87 u82 82)⟩,⟨Z961,(R Z4913 u76 76),Z961,Z961⟩,⟨Z2144,Z6100,Z2144,Z2144⟩,⟨(R u92 Z3116 92),(R Z6884 u82 82),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u15 Z320 15),Z4172,Z7696,(R u15 Z320 15)⟩,⟨(R u26 Z1305 26),Z5145,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u48 Z2468 48),Z6252,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨(R u127 Z3254 127),Z7062,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4444 u106 106),(R (R Z7843 u44 44) u116 116),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5358 u22 22) u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2700,Z6500,Z2700,Z2700⟩,⟨Z3465,(R Z7177 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z714,Z4753,Z714,Z714⟩,⟨(R u102 Z1899 102),(R Z5820 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6676 u44 44),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,⟨Z3694,(R (R Z7286 u44 44) u82 82),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z141,Z4002,(R (R Z7539 u88 88) u104 104),Z141⟩,⟨Z1065,(R (R (R Z4947 u22 22) u76 76) u86 86),Z1065,Z1065⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6144 u104 104),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u127 Z3165 127),(R Z6915 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z366,(R (R Z4226 u20 20) u106 106),(R Z7734 u104 104),Z366⟩,⟨(R u92 Z1371 92),(R (R (R Z5200 u20 20) u22 22) u86 86),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u113 Z2528 113),Z6314,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7096,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R Z586 u28 28),Z4506,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R Z1631 u28 28),(R (R (R Z5398 u22 22) u86 86) u106 106),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨Z2750,(R Z6558 u116 116),Z2750,Z2750⟩,⟨Z3536,(R (R (R Z7210 u44 44) u82 82) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4786 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5922,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2956 113),Z6716,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3756,Z7352,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R (R Z7404 u88 88) u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),Z4838,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2027 u104 104),(R Z6018 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3023 63),(R Z6760 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4072 u76 76),(R Z7563 u88 88),(R u65 Z225 65)⟩,⟨(R Z1180 u88 88),(R Z5048 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2319 u47 47),(R Z6190 u82 82),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3213,Z6993,Z3213,Z3213⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4272 u22 22) u86 86),Z7768,(R u1 Z421 1)⟩,⟨Z1479,(R (R Z5292 u20 20) u106 106),Z1479,Z1479⟩,⟨(R u49 Z2548 49),(R Z6388 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3351,(R Z7132 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z658 79),(R Z4656 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,⟨(R u63 Z2815 63),(R Z6604 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3616,(R Z7247 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R (R Z7494 u88 88) u104 104),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4884 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2108,Z6060,Z2108,Z2108⟩,⟨Z3073,(R Z6832 u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4125 u22 22) u86 86),(R (R Z7615 u104 104) u116 116),(R u102 Z277 102)⟩,⟨Z1280,(R (R Z5083 u22 22) u86 86),Z1280,Z1280⟩,⟨(R u48 Z2361 48),(R Z6220 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3232 63),(R Z7043 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4312 u22 22) u86 86),(R (R Z7823 u44 44) u104 104),(R u26 Z469 26)⟩,⟨(R u26 Z1506 26),(R (R Z5325 u22 22) u86 86),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2634 113),(R Z6430 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3434,Z7159,Z3434,Z3434⟩⟩,⟨⟨Z702,(R Z4733 u76 76),Z702,Z702⟩,⟨(R (R u100 Z1866 100) u104 104),Z5705,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2866,(R (R Z6642 u104 104) u116 116),Z2866,Z2866⟩,⟨Z3651,(R (R Z7272 u82 82) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3911 u22 22) u86 86),(R Z7523 u88 88),(R u1 Z91 1)⟩,⟨Z967,(R (R (R (R Z4921 u20 20) u22 22) u76 76) u86 86),Z967,Z967⟩,⟨Z2154,Z6108,Z2154,Z2154⟩,⟨(R u63 Z3126 63),(R Z6894 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4189 u20 20) u22 22) u86 86),(R Z7714 u104 104),(R u79 Z335 79)⟩,⟨(R (R u26 Z1310 26) u28 28),Z5169,(R (R u26 Z1310 26) u28 28),(R (R u26 Z1310 26) u28 28)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6264,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u127 Z3258 127),(R Z7082 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4460,(R Z7852 u116 116),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5365 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2712 49),(R Z6516 u44 44),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3491,(R (R Z7188 u82 82) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z718,(R Z4761 u106 106),Z718,Z718⟩,⟨(R u102 Z1907 102),Z5835,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2912,(R Z6686 u44 44),Z2912,Z2912⟩,⟨Z3708,(R (R Z7291 u82 82) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4020,(R (R Z7546 u88 88) u104 104),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1074 u86 86),(R Z4955 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2224,(R Z6152 u44 44),Z2224,Z2224⟩,⟨Z3184,(R Z6927 u44 44),Z3184,Z3184⟩⟩,⟨⟨Z375,(R Z4236 u20 20),Z7747,Z375⟩,⟨Z1393,(R (R (R Z5205 u20 20) u22 22) u86 86),Z1393,Z1393⟩,⟨(R u113 Z2532 113),Z6336,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7102 u44 44),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4530,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1659,(R (R Z5403 u22 22) u86 86),Z1659,Z1659⟩,⟨(R (R Z2776 u22 22) u38 38),Z6568,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3546,(R (R Z7214 u82 82) u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1975 102),Z5960,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u26 Z2972 26),Z6727,(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3761,Z7360,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,Z7366,(R u1 Z4 1)⟩,⟨(R u79 Z751 79),(R (R Z4798 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1983,(R Z5974 u88 88),Z1983,Z1983⟩,⟨(R u26 Z2984 26),Z6735,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u100 Z180 100),Z4040,(R (R Z7551 u88 88) u104 104),(R u100 Z180 100)⟩,⟨Z1141,(R (R Z5005 u76 76) u106 106),Z1141,Z1141⟩,⟨Z2241,Z6164,Z2241,Z2241⟩,⟨Z3197,(R Z6948 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4254 u22 22) u86 86),(R Z7753 u104 104),(R Z400 u88 88)⟩,⟨(R u92 (R (R Z1441 u76 76) u90 90) 92),(R Z5219 u20 20),(R u92 (R (R Z1441 u76 76) u90 90) 92),(R u92 (R (R Z1441 u76 76) u90 90) 92)⟩,⟨(R u113 Z2537 113),(R Z6362 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3297 127),Z7119,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4630,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5411 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u102 Z2782 102),Z6580,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3570,(R (R Z7222 u44 44) u82 82),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,Z7443,(R u65 Z28 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4854,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2040,Z6028,Z2040,Z2040⟩,⟨(R u127 Z3045 127),(R Z6793 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4090 u76 76),(R Z7581 u104 104),(R u65 Z238 65)⟩,⟨Z1202,(R Z5060 u20 20),Z1202,Z1202⟩,⟨Z2344,(R Z6200 u82 82),Z2344,Z2344⟩,⟨Z3219,(R (R Z7017 u44 44) u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4290 u22 22) u86 86),Z7786,(R u65 Z440 65)⟩,⟨Z1491,(R Z5304 u20 20),Z1491,Z1491⟩,⟨(R u113 Z2573 113),(R Z6398 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3373,Z7139,Z3373,Z3373⟩⟩,⟨⟨Z686,(R Z4672 u106 106),Z686,Z686⟩,⟨(R u100 Z1796 100),(R Z5491 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2840 127),(R Z6618 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3632,(R (R Z7254 u82 82) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R Z7500 u88 88),(R u1 Z45 1)⟩,⟨Z943,Z4897,Z943,Z943⟩,⟨(R Z2131 u106 106),(R Z6074 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6865 u104 104),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u102 Z291 102),Z4140,(R Z7627 u116 116),(R u102 Z291 102)⟩,⟨Z1287,Z5099,Z1287,Z1287⟩,⟨(R u102 Z2383 102),(R Z6230 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7049 u82 82),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4352,(R (R Z7830 u104 104) u116 116),(R u26 Z475 26)⟩,⟨Z1516,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1516,Z1516⟩,⟨Z2658,(R Z6440 u116 116),Z2658,Z2658⟩,⟨Z3454,(R Z7166 u44 44),Z3454,Z3454⟩⟩,⟨⟨Z707,(R Z4743 u76 76),Z707,Z707⟩,⟨Z1885,(R Z5735 u106 106),Z1885,Z1885⟩,⟨Z2877,(R Z6652 u104 104),Z2877,Z2877⟩,⟨Z3680,(R (R Z7277 u82 82) u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3980,(R (R Z7528 u88 88) u116 116),(R u65 Z117 65)⟩,⟨Z1038,(R (R (R Z4937 u22 22) u76 76) u86 86),Z1038,Z1038⟩,⟨(R Z2162 u44 44),Z6120,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3151 127),Z6900,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4196 u20 20),Z7722,(R u79 Z346 79)⟩,⟨Z1356,Z5184,Z1356,Z1356⟩,⟨(R u49 Z2514 49),(R Z6284 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4482,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5371 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2732 113),Z6540,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3501,(R Z7198 u82 82),Z3501,Z3501⟩⟩,⟨⟨Z723,(R Z4769 u20 20),Z723,Z723⟩,⟨(R u102 Z1958 102),(R Z5845 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2940 113),(R Z6702 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3719,(R Z7314 u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3793,Z7387,(R u1 Z9 1)⟩,⟨(R u79 Z755 79),(R Z4806 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2003 u47 47),Z5998,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z3012 u106 106),(R Z6745 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z194,(R Z4052 u76 76),(R Z7556 u88 88),Z194⟩,⟨Z1167,(R Z5031 u76 76),Z1167,Z1167⟩,⟨Z2300,(R Z6172 u82 82),Z2300,Z2300⟩,⟨Z3201,(R Z6955 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4263 u22 22) u86 86),Z7758,(R (R Z404 u88 88) u104 104)⟩,⟨(R u92 (R (R Z1446 u76 76) u90 90) 92),(R Z5255 u20 20),(R u92 (R (R Z1446 u76 76) u90 90) 92),(R u92 (R (R Z1446 u76 76) u90 90) 92)⟩,⟨Z2541,(R Z6370 u88 88),Z2541,Z2541⟩,⟨Z3318,Z7124,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z634 15),Z4642,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1712,Z5432,Z1712,Z1712⟩,⟨(R u102 Z2793 102),(R Z6592 u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3579,(R Z7226 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3842,Z7451,(R u65 Z32 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4876 u106 106),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2084,(R Z6036 u82 82),Z2084,Z2084⟩,⟨(R u127 Z3056 127),(R Z6800 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z258,(R Z4110 u76 76),Z7587,Z258⟩,⟨(R (R Z1208 u20 20) u22 22),(R (R Z5073 u22 22) u86 86),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R u48 Z2349 48),(R (R Z6206 u82 82) u104 104),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3223,(R (R Z7028 u44 44) u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4301 u22 22) u86 86),Z7804,(R u65 Z449 65)⟩,⟨Z1496,(R (R Z5314 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u49 Z2596 49),Z6410,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3392,(R Z7152 u104 104),Z3392,Z3392⟩⟩,⟨⟨Z691,Z4692,Z691,Z691⟩,⟨(R u100 Z1800 100),(R Z5601 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2849 127),Z6628,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3639,(R Z7261 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R (R Z7515 u88 88) u104 104),(R u65 Z66 65)⟩,⟨Z951,(R (R (R Z4905 u22 22) u76 76) u86 86),Z951,Z951⟩,⟨Z2141,Z6088,Z2141,Z2141⟩,⟨Z3109,Z6873,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z309 15),(R Z4164 u106 106),Z7632,(R u15 Z309 15)⟩,⟨(R u26 Z1296 26),Z5140,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6242,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7054 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4426,(R Z7837 u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨Z1536,(R (R Z5351 u22 22) u86 86),Z1536,Z1536⟩,⟨(R (R Z2671 u20 20) u36 36),Z6448,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3462,Z7172,Z3462,Z3462⟩⟩,⟨⟨Z711,(R Z4750 u76 76),Z711,Z711⟩,⟨(R Z1893 u38 38),Z5750,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2884,Z6668,Z2884,Z2884⟩,⟨Z3688,(R (R Z7283 u44 44) u82 82),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3992,(R (R Z7534 u44 44) u88 88),(R u65 Z128 65)⟩,⟨(R Z1048 u22 22),(R (R (R Z4944 u22 22) u76 76) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6132,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u127 Z3162 127),(R (R Z6910 u82 82) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z359,(R Z4210 u20 20),(R Z7726 u44 44),Z359⟩,⟨(R Z1366 u28 28),(R (R (R Z5195 u20 20) u22 22) u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2525 113),(R Z6296 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7092 u88 88) u116 116),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4496,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1627 u28 28),(R (R Z5394 u22 22) u86 86),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u113 Z2743 113),Z6548,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3521,(R (R Z7206 u82 82) u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z732 15),(R Z4781 u20 20),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1968 102),Z5867,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2952 113),Z6712,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3735,Z7321,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R Z7398 u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z760 15),Z4812,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2022,Z6008,Z2022,Z2022⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6751 u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z4060 u22 22) u76 76) u86 86),(R (R Z7560 u44 44) u88 88),(R u1 Z211 1)⟩,⟨(R Z1176 u88 88),(R (R Z5039 u76 76) u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2315,(R (R Z6180 u82 82) u88 88),Z2315,Z2315⟩,⟨Z3210,Z6970,Z3210,Z3210⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4269 u22 22) u86 86),Z7765,(R u1 Z411 1)⟩,⟨Z1465,(R Z5289 u20 20),Z1465,Z1465⟩,⟨(R u49 Z2545 49),(R Z6380 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,Z7128,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z648 79),(R Z4652 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1737 u38 38),Z5456,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z2808 63),Z6598,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3613,(R Z7244 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,Z7485,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4881,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2102,Z6044,Z2102,Z2102⟩,⟨(R u127 Z3063 127),(R Z6805 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4120 u76 76),Z7610,(R (R Z272 u22 22) u38 38)⟩,⟨Z1273,(R (R Z5080 u22 22) u86 86),Z1273,Z1273⟩,⟨Z2355,(R (R Z6214 u44 44) u82 82),Z2355,Z2355⟩,⟨Z3227,(R (R Z7039 u82 82) u88 88),Z3227,Z3227⟩⟩,⟨⟨Z459,(R (R Z4306 u22 22) u86 86),Z7817,Z459⟩,⟨(R u26 Z1501 26),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2610 49),Z6418,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,(R Z7156 u104 104),Z3399,Z3399⟩⟩,⟨⟨Z695,Z4722,Z695,Z695⟩,⟨(R u100 Z1853 100),Z5660,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2859,(R (R Z6636 u44 44) u104 104),Z2859,Z2859⟩,⟨Z3645,(R Z7268 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z3884,(R Z7520 u88 88),Z88⟩,⟨Z964,(R (R Z4914 u76 76) u106 106),Z964,Z964⟩,⟨Z2145,(R Z6102 u82 82),Z2145,Z2145⟩,⟨(R Z3118 u116 116),(R Z6887 u88 88),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z328 79),Z4178,(R Z7700 u44 44),(R u79 Z328 79)⟩,⟨(R u26 Z1306 26),Z5147,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u48 Z2469 48),Z6256,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R u127 Z3255 127),Z7067,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4448,(R Z7845 u44 44),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1549 u90 90),(R (R Z5360 u22 22) u86 86),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2705 49),Z6504,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3467,(R (R Z7181 u82 82) u104 104),Z3467,Z3467⟩⟩,⟨⟨Z715,Z4755,Z715,Z715⟩,⟨(R u102 Z1900 102),(R Z5822 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6680 u44 44) u116 116),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3697,(R (R Z7287 u82 82) u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z152,Z4004,(R (R Z7541 u44 44) u88 88),Z152⟩,⟨(R Z1070 u86 86),(R (R (R Z4949 u22 22) u76 76) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2217,Z6146,Z2217,Z2217⟩,⟨(R u127 Z3166 127),(R Z6916 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z368,(R (R Z4228 u20 20) u106 106),Z7737,Z368⟩,⟨(R u92 Z1375 92),(R (R (R (R Z5201 u20 20) u22 22) u86 86) u106 106),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u113 Z2529 113),(R Z6322 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),Z7097,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4512,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u92 Z1644 92),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2753,(R Z6560 u116 116),Z2753,Z2753⟩,⟨Z3542,(R (R Z7211 u82 82) u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4787 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5926 u104 104),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2958 113),Z6718,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3758,(R Z7355 u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,(R (R Z7406 u44 44) u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z764 15),Z4846,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2028 u104 104),(R Z6020 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3024 63),(R Z6763 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4074 u76 76),(R (R Z7564 u88 88) u116 116),(R u65 Z226 65)⟩,⟨Z1181,(R Z5050 u76 76),Z1181,Z1181⟩,⟨Z2326,(R Z6192 u82 82),Z2326,Z2326⟩,⟨Z3214,(R Z6994 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4282 u22 22) u86 86),Z7775,(R u1 Z424 1)⟩,⟨Z1480,(R (R Z5295 u20 20) u106 106),Z1480,Z1480⟩,⟨(R u49 Z2549 49),(R (R Z6390 u88 88) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,Z7133,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z659 79),(R Z4662 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1782,Z5461,Z1782,Z1782⟩,⟨(R u63 Z2821 63),Z6608,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3617,(R (R Z7250 u82 82) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R (R Z7496 u44 44) u88 88),(R u1 Z41 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4886 u106 106),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2121,Z6064,Z2121,Z2121⟩,⟨Z3082,(R Z6841 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4126 u22 22) u86 86),(R Z7616 u104 104),(R u102 Z282 102)⟩,⟨(R Z1282 u90 90),(R (R Z5085 u22 22) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u48 Z2364 48),(R (R Z6222 u82 82) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3233 63),(R Z7044 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4320,(R (R (R Z7824 u44 44) u104 104) u116 116),(R u26 Z471 26)⟩,⟨(R u26 Z1507 26),(R (R Z5326 u22 22) u86 86),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2635 113),(R Z6432 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3437,Z7162,Z3437,Z3437⟩⟩,⟨⟨Z703,(R (R Z4734 u20 20) u76 76),Z703,Z703⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z5725 u106 106),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2871,(R (R Z6644 u104 104) u116 116),Z2871,Z2871⟩,⟨Z3661,(R (R (R Z7273 u44 44) u82 82) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3950,(R (R Z7524 u88 88) u104 104),(R u1 Z92 1)⟩,⟨Z969,(R (R (R Z4930 u20 20) u76 76) u106 106),Z969,Z969⟩,⟨Z2155,Z6110,Z2155,Z2155⟩,⟨(R u63 Z3127 63),(R Z6896 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4190 u20 20) u22 22) u86 86),(R (R Z7715 u104 104) u116 116),(R u79 Z340 79)⟩,⟨(R (R u26 Z1311 26) u28 28),(R Z5173 u106 106),(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6272,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u127 Z3259 127),(R Z7084 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4462,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2717 49),(R Z6524 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3495,(R Z7189 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z719,Z4763,Z719,Z719⟩,⟨Z1923,Z5836,Z1923,Z1923⟩,⟨(R u49 Z2920 49),(R Z6688 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3710,(R Z7292 u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z173,(R Z4024 u106 106),(R (R (R Z7547 u44 44) u88 88) u104 104),Z173⟩,⟨Z1075,(R Z4958 u76 76),Z1075,Z1075⟩,⟨Z2236,Z6154,Z2236,Z2236⟩,⟨Z3189,Z6936,Z3189,Z3189⟩⟩,⟨⟨Z377,(R Z4242 u20 20),(R (R Z7749 u44 44) u104 104),Z377⟩,⟨(R u92 Z1425 92),(R (R (R Z5206 u20 20) u22 22) u86 86),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u113 Z2533 113),(R Z6338 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3291 127),(R Z7104 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4542,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5405 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6570,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3547,(R Z7216 u82 82),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4793 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5962 u82 82),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2977,Z6729,Z2977,Z2977⟩,⟨Z3762,Z7361,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3769,(R (R Z7378 u44 44) u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z752 79),Z4800,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1984,(R Z5976 u88 88),Z1984,Z1984⟩,⟨Z2986,Z6737,Z2986,Z2986⟩⟩,⟨⟨(R u100 Z183 100),Z4042,(R (R Z7552 u44 44) u88 88),(R u100 Z183 100)⟩,⟨Z1142,(R Z5009 u76 76),Z1142,Z1142⟩,⟨(R u100 Z2276 100),Z6166,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3198,(R Z6949 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4256 u22 22) u86 86),(R Z7754 u44 44),(R Z401 u104 104)⟩,⟨(R u92 (R (R Z1443 u76 76) u90 90) 92),(R Z5241 u20 20),(R u92 (R (R Z1443 u76 76) u90 90) 92),(R u92 (R (R Z1443 u76 76) u90 90) 92)⟩,⟨(R u113 Z2538 113),(R Z6364 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3299 127),Z7120,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4632,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5415 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2787 102),(R Z6584 u44 44),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3572,(R Z7223 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,Z7445,(R u65 Z29 65)⟩,⟨(R u79 Z786 79),Z4856,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u48 Z2050 48),Z6030,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z3049 127),(R Z6795 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4091 u76 76),(R Z7583 u44 44),(R u65 Z239 65)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5066 u20 20) u106 106),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2345,(R Z6202 u82 82),Z2345,Z2345⟩,⟨Z3220,(R Z7018 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4292 u22 22) u86 86),(R (R Z7788 u44 44) u116 116),(R u65 Z441 65)⟩,⟨Z1493,(R Z5310 u20 20),Z1493,Z1493⟩,⟨(R u113 Z2575 113),(R Z6400 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3375,Z7144,Z3375,Z3375⟩⟩,⟨⟨Z688,Z4682,Z688,Z688⟩,⟨(R u100 Z1797 100),Z5496,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2841 127),(R Z6620 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3633,(R Z7255 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R Z7512 u88 88),(R u65 Z62 65)⟩,⟨Z948,Z4901,Z948,Z948⟩,⟨(R Z2133 u106 106),Z6080,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3100,(R (R Z6866 u104 104) u116 116),Z3100,Z3100⟩⟩,⟨⟨(R Z294 u86 86),Z4158,Z7629,(R Z294 u86 86)⟩,⟨(R u26 Z1293 26),(R Z5120 u106 106),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2384,(R Z6232 u82 82),Z2384,Z2384⟩,⟨(R u127 Z3248 127),(R (R Z7050 u82 82) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u26 Z476 26),Z4360,(R Z7832 u104 104),(R u26 Z476 26)⟩,⟨(R u26 Z1519 26),(R (R Z5346 u22 22) u86 86),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2668 u36 36),Z6442,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3456,Z7169,Z3456,Z3456⟩⟩,⟨⟨Z708,(R (R Z4744 u76 76) u106 106),Z708,Z708⟩,⟨Z1886,(R Z5737 u106 106),Z1886,Z1886⟩,⟨Z2878,(R Z6656 u44 44),Z2878,Z2878⟩,⟨Z3683,(R (R Z7278 u44 44) u82 82),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3982 u20 20),(R Z7529 u88 88),(R u65 Z118 65)⟩,⟨Z1039,(R (R (R Z4939 u22 22) u76 76) u86 86),Z1039,Z1039⟩,⟨Z2189,Z6126,Z2189,Z2189⟩,⟨(R u127 Z3152 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z349,(R Z4202 u20 20),(R Z7723 u44 44),Z349⟩,⟨(R Z1362 u28 28),Z5186,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u49 Z2515 49),Z6288,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,(R Z7089 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z550 79),Z4484,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5372 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2733 113),(R Z6542 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3505,(R (R Z7202 u82 82) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z727 15),(R Z4773 u20 20),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1959 102),(R Z5846 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2943 113),(R Z6704 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3722,(R (R Z7315 u44 44) u88 88),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3794,(R (R Z7389 u44 44) u116 116),(R u1 Z12 1)⟩,⟨(R u79 Z757 79),Z4807,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2015,Z6000,Z2015,Z2015⟩,⟨(R Z3013 u90 90),Z6746,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4054 u20 20) u76 76),(R (R Z7557 u44 44) u88 88),(R u1 Z199 1)⟩,⟨Z1168,(R Z5033 u76 76),Z1168,Z1168⟩,⟨Z2301,(R Z6174 u82 82),Z2301,Z2301⟩,⟨Z3203,(R Z6957 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4264 u22 22) u86 86),(R (R Z7760 u44 44) u116 116),(R (R Z405 u88 88) u104 104)⟩,⟨Z1447,(R (R Z5261 u20 20) u106 106),Z1447,Z1447⟩,⟨(R u49 Z2542 49),(R Z6372 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3319,(R Z7125 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z645 79),Z4646,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5440,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u102 Z2796 102),Z6594,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3589,(R Z7238 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3847,(R (R Z7469 u44 44) u104 104),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4877,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2086,Z6038,Z2086,Z2086⟩,⟨(R u127 Z3057 127),(R (R Z6801 u44 44) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4112 u76 76),Z7596,(R Z269 u38 38)⟩,⟨Z1235,(R (R Z5075 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u48 Z2351 48),(R (R Z6208 u82 82) u104 104),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3224,(R Z7030 u44 44),Z3224,Z3224⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4302 u22 22) u86 86),Z7807,(R u65 Z450 65)⟩,⟨Z1497,(R (R Z5315 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u49 Z2597 49),Z6412,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3394,(R (R Z7153 u44 44) u104 104),Z3394,Z3394⟩⟩,⟨⟨Z692,Z4698,Z692,Z692⟩,⟨Z1817,Z5605,Z1817,Z1817⟩,⟨(R u127 Z2850 127),(R Z6630 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3641,(R Z7264 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R (R Z7517 u44 44) u88 88),(R u65 Z68 65)⟩,⟨Z952,(R Z4906 u76 76),Z952,Z952⟩,⟨Z2142,(R Z6090 u116 116),Z2142,Z2142⟩,⟨(R u92 Z3110 92),Z6880,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u15 Z315 15),Z4168,(R Z7692 u44 44),(R u15 Z315 15)⟩,⟨(R u26 Z1297 26),(R Z5141 u106 106),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6244,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),Z7057,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4438,Z7839,(R (R Z507 u76 76) u106 106)⟩,⟨Z1542,(R (R Z5352 u22 22) u86 86),Z1542,Z1542⟩,⟨(R (R Z2672 u20 20) u36 36),Z6494,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3463,(R (R Z7174 u82 82) u88 88),Z3463,Z3463⟩⟩,⟨⟨Z712,(R Z4751 u20 20),Z712,Z712⟩,⟨(R Z1894 u38 38),Z5751,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6670,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3690,(R (R (R Z7284 u44 44) u82 82) u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3998,(R Z7535 u88 88),(R u65 Z129 65)⟩,⟨Z1063,(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),Z1063,Z1063⟩,⟨(R (R Z2211 u44 44) u47 47),Z6136,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u127 Z3163 127),(R (R Z6912 u44 44) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z364,(R Z4222 u20 20),Z7729,Z364⟩,⟨(R u92 Z1369 92),(R (R (R Z5196 u20 20) u22 22) u86 86),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u113 Z2526 113),Z6298,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),(R Z7093 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4502,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1629 u28 28),(R (R Z5395 u22 22) u86 86),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2744 113),(R Z6552 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3524,(R (R Z7207 u82 82) u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z735 15),(R Z4783 u20 20),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1969 102),Z5882,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2953 113),Z6713,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3739,(R Z7325 u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R Z7400 u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z761 15),Z4827,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2024 u104 104),(R Z6012 u44 44),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6753 u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4064 u76 76),(R (R Z7561 u88 88) u116 116),(R u1 Z213 1)⟩,⟨(R Z1177 u88 88),(R (R Z5041 u76 76) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2317 u47 47),(R Z6182 u82 82),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3211,(R Z6985 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4270 u22 22) u86 86),(R Z7766 u116 116),(R u1 Z414 1)⟩,⟨Z1470,(R Z5290 u20 20),Z1470,Z1470⟩,⟨(R u49 Z2546 49),(R (R Z6382 u44 44) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R Z7130 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z656 79),(R Z4653 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5457 u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u63 Z2811 63),Z6600,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3614,(R (R Z7245 u82 82) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R Z7490 u88 88),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4882,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2104,(R Z6046 u88 88),Z2104,Z2104⟩,⟨Z3068,Z6814,Z3068,Z3068⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4122 u20 20),Z7611,(R (R Z273 u22 22) u38 38)⟩,⟨Z1274,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1274,Z1274⟩,⟨Z2358,(R (R Z6216 u44 44) u82 82),Z2358,Z2358⟩,⟨Z3228,(R Z7040 u82 82),Z3228,Z3228⟩⟩,⟨⟨Z463,(R (R Z4308 u22 22) u86 86),(R Z7819 u104 104),Z463⟩,⟨Z1503,(R (R Z5321 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2632 113),(R Z6422 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,(R Z7157 u104 104),Z3420,Z3420⟩⟩,⟨⟨Z696,Z4724,Z696,Z696⟩,⟨(R u100 Z1859 100),Z5662,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2863,(R Z6638 u104 104),Z2863,Z2863⟩,⟨Z3647,(R (R Z7269 u82 82) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R Z7521 u88 88),(R u1 Z89 1)⟩,⟨Z965,(R Z4918 u76 76),Z965,Z965⟩,⟨Z2146,(R Z6104 u82 82),Z2146,Z2146⟩,⟨Z3124,Z6890,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z331 79),Z4182,(R Z7707 u44 44),(R u79 Z331 79)⟩,⟨(R u26 Z1307 26),(R Z5165 u106 106),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),Z6260,(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,⟨(R u127 Z3256 127),(R Z7068 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4452,(R (R Z7846 u44 44) u116 116),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5361 u22 22) u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2706 49),Z6512,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3488,(R (R Z7183 u44 44) u82 82),Z3488,Z3488⟩⟩,⟨⟨Z716,Z4757,Z716,Z716⟩,⟨(R u102 Z1901 102),Z5829,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6682 u44 44),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,⟨Z3701,(R Z7289 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4006,(R Z7542 u88 88),(R Z163 u36 36)⟩,⟨(R Z1071 u86 86),(R (R (R Z4950 u22 22) u76 76) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2218,Z6148,Z2218,Z2218⟩,⟨Z3175,Z6922,Z3175,Z3175⟩⟩,⟨⟨Z369,(R Z4230 u20 20),Z7740,Z369⟩,⟨(R u92 Z1376 92),(R (R (R Z5202 u20 20) u22 22) u86 86),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u113 Z2530 113),(R Z6330 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7098,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4522,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u92 Z1645 92),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R Z2774 u38 38),Z6564,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3543,(R (R (R Z7212 u82 82) u88 88) u116 116),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4788 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5942 u116 116),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2961,Z6720,Z2961,Z2961⟩,⟨Z3759,Z7356,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R Z7410 u88 88),(R u65 Z25 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4851,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2029,Z6022,Z2029,Z2029⟩,⟨(R u63 Z3025 63),Z6777,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4076 u76 76),(R (R Z7565 u88 88) u116 116),(R u65 Z227 65)⟩,⟨Z1190,(R Z5054 u76 76),Z1190,Z1190⟩,⟨Z2329,(R Z6194 u82 82),Z2329,Z2329⟩,⟨Z3216,(R Z6996 u44 44),Z3216,Z3216⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4284 u22 22) u86 86),(R (R Z7777 u44 44) u104 104),(R u1 Z426 1)⟩,⟨Z1481,(R (R Z5296 u20 20) u106 106),Z1481,Z1481⟩,⟨(R u49 Z2550 49),(R (R Z6392 u88 88) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3357,Z7135,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z660 79),(R Z4664 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1783,Z5462,Z1783,Z1783⟩,⟨(R u63 Z2826 63),(R Z6610 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3618,(R Z7251 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R Z7497 u88 88),(R u1 Z42 1)⟩,⟨Z917,(R Z4888 u106 106),Z917,Z917⟩,⟨Z2122,Z6066,Z2122,Z2122⟩,⟨(R (R Z3094 u28 28) u44 44),Z6842,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z284,(R (R Z4127 u22 22) u86 86),(R Z7617 u104 104),Z284⟩,⟨(R Z1283 u90 90),(R (R Z5086 u22 22) u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2367,(R (R Z6224 u82 82) u116 116),Z2367,Z2367⟩,⟨(R u63 Z3237 63),(R (R Z7046 u82 82) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z472,Z4340,(R (R Z7825 u44 44) u104 104),Z472⟩,⟨Z1510,(R (R Z5340 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u113 Z2636 113),Z6434,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3439,(R Z7163 u44 44),Z3439,Z3439⟩⟩,⟨⟨Z704,(R (R (R Z4735 u22 22) u76 76) u86 86),Z704,Z704⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5729,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2872,(R Z6646 u104 104),Z2872,Z2872⟩,⟨Z3663,(R (R Z7274 u82 82) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3974 u76 76),(R Z7525 u88 88),(R u1 Z104 1)⟩,⟨(R u92 Z1004 92),(R (R Z4934 u20 20) u76 76),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2156,Z6112,Z2156,Z2156⟩,⟨(R u63 Z3128 63),Z6897,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4191 u20 20) u22 22) u86 86),(R Z7716 u104 104),(R u79 Z341 79)⟩,⟨(R (R u26 Z1314 26) u28 28),(R Z5175 u106 106),(R (R u26 Z1314 26) u28 28),(R (R u26 Z1314 26) u28 28)⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),(R Z6276 u44 44),(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,⟨(R u127 Z3260 127),(R Z7085 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4464,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5367 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),Z6532,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3496,(R Z7191 u82 82),Z3496,Z3496⟩⟩,⟨⟨Z720,Z4765,Z720,Z720⟩,⟨(R u102 Z1955 102),(R Z5838 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2921 49),(R Z6692 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3713,(R Z7309 u88 88),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4028,(R (R Z7548 u88 88) u104 104),(R u100 Z174 100)⟩,⟨Z1129,(R Z4963 u76 76),Z1129,Z1129⟩,⟨Z2237,Z6156,Z2237,Z2237⟩,⟨Z3194,(R Z6943 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z378,(R Z4244 u20 20),(R Z7750 u104 104),Z378⟩,⟨(R u92 Z1427 92),(R (R (R Z5207 u20 20) u22 22) u86 86),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u113 Z2534 113),(R Z6340 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),Z7105,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z618,Z4546,Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5406 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6572,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3550,(R Z7217 u82 82),Z3550,Z3550⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4794 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1977,(R Z5964 u82 82),Z1977,Z1977⟩,⟨(R u26 Z2978 26),Z6730,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3763,(R Z7363 u104 104),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3773,(R Z7379 u104 104),(R u1 Z7 1)⟩,⟨(R u79 Z753 79),Z4801,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2001 u47 47),Z5994,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2992,Z6738,Z2992,Z2992⟩⟩,⟨⟨(R u100 Z186 100),Z4048,(R Z7553 u88 88),(R u100 Z186 100)⟩,⟨Z1153,(R (R Z5029 u76 76) u106 106),Z1153,Z1153⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6168,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3199,(R (R Z6952 u88 88) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4261 u22 22) u86 86),Z7755,(R (R Z402 u88 88) u104 104)⟩,⟨(R u92 (R (R Z1444 u76 76) u90 90) 92),(R Z5244 u20 20),(R u92 (R (R Z1444 u76 76) u90 90) 92),(R u92 (R (R Z1444 u76 76) u90 90) 92)⟩,⟨(R u113 Z2539 113),(R Z6366 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R Z3316 u112 112),(R Z7121 u104 104),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z630 15),Z4638,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5416 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2790,Z6588,Z2790,Z2790⟩,⟨Z3575,(R (R Z7224 u82 82) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3831,(R Z7446 u104 104),(R u65 Z30 65)⟩,⟨(R u79 Z787 79),Z4857,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6032,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3050 127),(R Z6796 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z244,(R Z4092 u76 76),Z7584,Z244⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z5070 u20 20),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2347,(R Z6204 u82 82),Z2347,Z2347⟩,⟨Z3221,(R Z7021 u104 104),Z3221,Z3221⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4294 u22 22) u86 86),Z7793,(R u65 Z446 65)⟩,⟨Z1494,(R Z5311 u20 20),Z1494,Z1494⟩,⟨(R (R Z2593 u82 82) u116 116),Z6406,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3378,Z7146,Z3378,Z3378⟩⟩,⟨⟨Z689,Z4684,Z689,Z689⟩,⟨(R u100 Z1798 100),Z5506,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2846 127),Z6624,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3635,(R Z7256 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R Z7513 u88 88),(R u65 Z63 65)⟩,⟨Z949,Z4902,Z949,Z949⟩,⟨(R Z2134 u106 106),(R Z6082 u44 44),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u92 Z3101 92),(R Z6867 u104 104),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z300,Z4160,(R Z7630 u116 116),Z300⟩,⟨(R u26 Z1294 26),Z5127,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u102 Z2394 102),Z6234,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3249 127),(R Z7051 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4368,(R Z7833 u44 44),(R u26 Z478 26)⟩,⟨Z1529,(R (R Z5349 u22 22) u86 86),Z1529,Z1529⟩,⟨(R Z2669 u20 20),Z6444,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3458,(R Z7170 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z709,(R Z4746 u76 76),Z709,Z709⟩,⟨Z1887,Z5740,Z1887,Z1887⟩,⟨Z2880,Z6660,Z2880,Z2880⟩,⟨Z3684,(R Z7279 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3986 u22 22) u86 86),(R Z7530 u88 88),(R u65 Z126 65)⟩,⟨(R Z1045 u22 22),(R (R (R Z4940 u22 22) u76 76) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2203,Z6128,Z2203,Z2203⟩,⟨(R u127 Z3153 127),(R Z6904 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z353,(R Z4204 u20 20),(R (R Z7724 u44 44) u116 116),Z353⟩,⟨(R Z1363 u28 28),Z5191,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u49 Z2520 49),Z6290,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3265 63),(R (R Z7090 u44 44) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4488 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2738 113),(R Z6544 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3517,(R (R Z7204 u82 82) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z728 15),(R Z4776 u20 20),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1960 102),(R Z5850 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2946 113),(R Z6706 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3724,(R Z7316 u88 88),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3795,(R Z7390 u44 44),(R u1 Z18 1)⟩,⟨Z758,Z4810,Z758,Z758⟩,⟨Z2016,(R Z6002 u104 104),Z2016,Z2016⟩,⟨(R (R Z3014 u90 90) u106 106),Z6747,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4056 u20 20) u76 76),(R (R (R Z7558 u44 44) u88 88) u116 116),(R u1 Z200 1)⟩,⟨Z1171,(R Z5035 u76 76),Z1171,Z1171⟩,⟨Z2302,(R Z6176 u82 82),Z2302,Z2302⟩,⟨Z3208,(R Z6958 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z406,(R (R Z4266 u22 22) u86 86),(R Z7762 u44 44),Z406⟩,⟨Z1452,(R Z5265 u20 20),Z1452,Z1452⟩,⟨(R u49 Z2543 49),(R (R Z6374 u88 88) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,Z7126,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z646 79),Z4648,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5443,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2801 u86 86),Z6596,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3593,(R (R Z7241 u82 82) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3854,(R Z7470 u104 104),Z35⟩,⟨(R u49 (R u1 Z827 1) 49),Z4878,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2089,Z6040,Z2089,Z2089⟩,⟨(R u127 Z3061 127),(R Z6802 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4114 u76 76),Z7601,(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1236 26),(R (R Z5076 u22 22) u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u48 Z2352 48),(R Z6210 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3225,(R Z7034 u116 116),Z3225,Z3225⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4303 u22 22) u86 86),(R Z7811 u44 44),(R u65 Z452 65)⟩,⟨Z1499,(R (R Z5316 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u49 Z2598 49),Z6414,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3395,(R Z7154 u104 104),Z3395,Z3395⟩⟩,⟨⟨Z693,Z4700,Z693,Z693⟩,⟨(R u100 Z1846 100),Z5650,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u127 Z2852 127),(R Z6632 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3642,(R (R Z7265 u82 82) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R Z7518 u88 88),(R u65 Z70 65)⟩,⟨Z960,(R Z4910 u76 76),Z960,Z960⟩,⟨Z2143,(R Z6092 u116 116),Z2143,Z2143⟩,⟨(R u92 Z3113 92),(R Z6881 u116 116),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u15 Z318 15),Z4170,Z7693,(R u15 Z318 15)⟩,⟨(R u26 Z1298 26),Z5143,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6250,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),Z7058,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4440,(R Z7841 u116 116),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R (R Z5356 u22 22) u86 86) u106 106),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6496,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3464,(R Z7175 u82 82),Z3464,Z3464⟩⟩,⟨⟨Z713,(R (R Z4752 u22 22) u86 86),Z713,Z713⟩,⟨(R Z1896 u38 38),(R Z5818 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6672,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3691,(R (R Z7285 u44 44) u82 82),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4000,(R Z7538 u88 88),(R u65 Z130 65)⟩,⟨Z1064,(R (R (R Z4946 u22 22) u76 76) u86 86),Z1064,Z1064⟩,⟨(R (R Z2212 u44 44) u47 47),Z6140,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u127 Z3164 127),(R Z6913 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z365,(R Z4224 u20 20),(R Z7730 u116 116),Z365⟩,⟨(R u92 Z1370 92),(R (R (R Z5197 u20 20) u22 22) u86 86),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u113 Z2527 113),Z6310,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),(R Z7094 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4504,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1630,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1630,Z1630⟩,⟨(R u113 Z2745 113),Z6556,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3525,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z4784 u22 22) u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u102 Z1970 102),(R Z5886 u82 82),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2955 113),(R Z6714 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3746,(R Z7348 u44 44),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,(R Z7401 u88 88),(R u65 Z22 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4835,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z2025 u104 104),Z6016,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3018,(R (R Z6757 u82 82) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z221 65),(R Z4070 u76 76),(R Z7562 u88 88),(R u65 Z221 65)⟩,⟨(R Z1179 u88 88),(R Z5044 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2318 u47 47),(R Z6184 u82 82),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3212,(R Z6987 u44 44),Z3212,Z3212⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4271 u22 22) u86 86),(R Z7767 u116 116),(R u1 Z415 1)⟩,⟨Z1478,(R Z5291 u20 20),Z1478,Z1478⟩,⟨(R u49 Z2547 49),(R Z6386 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,Z7131,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z657 79),(R Z4654 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5458,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u63 Z2814 63),(R Z6602 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3615,(R Z7246 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R Z7491 u88 88),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4883 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2107,Z6050,Z2107,Z2107⟩,⟨Z3071,Z6817,Z3071,Z3071⟩⟩,⟨⟨Z275,(R Z4124 u20 20),(R (R Z7613 u44 44) u104 104),Z275⟩,⟨Z1277,(R (R Z5082 u22 22) u86 86),Z1277,Z1277⟩,⟨(R u48 Z2360 48),(R Z6218 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3229,(R Z7042 u82 82),Z3229,Z3229⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4310 u22 22) u86 86),(R Z7822 u104 104),(R u26 Z465 26)⟩,⟨Z1504,(R (R Z5324 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u113 Z2633 113),Z6426,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3432,(R Z7158 u44 44),Z3432,Z3432⟩⟩,⟨⟨Z697,Z4732,Z697,Z697⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5684,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2865,(R Z6640 u104 104),Z2865,Z2865⟩,⟨Z3649,(R Z7270 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,(R Z7522 u88 88),(R u1 Z90 1)⟩,⟨Z966,(R Z4919 u76 76),Z966,Z966⟩,⟨Z2153,Z6106,Z2153,Z2153⟩,⟨(R u63 Z3125 63),Z6891,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4188,(R (R Z7713 u44 44) u104 104),(R u79 Z334 79)⟩,⟨(R u26 Z1308 26),Z5167,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),Z6262,(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,⟨(R u127 Z3257 127),Z7071,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z512,Z4458,(R Z7850 u116 116),Z512⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5362 u22 22) u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2707 49),(R Z6514 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3489,(R Z7186 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z717,Z4760,Z717,Z717⟩,⟨(R u102 Z1906 102),Z5831,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6684 u44 44),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,⟨Z3703,(R (R Z7290 u82 82) u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4018,(R Z7545 u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1072 u86 86),(R (R (R Z4951 u22 22) u76 76) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2223,(R Z6150 u44 44),Z2223,Z2223⟩,⟨Z3177,(R Z6925 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z372,(R Z4232 u20 20),Z7744,Z372⟩,⟨Z1382,(R (R (R Z5203 u20 20) u22 22) u86 86),Z1382,Z1382⟩,⟨(R u113 Z2531 113),Z6334,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),(R Z7100 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4526 u106 106),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R Z1656 u88 88),(R (R (R Z5402 u22 22) u86 86) u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2775 u22 22),Z6566,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3545,(R (R Z7213 u82 82) u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4791 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5956,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2965,(R Z6726 u44 44),Z2965,Z2965⟩,⟨Z3760,(R Z7359 u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,Z7412,(R u65 Z26 65)⟩,⟨(R u15 Z766 15),(R Z4852 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u48 Z2038 48),Z6024,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u63 Z3031 63),(R Z6790 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4078 u76 76),(R Z7566 u88 88),(R u65 Z232 65)⟩,⟨Z1191,(R Z5055 u76 76),Z1191,Z1191⟩,⟨Z2342,(R Z6196 u82 82),Z2342,Z2342⟩,⟨Z3217,(R Z6998 u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4286 u22 22) u86 86) u106 106),(R (R Z7779 u104 104) u116 116),(R u65 Z434 65)⟩,⟨Z1482,(R (R Z5297 u20 20) u106 106),Z1482,Z1482⟩,⟨(R u49 Z2551 49),(R Z6394 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3359,Z7136,Z3359,Z3359⟩⟩,⟨⟨Z669,(R Z4666 u106 106),Z669,Z669⟩,⟨(R Z1788 u36 36),Z5463,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2834 127),(R Z6612 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3619,(R (R Z7252 u44 44) u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R (R Z7498 u88 88) u116 116),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),Z4891,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2125,Z6068,Z2125,Z2125⟩,⟨(R (R Z3095 u28 28) u44 44),Z6847,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4128 u22 22) u86 86),Z7622,(R u102 Z286 102)⟩,⟨(R Z1285 u90 90),(R (R Z5087 u22 22) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2373 u38 38),(R Z6226 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3238 63),(R Z7047 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4344 u106 106),(R (R Z7826 u44 44) u104 104),(R u26 Z473 26)⟩,⟨(R u26 Z1512 26),(R (R Z5341 u22 22) u86 86),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2645 u116 116),Z6436,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3451,(R (R Z7164 u44 44) u116 116),Z3451,Z3451⟩⟩,⟨⟨Z705,(R Z4736 u76 76),Z705,Z705⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5732 u106 106),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2875,(R Z6648 u104 104),Z2875,Z2875⟩,⟨Z3665,(R (R (R Z7275 u82 82) u104 104) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3976 u76 76),(R (R Z7526 u44 44) u88 88),(R u65 Z115 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z4935 u20 20) u76 76),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R Z2157 u44 44),(R Z6116 u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3138 63),(R Z6898 u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4192 u20 20) u22 22) u86 86),(R Z7717 u104 104),(R u79 Z343 79)⟩,⟨Z1341,(R Z5176 u106 106),Z1341,Z1341⟩,⟨(R u49 Z2509 49),Z6280,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),(R Z7086 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4468,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5368 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2727 113),Z6534,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3498,(R (R Z7195 u82 82) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z721,Z4767,Z721,Z721⟩,⟨(R u102 Z1956 102),(R Z5840 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2929 49),Z6696,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3716,(R Z7310 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4032,(R (R (R Z7549 u88 88) u104 104) u116 116),(R u100 Z177 100)⟩,⟨Z1130,(R Z4988 u76 76),Z1130,Z1130⟩,⟨Z2238,(R Z6160 u116 116),Z2238,Z2238⟩,⟨Z3195,Z6944,Z3195,Z3195⟩⟩,⟨⟨Z380,(R Z4246 u20 20),(R (R Z7751 u104 104) u116 116),Z380⟩,⟨(R u92 Z1429 92),(R Z5211 u20 20),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u113 Z2535 113),Z6344,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),Z7106,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4624 u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5409 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6574 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3551,(R Z7218 u82 82),Z3551,Z3551⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4796 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1978,Z5968,Z1978,Z1978⟩,⟨(R u26 Z2981 26),(R Z6731 u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3764,Z7364,Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35306 ok35306)
