import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s33838 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119859854393368) (lf 1098989367538090058) (lf 57349)) (node (lf 1324087979878400006) (lf 9298140883638609985564) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 102157552558725185994768402) (lf 105015709843494) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135043461982863572) (lf 765693305882492948) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 92368641532036) (lf 1135014320964337722) (lf 92368641532036) (lf 92368641532036)) (node (lf 8781505959233624260750) (lf 954876382243618894) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794139) (lf 108864469516356) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675216444) (lf 846777896021753892) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5704458261) (lf 100067102031926) (lf 5704458261) (lf 5704458261)) (node (lf 138001260044443) (lf 8265105228598277226574) (lf 138001260044443) (lf 138001260044443)) (node (lf 12986944728738600452128) (lf 134153237332076) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178789) (lf 990893085037396018) (lf 3178789) (lf 3178789))) (node (node (lf 121506840682637) (lf 138550008840216) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729259970569) (lf 1044912086343999500) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915945) (lf 1098953083654373384) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490145) (lf 891816085010546748) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335443) (lf 11544101027) (lf 9003056058540317540434) (lf 1335443)) (node (lf 101716168335525) (lf 116559910862932) (lf 101716168335525) (lf 101716168335525)) (node (lf 8929188018558074372242) (lf 860290894329774122) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781975) (lf 101165002752020) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321394720907) (lf 1008922877850550356) (lf 86321394720907) (lf 86321394720907)) (node (lf 3422855189) (lf 1117015864433901664) (lf 3422855189) (lf 3422855189)) (node (lf 9224371956382669815962) (lf 12818677828) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 891802890871013412) (lf 1007735) (lf 1007735))) (node (node (lf 14429642899) (lf 136351119966328) (lf 14429642899) (lf 14429642899)) (node (lf 8389107741) (lf 105012756471820) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 828752500516749320) (lf 1925349) (lf 1925349)) (node (lf 3359035) (lf 8560181060790966075442) (lf 3359035) (lf 3359035))) (node (node (lf 221199) (lf 1008926169741606936) (lf 221199) (lf 221199)) (node (lf 7315529803) (lf 122607895740436) (lf 7315529803) (lf 7315529803)) (node (lf 15772246187) (lf 738667310071709708) (lf 15772246187) (lf 15772246187)) (node (lf 3277173) (lf 990895278289190972) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11074084997) (lf 123158389948512) (lf 11074084997) (lf 11074084997)) (node (lf 1342130966965346338) (lf 1008926174573494362) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 12544308438262509764628) (lf 105015306715186) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141303956283625) (lf 8117459186528457113620) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11745239183) (lf 85771570872344) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957927) (lf 981901278676992084) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057693) (lf 1099000917913403462) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023647) (lf 990882084149657636) (lf 2023647) (lf 2023647))) (node (node (lf 3959660571) (lf 1008922874427998292) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 105012487815176) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 9002812823478508863496) (lf 7852597349) (lf 7852597349)) (node (lf 3211591) (lf 945859288189517884) (lf 3211591) (lf 3211591))) (node (node (lf 1564815) (lf 927836091707932700) (lf 1564815) (lf 1564815)) (node (lf 7315431437) (lf 1044940126843371540) (lf 7315431437) (lf 7315431437)) (node (lf 893009) (lf 909804095509397516) (lf 893009) (lf 893009)) (node (lf 3506557) (lf 111056043720772) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11208417415) (lf 136352529498232) (lf 11208417415) (lf 11208417415)) (node (lf 103915460059277) (lf 954863188104085558) (lf 103915460059277) (lf 103915460059277)) (node (lf 16577650899) (lf 12819300460) (lf 16577650899) (lf 16577650899)) (node (lf 16980599003) (lf 990873289130475540) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570207763) (lf 95667981778972) (lf 5570207763) (lf 5570207763)) (node (lf 136351858475176) (lf 981901273039798344) (lf 136351858475176) (lf 136351858475176)) (node (lf 1008927827197329564) (lf 134148203995216) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3293449) (lf 846767996659007526) (lf 3293449) (lf 3293449))) (node (node (lf 51131384569869) (lf 11274879000) (lf 51131384569869) (lf 51131384569869)) (node (lf 127008023109831) (lf 860285394758287372) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 74772159954952) (lf 7047274567) (lf 7047274567)) (node (lf 3473749) (lf 1098987173078532166) (lf 3473749) (lf 3473749))) (node (node (lf 352291) (lf 9297996768450533867548) (lf 352291) (lf 352291)) (node (lf 1071978770998050958) (lf 90166329376804) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9224480056519836713138) (lf 1098955282677628940) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 116561319952468) (lf 127550597431364) (lf 116561319952468) (lf 116561319952468))))) (node (node (node (node (lf 1106053) (lf 94568940011548) (lf 1044946171472969802) (lf 1106053)) (node (lf 100617059377319) (lf 102266125484090) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410953392339) (lf 1004413778718703654) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 7305712375291212873748) (lf 2023543) (lf 2023543))) (node (node (lf 5033517067) (lf 119859854393416) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 1135020367338766414) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626072694811) (lf 111057050353732) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245757) (lf 101166076264484) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85771907383428) (lf 116559776448596) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150619963546) (lf 9150566958536455831630) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248821469) (lf 630578719991365640) (lf 17248821469) (lf 17248821469)) (node (lf 3162407) (lf 846774591044419634) (lf 3162407) (lf 3162407))) (node (node (lf 121508719730829) (lf 123156980039704) (lf 121508719730829) (lf 121508719730829)) (node (lf 12101532530700077006856) (lf 122604942622732) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 128108541542568) (lf 9003056017858387312648) (lf 128108541542568) (lf 128108541542568)) (node (lf 3309923) (lf 990895278289092668) (lf 3309923) (lf 3309923)))) (node (node (node (lf 872488965) (lf 136352529449080) (lf 872488965) (lf 872488965)) (node (lf 128105521160359) (lf 138550143418492) (lf 128105521160359) (lf 128105521160359)) (node (lf 51132995625029) (lf 122606955888682) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 8560136008302017871892) (lf 2039929) (lf 2039929))) (node (node (lf 95117487743109) (lf 1008923975214694486) (lf 95117487743109) (lf 95117487743109)) (node (lf 7852236837) (lf 102266258915386) (lf 7852236837) (lf 7852236837)) (node (lf 68725987057755) (lf 134148203995204) (lf 68725987057755) (lf 68725987057755)) (node (lf 974943) (lf 1044925280483311652) (lf 974943) (lf 974943))) (node (node (lf 963870385950048390) (lf 954865385248292922) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 139100905906333) (lf 127556167467103) (lf 139100905906333) (lf 139100905906333)) (node (lf 1925351) (lf 8117306057544056471560) (lf 1925351) (lf 1925351)) (node (lf 3408193) (lf 1044932977064804402) (lf 3408193) (lf 3408193))) (node (node (lf 10551960966120767406094) (lf 837761900137103388) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 5033730061) (lf 81370236354580) (lf 5033730061) (lf 5033730061)) (node (lf 8389501029) (lf 7305712370893166362636) (lf 8389501029) (lf 8389501029)) (node (lf 3424633) (lf 9002956967253887303740) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1105927) (lf 107214598946870) (lf 1105927) (lf 1105927)) (node (lf 96218878664843) (lf 100067236479030) (lf 96218878664843) (lf 96218878664843)) (node (lf 134705007206611) (lf 105015978426428) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641238713) (lf 7748542319452104507412) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11745222791) (lf 100065222246424) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 1135026964542750810) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369885) (lf 1004423676739420234) (lf 8389369885) (lf 8389369885)) (node (lf 9445859000902036996286) (lf 8560280132286187012132) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361547) (lf 1135024763506229334) (lf 10537361547) (lf 10537361547)) (node (lf 1728707) (lf 990896930509520904) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 101164197216264) (lf 7315693637) (lf 7315693637)) (node (lf 3539273) (lf 1098981675520393276) (lf 3539273) (lf 3539273))) (node (node (lf 2214830105) (lf 1116987276057837596) (lf 2214830105) (lf 2214830105)) (node (lf 12249124504285802479628) (lf 122605479493652) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7852679251) (lf 1044912086343778316) (lf 7852679251) (lf 7852679251)) (node (lf 3408255) (lf 1098989367538040900) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1122313) (lf 927848737836482614) (lf 1122313) (lf 1122313)) (node (lf 95119165653132) (lf 1135007173199233078) (lf 95119165653132) (lf 95119165653132)) (node (lf 135804116164807) (lf 105015977476156) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 1098959680724369428) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013707411) (lf 1134992877669023772) (lf 12013707411) (lf 12013707411)) (node (lf 11584825526706189451290) (lf 981902372551442504) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1135030266232471708) (lf 1098993770618060882) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3408153) (lf 1044926379995037734) (lf 3408153) (lf 3408153))) (node (node (lf 85837127663781805736280076) (lf 136350717116440) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 963883583311200390) (lf 105012756250636) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577798375) (lf 74774039003144) (lf 16577798375) (lf 16577798375)) (node (lf 3424599) (lf 1098989372101787722) (lf 3424599) (lf 3424599))) (node (node (lf 1466531) (lf 1008892084880998428) (lf 1466531) (lf 1466531)) (node (lf 6510223439) (lf 90166329475108) (lf 6510223439) (lf 6510223439)) (node (lf 8121131093) (lf 1098955282677858316) (lf 8121131093) (lf 8121131093)) (node (lf 138551552508028) (lf 990900775847329862) (lf 138551552508028) (lf 138551552508028))))) (node (node (node (node (lf 1597573) (lf 107212853280796) (lf 1098993765584617552) (lf 1597573)) (node (lf 127005875314855) (lf 117659288272982) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410819158163) (lf 1004423674323501094) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147447) (lf 9002812830075578630164) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624254603) (lf 138551552344136) (lf 13624254603) (lf 13624254603)) (node (lf 837769598262853778) (lf 1135023665873649748) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733439179) (lf 14965932100) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224522429) (lf 1098979475154960420) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 954848892909928580) (lf 138550009004156) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094124061) (lf 9150566961834990714964) (lf 4094124061) (lf 4094124061)) (node (lf 876645) (lf 828743704423596040) (lf 876645) (lf 876645)) (node (lf 3195179) (lf 8560136024794692288562) (lf 3195179) (lf 3195179))) (node (node (lf 8117414157133615939724) (lf 116553870278680) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 120410416439435) (lf 1004392886789505044) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925227) (lf 666609716033650700) (lf 1925227) (lf 1925227)) (node (lf 3309929) (lf 891816085681651772) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1409392645) (lf 13087637576) (lf 1409392645) (lf 1409392645)) (node (lf 128104447385737) (lf 116559507521608) (lf 128104447385737) (lf 128104447385737)) (node (lf 46734814781461) (lf 860290894866645042) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716307161192) (lf 909808493555908628) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 702640716170477700) (lf 1008926174237950042) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1387172460931465236) (lf 1135009372356706362) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 8389369947) (lf 108858027147334) (lf 8389369947) (lf 8389369947)) (node (lf 2105583) (lf 8117459195324550135844) (lf 2105583) (lf 2105583))) (node (node (lf 10330320810210796666888) (lf 117657408553032) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1135011022429847708) (lf 666607518017028104) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1990891) (lf 747672310303211528) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 9003001997752602951730) (lf 3522881) (lf 3522881))) (node (node (lf 1564833) (lf 981877088213221404) (lf 1564833) (lf 1564833)) (node (lf 6241787973) (lf 1004413777510744084) (lf 6241787973) (lf 6241787973)) (node (lf 16040943791) (lf 101164465651724) (lf 16040943791) (lf 16040943791)) (node (lf 3539321) (lf 1044938474891575356) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2617434119) (lf 116559910821972) (lf 2617434119) (lf 2617434119)) (node (lf 129205167055019) (lf 116559910895700) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832803989) (lf 108864470450246) (lf 14832803989) (lf 14832803989)) (node (lf 17249018041) (lf 945837291111841812) (lf 17249018041) (lf 17249018041))) (node (node (lf 79724190736521) (lf 116557896908824) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651925158) (lf 1008906378532159542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766869) (lf 111057922941002) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304157634784) (lf 9003056033251550101540) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 14698111123) (lf 94568469200920) (lf 14698111123) (lf 14698111123)) (node (lf 47834058006599) (lf 1098983321566609416) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778560549) (lf 846751501300236296) (lf 6778560549) (lf 6778560549)) (node (lf 3457359) (lf 115461069619268) (lf 3457359) (lf 3457359))) (node (node (lf 6509830169) (lf 954858788983832604) (lf 6509830169) (lf 6509830169)) (node (lf 100949364644900102929465358) (lf 1004393987374891044) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846332147) (lf 909804095912099852) (lf 16846332147) (lf 16846332147)) (node (lf 13087408152) (lf 7248412740) (lf 13087408152) (lf 13087408152)))) (node (node (node (lf 1188989885655097348) (lf 1008913531129298998) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 96218744414351) (lf 1135009372222488634) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711950551) (lf 990896933999181884) (lf 16711950551) (lf 16711950551)) (node (lf 2072701) (lf 6936777502612443775012) (lf 2072701) (lf 2072701))) (node (node (lf 12013756563) (lf 11275468872) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 1117012562409111624) (lf 103916399648939) (lf 103916399648939)) (node (lf 778327) (lf 120953527591004) (lf 778327) (lf 778327)) (node (lf 3522841) (lf 801734197529428010) (lf 3522841) (lf 3522841))) (node (node (lf 103914386186389) (lf 102266124582936) (lf 103914386186389) (lf 103914386186389)) (node (lf 44535120453701) (lf 1004411577950584844) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 8560181037701221892104) (lf 16040911015) (lf 16040911015)) (node (lf 3359067) (lf 134152767570000) (lf 3359067) (lf 3359067))) (node (node (lf 125905692598437) (lf 8043708243428550230044) (lf 125905692598437) (lf 125905692598437)) (node (lf 6510223439) (lf 105014367191076) (lf 6510223439) (lf 6510223439)) (node (lf 136905641320661) (lf 738671707312914452) (lf 136905641320661) (lf 136905641320661)) (node (lf 11678277656) (lf 990900776921169990) (lf 11678277656) (lf 11678277656))))) (node (node (node (node (lf 1597575) (lf 981891931620196380) (lf 127550597431376) (lf 1597575)) (node (lf 8486322024707362447522) (lf 138550009200764) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605092909203) (lf 122606687453222) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130775) (lf 101165002522644) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624369291) (lf 1117005970372755534) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 1135024765385277526) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 122610311200836) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345000124) (lf 8117414159328276348964) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3691192343) (lf 116559910666324) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860061) (lf 9298167937122211463254) (lf 68723570860061) (lf 68723570860061)) (node (lf 843843) (lf 7748299118475156291592) (lf 843843) (lf 843843)) (node (lf 3359031) (lf 97861904138290) (lf 3359031) (lf 3359031))) (node (node (lf 270359) (lf 963883575726948376) (lf 270359) (lf 270359)) (node (lf 1053955576127045770) (lf 860285395295158292) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 9002677717688710758412) (lf 16040943819) (lf 16040943819)) (node (lf 3457393) (lf 8117477222917199183932) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630683653) (lf 116561320181844) (lf 4630683653) (lf 4630683653)) (node (lf 1044928033423917192) (lf 1008922876038611028) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 64327672045589) (lf 97862910869554) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554745) (lf 1044916484390289428) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 774704907479523460) (lf 1117015865977405536) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1396146124410372118) (lf 136351119769672) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 68725987057749) (lf 108864469827654) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056431) (lf 909817290051633188) (lf 2056431) (lf 2056431))) (node (node (lf 1261025489527668744) (lf 138548129792072) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1564847) (lf 860285394489851912) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 7305712368694143107080) (lf 1990819) (lf 1990819)) (node (lf 3260741) (lf 103366441599036) (lf 3260741) (lf 3260741))) (node (node (lf 1564827) (lf 95669055619100) (lf 1564827) (lf 1564827)) (node (lf 6241787917) (lf 945860935041040404) (lf 6241787917) (lf 6241787917)) (node (lf 1076488969238724782) (lf 1098979473544347660) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3391869) (lf 990900775847247940) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11208302727) (lf 119858445705306) (lf 11208302727) (lf 11208302727)) (node (lf 8633913990596238000266) (lf 138550143451260) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1761367) (lf 12348809296) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 1098959680724140052) (lf 8389615675) (lf 8389615675))) (node (node (lf 87970662170764) (lf 136349106503704) (lf 87970662170764) (lf 87970662170764)) (node (lf 136901614297257) (lf 954876376337989704) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709890928797) (lf 127556167467088) (lf 123709890928797) (lf 123709890928797)) (node (lf 3285391) (lf 846777896155971622) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 1008892084880637976) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768226848834) (lf 860277698176778252) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 134155989721252) (lf 8560136001704948105224) (lf 134155989721252) (lf 134155989721252)) (node (lf 3277139) (lf 134152767569988) (lf 3277139) (lf 3277139))) (node (node (lf 15100813457) (lf 819740898920677404) (lf 15100813457) (lf 15100813457)) (node (lf 131405532717199) (lf 122607895871524) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 945832893065330700) (lf 16577880243) (lf 16577880243)) (node (lf 11678277776) (lf 115455969345604) (lf 11678277776) (lf 11678277776)))) (node (node (node (lf 79174032212100) (lf 954870335869190202) (lf 79174032212100) (lf 79174032212100)) (node (lf 855780147877691534) (lf 119858310889544) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 136354475983060) (lf 103361341546556) (lf 136354475983060) (lf 136354475983060)) (node (lf 68727329235005) (lf 8117369123332002562084) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1220629) (lf 123156577779808) (lf 1220629) (lf 1220629)) (node (lf 138001394393259) (lf 7896161339924160348238) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827031) (lf 127556167499880) (lf 1827031) (lf 1827031)) (node (lf 3473693) (lf 846777896961278002) (lf 3473693) (lf 3473693))) (node (node (lf 88521223348365) (lf 117659287601176) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535120453641) (lf 945832893937762316) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266164902) (lf 909801898767892488) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375457) (lf 1098999267706437724) (lf 3375457) (lf 3375457))) (node (node (lf 8412490009117514285188) (lf 9150539909450900865052) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6510223433) (lf 1099000915631702052) (lf 6510223433) (lf 6510223433)) (node (lf 136905641205973) (lf 738671709997269012) (lf 136905641205973) (lf 136905641205973)) (node (lf 113262784528408) (lf 1098987168515063878) (lf 113262784528408) (lf 113262784528408)))))) (node (node (node (node (node (lf 155653) (lf 123158389325848) (lf 8117513259410799607882) (lf 155653)) (node (lf 1324114369164140578) (lf 9298167905236374257692) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 102158438002440724053245970) (lf 122607895887910) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1117027414004498644) (lf 828760197903564820) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1138699) (lf 113262784528456) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 963883581498376270) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 108858027065412) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020088513050138345532) (lf 101166076166180) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5704491029) (lf 102266125287482) (lf 5704491029) (lf 5704491029)) (node (lf 7010609527555859234970) (lf 9150548944137946316878) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1585320401457348640) (lf 134148204101727) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195173) (lf 1044936280565940274) (lf 3195173) (lf 3195173))) (node (node (lf 103914386137229) (lf 11677532184) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729796874249) (lf 1044957718492545036) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899561) (lf 9002956938666584981512) (lf 136904835899561) (lf 136904835899561)) (node (lf 3514795) (lf 909830483788464188) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 11544100931) (lf 9003056064037875679324) (lf 1597587)) (node (lf 92919941079177) (lf 117659422490710) (lf 92919941079177) (lf 92919941079177)) (node (lf 8929206032956583854226) (lf 105014769516586) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781943) (lf 1098979474081218580) (lf 16577781943) (lf 16577781943))) (node (node (lf 95117487743115) (lf 1117009268907638868) (lf 95117487743115) (lf 95117487743115)) (node (lf 7852154917) (lf 1135030262943416416) (lf 7852154917) (lf 7852154917)) (node (lf 1810525) (lf 7248535620) (lf 1810525) (lf 1810525)) (node (lf 1007727) (lf 909817289648930852) (lf 1007727) (lf 1007727))) (node (node (lf 12282159239) (lf 138550143221884) (lf 12282159239) (lf 12282159239)) (node (lf 103916399599773) (lf 105013293342740) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990885) (lf 738665110243147784) (lf 1990885) (lf 1990885)) (node (lf 3391803) (lf 891810590002561074) (lf 3391803) (lf 3391803))) (node (node (lf 778267) (lf 94569275555868) (lf 778267) (lf 778267)) (node (lf 5436432397) (lf 860290892853379092) (lf 5436432397) (lf 5436432397)) (node (lf 1126030764498567338) (lf 738667311950757900) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3309941) (lf 1044938474622943292) (lf 3309941) (lf 3309941)))) (node (node (node (lf 10000375941) (lf 136350985904248) (lf 10000375941) (lf 10000375941)) (node (lf 1342130965958639626) (lf 1117015864165466208) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 14832804051) (lf 122607492759602) (lf 14832804051) (lf 14832804051)) (node (lf 17249018101) (lf 8560181044298291658772) (lf 17249018101) (lf 17249018101))) (node (node (lf 13892722831) (lf 11275468824) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957911) (lf 1008922876441264212) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369941) (lf 111057050402890) (lf 8389369941) (lf 8389369941)) (node (lf 2023615) (lf 1044925280483409956) (lf 2023615) (lf 2023615))) (node (node (lf 6107144219) (lf 1135023663994601556) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 74773166587912) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 846777894142705672) (lf 7047258181) (lf 7047258181)) (node (lf 3293511) (lf 990895284463304764) (lf 3293511) (lf 3293511))) (node (node (lf 1826959) (lf 954857689472204828) (lf 1826959) (lf 1826959)) (node (lf 7315628045) (lf 1044916484390510612) (lf 7315628045) (lf 7315628045)) (node (lf 860241) (lf 76971183210508) (lf 860241) (lf 860241)) (node (lf 3539325) (lf 990902974870536260) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13355901063) (lf 138550143377532) (lf 13355901063) (lf 13355901063)) (node (lf 103915460010125) (lf 963870387358842934) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134423) (lf 14966784108) (lf 14430134423) (lf 14430134423)) (node (lf 16980598971) (lf 9003001981259928535060) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570453523) (lf 85771571232796) (lf 5570453523) (lf 5570453523)) (node (lf 16644513960) (lf 1008922871206674504) (lf 16644513960) (lf 16644513960)) (node (lf 9298167940976811344028) (lf 1044950569250971730) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3326217) (lf 91264834371622) (lf 3326217) (lf 3326217))) (node (node (lf 85835946946058649289785356) (lf 116559507521560) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118211393151111) (lf 105015709630476) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 945830694041976840) (lf 7047274535) (lf 7047274535)) (node (lf 3490133) (lf 111063023091786) (lf 3490133) (lf 3490133))) (node (node (lf 1351843) (lf 927827290380369948) (lf 1351843) (lf 1351843)) (node (lf 1071978770998018190) (lf 1004411579561197604) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 9002956940865608237068) (lf 2007157) (lf 2007157)) (node (lf 123156242235488) (lf 1099005860212703300) (lf 123156242235488) (lf 123156242235488))))) (node (node (node (node (lf 1138821) (lf 107213927710748) (lf 1098989367538319434) (lf 1138821)) (node (lf 96218610196615) (lf 11544100936) (lf 96218610196615) (lf 96218610196615)) (node (lf 133605092925651) (lf 91265841102886) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147507) (lf 801722102901522452) (lf 8121147507) (lf 8121147507))) (node (node (lf 9597722763) (lf 123156241842248) (lf 9597722763) (lf 9597722763)) (node (lf 133603213631667) (lf 963886880033259604) (lf 133603213631667) (lf 133603213631667)) (node (lf 104575551798932480008470554) (lf 122609103093828) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067049149) (lf 990893084097871908) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 954848892909928580) (lf 117659288076374) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227823600260169882) (lf 9150593980134220103758) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304993) (lf 630578721870413832) (lf 15101304993) (lf 15101304993)) (node (lf 3211559) (lf 846774591849726002) (lf 3211559) (lf 3211559))) (node (node (lf 6936696433977169445004) (lf 136351119769624) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663051) (lf 1098983321835044876) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425576) (lf 6567707499954620760076) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3342691) (lf 1044938474622844988) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1409359877) (lf 11678351523) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 102265856262202) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327672045651) (lf 1098983323848310826) (lf 64327672045651) (lf 64327672045651)) (node (lf 1693419988264583272) (lf 846758101054357524) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 95118293082253) (lf 1008923977362178134) (lf 95118293082253) (lf 95118293082253)) (node (lf 7852236821) (lf 954865387261558842) (lf 7852236821) (lf 7852236821)) (node (lf 53332555816989) (lf 134155384815684) (lf 53332555816989) (lf 53332555816989)) (node (lf 1720442135784570974) (lf 90167201792036) (lf 1720442135784570974) (lf 1720442135784570974))) (node (node (lf 13745439023113) (lf 1135009370343440442) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916332482716) (lf 12818677855) (lf 103916332482716) (lf 103916332482716)) (node (lf 1990887) (lf 8560027915313891016712) (lf 1990887) (lf 1990887)) (node (lf 3440961) (lf 97863783284786) (lf 3440961) (lf 3440961))) (node (node (lf 1319067) (lf 92369446305820) (lf 1319067) (lf 1319067)) (node (lf 7315628107) (lf 122605479165972) (lf 7315628107) (lf 7315628107)) (node (lf 1957999) (lf 101164465553420) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 8560280145480326545468) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 102266259660858) (lf 1006706695) (lf 1006706695)) (node (lf 129204361732267) (lf 102266259734586) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510330785941) (lf 122608164470844) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114361) (lf 8117477200926966628372) (lf 16712114361) (lf 16712114361))) (node (node (lf 13892706439) (lf 102264245534744) (lf 13892706439) (lf 13892706439)) (node (lf 100617327796375) (lf 1135030263077634144) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709890978005) (lf 1044946171204460618) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249050873) (lf 990882085223497764) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550643867) (lf 1008926172962881626) (lf 12550643867) (lf 12550643867)) (node (lf 5704851525) (lf 1044909887320743944) (lf 5704851525) (lf 5704851525)) (node (lf 7315693605) (lf 1044936277747367944) (lf 7315693605) (lf 7315693605)) (node (lf 3391821) (lf 108863999754308) (lf 3391821) (lf 3391821))) (node (node (lf 270365) (lf 1135001674567352348) (lf 270365) (lf 270365)) (node (lf 12249124504285802430476) (lf 1098983322371915796) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7852679219) (lf 76973062258700) (lf 7852679219) (lf 7852679219)) (node (lf 3441023) (lf 115454224498756) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1188963496369373188) (lf 954870335600754742) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 103365704237196) (lf 102266124697658) (lf 103365704237196) (lf 103365704237196)) (node (lf 9076798001593970114710) (lf 103360468910140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 747687705345048612) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161191059) (lf 11544101008) (lf 14161191059) (lf 14161191059)) (node (lf 11585104750433446281258) (lf 1008923970718318664) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1826911) (lf 1044956072647655516) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 91266713518118) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663780156267462668) (lf 138549740404760) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1035941177349128326) (lf 76972189843468) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257863) (lf 1098953083654275080) (lf 15638257863) (lf 15638257863)) (node (lf 3473751) (lf 120958627840080) (lf 3473751) (lf 3473751))) (node (node (lf 1351717) (lf 1116978477548503068) (lf 1351717) (lf 1351717)) (node (lf 663631) (lf 945860936114782244) (lf 663631) (lf 663631)) (node (lf 8389566549) (lf 6567779561946705330196) (lf 8389566549) (lf 8389566549)) (node (lf 107212852920344) (lf 1044943972181082182) (lf 107212852920344) (lf 107212852920344))))) (node (node (node (node (lf 1138823) (lf 927848736091652124) (lf 1044956066809086032) (lf 1138823)) (node (lf 100617059360903) (lf 119858311528538) (lf 100617059360903) (lf 100617059360903)) (node (lf 133604958691475) (lf 1044940128051331110) (lf 133604958691475) (lf 133604958691475)) (node (lf 7986667575) (lf 846777894948012052) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476787339) (lf 954876383787122766) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376620322978) (lf 981902378054402134) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003542139083) (lf 115461539381316) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664395965) (lf 846766894463025188) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 116558702747780) (lf 100067236249654) (lf 116558702747780) (lf 116558702747780)) (node (lf 8389107771) (lf 9298167936022699835476) (lf 8389107771) (lf 8389107771)) (node (lf 942181) (lf 666607516205088776) (lf 942181) (lf 942181)) (node (lf 3309867) (lf 846774593728774194) (lf 3309867) (lf 3309867))) (node (node (lf 8117414155484147122316) (lf 117653516124184) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 129206509461643) (lf 860278798225293332) (lf 129206509461643) (lf 129206509461643)) (node (lf 7315742795) (lf 7748299120674179547148) (lf 7315742795) (lf 7315742795)) (node (lf 3285391) (lf 8117459208518689669180) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 113261241720910) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160329) (lf 117659019165768) (lf 128105521160329) (lf 128105521160329)) (node (lf 64327135158293) (lf 1004406082942500914) (lf 64327135158293) (lf 64327135158293)) (node (lf 206716307144808) (lf 81369229721620) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 774698310208405636) (lf 1008926176385433690) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1387172460260261908) (lf 116559910174792) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 6241869853) (lf 1004418178912763974) (lf 6241869853) (lf 6241869853)) (node (lf 2105567) (lf 8560181053094384680996) (lf 2105567) (lf 2105567))) (node (node (lf 1261025489527685140) (lf 119856431841352) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 138551150084252) (lf 747672311309844488) (lf 138551150084252) (lf 138551150084252)) (node (lf 1925315) (lf 765686708812726280) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 1044932977333436466) (lf 3547567) (lf 3547567))) (node (node (lf 1826977) (lf 1008898685977493532) (lf 1826977) (lf 1826977)) (node (lf 7315529797) (lf 105013293219860) (lf 7315529797) (lf 7315529797)) (node (lf 16040911055) (lf 990893082487259148) (lf 16040911055) (lf 16040911055)) (node (lf 3187075) (lf 1098981670956924988) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 116561320198228) (lf 4765048839) (lf 4765048839)) (node (lf 6862972516324592599178) (lf 117659422523478) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16443416725) (lf 122608835559494) (lf 16443416725) (lf 16443416725)) (node (lf 16712016057) (lf 990873288056635412) (lf 16712016057) (lf 16712016057))) (node (node (lf 88520417976457) (lf 117657408552984) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361651925142) (lf 954865381221662778) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733455517) (lf 122609103372362) (lf 121510733455517) (lf 121510733455517)) (node (lf 3162371) (lf 1098968476817391652) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 95667980828696) (lf 12550627467) (lf 12550627467)) (node (lf 56630151028807) (lf 860268902083624972) (lf 56630151028807) (lf 56630151028807)) (node (lf 16443580645) (lf 7305757404690416893960) (lf 16443580645) (lf 16443580645)) (node (lf 3490127) (lf 120958627840068) (lf 3490127) (lf 3490127))) (node (node (lf 794657) (lf 1008901984512376860) (lf 794657) (lf 794657)) (node (lf 100949364644900102929432590) (lf 860280998322323492) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662547) (lf 8117477196528920117260) (lf 16443662547) (lf 16443662547)) (node (lf 107212853870620) (lf 134148203872324) (lf 107212853870620) (lf 107212853870620)))) (node (node (node (lf 92918464454791) (lf 1135014320695902262) (lf 92918464454791) (lf 92918464454791)) (node (lf 131403384971431) (lf 113261241024584) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711950549) (lf 1004423675799896124) (lf 16711950549) (lf 16711950549)) (node (lf 68727732019261) (lf 801730898189238308) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161240211) (lf 116559508013140) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 1117015860944044104) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 122610311331932) (lf 778319) (lf 778319)) (node (lf 3375389) (lf 93463857627178) (lf 3375389) (lf 3375389))) (node (node (lf 121506572230805) (lf 11543314456) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259987013) (lf 909832137485139980) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 891787500258377736) (lf 16577781959) (lf 16577781959)) (node (lf 3391835) (lf 1044950574619754578) (lf 3391835) (lf 3391835))) (node (node (lf 125905424130181) (lf 8265069172313467502620) (lf 125905424130181) (lf 125905424130181)) (node (lf 6510223433) (lf 90167202013220) (lf 6510223433) (lf 6510223433)) (node (lf 139104664576213) (lf 7305649324896429572116) (lf 139104664576213) (lf 139104664576213)) (node (lf 13087653912) (lf 9003002008747719229510) (lf 13087653912) (lf 13087653912))))) (node (node (node (node (lf 1204363) (lf 1008913529384468508) (lf 1099005860212703312) (lf 1204363)) (node (lf 8486285992611741450374) (lf 100067236446262) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 133605361344659) (lf 1098983323579875366) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130743) (lf 945857086750343188) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624500363) (lf 1135020368882270286) (lf 13624500363) (lf 13624500363)) (node (lf 4094058533) (lf 1008926174841929818) (lf 4094058533) (lf 4094058533)) (node (lf 8191345281055680184474) (lf 127556167467076) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606779068) (lf 8560136017098110894116) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 5838675991) (lf 117659422294102) (lf 5838675991) (lf 5838675991)) (node (lf 499741) (lf 9150593986731289870426) (lf 499741) (lf 499741)) (node (lf 843811) (lf 8559955857719852957704) (lf 843811) (lf 843811)) (node (lf 3424567) (lf 1044932977064706098) (lf 3424567) (lf 3424567))) (node (node (lf 270351) (lf 981897974504865816) (lf 270351) (lf 270351)) (node (lf 1053962173196812426) (lf 1004400583371014164) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943787) (lf 828752500785184780) (lf 16040943787) (lf 16040943787)) (node (lf 3482023) (lf 909830486070214716) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 117660831809622) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468488) (lf 1117009267095699540) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135043605) (lf 990896933328093234) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130793) (lf 81371108769812) (lf 16712130793) (lf 16712130793))) (node (node (lf 1171471) (lf 1135030262339436640) (lf 1171471) (lf 1171471)) (node (lf 1396180759362289702) (lf 138550143057992) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 53332555767837) (lf 108858899685446) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056415) (lf 8117477209723059650596) (lf 2056415) (lf 2056415))) (node (node (lf 1269787) (lf 954876380364570702) (lf 1269787) (lf 1269787)) (node (lf 21475328032) (lf 105015709597704) (lf 21475328032) (lf 21475328032)) (node (lf 8929278100447367282850) (lf 801715505831755784) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293509) (lf 891816092660973628) (lf 3293509) (lf 3293509))) (node (node (lf 1826971) (lf 819749700650844188) (lf 1826971) (lf 1826971)) (node (lf 7315529741) (lf 945837291984273428) (lf 7315529741) (lf 7315529741)) (node (lf 909421) (lf 846753700323491852) (lf 909421) (lf 909421)) (node (lf 3416479) (lf 1044943972181000260) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355786375) (lf 123156980588640) (lf 13355786375) (lf 13355786375)) (node (lf 8633913991695749628042) (lf 837769597792239670) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12618104422856248672278) (lf 115461540216914) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255135803) (lf 8117513229723985657876) (lf 8255135803) (lf 8255135803))) (node (node (lf 87970662170760) (lf 138548129792024) (lf 87970662170760) (lf 87970662170760)) (node (lf 12416630952) (lf 963883575726948424) (lf 12416630952) (lf 12416630952)) (node (lf 139103322218653) (lf 127550328922192) (lf 139103322218653) (lf 139103322218653)) (node (lf 3293443) (lf 101166210482214) (lf 3293443) (lf 3293443))) (node (node (lf 33537050976269) (lf 11544100888) (lf 33537050976269) (lf 33537050976269)) (node (lf 98530627489893313900199942) (lf 1004392886252634124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 846751503984590856) (lf 1892455) (lf 1892455)) (node (lf 3293523) (lf 108863999836230) (lf 3293523) (lf 3293523))) (node (node (lf 123156108116112) (lf 7822239228152575868956) (lf 123156108116112) (lf 123156108116112)) (node (lf 131405532684431) (lf 860290893927120932) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315731) (lf 990868890010124300) (lf 16846315731) (lf 16846315731)) (node (lf 13087654032) (lf 1098993765584617540) (lf 13087654032) (lf 13087654032)))) (node (node (node (lf 756683911430455428) (lf 981891933633462330) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071961176664260774) (lf 123156845822024) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16644751572) (lf 122608163848252) (lf 16644751572) (lf 16644751572)) (node (lf 68726792364093) (lf 8560090981101837107236) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1677893651) (lf 136350717313144) (lf 1677893651) (lf 1677893651)) (node (lf 102816351084699) (lf 8043735292514105196622) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 127550597431391) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 101167015690290) (lf 3490077) (lf 3490077))) (node (node (lf 103914654638229) (lf 119858310889496) (lf 103914654638229) (lf 103914654638229)) (node (lf 57729259986953) (lf 990896930777956364) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 990866690986868744) (lf 1908841) (lf 1908841)) (node (lf 3408225) (lf 127555697737832) (lf 3408225) (lf 3408225))) (node (node (lf 1026913085091496068) (lf 9298113862040845713436) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1728595) (lf 1004396186532397094) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 9002749779680795328532) (lf 139104664461525) (lf 139104664461525)) (node (lf 116561319460888) (lf 990902974870585418) (lf 116561319460888) (lf 116561319460888)))))) (node (node (node (node (node (lf 90119) (lf 136352529055768) (lf 990902975944425546) (lf 90119)) (node (lf 1324114368157466630) (lf 11678351528) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 102158438020455122562727954) (lf 122606687125542) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135041812513980628) (lf 6936777493816350752788) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 2885787659) (lf 116561319460936) (lf 2885787659) (lf 2885787659)) (node (lf 3959873587) (lf 1008919577772163150) (lf 3959873587) (lf 3959873587)) (node (lf 51133398278171) (lf 122608834625604) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020088509751603462204) (lf 891813892295540772) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 117108525670547) (lf 11543904328) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150620029098) (lf 9298122896727891165262) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12986944728738600452128) (lf 134155384815724) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309861) (lf 101167016017970) (lf 3309861) (lf 3309861))) (node (node (lf 121506572181645) (lf 113261375242264) (lf 121506572181645) (lf 121506572181645)) (node (lf 12101532530700077023300) (lf 105012756578316) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 136355080093924) (lf 9003001974662858768392) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539297) (lf 103359462277180) (lf 3539297) (lf 3539297)))) (node (node (node (lf 7158066364012550996100) (lf 13087637672) (lf 1098999263142969436) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 123156980629600) (lf 128104447402149) (lf 128104447402149)) (node (lf 8929206034056095482002) (lf 1004411579963850794) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 846758098370002964) (lf 16577650871) (lf 16577650871))) (node (node (lf 95118293049483) (lf 1135023667417153620) (lf 95118293049483) (lf 95118293049483)) (node (lf 7852154901) (lf 1135043457082949752) (lf 7852154901) (lf 7852154901)) (node (lf 53332555817045) (lf 14966161476) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007711) (lf 90165322743844) (lf 1007711) (lf 1007711))) (node (node (lf 14429642887) (lf 100065222393910) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021037) (lf 12818571332) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876163) (lf 7305649318299359805448) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 9002902918560800620594) (lf 3350935) (lf 3350935))) (node (node (lf 188431) (lf 95668787183644) (lf 188431) (lf 188431)) (node (lf 6241738821) (lf 1004406080929234964) (lf 6241738821) (lf 6241738821)) (node (lf 893035) (lf 6567788564747913576460) (lf 893035) (lf 893035)) (node (lf 3375481) (lf 103361341423676) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074117765) (lf 136352529481848) (lf 11074117765) (lf 11074117765)) (node (lf 10994736881380117200906) (lf 1135030262674980960) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16443416787) (lf 1098983324385181746) (lf 16443416787) (lf 16443416787)) (node (lf 141303956283577) (lf 9002902902068126203924) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11745222795) (lf 11543904280) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 1117009267498352724) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241820701) (lf 945866978798223434) (lf 6241820701) (lf 6241820701)) (node (lf 1958111) (lf 90167201890340) (lf 1958111) (lf 1958111))) (node (node (lf 6107389979) (lf 1008923973939626070) (lf 6107389979) (lf 6107389979)) (node (lf 1630403) (lf 1004411577682149384) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 101164197117960) (lf 7047258149) (lf 7047258149)) (node (lf 3424585) (lf 1044938479991849020) (lf 3424585) (lf 3424585))) (node (node (lf 8191210140627507527822) (lf 963864888726962204) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12249124504285802479684) (lf 105013293449236) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1657385143260479568) (lf 945832893065232396) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 3359103) (lf 1044946171204288580) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13356032135) (lf 138551552753788) (lf 13356032135) (lf 13356032135)) (node (lf 846771849111306380) (lf 1008906383632629814) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16577650887) (lf 134153237889140) (lf 16577650887) (lf 16577650887)) (node (lf 16846315739) (lf 1044916484659019796) (lf 16846315739) (lf 16846315739))) (node (node (lf 10134659219) (lf 954848892573876252) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 1117009263874179144) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 115455969452114) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293453) (lf 91266713419814) (lf 3293453) (lf 3293453))) (node (node (lf 85837127537679366701088780) (lf 119858042454040) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127007486173319) (lf 122607895674892) (lf 127007486173319) (lf 127007486173319)) (node (lf 6912794663) (lf 990866690986770440) (lf 6912794663) (lf 6912794663)) (node (lf 3539285) (lf 990902981044699210) (lf 3539285) (lf 3539285))) (node (node (lf 1368227) (lf 954848888547246108) (lf 1368227) (lf 1368227)) (node (lf 8781650092016033906830) (lf 909832139095752740) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867093) (lf 990868891083964428) (lf 68727597867093) (lf 68727597867093)) (node (lf 123158389719136) (lf 134148204101700) (lf 123158389719136) (lf 123158389719136))))) (node (node (node (node (lf 1204357) (lf 95668451639324) (lf 1044950569250865232) (lf 1204357)) (node (lf 127005338443943) (lf 113261241761870) (lf 127005338443943) (lf 127005338443943)) (node (lf 118211795902611) (lf 945847187588923430) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147495) (lf 8560090972305744085012) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403029131) (lf 123158389325896) (lf 10403029131) (lf 10403029131)) (node (lf 133602945163411) (lf 1008922876307046484) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357961242) (lf 12818448452) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719069) (lf 1044936279626416164) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 116558702747794) (lf 123156846215264) (lf 116558702747794) (lf 116558702747794)) (node (lf 1548349) (lf 9298167932724164952142) (lf 1548349) (lf 1548349)) (node (lf 1153045214564941984) (lf 6051198663690790535176) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3309863) (lf 7748479285549995622450) (lf 3309863) (lf 3309863))) (node (node (lf 8117288054694580748428) (lf 100060390408216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 6107553867) (lf 1099000914021089292) (lf 6107553867) (lf 6107553867)) (node (lf 136355080093864) (lf 666609715228344332) (lf 136355080093864) (lf 136355080093864)) (node (lf 3178857) (lf 103361341325372) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2483101701) (lf 107214598930486) (lf 2483101701) (lf 2483101701)) (node (lf 101716168319113) (lf 1116994973444538426) (lf 101716168319113) (lf 101716168319113)) (node (lf 51132995624981) (lf 105015709941810) (lf 51132995624981) (lf 51132995624981)) (node (lf 1693419988264583272) (lf 9002857866071852417044) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 95118293049477) (lf 1117010368419266646) (lf 95118293049477) (lf 95118293049477)) (node (lf 7852040213) (lf 981886985025830970) (lf 7852040213) (lf 7852040213)) (node (lf 6241869909) (lf 1004413780866187334) (lf 6241869909) (lf 6241869909)) (node (lf 2105595) (lf 1098968476817063972) (lf 2105595) (lf 2105595))) (node (node (lf 18143619751945) (lf 113259361976392) (lf 18143619751945) (lf 18143619751945)) (node (lf 138551150198956) (lf 860264503768612872) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892547) (lf 738665112927502344) (lf 1892547) (lf 1892547)) (node (lf 3473729) (lf 1098976173398556722) (lf 3473729) (lf 3473729))) (node (node (lf 1319063) (lf 954855490448949276) (lf 1319063) (lf 1319063)) (node (lf 6241738765) (lf 1004411578487455764) (lf 6241738765) (lf 6241738765)) (node (lf 909391) (lf 891813890684928012) (lf 909391) (lf 909391)) (node (lf 3473785) (lf 990895279363031100) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2617319431) (lf 107214867382330) (lf 2617319431) (lf 2617319431)) (node (lf 102815948431499) (lf 11678351432) (lf 102815948431499) (lf 102815948431499)) (node (lf 134704470319253) (lf 12819300420) (lf 134704470319253) (lf 134704470319253)) (node (lf 17249018089) (lf 909808495837659156) (lf 17249018089) (lf 17249018089))) (node (node (lf 13892968591) (lf 9664266264) (lf 13892968591) (lf 13892968591)) (node (lf 135801968418983) (lf 954863182198407222) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218715) (lf 1044957722653294666) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050849) (lf 9003001990056021557284) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698127515) (lf 1135030261064368224) (lf 14698127515) (lf 14698127515)) (node (lf 97926681115941660810297348) (lf 105012488142856) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 101164197445640) (lf 7852564549) (lf 7852564549)) (node (lf 3457357) (lf 111063023042628) (lf 3457357) (lf 3457357))) (node (node (lf 6509830173) (lf 837765198671986716) (lf 6509830173) (lf 6509830173)) (node (lf 44535523139655) (lf 1099000914557960212) (lf 44535523139655) (lf 44535523139655)) (node (lf 7718199347) (lf 1098955282677530636) (lf 7718199347) (lf 7718199347)) (node (lf 3506559) (lf 120952453726276) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1188989884648439812) (lf 963877534855512118) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 846771849111306380) (lf 954865387127341114) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101255893) (lf 1004411581171810364) (lf 15101255893) (lf 15101255893)) (node (lf 16846119099) (lf 8117333094534983532580) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013723795) (lf 11678318736) (lf 12013723795) (lf 12013723795)) (node (lf 11585104750433446281242) (lf 1135024762163740744) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 794719) (lf 1044956066809110620) (lf 794719) (lf 794719)) (node (lf 3473689) (lf 1098969576328790054) (lf 3473689) (lf 3473689))) (node (node (lf 85837127663781805736230924) (lf 11678351384) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1035945575395639430) (lf 122604942295052) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 891787498379329544) (lf 15638257831) (lf 15638257831)) (node (lf 3490135) (lf 127555697705040) (lf 3490135) (lf 3490135))) (node (node (lf 1315106069256880132) (lf 1134992876326420508) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 53331750412361) (lf 990896932388569124) (lf 53331750412361) (lf 53331750412361)) (node (lf 112434676557187077582389332) (lf 828752501322055700) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 11544059928) (lf 108858899562566) (lf 11544059928) (lf 11544059928))))) (node (node (node (node (lf 1204359) (lf 954870333855924252) (lf 120953527566416) (lf 1204359)) (node (lf 127005875364007) (lf 123156846411872) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605361377491) (lf 1044926379995160614) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 101165002424340) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624270987) (lf 963883583041880142) (lf 13624270987) (lf 13624270987)) (node (lf 1089971177395601554) (lf 1008923975818674262) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733373595) (lf 115455096930372) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606975708) (lf 7453331372673524531236) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1237015) (lf 102266259505210) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 8265123247394833252438) (lf 4094124061) (lf 4094124061)) (node (lf 876647) (lf 7305577260705321746440) (lf 876647) (lf 876647)) (node (lf 3326251) (lf 9002857882564526833714) (lf 3326251) (lf 3326251))) (node (node (lf 8117414157133615890572) (lf 119852807815192) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1053962173398212802) (lf 747678908379611156) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742763) (lf 8117234002149041668108) (lf 7315742763) (lf 7315742763)) (node (lf 3408241) (lf 8560181066288524214332) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630618117) (lf 113262785298510) (lf 4630618117) (lf 4630618117)) (node (lf 828755251310133384) (lf 123156577386568) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 64327672045637) (lf 105015306387506) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554793) (lf 945837291111743508) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 774704907479523466) (lf 1117012567442522202) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1387172460931350548) (lf 117659421818952) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 68725718605853) (lf 1004423676470984774) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105535) (lf 891802893421166628) (lf 2105535) (lf 2105535))) (node (node (lf 1261021641035644936) (lf 123154966773832) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1564859) (lf 1004393985495842824) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 828760197098258440) (lf 1925283) (lf 1925283)) (node (lf 3178821) (lf 9003056040948131495986) (lf 3178821) (lf 3178821))) (node (node (lf 1269911) (lf 1116985077034582044) (lf 1269911) (lf 1269911)) (node (lf 5436383245) (lf 81370236452884) (lf 5436383245) (lf 5436383245)) (node (lf 16040911023) (lf 1044936278015803404) (lf 16040911023) (lf 16040911023)) (node (lf 3219847) (lf 909835981346619460) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 117659422449750) (lf 9597689991) (lf 9597689991)) (node (lf 8633913991695816810658) (lf 123156980662368) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 134705007206549) (lf 122609103994954) (lf 134705007206549) (lf 134705007206549)) (node (lf 9445854497302812360888) (lf 1044916484390387732) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 720655664502898824) (lf 119856431841304) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651826838) (lf 9150539925943575281722) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766813) (lf 115455096930384) (lf 139103053766813) (lf 139103053766813)) (node (lf 3187075) (lf 801731998506172454) (lf 3187075) (lf 3187075))) (node (node (lf 14698111115) (lf 819740897712504856) (lf 14698111115) (lf 14698111115)) (node (lf 43435608825863) (lf 666609717040283660) (lf 43435608825863) (lf 43435608825863)) (node (lf 15638241445) (lf 846751502105542664) (lf 15638241445) (lf 15638241445)) (node (lf 3162451) (lf 127555697705028) (lf 3162451) (lf 3162451))) (node (node (lf 10805813393) (lf 1116988375569465372) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717255) (lf 1004400584444756004) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 909804097791148044) (lf 16443662515) (lf 16443662515)) (node (lf 11544060048) (lf 990907372917112900) (lf 11544060048) (lf 11544060048)))) (node (node (node (lf 92918464454789) (lf 107214866546746) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384971407) (lf 116559775957064) (lf 131403384971407) (lf 131403384971407)) (node (lf 136354475983060) (lf 1044940129527726140) (lf 136354475983060) (lf 136354475983060)) (node (lf 68727329366109) (lf 7305712384087305895972) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161436819) (lf 117659019640918) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393267) (lf 1135030259721961544) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843423) (lf 1098999268176199772) (lf 1843423) (lf 1843423)) (node (lf 3391773) (lf 891806190077001770) (lf 3391773) (lf 3391773))) (node (node (lf 103914386186381) (lf 113261241024536) (lf 103914386186381) (lf 103914386186381)) (node (lf 40136939708425) (lf 909804096918732812) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 9002902895471056437256) (lf 16577781927) (lf 16577781927)) (node (lf 3490139) (lf 1098993770148298834) (lf 3490139) (lf 3490139))) (node (node (lf 774711505958748292) (lf 8043735265026314502172) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 663625) (lf 122606553235492) (lf 663625) (lf 663625)) (node (lf 139104933028069) (lf 738671708118220820) (lf 139104933028069) (lf 139104933028069)) (node (lf 107214597963800) (lf 1044943972449714246) (lf 107214597963800) (lf 107214597963800))))) (node (node (node (node (lf 1335435) (lf 1116999920441557020) (lf 134148204101712) (lf 1335435)) (node (lf 8486322021408760414342) (lf 102266259701818) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8929206034056162730178) (lf 1099000915765919782) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880279) (lf 990893083024130068) (lf 16577880279) (lf 16577880279))) (node (node (lf 1155085) (lf 963886881576763476) (lf 1155085) (lf 1155085)) (node (lf 4094058517) (lf 1117012565899018330) (lf 4094058517) (lf 4094058517)) (node (lf 9224371956933029675162) (lf 127550328922180) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139548161054572732) (lf 846766897147379748) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 5838921751) (lf 119858445549658) (lf 5838921751) (lf 5838921751)) (node (lf 1024061) (lf 9298167939321234718810) (lf 1024061) (lf 1024061)) (node (lf 106994141370981130044981282) (lf 9002677715489687502856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506487) (lf 1098976173398458418) (lf 3506487) (lf 3506487))) (node (node (lf 778273) (lf 981901273039798296) (lf 778273) (lf 778273)) (node (lf 8634058124478159274122) (lf 105015709696020) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 738667309266403340) (lf 16846250187) (lf 16846250187)) (node (lf 3506545) (lf 9002920938456868274236) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9463472261) (lf 119859855065178) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962452104) (lf 1135023665605214292) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12544308438262509879364) (lf 990889780932476978) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 136905775456441) (lf 1098959680724041748) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9731956875) (lf 1135030264486920288) (lf 9731956875) (lf 9731956875)) (node (lf 1396180759362289686) (lf 954876382377836622) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 8389402717) (lf 122608834936902) (lf 8389402717) (lf 8389402717)) (node (lf 2056383) (lf 909817291930681380) (lf 2056383) (lf 2056383))) (node (node (lf 1946378259) (lf 963886878154211412) (lf 1946378259) (lf 1946378259)) (node (lf 565315) (lf 101164197339144) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 8117369107938839773192) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 909830491170488380) (lf 3342661) (lf 3342661))) (node (node (lf 1237135) (lf 837764099160358940) (lf 1237135) (lf 1237135)) (node (lf 7315628101) (lf 990896931314827284) (lf 7315628101) (lf 7315628101)) (node (lf 7315726417) (lf 846753701128798220) (lf 7315726417) (lf 7315726417)) (node (lf 3441021) (lf 108858899480644) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11208351879) (lf 123158389964896) (lf 11208351879) (lf 11208351879)) (node (lf 103915460059301) (lf 100067101442102) (lf 103915460059301) (lf 103915460059301)) (node (lf 12618104422856248573974) (lf 120959098355804) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599027) (lf 8560235087493820203028) (lf 16980599027) (lf 16980599027))) (node (node (lf 87970662154376) (lf 92369446895644) (lf 87970662154376) (lf 87970662154376)) (node (lf 136351858475176) (lf 1008919572671742024) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103053717661) (lf 7248535632) (lf 139103053717661) (lf 139103053717661)) (node (lf 3178761) (lf 846767994779959334) (lf 3178761) (lf 3178761))) (node (node (lf 51129237020685) (lf 11678318616) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821732469624815622) (lf 1004393985764278284) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 891787497708224520) (lf 7449944167) (lf 7449944167)) (node (lf 3391829) (lf 1044943977549987910) (lf 3391829) (lf 3391829))) (node (node (lf 303139) (lf 837755297430192156) (lf 303139) (lf 303139)) (node (lf 1071978770998051014) (lf 1004406082002976804) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315699) (lf 1044912086343876620) (lf 16846315699) (lf 16846315699)) (node (lf 13087408200) (lf 120953527566404) (lf 13087408200) (lf 13087408200)))) (node (node (node (lf 92368171745412) (lf 1008913531397734458) (lf 92368171745412) (lf 92368171745412)) (node (lf 1071961176664260750) (lf 136350985551944) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16644833494) (lf 1098983325056270396) (lf 16644833494) (lf 16644833494)) (node (lf 14020088513050675347548) (lf 801730900873592868) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1946361877) (lf 138549740568700) (lf 1946361877) (lf 1946361877)) (node (lf 138001260109995) (lf 8265096221399022469198) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843297) (lf 127558314983528) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 891813893235064882) (lf 3522845) (lf 3522845))) (node (node (lf 121506840682645) (lf 123156845821976) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729796874309) (lf 1004423672578670604) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032777) (lf 1044909887320621064) (lf 8121032777) (lf 8121032777)) (node (lf 3440993) (lf 1099005864776204392) (lf 3440993) (lf 3440993))) (node (node (lf 1026915284114751620) (lf 8265105201110486532124) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50033618231379) (lf 860285396503117862) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040563618513108) (lf 747678906567671828) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 117658683621400) (lf 1044946171204337738) (lf 117658683621400) (lf 117658683621400)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 138551552344088) (lf 9003002010946742485066) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 100067102228534) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 102158438020456222074355730) (lf 1004411579695415334) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982748884) (lf 801722102096216084) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 2885804043) (lf 117660831105096) (lf 2885804043) (lf 2885804043)) (node (lf 3691405331) (lf 1117005968829251662) (lf 3691405331) (lf 3691405331)) (node (lf 67626072694859) (lf 111063492804676) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245789) (lf 909828290805055524) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 117108525670533) (lf 113261241565262) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150620029082) (lf 8265123242996786741326) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585320401457250336) (lf 630578719186059272) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326245) (lf 1098979476094484530) (lf 3326245) (lf 3326245))) (node (node (lf 121508719730837) (lf 116559910174744) (lf 121508719730837) (lf 121508719730837)) (node (lf 12101532530700077023240) (lf 76973062479884) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1117020816129425576) (lf 1044909887589253128) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162467) (lf 945859281344299068) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1089541) (lf 116561320149076) (lf 1099005860212736104) (lf 1089541)) (node (lf 101716168335497) (lf 136351120162936) (lf 101716168335497) (lf 101716168335497)) (node (lf 1744981) (lf 1044940128319766570) (lf 1744981) (lf 1744981)) (node (lf 9150697582724241866934) (lf 846758099175309332) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86321394720901) (lf 981902379597906006) (lf 86321394720901) (lf 86321394720901)) (node (lf 4093943829) (lf 100067235659830) (lf 4093943829) (lf 4093943829)) (node (lf 6510321755) (lf 134153237332036) (lf 6510321755) (lf 6510321755)) (node (lf 974959) (lf 990882084149559332) (lf 974959) (lf 974959))) (node (node (lf 14429905047) (lf 102264245649466) (lf 14429905047) (lf 14429905047)) (node (lf 139100906021021) (lf 115461539487826) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876131) (lf 738665111048454152) (lf 1876131) (lf 1876131)) (node (lf 3375425) (lf 990889780731052082) (lf 3375425) (lf 3375425))) (node (node (lf 778263) (lf 819747501627588636) (lf 778263) (lf 778263)) (node (lf 7315480645) (lf 105013293121556) (lf 7315480645) (lf 7315480645)) (node (lf 1024109) (lf 747674509326467084) (lf 1024109) (lf 1024109)) (node (lf 3408249) (lf 1098981670956695612) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074183301) (lf 138551552737404) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 1135043456814514296) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295916693) (lf 1099000916571226162) (lf 14295916693) (lf 14295916693)) (node (lf 16712114409) (lf 909808493958610964) (lf 16712114409) (lf 16712114409))) (node (node (lf 13892706443) (lf 11678122008) (lf 13892706443) (lf 13892706443)) (node (lf 101717107859607) (lf 1135023666007867476) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718556701) (lf 990902975072010314) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958079) (lf 1098968476817162276) (lf 1958079) (lf 1958079))) (node (node (lf 10537361555) (lf 1117010364996714582) (lf 10537361555) (lf 10537361555)) (node (lf 1663171) (lf 74773166686216) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 891813890416492552) (lf 7852630117) (lf 7852630117)) (node (lf 3457353) (lf 103366441926716) (lf 3457353) (lf 3457353))) (node (node (lf 1318945) (lf 1008900885000749084) (lf 1318945) (lf 1318945)) (node (lf 12249052440094292082700) (lf 81371108990996) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1990771) (lf 990868890010025996) (lf 1990771) (lf 1990771)) (node (lf 3383707) (lf 111057922768964) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7305658333200028598407) (lf 107214598111286) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103365704237220) (lf 1116992774689718326) (lf 103365704237220) (lf 103365704237220)) (node (lf 14430036119) (lf 134155385372788) (lf 14430036119) (lf 14430036119)) (node (lf 16846315707) (lf 9003056024455457079316) (lf 16846315707) (lf 16846315707))) (node (node (lf 10403094675) (lf 963856091828633628) (lf 10403094675) (lf 10403094675)) (node (lf 33539064487979) (lf 1135023662652096584) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135028616763703452) (lf 122609640243282) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3375385) (lf 1098969576328691750) (lf 3375385) (lf 3375385))) (node (node (lf 85837127663781805736280084) (lf 123156577386520) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035945575865442498) (lf 860290892316508172) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040927463) (lf 1044909887320522760) (lf 16040927463) (lf 16040927463)) (node (lf 3359063) (lf 111063023321162) (lf 3359063) (lf 3359063))) (node (node (lf 1400995) (lf 963856087936204828) (lf 1400995) (lf 1400995)) (node (lf 5436465225) (lf 105014366961700) (lf 5436465225) (lf 5436465225)) (node (lf 8389599349) (lf 1044912086612508684) (lf 8389599349) (lf 8389599349)) (node (lf 136352529252472) (lf 909835981749305414) (lf 136352529252472) (lf 136352529252472))))) (node (node (node (node (lf 1335429) (lf 878301993364799516) (lf 115455969345616) (lf 1335429)) (node (lf 100616656707719) (lf 116559776645204) (lf 100616656707719) (lf 100616656707719)) (node (lf 133605361361107) (lf 1004418176765280294) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147479) (lf 801722104780570644) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476770955) (lf 136352529055816) (lf 11476770955) (lf 11476770955)) (node (lf 133603213598867) (lf 1117009267364134996) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608357357895706) (lf 6375997508) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719037) (lf 101166076493860) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 116558232961156) (lf 136350985748600) (lf 116558232961156) (lf 116558232961156)) (node (lf 499771) (lf 8265123246295321624660) (lf 499771) (lf 499771)) (node (lf 843877) (lf 6567707497755597504520) (lf 843877) (lf 843877)) (node (lf 3162411) (lf 8117414167024857743410) (lf 3162411) (lf 3162411))) (node (node (lf 8117414157133615939732) (lf 102259413696536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 129207314800843) (lf 860277698713649172) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355080077480) (lf 7453151215494289850380) (lf 136355080077480) (lf 136355080077480)) (node (lf 3211625) (lf 1098981670956597308) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4630585349) (lf 11544059976) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160357) (lf 113260972589128) (lf 128105521160357) (lf 128105521160357)) (node (lf 64327135158341) (lf 122607895986226) (lf 64327135158341) (lf 64327135158341)) (node (lf 206716307161204) (lf 891794094777991188) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6346382602072256233604) (lf 1135024766928781398) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1387172460931465252) (lf 1008908582790103098) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 68725718605909) (lf 108864469598278) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105591) (lf 891802891542118436) (lf 2105591) (lf 2105591))) (node (node (lf 10330320810210796666888) (lf 116557896908872) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138551150198940) (lf 1004379691844468744) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892515) (lf 9002749773083725561864) (lf 1892515) (lf 1892515)) (node (lf 3506497) (lf 8560280139982768406578) (lf 3506497) (lf 3506497))) (node (node (lf 1319055) (lf 963862689703706652) (lf 1319055) (lf 1319055)) (node (lf 7315480589) (lf 909808494965243924) (lf 7315480589) (lf 7315480589)) (node (lf 16040943823) (lf 909828289194442764) (lf 16040943823) (lf 16040943823)) (node (lf 3506553) (lf 9003002003250161090620) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4764803079) (lf 11678277704) (lf 4764803079) (lf 4764803079)) (node (lf 102816082649227) (lf 113261376012366) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443482325) (lf 14966784068) (lf 16443482325) (lf 16443482325)) (node (lf 141303956185273) (lf 9002920916466635718676) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7600842263877932630150) (lf 113259361976344) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010591510958326464662) (lf 963870381587365942) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890977949) (lf 111063493083210) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249018081) (lf 1044925280752042020) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550627475) (lf 92369445945368) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 74774039224328) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 1098979473275912200) (lf 7852564517) (lf 7852564517)) (node (lf 3359055) (lf 12348686404) (lf 3359055) (lf 3359055))) (node (node (lf 270361) (lf 95667981189148) (lf 270361) (lf 270361)) (node (lf 100949364644900102929465414) (lf 860278799299035172) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577896691) (lf 891789697402585100) (lf 16577896691) (lf 16577896691)) (node (lf 3539327) (lf 127550328799300) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9740205143286557491204) (lf 981891933365026870) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103365704188044) (lf 1116994973712973882) (lf 103365704188044) (lf 103365704188044)) (node (lf 16711868629) (lf 103360469008444) (lf 16711868629) (lf 16711868629)) (node (lf 9298289549712696230074) (lf 828760198977306660) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161207443) (lf 102265856852026) (lf 14161207443) (lf 14161207443)) (node (lf 11585104750433446215706) (lf 1008926169741606984) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 778331) (lf 120959097733212) (lf 778331) (lf 778331)) (node (lf 3490073) (lf 1044926380263669798) (lf 3490073) (lf 3490073))) (node (node (lf 86322065875085) (lf 100067101294616) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 891789698409218060) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 8117459179931387346952) (lf 16040911047) (lf 16040911047)) (node (lf 3539287) (lf 12348915792) (lf 3539287) (lf 3539287))) (node (node (lf 95119098552453) (lf 7896134290838605381660) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436465225) (lf 1044940127917113380) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028083) (lf 6936714443421567451156) (lf 139104933028083) (lf 139104933028083)) (node (lf 13087637528) (lf 1098987168514834502) (lf 13087637528) (lf 13087637528))))) (node (node (node (node (lf 1335431) (lf 963877533110681628) (lf 1098999263142838352) (lf 1335431)) (node (lf 6715398561535624495238) (lf 136350985945208) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410953375891) (lf 105014501408806) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 909828289731313684) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476885643) (lf 1008919579315667022) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376418857106) (lf 1117010366875762774) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003407855819) (lf 120952655151172) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975676) (lf 846766895268331556) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1677910023) (lf 11678122056) (lf 1677910023) (lf 1677910023)) (node (lf 8389107771) (lf 9150593984532266614870) (lf 8389107771) (lf 8389107771)) (node (lf 942183) (lf 666607517010395144) (lf 942183) (lf 942183)) (node (lf 3424565) (lf 891810587452407858) (lf 3424565) (lf 3424565))) (node (node (lf 270363) (lf 123151745351704) (lf 270363) (lf 270363)) (node (lf 981897982089117834) (lf 1004393986301149204) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7181262891) (lf 666609717912698892) (lf 7181262891) (lf 7181262891)) (node (lf 3441009) (lf 909830484191166524) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2483200005) (lf 116559776604244) (lf 2483200005) (lf 2483200005)) (node (lf 1044936279962468516) (lf 138549740404808) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 51132995510293) (lf 1004411580500721714) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130805) (lf 990873288056537108) (lf 16712130805) (lf 16712130805))) (node (node (lf 774704907278172292) (lf 1135026965952036954) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1499191) (lf 123156980039752) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 1044943972181205062) (lf 6510321749) (lf 6510321749)) (node (lf 2056439) (lf 9002902910864219226148) (lf 2056439) (lf 2056439))) (node (node (lf 1261025489527685128) (lf 136349106503752) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1564855) (lf 860280996443275272) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 801715505026449416) (lf 1990851) (lf 1990851)) (node (lf 3195205) (lf 1098976173398786098) (lf 3195205) (lf 3195205))) (node (node (lf 1269903) (lf 1134999475544096796) (lf 1269903) (lf 1269903)) (node (lf 7315628113) (lf 122605479264276) (lf 7315628113) (lf 7315628113)) (node (lf 16040714415) (lf 101164465881100) (lf 16040714415) (lf 16040714415)) (node (lf 3375485) (lf 108857020432452) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10134560903) (lf 117660831826006) (lf 10134560903) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 136351120195704) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1098999269653364884) (lf 12819300432) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389615707) (lf 81371108868116) (lf 8389615707) (lf 8389615707))) (node (node (lf 79724123619464) (lf 123154966773784) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653868811560468630) (lf 9298113878533520130106) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218709) (lf 120952655151184) (lf 139103322218709) (lf 139103322218709)) (node (lf 3219847) (lf 801732000385220646) (lf 3219847) (lf 3219847))) (node (node (lf 14698373275) (lf 85766739034136) (lf 14698373275) (lf 14698373275)) (node (lf 47834057990151) (lf 1004384090159480844) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547813) (lf 8117414143935113560072) (lf 16443547813) (lf 16443547813)) (node (lf 3195219) (lf 12348915780) (lf 3195219) (lf 3195219))) (node (node (lf 15100813469) (lf 1135002774078980124) (lf 15100813469) (lf 15100813469)) (node (lf 113813078204559) (lf 105015709827108) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 9002920912068589207564) (lf 16577880275) (lf 16577880275)) (node (lf 13087637648) (lf 1044950569250865220) (lf 13087637648) (lf 13087637648)))) (node (node (node (lf 756683911430455428) (lf 927848738104918074) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384938639) (lf 117659287601224) (lf 131403384938639) (lf 131403384938639)) (node (lf 15034138836) (lf 105015977803836) (lf 15034138836) (lf 15034138836)) (node (lf 68727329366077) (lf 801730898994544676) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7748434236364146507923) (lf 119858042896474) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 1135043453861691464) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 1099000919389798492) (lf 1827035) (lf 1827035)) (node (lf 3440925) (lf 1044928579018293290) (lf 3440925) (lf 3440925))) (node (node (lf 121506572230797) (lf 116559775957016) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729796874311) (lf 76972189941772) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 909801896888844296) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 120958627971164) (lf 3318163) (lf 3318163))) (node (node (lf 1026915284316102818) (lf 8265096193911231774748) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 794705) (lf 1098983323445657636) (lf 794705) (lf 794705)) (node (lf 139104933028053) (lf 8560027921910960783380) (lf 139104933028053) (lf 139104933028053)) (node (lf 13086818328) (lf 9003056051943247773766) (lf 13086818328) (lf 13086818328))))) (node (node (node (node (lf 1597579) (lf 1135014318951071772) (lf 9003002015344788996178) (lf 1597579)) (node (lf 8486322024707295297670) (lf 11678318664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043744303020015894674) (lf 105015709876266) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880247) (lf 1044936278552674324) (lf 16577880247) (lf 16577880247))) (node (node (lf 1206980094170578948) (lf 981901280086278228) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 7852236851) (lf 1135026964408533082) (lf 7852236851) (lf 7852236851)) (node (lf 9224371956933029609626) (lf 127558314950724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609204125884) (lf 9002857874867945439268) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12282159251) (lf 123156980432992) (lf 12282159251) (lf 12282159251)) (node (lf 8389107741) (lf 105012488036360) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 6567779555349635563528) (lf 1892581) (lf 1892581)) (node (lf 3522871) (lf 8117459203021131530290) (lf 3522871) (lf 3522871))) (node (node (lf 221207) (lf 1008923970718318616) (lf 221207) (lf 221207)) (node (lf 5436432453) (lf 101165002645524) (lf 5436432453) (lf 5436432453)) (node (lf 16846250155) (lf 7453223273088327909388) (lf 16846250155) (lf 16846250155)) (node (lf 3178869) (lf 945859281344397372) (lf 3178869) (lf 3178869)))) (node (node (node (lf 10000343173) (lf 123156846370912) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 1135024765116842070) (lf 1400875) (lf 1400875)) (node (lf 12544308438262509879316) (lf 1044940128856637490) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130745) (lf 891794095449096212) (lf 16712130745) (lf 16712130745))) (node (node (lf 9731956871) (lf 1135043458626453624) (lf 9731956871) (lf 9731956871)) (node (lf 1396180759362191382) (lf 963886880167477332) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 6510321693) (lf 1098987173548294214) (lf 6510321693) (lf 6510321693)) (node (lf 2023663) (lf 945846087204864036) (lf 2023663) (lf 2023663))) (node (node (lf 1946378251) (lf 981901276663726164) (lf 1946378251) (lf 1946378251)) (node (lf 581699) (lf 860290892048072712) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 8560090965708674318344) (lf 7315726437) (lf 7315726437)) (node (lf 3162439) (lf 103366441697340) (lf 3162439) (lf 3162439))) (node (node (lf 1826967) (lf 94568469561372) (lf 1826967) (lf 1826967)) (node (lf 6241689613) (lf 1004423673115541524) (lf 6241689613) (lf 6241689613)) (node (lf 893033) (lf 846753703007846412) (lf 893033) (lf 893033)) (node (lf 3473789) (lf 1098987168514752580) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13355835527) (lf 136351120121976) (lf 13355835527) (lf 13355835527)) (node (lf 95119232770189) (lf 927841590339813430) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134471) (lf 127556168122472) (lf 14430134471) (lf 14430134471)) (node (lf 16980599019) (lf 9002956945263654748180) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 94568470151196) (lf 1204243) (lf 1204243)) (node (lf 16644513974) (lf 963886874261880904) (lf 16644513974) (lf 16644513974)) (node (lf 1135030266232520916) (lf 14966161488) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3211529) (lf 8117414160427787976742) (lf 3211529) (lf 3211529))) (node (node (lf 51131384569877) (lf 102265856147480) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821735768159698950) (lf 860280996711710732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986815079) (lf 909801896486141960) (lf 7986815079) (lf 7986815079)) (node (lf 3424597) (lf 108864000065606) (lf 3424597) (lf 3424597))) (node (node (lf 319523) (lf 7822257242551085383708) (lf 319523) (lf 319523)) (node (lf 999912930287337614) (lf 105014366863396) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16309182643) (lf 76973062357004) (lf 16309182643) (lf 16309182643)) (node (lf 113260637585486) (lf 1098999263142838340) (lf 113260637585486) (lf 113260637585486)))) (node (node (node (lf 92368641532038) (lf 1116999922454822970) (lf 92368641532038) (lf 92368641532038)) (node (lf 1071961176664227982) (lf 138550008840264) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16644833492) (lf 1099000917242314812) (lf 16644833492) (lf 16644833492)) (node (lf 14020088513050675347516) (lf 9002812838871671652388) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 46731190542357) (lf 11678351504) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260109979) (lf 8043744299713359953998) (lf 138001260109979) (lf 138001260109979)) (node (lf 1585320401457348688) (lf 1099005865245966440) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522847) (lf 101167015788594) (lf 3522847) (lf 3522847))) (node (node (lf 103914654638221) (lf 136350985551896) (lf 103914654638221) (lf 103914654638221)) (node (lf 44535120437257) (lf 1044940126306500620) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757368004680) (lf 74774039101448) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473761) (lf 134152767570028) (lf 3473761) (lf 3473761))) (node (node (lf 1368103) (lf 8265123215508996046876) (lf 1368103) (lf 1368103)) (node (lf 102158438020456222141603906) (lf 1004400584578973734) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982863588) (lf 747678907372978196) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 117660831105048) (lf 111057922818122) (lf 117660831105048) (lf 117660831105048)))))))
set_option maxRecDepth 524288 in
private def p33838 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa5a12dc1e704b50dbe1a2836e86d70d141b54367868a0d9a1b4c34506d10e661a3839887370d1c1cd44238692108a250c4f70941127627b849c893713dc24d449f89ee127a824c3472091143627a850ca29f0d148a7511f8692447a884c1e7221145ae2ab90d2a12f07a484b5087866e421a837c1e520dd45a62a985fea2cf036c02e821aa2cb04cc8b1c77d0dd71eac375516181d604428afc279019245760608076a2b700e41a651598a5617fa3b6c7830ed91c6e3d5871aa2af052c0c54219842e0864004851f03f54556228810ca2a715d42b68654a2a31b2413b81c4a29f01942bb836ea29b07a4331865d0531452e06480c500490d3619e834c8a0713b4281503b82a640ea8a4c66109aa1a62210c3490841451e0f180412242147c05c514583c615b486580090439450e0e583110282059a7eac4331fa93f5e21d84331fad450605e81c4a27f07343c281670dfb1ccc37e513d828a196c1fe848ca277198c182513984a20c12283c4ed0a0d44de27685030c5644d63be87a98f561ea2899c4ed039a12ec28151318ada161a6ebc3a70782375a80fce631fbe10c480f512f8d5e1adc34a44218bbe1082896c149014a062a7d4ce2d1f5210c47c7442181ea1082895c3470b4214ea183c335060d44a62ca80850a3a090c3c587158e4a1c52893c0eb0845449627c84f508f1448e358869aa243016410e511f89ee13e420e511d8aea15c43644ad5848e0c124fcc9f906222b5288dc663060d44661a484208f231e44370c7770dc1445e01f807ca22b0b54091807ca2270d142b5836aa2233efc7e483cd1fa5443e0f2856d04310c2619a8308a21b0cd43318308a217052c0c851098b42026c12c510783aa02ac06c427f867209fa0fec1e30aae07f2882c5430afd440e13d90fd8b6a16c429d424583c202141224dd39ba643f46e383a71bc943f66e990fd074a372a880c3810a860d3287fc1e304420b4c10f50fd8756374e6ea8dd3077a370287dc047021143e619a85d10baa0c2a87bc3ad07523f7287ac3350ba21754182408983c2022412250f383c6098c876473b8eee1cea878c5570bfd43be02281f4a1db01140fe50eb8c960b8a874c69321cf113c30050e58a5214ac33750e38a42148c337505b8aee416a1f0c4f501860f823cac7b90f761e52870c0c101b11a7e05580a50d3e017401250df8e1e1c0286ec5551d55436e2e08ea4a1b342ec36586c8a1af0d1427d84f906dd193e0ec90b88c7b18f432786c8a1ab022412140dd8b4e2a8a06bc0dd035e035a869c1e3008e07ea868d0d10a9e152c7f250d19d56151c75650cfa19e3f442a6901ca19f151c2a48fd2a19b03d421250cb8aaa02e2864c34500be03341b750c78582416a862c02520be0a3416950c3808a02e2860c091072d42fe27c9061004a051c0e2450589da14140b290bd8ef61bd63dd86f4a177197c32e853aa173030406d41f98b3216e205cc1e303f102d605a800b0171086e0f2821aa16f02441cc505b83ca416a6e8cdd11fa242bc7e04dd19ba20ea41d38dde9ba33ffc1e08dd0a16b16741cc8395003a199429d50b39ac235fc6bbc3a71aed42c633084d50d3542be1d783a71b8540be27d80cd205d42b6048839aa1571994207849ca1531354194869ca14f35846bf83c11a1142968528fd1077e377a852c3bd0786370a851ceeb0782369a850cddb202a0f047e6509f8182035a84ec72f0f031e0c3c0509b8086419c01250998cb6051417650978bbe03d414a41958b9e14ec30b86028327064c0d58194a12b1594029835ca12707b43dac06d0dbf1c0c3da86dea123062405b46e78ece1f1c373508f8daa1cd2846c0af02de05e40e2508b85ee0712844c17f01a602ba843c625024e0b4a842c5270a460bc414b50838c6a190436450818236183c83fc1370c6241f637787830f5d41ee229810ca0f306bc0d6827f0d7e0b5283bc1190c220afc31887190f8e1e920fbc6610939044e2aa81f6821b044c006810c8103023c057407f8102002403f50758b0a41ce31d90718c9a1b22835c34720d541be2b68229058e018410e506da0ce0422835c5a101360e62834c53b0b721744364506781ce03940e2504d83c608840fa502f8b6e0f8213ec33904f91e3e27d85b707c91a7e0b78179014a0714072878e8d3b1a74356869e8f1f0794058802502de05e4817475983d241323a1c4fb07c11cfe3bb87428dab1b5439f474d8f361d32387c7b30e1d1b6636c87588daf1b5c3c747418dae1d02385c7b50e1541962aa8fe084f30ce413c47118e161ed438847098f661c22831c1e303f9418609081250049417e091811f00494176330814d0939416e032821ca0b31c843e387b6a0af03a414a505580e601d401246078d6a1ac4124827c8c03181c2918600a0a7170c2e08f7aa0a335fc6b0904f877a35ea826c0e90baa0a52825c1ad036a0642824c149029a0e6a823d0471ece0f047a65047875e0ea47ab5045868e41147cd83c11f0541161d783a91f19410e79f8eff053e3dc2820c1af036e064281fc2c105bd07b60ee81eca07b0794295828b043d40ee35a86ad049a0c2281cc6b50d5a052c1835037a06e40e414f82a91cdd40e6748829b1e0d40de7408ef905463d2281ac5c10b863ec2819c3f507ee0fac56e503180ba40be03081c4a05b0884137502b80860442814c1d30675) (ReplayFast.packedGroup 6 0x417a935d10100f149a6144914aa4cf1d443bf5265828e04140c65263850a4262930c28505d9497e25c81d124b549760748290a4b7140c89e8680a4b3109422b5257a29609fa92ac349068e126a929c0cd04fd494630982bca49f40bc8848712a49b0054084524b82a20712924c6ad0d62127c923c1b70e854916081816c8dfb1bf43405243808602ba920c24904f948f6104827b04f21afc91e523f841209fc91ec1bd05a945ce1238713819a45ca003c0070e2548ee03481ff0af608ea91cd067021d481619a9204a46f00fc8808024a46b06dc06d52338b421d0a8bec1c901fe04e48be8164a41b073407f920d226548c60a684cf032148be074810ea45b0d2c07f8e32a45714842988602a45348a47d2521d849a4872914cdbd07823e12913c5a71f49489672b901d08763f42911c6fb0e5d488635c91a0a43f084c90ec2890049486e0a3814920a94866123910ca42f029c85f42ef82820bba90ac069026d484e0a3814900490bbe18c82eea423051c082818ea41f141c906d1630271482e35786b70d35481e3669206a41303ac223810ea40f198c34d52058cce0c1c901c5d90d9148060239062a3ff15fc8fec6d70e0547ee2cf825aa3f319ac18451f78cc2133434d51f5848e46840db910ca3e705041888168a3e31df43a28386a3df130428051ed848e1ab43588309036e46828f5c6b906110bbe32c82eea3d30d2c7e051e7a2ee141a8f2c1d30a0d478e34191e18f421ca28cdc6cd2335477e2839163026d47761a58fd0a3b709e413f85b104b14766383873ca3af0e347e0448f8cb60e3424751d58dea1ca419d51d3867645ec09b51d1a0be0b528e7c66d0941473605480a30049472e250849f2393102427451c786a2471630991c3823a11728e0c043016146f633391bca37f02fc06d51bd829e0a3c18551bb81b202f41cc8dd0a37303048d0c24704f91f0e2d384c90286195c1c686832342123a37bc6f70dd604ca37ec6fd0f8546de0ec80c301b546d612d8268a367030488351b180b2086a8a8d1510a0146be2b6821aa35b046c09b413182da45f409851ab829a127a8d4c5ad07a1469e2198fcaa34b15dc1b651a38cae123a8d0c7250f81467e0ab866d093d467607f8166a337136c8ccc1d70a19465e25e84fea32b073428051938e5e1e04283519189f2102482e518f818209f28c6c04103f5462e2fd8694a31342f40b4509da13a14028c3c5010f0a1cc419d5185807a460e04880b6a30316b41a883d2a2ff010488a517d8dea1ba28bdc6ef0e5d45e61a88386a2ef1e148bac731205145ce2db827ca24315b489051718ad6162a8b7c26321dd1b6636c8738a2a31a0c89ec7a10ef544e63c0916c8e2b1cec36d46ff8e2a1bfa894c047222b15540fd5103823604ca880c05500ae071203bc01300ed43fe02081f4a1ef03d42ef8296a1ab002400a8110a18b1e8434250b58dd604da857c09d01ad1a7e021869ea1430ce48a8508d80864232844c1e1225141e687f821a95ab0cdc86247cf866e44523e6c339220514160e685048f97429485047c989de44f23e3c33922711eee1d790f68f7300bc88047b386722b523d5c59721a91e6e0d890788f070e848574777807a42223bac34721691cce2a281ec84830784120424383c2090a1acc33f06b10d7619f835c840f077c103420383be080a102c1df040908060ef820088070d0c201435b867e0d6a1afc33f06bd0ffe1a183fe880f0d0c203440186861002245c4ef0915123e277848e87a313cc1e841a98e6606a2398c7330e611c7e399871e8de31ccc37847638f061d8a37dc7830df51d4e3c187528e4b1e0c3ba46ef8f061bba383c7250e0d1b8e39286e2800f1ddc00346e58eee1b923adc7770eb51e663cd87988ea31e6c3a847478f361d1a3afc7ab0ebd1c5e3d587168ed31eac3b447458f561d123d0c7bb0f711dce3dd87728ebb1eec3ae474b8f761d2a391c7bb0e451e1e3e387868ee31f1c3b847678f8e1d9a3a7c7c70e9d1c863e387208e331f1c38c47938f261e8228ec7b30a391b4e3d986d28eab1ecc3aa46ab8f9e1aaa3e2c7c90d551e2e3e686aa8f131f2c35547878f8a1aaa28ec7870a391bfe3c5851c8db71e2428e41a98dfe06a2003c6db000d1b4e3698006891b13bc246445b89e2116a22ec4f108b90f3e27983ce87a713cc1e944058686101227fc4ed09fd14062768500a2db074c28151478446451a8a2c225228944ee19a913a83ef13dc0fb51238d72448a890c1e5224144ae0f3912aa2370cd488d51278692449a863c577218d43b60f190eca1df078c87740898b2e0222860c347218143362ef90cca15b0d1c856411383c6044a85bc347216d425619f9094a15713dc855505d89aa4172826c047209909ee19c827a85030ce414041fb83c607ea0fac1e303e90f9627d83e484a7079c129425783ce095a12ac1e704a9126627b8498873b0d1c1ce4397868e0e5a1cac3470729415e0f4905687bf13ec1ef43dd89f60f721f1c4fb07c50b4619b82d085ab0cdc16a42d7866e0b5a20ec34908390c2e19a830a860b0cd41824303866a0c0a10ec1e50439087e0f2821e84b3079c12c429183d20a4214ac1e9052910961a48424883f0d2420f421783ca085a1b6c34506d911ae27c846a859f0cdc16742d3866e0b4a303c0c50c0d0a660f48298852707a4149429783d2)) (q (ReplayFast.packedGroup 6 0xa845e54b8f978a0a846204b5f85420ef461d4b51866a06243d1c693065d1d6e1d38b848e2b192c30146db8c9618022a3c7310f61077e5d985470e2a2d646098beb17be0cd419b83390522497414980df00362e3c29585c70a62148c2ea825b17ee2f4c5a886db065e06240ef8bed0cea2fc236dcbf717d62f7c5c7867103bf10c45f885950eb60cf410b81df0f461b6c2f685630c5216145f7475b88621d6c2028481074e42b45f24b5197ee2e3c1558bda8e2b151c609821703be0cd419b833926864d1c9a6829105264bbc00d85c70a62096c5af9345179633a4615833d08621654632822d045e2d4438a8cfe96bf4bbc9a6934316be2e7411785bf17812d7e19a833705220a4c29185310672006c12d85c725de4d342a38b5f16d243cc1558c6896bf10ec5af90f318412d7e19e821703be2d8c5af822d045e1654596871516fd308621d833d042e077c1558c49184208b41178595167e31d438ac7b90ac61c529a6d3471a024d0c6508bc508764d34630534f84be2f3a9a6c33d042e4bbc116822f169a33e402687b90ac61cd466cc7090409151e66c854d0a8e328266cc335066e4d142a48c1b1a012ece1418bb30aa2153c66c5341802602ca987c03d261d4c1e006801b01614c162e3829298b7148c295858497730cd419680ab065d2ece9a093431766304c983934d17720ab49a38337260a33fa5dcc1eb042e07fc62f8c5b167610c4156804d262631941ba855318a2191c2b58bb8a69b4c1c19a8337269a0ab460d8c64a69b4d1c9a682ad19fd4c1e5e0930717394d36119934b866e194c170534986fe4c4a9a3c335066e306a9a2c28319b14d0e19a833724b92ee611a858a97670cd419b925d2682304c19a833726862ee45d9842f18362f2a5d9c03b17660d3439e87070e652ece1be8bb2a6874d0401d82170ac60cd419b8339055a0a44149801b0b8e14c42ea825b18561ccc19e821703be1c0428e85951a014d061418335066e497466c82ad174d4cfe1c1804f00d9424e02c926e9727174c88c42179726424c10b5339830602da99ac6470b094c4e01793210699424e19b83390ada087c024910f045208ac112931317ae313459d8c510aa200ec1ba9092843331741de8c60842f2e4c10b93352672086299ec445223102262cb86ff01114cee3018629220908660f283370672086299cc221266f16fc630533598be079419b83390442086210bc217266a15142a18bdea66b326c2a88bee842f085c5c9533382364aac998d07d02654cbe248841ca65b0cdc16d532b809e01ba994c5310bfd11362e980eb089a4462993c009002a043a976c33725d94be638186d725f14c7614982910a56005410f4cd9866a0cdc6538c1b1869085e10b8c81193532e6047825a995f06241334c8199f20ecc66c4217990216fc5a68217044e3182640d313263a320465c9313076632ba98ed31d17cf2f7c5f883b317cd4c960279323805a424a990c73d0dc601b298fc37b009e1ed298ec02d06f6013c849531b8b42026c12d53198b2a147298bc22121a51b7e36f81eca62b1d6c3825313866e0ce4988c57700ca087a987c079261b004c05843598ac20d62985c49121594c2622f92eb80b60db260bc5d30bf9304e19a8337180303d42ef8298979f0cd419c92fa9727305c5c98bcf25d6300411785bf1825306e2ea829297fb006c0874b9397262ff460082a32602306a983c337260b194c16f53038aa6180a980c33725ff192c16f52fd830a40aa97dc08f04a54be61b9856122094bde2b5836ca5eb17340718402a5e71134978c0eb021d2e4e19a8337052649742ea8b93055a306a977c335066e0a4c1488523001a07ea976c2dd0d6a0cdc36182db0ca94bae19b82db18014ba602092e78aae07ea10bc3370672016410b52e58cb21e1a8ecd1d903d94b8e295836b25bd4b860f381e504f54b7e20c846aa0070ff41c684ad2005480e2ee9202a5bb196434152db9c323dc41568e88a48300948a59240a5b3076428652d78be617ec87e52d584fa09fc125820d0a7518ae307862aa5a744d431952d18c1e046c22e52cf82ae19b424e52cd817a02fc01252cb82824b2632c82eca58f0c9488652c58c460b5a961c4a7071a0fa47fd52c18c26047415f52bf898205a2391c7230f8944f689e8684a57b1df43bf87a90f324aee31886a70b894ae628392b30e3e1e1295bc44508d5426e04781e721354ad604780b6a31307340a184ab2312140a959c1190c220afa958c57d148d4abe093846aa55b074409b52ab8c1e18ba954c11923bd4a9e6e987bb1f860f0480240f381e603bc0e252a58b4e2a92951c40908f9280625e84bf094e2802950c5a713014a7e0e28115026d4a7625e84bf096e27ea94dc00b002601f28efc1d123bd4a660048013016d4a5e0e79295863a0cea949c33502960712948c4cf0a194a3e0a58308a467095c2d79232a51b16dc06683e2a4a30474928528b82f6419a944d25d206d4a1e3918728a50b0fdc1fa8af2a507052c88d52818baa180a2c7c4db03ae442a2c6c58d0a3e163a90cc14b243149fe1238308a4fb00f40575271a4e20544148527b809a081a929c5b724a549c684b9271052549e62cf8258825f067c097527781fa07240b35275839a0fdc8f752738cae1a0a37bc6f702d949c62ee849ca4df00fc03c42cf823e0b3a936c279049e) (ReplayFast.packedGroup 6 0x1c412240fb854209146598c28810f088c97440718d8a070c6038c6d05820a54149801505e209f410f404b8ac2158c2bd8c85009600d45b88c530685012e2b08563010e33046428381005e143c21d834d0e7a1b8c03885630ac2021c66082a5048a4e0c5a28c85070200bc287843b069a1cd43aa851701f6101409685610ac632140438cc1087603ec025812b09d6157c28b8381005e143c1a687350eaa0a941229383168a100c22e876f03521da42ae84890f11091627c84fb186d012e1c0850f00964c4a043cc730ac2158c6428381005e157c28785170a32146c27c84eb09f62edc5cb936f084e113c222834d196a2d1439a80e10eaa100c2028483090a32b49c79379025a04ac22e876f0352012c369808704894de69b78427190a0e04017850f069a1cf43718070a6df4e6c63953198c964de267bcc071967089c02c8c1298f706142704c37986e453c5ff4c738ac615846144b4589f213ec607914f19652cd627c84fb168a453c59a4c5389ee13ec1d390c1195930a627c84fb18a6453c6014b7189f213ec5b84c258e121b725f1c4f909f62f8a5e4c18302112efe0478256976f192c27a84f908a611d25abcb5717912eae160829296af00d45ab84f709f62eac1d08bb6976313dc27d809107392eae8608bb0955b03745e480dd1756037427d8aad09ee43041d38bb0959313d427b8aaf88a2138206ec0dd155a061427a84f709c2114406e4aad806a4dba359c187021907f60f0853f2631037601a86bb0d662efc06e86950d36155c9ba90f306524df45b240dd977e00d45c186c50d76070c27a81bb09ee03749b78ac903fa097c13e8309184a31cc9d585bf19e631ec6148c4305ce2ab42548aae83fb011c0fe8cf6a6df2e0c2df8b8899ef3094639cd0519ee19ec63f4c25984a19d433c8b89159231ea612cb7d19e619dc6398ac984c6060c1994a9f852a0c2a06ecbbf006a2e0c06e8ac9184a2a7a564c6c5038613dc2df8b8904be09f45644c2589f213dc2df8b890686098c12f8cfd18f630a46698c2503c20d041a490cd26de310c65285c705ce150c0444ce7826632f68bd833a81bb2e0c90085210a464dbc06e8a9f8b7e33ca06ec4f509ee13ec1ca8a9f184a129c06e4c2599a6120c6734bbf977e2f2401a8b5709ee13ec86083ab17612eb6222911e806b00d49dc803527464eea122cc25229e2fea01acb83006a150c652403597062eb45e493b717ea4e5c673938f185232f41a1809d09ee13ec1ca8591194a00d41228735069a0efc2178cf31a0a4e2c9c9424583c209129c0c01b02210d0e27c84fb0ac615849d8424586861c3c28e82450b9a17241728c432756341265ed381197a0dcc65253b7975a4edc5e493b987762eda9dbd3b727724eee1e083c319314ee667983bf19494ede5c18451275a1c14372803309ea13dc27d839709c2020c0ac809ea76b03a408453ad80661cca5d6d3ad175a4e8e22893a2a767158c0268204a76332f48a78c18a717061c27a84f708aa4e2a5f1c5630ac22f448a78be2975b2ec41d78bc8972f13e427d85630ac22e5c8a78baca75b4eb41df93b0995b13e427d85630ac230248a78caca7630eb46454c8589f213ec2b18561180a453c64253af80b201f2660c4f909f630748a78cc0a6df13e427b936ea75b33241d48c98996b13e427d85630ac230448a78cb4a75717549d4c0e9052d4e9e116918c99fb13dc27d90c0993f1ea43c44b83993e2e0c67e53a5884e4e8e27a84f908ed4e8689a8630a73f4594281539d84c64e129b5c44726d5435e02d90d6a737192c892539989f213ec9b05391889e4e429cbc4f909ee13ec1cb8395003614c4212539586160cba9c9c26b26e94e4627a84f709bd4e3e27b84fb271b026c2d0839ca7171a4c27153898baa0a5a666c44f0d2d2e0e5c183a719994e1e3d48630a70b155c876538389f213dc9b2538189f213dc27d836706d214a4009839ca6ff0bc4195537d821a1aec0df86b30d8243ec34a80e90aae17dc98b937b85ae0b7a9bcc4f509f211f29bbc2d505254dd602381fc970713dc27d90c117060f0467e537386521a6a391c65b0e46498a9b8d1e10d014dbe0758424a6db18a423c536b89f213dc9b3536981d243ea88fc5d3223d4d9e075841ea6cb0d24866536389ea13e4314847c96e32dc48a78b5ca6c3016c1b4535f8cda055c184535d897a18bc89a8502a6b707940f18236a34b01948d2535987f20fc44f1533d81e64cf29abc2c1207a0a5268fc0530409343e967849d029a0cba686cd0f05460a946864d0f9a1e0ab468f535585ca0cba9a9c66109314d46310853aa69b14a410d53458b420e6a977c32904dd449e0a684a099ff11fc30c847699d318a423f4c4585e20a5a610c7190e4e0cea609c2c104392fde2b0837b0afd1c0e38181ec97df0b0414a4bed8c5211ea5f5c625255d2f9600983988b1f0c9c2c74bc5806600b46834bc1849a054c1814bbd80860444385c01b016d1c0e385870297470cd40c387a297334c045b14b538922449a5a8cbe703be2d445a9829b05422e8a5a9cb99054e30c25a8cbe703be2d445b082a116a52d465f38be503be2d425d9c33b16bf151c3174b5196a22d7a5c7c7a50c612d7e5d98bc096a32d445c78b5f177a0ef45e24be597ce077c61a82a1174d2f4e00d80b29797192c8744bc197320ab46224bb38546))) (q (q (ReplayFast.packedGroup 6 0x3cce90f933d1e663a3c2aa8f7aa67b154c2ab8ece9e67487c99e86b90d621a5c99f8f331da63aac76782331a5a148c11486c70d8a4de49d1827527264e9418e831b05560a7c4e58df926fa39f29d2c6b90d621a5c53853a38a42147c2dc825711fe2964061808f063e03540ea89b8a73718449cbc5c50c621ea43cb5393920a4e0e1bf8ec4a6f34e0c947937913720c7c52c5383a7064e2c52c831314954e2e0608278a707244418989029e671ae435886970aaa409c2aa82210a461b1c35c86c514e24dbc9bc8275063a244418d82ab053e272c7328f3326fb052c0ea9057058607129bcc309036e09e29b7c31d14b14cfe90f933d267e4d8c767536d8efe4dae3cc85c4a6c7194c2c6533f8aaa47bc81382ab1cc94cf67d885551d39487e2df921ea657179c7a4521fa43e4c862e18f6ea5db09cc2dc4a71863a0c3c53852e394320c4c504521f8b7e487a96fc0c11b3f075406d4d9d9b3e3a8c1d78d9c9b3f0f041d38d9ea5ab0ecc1dd8d9c8f071e0c6e883b31f05487e90f9267257d4b2e04780b2a57f170c76252af802601e2933c221045a170c9338eeaa52306ac0db80d4a4eb3f9480583a91bd1499e6bf8c251fa1492e0768294a48717ac989521f8b7e487a920ce9307663a5a90fc5c3243e3b12612c02f070201349d98c2500d948c60ea818aa43f170c2df8fa50d721ac42ab869724330c7450c520f80b60daa8f9c5f50d2d456e290851f22b547be02381f4a3b3075406a518194320c7c4d1517f809a4c828adc2730436004c12b513d8d720c141838273012e095a88fc5230a3e0b04609801505311a7e0f2869e975b2eb499e40898682022286bd2e12481433687e92d4a1970744907505d83d2487a56ac53715a9405e0e692be890712ac2414fbb806607b2095c5430255123e0a2848e9f330fbc8c04c37845630da5d8c12317611c5631287149e6b00b43994bc580762f12792c61d25bd391618c92ca9c130c9490c4d7183ae4a426b3c1d7246135760e691ee8f8f19ac3e347b9867a1ee23d5c1e10f5530160208c0481bb03e406e4cf789ee4172660c1ab036e036265ac37706fa3a82659c32d195b0ccc0a5830a99230ecc6a44c85810a16541214c7389220e6a636d1db04a50446833811098a700fc0874c378aa6191c8984c298ace15a43644c1d8c220af260cc2350aaa08ea608c323048e4d7a607c08f011609f2604c50124ce0f4a603c5a7227a49d2602c2312195300e0a6849c97ff14b4292858497f7018c1b44bf5802a04849714be38b320e725eac56f06d52f4602f81c49763083c16a47ff83aa02fc0e247fd97621ff458b837b0ffd1ff65d887fd1ac20ddc6b34bb197a22c5c5d887fe97a31ff46ae4bb1962e0e0c7db47ff8ffe3f3a58bc37f162d2e5e1b9837d1d5d2dc65b8837306e2406a5b8cff706fa3fba5aec56304092d165a282a1055a3cb25a2ce590546382a59acb3505460a847224b359c120ab47924b2f965e3cd41568e0c965f0a8c1508e66962f0e041ba8fea8fff0e0c1bc8fba8ffb1ff46be83731ad91ff61be83711ae11e4e118917e8f1345ac869855525d91cf690182968e7313ec06181c48e6f073c0994715888a4aba383c7fd0ffe14ea371c1cb039e230236bc6d7077a0e9c7cc46d79f120eac7c1459389da13c458b45918b42026c26a839a8abf394c76082ad202d15762d7853a8ab714340d581af093e1ae43a1451d813212541cd451b811e096228cc6b10d721a5228bc4f7249512260ec80d88907050c2414485839a059a241c1cd02d10d760e591f2867f0ab41528bd482570dcc8ad40878306023c1309242806300c40438ca481f717542ff4087806216f46484031806200ec2a1812b06e64e94025d1d9069900c619f812b06e6150c07d857b00622d6c5b28aad010e08849d28039165e0d3439a873d0e6e1b5437186d706b900c609583730096150c2bd803500624e941a687370dae4d8c2bf435d809615fc31480f90bc613d40d981bb009e4cac99f835d025a4aac89287af089e1e040c6850701fa26ca201d2ab0ece1e9219fc57b0b7e0cfc5ab8bb718c50cfe19f85bf02560dcc2a18039274a0d3439e870703da2fd219fc5bf01f6011463181fd8aae08840fd40fb8af607f45ab936b181e03ec2418c1d085e301207dc57b03fa2d5c01a8b5d155a2f449b58c0f0a8a0774095833f0096121460e85c9180a0dcc201834d0e6a147407d8c18890b15ec0fe8b5709072edc60141fd890630740fe91250c96300a241c1fd274a04ac60283730af6100c2a1834d0e721e4c2418c0f09ea13e42e484850ce24db42f64485980a07f427a84f709f6137c2428c1083fb30642418c0f274a04ac60283730af6100c2a1834d0e6a1224608844f183a17240fe83a7181107f6095833f00964e3c5fd81fd1831122660284f709f612161d28c09218230641e18b5c890713e427b8349219a2ffc24284450905121627c84f7069243345ff911f09070a9460e4405845a01f2201c03900762ab45e84343848e4b1a122c52303f506a62ab8714825716fc27c84fb276103ee2c8859317623022038c0e90221012e2bd855b0ac615840258b3521ae01c45568b5717c603ec12282a318522edc66040fb8ab6158c2b0804b166a30a486b8cf680e3158c2b0804b166a156c60380fb17c6088c8c680870a46330415582a51852) (ReplayFast.packedGroup 6 0x4abc01e80af255e1b1c362803d0eee49aa6d1ceab1b460ea475e53d780ae11aa96ad2d51d560ed46d153d5845a43fa9e6d11300124f32765c15706153a9e7538ebd1d560e947654e8780ca086a040c5b701023a1a9e4c0c5279134be6868d2e9843073c6104eaf9a4e3abc7524081a226002404050a18d721ac48505193836e464c13c53d39aea36241b98d6aa7a3018c233836ca4db0bcc14b5269a4d206f493652698d8e1b1435f81c524d20b5a9e7c1d10c2204649e74e879d0e422a9e7c5070efa4326375871b0f524f3a845c5b70d8e1b141b790c90026422a9e7cc1d02660a9431753c38b7e3f42732ce6527853a1e2db86c70d8a119c5ea801301923a1a9e6c0b701ad39962e185c11cc94f0e72b85bf1ca90ad608085e905694eee23b9387884611aa9c1c5e70c5d0fb60e783ed23cd4c8617882d685ef074428341f383e60bdc9dd52679d064e1c69040af82ea02ba86ec04324cd42561199362a117018c743d1db211609e239fc00921b51c4638882048e1b1c3439f90949cd7192c2ac4d2d8b4e29fa17bd3c31d0e07cc17b93630466160c1148d2d0b820c34290851f0d7e035c9a493210b72030c06d8a55038e479a696c2290b0608cc2a9853d21ba34b47698e6b009a4e0c53e85e92625462e8c58a0ea78707cc75ad3cd1d694afe032836aa1b702340ba80b685ef0bdc4758233279a23ac1198eb5a57e3b3a17bc8ff0b6e23ac9e785530b0608a44878eb505ee1704482890f11fe16dc28f90db1d8e0d9c2f4846d12110bde2e0890511fe16dc36386b90d8a1ac486d8ec7222617a42f380130192018c484891123b609e434a84dd05ee076c0e24eb591d624142c1890f0aa6147c86e8d2d27863b4c1ba85e91d6a24242368366a79f23fc4758239041616dc5ea8905216b42d49e6c5c1279942d676790b51a594f362df8ec2a55f002c95753c3a0663b1286dcd2721b63abe1ba8eaea7773a3c2e08e88a567013c9894c2198424aca9c3c3751d09456e506915b14154d260ec85210a3e193c9dd521f8c621d1c3d6519385ee025c8ed515b86a2284285ac37b1d693df619d93870e553bbe0e791e683e707cc77785c1269215547b64db59eaa0f046da4f0381da07120fac1cf0676479c39593cb216907ce7438eef269207d40f9822d04421afc8ad862927863c0c90f896c9e074f0c74385571dde4d240fa8221045a07cc8ad8629061a073c19d872f0df6035c18685250a42147c35c86c50d6202748c985b901863df434a84a303123c0c4dc53c39d0e3bbc9a4915b0b824f0c46253c9811e09e29e1c30d039e0cec39587a923ce18cc318890d0bd2183c48493a388da242a040c1af02fe020413c515b83ea07cc11682210b820c34290915b279a0b649e4896f12da16dc060938b12ea4f0c195851b03aa4e8a9e1c30d05ee4f0c0e58951064e4a829e1c6c70d8a0cec8f3872b12fa1da40ec8471038a25cc4bc811527854f3635f8a57243f464c90f53c9861a0b640e7833b23ce1cac375871b27964f2409953cb82360464531847114c94f2608093c9054a4f2c239847114c2494454553cb94ca2a34928846f15294f262aa855720354f1e0ea81d9138d4f168b28506a787184c9dfc35108b9456e48782d9118a24040e791e706760464486872b08e61bac484810102654216283810122c907d60fa8041001a002487786bf11d60b6c94893a3035a0754195915b05ae42149c58a04a69316fc77750658266067c0b1502783a6479a781c0fd02d93bbe2aa8e871e063dec9a493bf045a035c2aa93bf045a361c1108eef009a155c81390650a7a40641bf9313084e10ec73293c1830604329a4c555277e08b46c382211dde01342ab9065061a14f481388ff0b6e241c9a4890f0bd24c4c1f79018a69316ac16c8901118a04640e7833b0e561cb437587990e6e171421d9348a6d74dac3d653bf83ea43bc02080d711d5456e28f86b922b6304c18553a3a7464ef60de80d4a777036c9dcc0c30b714ede1bd83811f794c86060938b01b6146c17881ad26f545de8bb916c8f231e4403650a189ae1a52781cf0326413cce35c86b111fe08241398f330d2a0624057832b0036023454f4f3384e61ae436286b10d7e0cb4199814b02fe3ccc850526783060424920c01b015d487e9c580c101aa0b7c0d681d526fe0b5a7bec32d066602847be51938a4a1484362938b0182146c04780b71efb05fc949905f05bd1bde07e81c90ded3cce925830a9e073a1c933830d21de07d402085c311d6281406080d5038e076419d919314293a1e90f8f3324823c0c35892410a421ae47be85530d2e169c52c8e830b6e0f041d38d9b216e3a1a9d0d3a10a0d4ec63078611153229a4093820905a93df69208e8c9e071ac435c85570d2e155c2aa85250d724ec42d38a1914e23df452c891106360aac14f89cb1c3e3c0c94780e904e6093c82a8c18a76315547a2537d8202270a920d2410aa6155c9be53a38a42147c363929101aa1ce406085b8a6fb1704761536f889e11fa99ec64b08fd490635c86b10d2e4df4920933d274619dc2ac823326dd4e9630886309d4f4e9475383ab1d454e961d383bd1d754e8e2e08ec6a4834df4920539380b6444a9bec6b90d621a5c99e822d26fa4e4c33b936f86364dbc48892df13954e4e2e0855520354df62aa933f8b823e8a99ec5a71431)) (q (ReplayFast.packedGroup 6 0xec6d5479791fe16dc3698dce8b4b0e1c2df851f010623fc2db920f0da62414483853d0b4a1e5c7dd87010e123ba41e88fea8f2f16fc47f85b70da637722d2c5bf11fe16dc3698273193d0e1e04188ff0b6e1b4c48280690a7a16ac2d2857b046608ac2e287970e8a0e1c5e287090e0207b40198db6978b23fc2db86d3120a241c1e88eea8f3b33643804673802a01e22d2c51f010623fc2db920f0da60f3c48243d186aa0d4c10243cf8ce640641b98fec810723fc2db85210a7a24143698bc503da1c0438783cf0b4a374483583990106031412183d104f10f3e604857b11fe16dc3698905120e16ac2e2879d0ea6377c6bf8fd107520dd41e74c0991fe16dc369890503d614f411c8273181216fc64fcddd1dee3eec86f8c84981316dc0f5823904162f546bf901906f63fb21e8c5b704e6082c5ea83d09047361c7f083751fe91b4e36989048e971ae435886f9864e1a6a339cfd10b863f82101c5bf1afa3bdc01681ed0e021c3c3d590b71ff902be7e883751fd9020604080ef03e623fc10180ae89173d3c245803b0e05122e76d8f5b0793159468f40af807a148c35c86bf015e01e4957801500aa082c5d8927d23b6052c14a83068407089c119890511fe16dc369803d0a4614f436386b90d8a02bc03c92af0092005402a805724fa476c846814b060e399401b81ed0e021c2414a82b705b20804487857d1dd1020648288ff0b6e1b4c07781f303d6148c040823d046a15ec2a985830412243c480861125b6080c0218f32810303bc0f986f90101080e35c86b10b561a5c48885e71f4e338480e862d0ce6327a040c521120a07ac1e4890f0472154c3a588ff0b6e1b4c292853d0a3e1b1c36282df056e122c41190dd0102464c5a282c3038a09d41e88c0905ca49a401381ed0e021c3c38482410a2a080a604c32b065a062428c482391fe16dc36986b90d621a5c48885e7063a3e9a3a5c57d11fe16dc36986c70d721b140e381ab035a06bc13c851b011e423441189010e962312411c6b90d621afc16b82f10d2e24442f38e59054e3e9a3a5c611023218c43d287b10e321cc415e828306760c3418346f983d60f2447f86f384120b7a369c3ef120d122e77682a9055a3b7486e8dfe89073d3c6a4844986ea3d6a1e8cef31dea0dd469943c991fe16dc48285830472082c5ea87fc878f03c4936438983960c7c19d419985c63d52077c8eb01de066450a8a05018212221abc1cf07d60cec75b872b0e5e1cb40d287450ea61e641c483d1074e17120ccca050b6e28340608a0b01b207544ad819907d9077615390ca83330c6c4d141978ca639aa09fc1eb1a1a34741508d40827b0764358850c81df027447581f30a424fac50285b7141a03bc09e90b707d604fc4d181cb032e066418681dd0d26133426b92451426283c5de86f30df2050c1c681030ee21d341e38e4f085e122a0eec9a3032e1ae435886950bf6283c5de81031c3906664d186b90d621a5c2fd831b141e2ef40818e12827f076406085250d8e1ae436286b10142029c26d869b0d2a05d42fd85f5038a418423d413d91d607cc9f580ef03b228142db8a0d0182149429185210a3e1b1c35c86c5143204f44d19181027e0cc485b85a70f86284c0ab84a1093e071407984cb141e4464092812712b6087407f938b2136388209fca050b6e283491383ef141504f650c81d9140a16dc06085250a3e1b1c36280a1014e06642d3813f1e8e05d40e291d320c2422c09e413f83b2281406085250a3e4b8c949906106ce04f68ad8f5e81df28142db8a0d013a28540e983f101de04f44d193f127d21dec3c286f50e6204fc1869028827f1ae435886970bf60c6c507810302d504f650280c10a4a147c36386c503aa02840538199027a05d419381c523a6476a09eca070d721ac434b85f5142e4f3c4ad40ef940a16dc5068a1507e2074c411809d03d6077429e86b90b56286407789a3230213046ae90bd0ef21dec01b874f0dea07b424190170e02284c0d0813b027a04fc60483d10da60e2c1ab84a1093e472450840ef940a16dc50683f103a6030404e85250a46148436386b90d8a16ac0ea80a1014e42dc2d384bd0a021dec3bf874b0f320f242e2838d0af6284c2ac814d0942071424f80ef0892418488c41978d721ac425184c5231505ae0b5819702d94fc635c86b1094612ec8c553ed806e07b29f5c09d11d628142db8a0d27da0c349f583331346072c19d872f0f021bec9f48a15248a17d417152458a32428492253e987e214049f484bb0bf6283a9f5c0c10a4a4faa9f6ca05013a23ac0f985250d721ac49f689a303960c6c19d872f0e521bec3d093f114321a5c34d85fb248b128c9228a0ea7e3169c2648685055a05b29f7c4a30d354fb606093eb83aa0284053819905b54fa61f885011aba128c28c8a1883331b1c362905f252607148ed81470426009209cc6330f5e1bbc09ac139033204d29f3d2d30a0d4f960cf8166a17b13046ae90bd02d93b969f385c11ad23b949f28fbca7cf3edc7718d6127cb013c2b28204a7c70dac0648278a7c33a1c03285b717a94f7e22c847c9d7b148428f90e11d794f7623f847d088611aa9edc14f20a94f660c48332a7731c245ae526ba0a63dbc2df8f6ca3a7018410e4ebda772036275bc1cf23a539d65e585589be73adc6f982a51ce91dde04880b2815f) (q (ReplayFast.packedGroup 6 0x4b8e2f385eb15894afe2f58e68a2f745ec31952b983fe08da95bc65905d5411e3d487a1208d1d8e261834b020217ac95b84410ec61f0295bc4c30bd61a12823c5e7208d1ba6261834b020217ac3748132a547179c922521f88fa487c23f4edb94ea040476d9296a2eb1e1418e9174a4fb01a48ef526da52e0c742f38356a4d33db47ad83731e9d2dc65b88fe306ee3efa922c4bd03a2489e92d86a126b9487e2048beaa2cf46c48b351f3a52e17ac08084c306961cac3af8440a3a71ff495f8238a393155c7f243cb89860d2c1e5518b8bf64282374c4410eba1ba28c0c30d204d42760e784bd213a4a5a8bdce750d09456e48383e9121944fe998862e8e4713bc39150df8c221c8a21fc77d0ebe10fa86ed1650a01431607e8505278942f609382d6a1474f248ed508d81fa4df2845d13f0a013d8e10482369be734bc2e18b2f965e37cc7b18ed09a5f2d147638df5054a39da09fc13f1a5d4146733837d1c79411e33f86a10c5d3fae2be939a9a1334246ee83811b853d8e15282ad1cf53cce1b88ea8997b0fe465e470d8e1a0f22781c34b1f9d3bde0a78f03060d3bd65cb8ec29ddb075439c46e78dce04da3b5c4c1063e45da3a8c4dd0d31066e08c83510c2611743b5876f0ea21bc47cc819b026d3bae0ec90e123364f2405b4ee996e23f4a5cbcb971d493af608d8ebc8a0b067c2824ee5823230722d2c57d03a6169276dd17b0e6d3af61a8860f08b939d63d087a69cd7074495c4df3965e37da59acb351be538761a584c501fe38da6e7c4cd093d36be11c820905be08f252dc30f14b5369e18d89ba9abb0c6c8134a5f94ca297c1f890269a8315f483b4d339a4e3a941c08ec2997b15f42d240af815e35fa3cbd06702511dfe36386c50d7e0b5c376c2fb038916969b68506840712f454841f3839e03f418d8cbd0269077607881c481df030c3cb40818406149c04080ef03e61bb40ee8a4d044e4e2c0f581970b6e147c90786bf14fa0b7c4b981cf00d2357453b811b1d6e0aa4153933283bb149c37681f303d60fd40cb81dc86af431439441dd8a4e020407782030dda089c28f81dd12da25fc3bf85b72716483c2be80690d7e0b7c6ae89790c1e487c8bc41dd8a4e02040f980ef04061bb40ee82df0a3e16dc9078227271601a435f8d5d0b6e0d5c2df857d150e2a5c1a88fec86af16dc0e78357150e2a5c08d91790b4a04da1abc35705520a9c09c43578b6e073c8408a830b560d5a0eec1cf0a4e02040f980ef04061bb40ee81d9044e08cc03481eb0a421ae43588a570afa143475e90811cea2efc5298fa326f211b426d810d03eb29440808e6483bb01a46a082d91a6616dc6bb81dd12fa409c35c86b1061a0c748f9898083bb07740fa86b90d620c3418e91f31545350628f86bf1a6616dc9078d411aef0fbc1fc8a849a83089c699938b1a8225fc4be857d03a64e84308860f12de35744bc4d41846601a40e78d41154215f48408a951aba2994308811920fd35b683e81369abb089c293852517d6049c16b80f521ee093c82a4d4183d634c408a847f08fa4adc2ac4d3380d225b452a83f903bb07748134d3187f2477a376c52701de1bb42c1926a8ddb1bb49354d1f8b7e3d7c1b98f568f2f0234048873927a20f7a376c52701de080c0f9853d0a3e08ac3768a4d0b6e483c53983eb09151bb61fa852701de080c0f986ed045614f428f87971a3e295a3cbc52701de080c11581f30a7a147c3cb8d1f8b6e483c2454d0da08e36dc6d583a71b5d302633d86771ef12f162d38a988f2f149c04081d90af603bc03a807300d21494290851f0d8e16e44b680c3039e3af47b78f4f2102294c64f8091217e02da3bfc96d0b6e25d2376c22b0aa615ec03486b90d6216ac35f877f154225f452a81cf0b6e2a141f787971d6e04dc18686ed0dde1a5c3cc87af1546171433b86328f2f045408c82d514c91dfe115857b00d21afc1fc877f12fe477c08a811905aa299a3bfc1d307f21ae435885ab0d7e4e8428391e70efa1dfc18687a90f321a5c31985c50cee4ec452c4449a54611fa101c527010203bc0f981eb0a42147c35f80d726921d24101823d0b061e5c60485b90186036c0d684491afe35845e283d51aed11267b7844907aa33667a78c9f874e3d8a604c1eb046a1d2435f85b70182082c06d8bd5035a11245e2d3dd20a111262248f4e8f2f14847b78f4f149a16dc1d390b71ec51d263a483ef07f22a142db8a548e9329ec1f88a730b6e29321afc56506bd1c0e1c287370b4b1bc43a443d182ae053c2114203840608a42c185530a42147c35c93490b4a0f449a4853d0d7e16dc06093c925be036c0d68797279a2f146b68d611a6200ec38183c8978b00b40f687010e123b941ba93dd077a3fa23cbcd7f1fa20dd49e68fec8b4b4d2435c86b114f6293496f89bf12e63bbc186831f0d2e29fa101c5210a3e1ae49a4820307a316e45df8a550186036c0d581d51372074c8f3830d06220c24525420383d608e4290853d0b6e082c1398bd5040640646bf8fed070f00b498f8f34810704dc83e862e810307cc077808101050d5609382d486a71144359408391fe16dc48380830a7a147c48286d3241e0e1c2d2823304560d4c7dd87010e120d541e890a31dc50d5647f85b70da60f047db435391fe16dc3698905120e1e5c1aa83531b4e0814384870103da) (ReplayFast.packedGroup 6 0x183c41693970b4e2a22420c10d211a21042be834b1c71210652e89bf105f046430881c907d92086462890f120a15f42db890700da208448493a3105b2e3c75e48218afa1ae435885e90c661ec439881cf252e0cec488830d06361a6c26d88de8e93073c8ed45a58f52116c2f192aa87db04042f4913e80db084c040806d07da24344be85a50b6a16c450685b7150a1afc3a48a9506ce046c1a8882100d201d4416819b14c920b610482d905a2418c2ea8e851d6e0aa47b048218236073c2db8a850f36299430993bf0ede1c7c39886f124a20cec14e87368e93210441f85b70d7e48ec2378bf514ca04643a4806900ea415475b830d021e07cc4e393c7105d1d2654681cf0182367c4e380ff21091b7618d833a8b4b25f4550857d0b6a16142db85b1141a1afc0e785a50ea229bc54a8069210116960e78a650232296c3d787a50f621bbc38c87310e6e307414e833a87db0fb49f9806d0e92084c2d885b50b6e020435f85a50dba074c283877d0ed2208441680750fde25d442191c712f211bc5fa9055021e35748138951061a0754417c0a10292062a416c0c11b3e35744a8482183a6141c3be87450b6216d42db86b10d7e210c416882f00d225d44b7897904120b648bc82d10af62082417c96f0f37030410482d9046a1e6c8b2482da47625ba36ec5a507da4fcc060806d0e92084c2d885b50b6e02040e885070efa1bac3b486dd023220b48ef873700d2367c417908d227a17c422d482f8182367c237908c905b0464419853b238e20ec23791df0e6e20e403480ff1b3e202a36ec1d10a0e1e1439893f301821b7487e882d120620bc6cf49039b4e409a417c069204e20bc865482d818216c435f820905b24e2c16a879b05a20454145851b24fa035236ec349068a00444168beb04120b6441d811b20c608d40348d308b4b0fb40368749042616c42da85b701021afc0e985070efa1d143d485a50dba296c4bf46dd8b0a210c4b78a6f0ea225d44bf806912f215f48bc45a580da1d240e985070efa1ea41f685b7120616948138119278a1b7452dc57d2749240e04085b70b6a16c403683ed27e61d240e985070efa1da43d489030b0a084c35f875108f916960e985070efa1ea435c86b10b56299c52f857d0b4a0c3431985e30cee296a481c833106a14ec75e857d274a1f5e1a4834510762fac4164751841229bc093920f05ae347c5f543ed918a16dc036874903a6141c35f85b5042602042d887d712064db448087850e62241c08c83ed278a0c3435c86b1252a040418d891112121d4446f536d920e0b6491d836712160d447ad490380da1d240e985070efa1ea42db82130b6216d404086bf121e15f49d28901041211f4093890305ad48ee10482d906a901b60368a7aa3b703f4842c31b19cd29be0608209047243b483180d5001606b48ed828b05ad29ae2df8fbc94b71a5c534406d80da25ca417c30d01f2369c52d8101252e07540a5818f14c21374534406d80da20bc040890507ee4fcc0e885070f0a1cc42d885b514ba04649e28831204e14ec18686b90d624a5c07e810114fe26fc53a87518bde1d42417c2130b6216d404086bf04120b6416881e910620fdc29d828b279e29aa36ec0f9061a0c74187936d02022a9453781d50296063c26e8a8e80db20bc0e88a5d07ee29f4015c1191cd64aa43088507278a01343be802b0f5201b431893b90db920be0e882130b6216d404086bf041220c441783f714fa3bbc29d923b210a29da91dc12705ae0a2c1878a6aa2cb43b406a513d9aba271268fc1e90692177c29d4903920e0fc43eb902705160c3c4814a1984121e6a508ce6b255248ec9d248438fda1fbc29d48359086211429d4833906620d429d4a0d907e210429d4837906e20e429d4a0982ee02da410c5d50ca9123601e807c842712344ad85b50b6e084c2388367142211cc04085b514161624507811b1412347c4104a09839e1ae4358864b020204cc375872b06764a54186831b1432268c26d8698842712344ad8a0b0b6e285c2be821308da4de2109ca17141615f404085b50b12283c41082e1042611ea410c34b1ea9084e040882111d612340ec80c10d7e049c8b2846b0bbe0b5c109864f00fa00f406c448d94161d244ad80810b6e1ae43588a15141a208489e8a17091a17c41f6830d06360c744d18751143112364ad8749142a073c28387790ee2020441088eb141e282450384770b62049c8b2848d061a479a8b2c5b10b6a16dc35f93e106d64e2c16b80130516096289ec1cf0a0e1df43d486b90d6216ac2be8cbd1dde18cc33b913c88b7184c08e86b90d7e1da438d845aa27b0c342f1869714314216283877d0f52046c95582ab2789284e0e880ff22ca44ca504c5b7141a12961f881cf02324212246c6bf024e2fac1fd85df082a0b5c509913d094a282432d814509194de65089379171f183c3b38b8e8817102c23f53f383ce07949c553f1a11a25dc081895088b7116c92883fb05061782412c6930c011f5e3eb87d50a752086410882521f94fae30786309feb0d447fa53cd83a64f329f4c3130cb2179434040cf819e07129e7c30f204d4f3625e93b1863a461a86fca5d14d6437c53c539b864e1a5a9bec09304ad2bde57b85e915cd4de65068a171d7a28429b6c0fd13924f3c4dd535d894206d42355349820226b298fc3511f6d))))) (q (q (q (ReplayFast.packedGroup 6 0x3ba636386b90d8a1ac477450818b320e6283ec31b102141662ea90f09feb023404581c49fe303c417982909fd7017c1b54a09811a28227afc59b04ad3c0e14292509dd7025c0e24ee9a23a087a76dc16f016d26161f389849d7b06ac91a4e418b3242da6cfc069215d347e2f18632908306b44204cbda0b24b725e2c4bb21b92eb608d860f07d92e3e307811b266218c24edc0fd0202276a5b8c5e514d5102e205846a805707440154a9d823218448644a9989761f1254bc4a308ad2a4e0f482d69517159c2c44a89802e0daa36ec1cb0db92a1e5b88ee895070f9c8f44a818d6213648cc4a778a5614c42dc47b581fa0c6c3da475189e6123c32d87508f6b07243da4a73824e11ea537c0ff039e0c7c26387b586761cac39786eb0df61ed2535c1190c2244fa52dc31b2051284e3b58aa09423134485549bd86360c3c4de4a0d85a60b44091821a92eb0c74951483381fa20ca483c1bd01b521060de80d88e974a5c2f38b5e82cb07442839135142101b6036816512d90cc62f385a726d618b20b2c74b02ca11cc0b28331233601b45268a5107ea26e4086922c866301b45288a4d14b2169c1a583f51fa105960b2874b0d721ac4420833109ba17dc34a49038e624a5a422c5330b712106198806d14a2040452a81d1140a05941fb85070efa1d7c375874b0d721ac4099811914920b6452684b70696110470a8f530bc6061c34b433180da29540e883f70a0e1e14398929714b105960368a5502ca01b44dc81d10e9603f41fb85070efa1bac237910314a5059603689b914aa2944899877b0dea12ec07f81d1066248345098069033e42bc0b2482183a2040425c939e8f37458c281474b866201b436386b10e9614ac29885370a7216e40618a050f36076428680db01b201cc03a80ef016e136485f847a8f3701b452b8a5503a21e6c3a585ab08fe210452c85a71041210635c86b109ba17cc34a479b80da1e6c52b483389821f12418c04302111d2e19886b10e9621040ea883109b21432418c06d14aa07440368a5710821d2c41884dd03a220cc28c483180da295c52c85e710612106040874b108201b44dc81c914ae03f442290a10bc611b49998a52908b26e452b83330bfe29642f383210b4e3eca420c06d14ae1e6c52a483d83ca07a416848378b362efa3cdc06d137207243cd88338bc620c60368a4d07ee15f49f34821997a29323cdc06d137207243cd8a5901fa202c18684bf0f89202e35c86b10d2d1e6e190879a8f8b0724281877d0ef61bac37a87b5a7ca04ca3cdc4c10ee7179c91347518ee61f123a5c06d14a2295c04086030bd201b452b8081149a15f41a58fe30e07159c2c245a5822e15f42aec02d0f6a3cd2198c06d11fd0ac62d9855c8427179431741318e561c5c158406d80da0cc4239833100da04c4109445b8022007c05b42138b6a16dc238897512e625dc1b3897907de0d441a58fb68263084c03685a503b24fcc06083310b6216d42db80810d8e1ae4358847106ce04c422d83f50e061d2c26d86950bde2eb441988370a7633dc08083510022008c41e810f095a39023a5c5b50b6e11c41b381d927e6030436386b90d8a1ac43a585ef0d2e193c06c807300ea436c05b8eeb038a006c10481288e9716c42da85b7106620dc29d83510022202c36980ff069638ba381c5b108e216dc545883b150643f41a585ef0a3213341ca91d71525116e040821300da13f419885a508e204c43a8811b0b6e0fd42da836708b62a24548835102020d2c535870288b716d42d893f302361e6c2db845b06a21d2c540445b8e96169c94b8f5f0e560b64325845b14c11e6e41b853b108e073c374475195162a643a5c1cf02024a5c39586eb026a04cc034879b27951b4e36386c5022104c623893f3106229dc87e8131137e1b4c2f784db0a311b4e08d8edb14fd04c62388a7702364fcc41890fd039e29d40ec80c10d721ac407f86d314fe17bc34b84c5061a193c06c8069013a04c2369c11b1db516960368331121216dc48385b5120a1b4c1a5847106ce4c7c48543318b6a0204109806d104216149f985b70e960cc42d289730afa1fbc4ba8a0d130211b42d383671fea25e2198c5b10b6a16dc35c8a7d150e211441a8a0d154a4a94198846d09b20d9c54b83511fe212c454e840f18050cc655289c9063e1f0c2648331153916962da858503b216942db85ab08da1d44358882d89ae14323a8c3f50afa240c5e290188b4b16d42c293f30d7e20c40e790fd141a29fc2368a7702361d4452e85a50e564a523a8ca6f00d20c7475b4331899642ac7d6815706611d2e3a58a7d0b6e2a1c1f78a8f010216d42c2834b27863c0a3a5c5b5010216143a589730afa0fd478189768e9716d4040821300da20842c285b10b6e1ae435885ab0d7e21043a5857d07ea3c0c1fa857d106e2a040e7882d15161d445308feb14b6169c3d88a910e62136c19d830d0d351d2e2d885b50b0a4fcc2db86b90d6216ac35f883114e629d487e84f314ce29fc26d847b0d361a543a58751061a174c60190de94cf130c2d3926c9083020410988210b6216d42c285b70d7e21042be83f51e06299a54ad07d0e6d299e2be88371502270c4168a8b0ea2298408c87489083020410988210b6216d42c293f30b6e1afc41890fd10821d4423d4841908229d252fd1e10675283696b90a09207) (ReplayFast.packedGroup 6 0x44d45ff85670b0a149c986932b03ae1ac403680a5015a08bc11486bf05be417c98f877f04ce0624286477f8b5e32e490e80cb0efd4cae986913517fe159c2c285270a4649f41198229045e01b405280ad0d7e0b7c23f847d20be4cac98f80251b0e041407a82670312115a995c0cb20c20d8e1b18066a0cb072407e9064a61b027409c88c7253f238407e87492377067c86f46df91c2476c48d406f8dbe01ba8c5c00f003a02c28a0c5c320ed36d6004930c93ab4c1c14b498b832211440c543e787ce0fa41f9888293131ae435f935c89173d3c7448551091526161b98b3492ab1b1c36280ed03b9211635c86b106521a6c34b84dd0c05102e35c86b109b64dca09cc985081601b44aa813903aa26248c5884493132554420498580da04e44a9c0c3220d211603a826904de211436386c5254a4dbc8a041398272255468f8a77226626244ea830d0816262c89a81d900da16ac4a9833b0e5a1e6494f8983130a15f42e28db5045a09a42cd91baa53f04e44aa8d1f14ee44cc4c489d5061a102c4a9833b0e561bac0368325231625540ec840b00d201b436386c504d24a949b780bd253d262684289550272347c205806d00ea2624197918b10893d160a993da93ab1ae435886970d36135c3014845908a458c35f82690b36093417889d52655347e0ec80c301b1275611382df20be0b5a4c4c26f0f2608b47a385bf1e8904e64c581391312260c0e9857d07f2141c3c2873126f627541868d1ea6f7074c842833a8273102c4c5806902722754186937b03e6274a9cbc2d3044e0b5a9bdceef0b86347a9b7c0972549275635c86b10d2e4dbc34d41398816262c036895500d204e48c5826f061a275209ccab7159615f42f3813901fa274a4eaceef22ee0fe455d84c1139d262e2058069131607cc4ea532ba26a16e42b8823692ab102c4aa918b8f26276e116926a92ab102c9cb806d014601cc4aa89db036a3bdc8c586bf05a63ba411b518b881601b4051939713b63bdc0da86bf044e4dea77bc1e901e241524edc06d0816028c06980d1272e276c1308955015601d436386b90d8a1ac40e2918b1dee143416f8127058611ec18584d7065d3bde205807500da028c9cb89550d8e034436280d3038a3bdc8c5d35b046e417c9954ef78d8e102c06886c501a6071466cc47d024e0b7a4edc2671dee079c82a495588164e5c06880d300da028c055809d00ea01a436386b90d8a1ac435f857b18521c0c119822b226a4f9429085270a1a415425190671dee0c349f381c505aa145c09d814f215a0cbc8c58cd92746254c8ea81691efa0cec308872b12aa1bac4ed8134a7474e8c70b83a11c414f9e83093d108f60f7c26590aca72f0d149cb53e588160344069806d014602ac36386c50e0608cc5ff927d0a4e41548338ef7061a4f940e2814f065e146425192db22ee0fd455b53e5824211f277bc6c70d721b141338ef725494f3e796829b1d8d4f2e74b8f0b05463e9a15cc11905714f1e7d285bf1f454ef612f9331058208e29dcc3a91c754e8e4c580fd13a945462d39150a45b3b4c73ecdf9054a39f26c3d21d245a4a926becd7d0b8616fc6bf4d7d9afa17046c3539f8baa0a529cbc347108a4de606183dea6db0a8c707536b817e019a998c6b904c20c1c952532b80c23ba298fc22926f54a962cd825aa54740fc11c527d8aa61c0a91ac1d501560352916c01b052d475e2b78366a3a706b49de513d817e048c03351338a3e44ca783d027156d102e03686c70d62102c0ec80d7120e3af406d850d01561ce405f913517aa1ff48aa89cf1cca03f44c14ef9853a3c1a568cf491c260a9477c49538396073c4a9440b80da1afc23e847f01ae028c56885af0186102c48383df08d610241cd440b95a216bc2d9840b00da035c05180a9015611fc23e86b9068a0f549e8836308be3af4250913d0e06154c293802523a61ae435882670d2e096c27291d7060d474e38185530d72128423f806d04c2474c192830b09ca475e0748456a3a70c3435c86b1065e1a54251917713121ed44e9513d8d721afc11c823d03ca3ba401282c101ee41ec2f0855905612b46205806d01ae11fc23e86bf108a44d489e82390a5214d42cd890703fe099c8e9830d23ae11ac20691cd041e40cc56851d780ca2f52205c06d01ae028c054847d0d7e078c0f8870323ae16cc2d7890708160d141b182b1245a08ec56a8ee8a45b07c491682de88171afc20551d780da035c0f890f30e06097c0f180a3015211f435c86bf14ee21148308ebd061248d423590f723ae49aa91ac6bf17aa019400a823b052e475a579c24d065d102e235840b06920ac2568d02715a2265c6108af2959f046c08c8ace95ab2ec456a522da3ae489e0f4853b051a47324f0c30f06360c744f04907835a241a906ce471c6647a61d38e569e7b3cf47a383a71e714786134826f0646096a8edc11b0e91475e16f822105ad45e60848456a2cb07c42ac516383ce078c134513d8b7244d489e416d86361b74911816ca11b03a4846513d8ae208e289ac6c70d721b143588c290e0644ce29085b8a11b423496643e7912e0f9c4464d1fa2ee40a4251872b0a321ea468f4cd999b23dba881c31d2655437e0e5831b21931b74911816288271ae435f85370bc2104c012508d8a6e0a524e6c31b061e2732422c52d1089421618d831d13ad)) (q (ReplayFast.packedGroup 6 0x44a8b8c65322e1513e2e885cf0d9151362398604a897089c03f5449845244c2a23c5570c095116331830aa88742b433585a106114a1e32b84af0cf90bae94382eaa883185c30a853aa87f06f41f1543d8d961a5251dca3b146150ee1b391d7287315cc3645437985216129b9d3731ec150d68d2827f0b6e475aa19d2e1004a452c02c827ea8630794140405f80be0da273ace750cfd5066a0c8e54a85f174c20e542d846a15b42c24a6d861e29b2a15c57d0c61278e4f18fe2951314bc5445429863a29faa13c52b1fd501ee02d807a947715f451d5371863a4dc494b48458e561c9c38d8721108a0af2a12c5f72847137434e5421a3360fdc4a5403180622e0aa0fc56b0b1150761149362a837159c99a54199c660dcc71f4dd1868a3742515ca2b062226aa9f3caf5063e27a2934d26927ce3d541b88f5ca1bb166c86e4eb98aa23ae2a03c185280d20b6366882c9b9f19846e7523b8c3648ea5fac61d17e93eee2a58fba86ab18941aa4e878aee3a1a792c1211e494a0e1939282a7af016c9eb53e1807a50622b8c57127c11f3e3e782d5007a2102a0cd19b016d37462b7853a9b8337441d1c3a307660eec1d08dc0a82b5054a0bd41707660eec6d554179b620f047a754159ede3d5c1da8db6a82316dc1a394112101504e1d08f4c9f8f003400a807c9bab16641ca43a39baa0e8c1da8fc69bab372c1cf8dd4a823007487e540f87ee28d200bc00f002e01f2a06c05b17a9502e1b8837d1f2940862b783d5241d399e25984bf161d1eae1fa87aa9b8b10cc6e249e3a04210c473346d388a21b4a3d5c3eb13c51bfe06080d48b2f165c37f87aaa5db166c13550dd8ae24bb27fbc34b0afa0e347e24f7582322f160e680ff17893d460e890dc9da30e041ba8ff69d9f079c0f182669c3715347684e159c2a388c2178e1a9af342cc1cf83b31af13ae62a485431d9d360e2a2854b0aa23f826b1cec5074e3ae268ecd1d087610c47ba4d1d9eb210cc7a84d199ac6344c68c842f1a39358e6b1843b0862360a6b1cd6b0866358aa04c46b08f1501e021844b22c11c2e006870aa80b241c75e80db0e723faa517c3eb145d500e1fa83f7111550062d790ad26f14ffe7a78d4907023db29fece3906fe346a9fdd3fb1ab235441be8d54a7f74fec1c183811f094fee7c5837f1f454fe61398f5ea7ef0f540fc537b83d24dea9f2c5df27c94fd62a490d0a7cf49a41be83771e954dbe079841ea54f073c0e589569cb7396c2178e36a53f11ac23e525b8492028c134495983a6073c0e58958a33b11fc206847ca2f7091c0a583230611442e123832504cd255635c814f12aa0c2a777c26121c1374e07585e0881f103c2744357863a0d5c36e4b5f96be1b726b6c6c70d8a166c12d936f012607124bacc1d108b067c17647bb89a21a5236fc5e50972496a2c7cdd3254e1eec1e183bf1f8d151e2f38547252d0d5e26483568a8f151c319455d83ce078c132440ba1ee2faa15ac11b1ada4aaa159c45108fd04e6358806d056a102c09c86b90dbe0ca4159891f03ae163c26d819103261a64229814726de043c0f78264856704e403682b512421b7c15988c703a20fdc9f342b38d62231c19486b902960c1c14183f70d360744283877d0f521d7c38b84a309ba24642f48101088218cc86593c505660e0408b855c8dbf04e403682b50dbe0c3419189211246179c2d589150cb2211433f85bf0b824a7a422c5e70f7a1ea49fa46df88160ad409c89210dbe247c6b3892312ea245418b8923123a179c2d384b1108a45ea4bac40b056a04e403689210dbe247c6b381d71246179c35c928f049a442c2cd84d90c020e6c2d392748dbf25d446345a5898e467215ac13927ee238446389211dde4fe439587170f521b7c23689190bd20ad43a481f30b4a18ca9fcc91f07ee409a9fbc31b11c14fd64228632997b32f417751ab899e46aa986c03d016105b607e816ca4db1bd439492968eff046c37b440ba61a1ac409c877f123e102c0eb850d0946466c46389211246170493653ef869e2faa205c77f027201b4986891f081604e449089230b56211494f53bd854e396294fc5e70c661eb43cc85a70b89414e04782669b0f1e949c148458afa245a3edc6b90d62098c34b477f8efe4ef49ad81390fb6231c94f806d0d7e4c3405680a512ea0ca48298bb115aa417c1698d8704ce07c442253e7a3ce0c3c48a505382724a7c3bf891320a605929dec06d261a04e4463929f0efe0b7c35c897506521f6c35893bd061e4fbc8bb53bd8652029405686c70d721b1435889150fb2052c9479331277a487434d818122014f6e3d0867c92eb25d4491537b92aa009294fc139124148560748830a26b4c1c4184eef8dba23823bfc5670b0a148c09c927d226a3bbc3bf86bf242a2ec446387db0d7e20f404e806d0d8e4dec843846d27b64f945f583db253e02b405281d7217d4f9607a8422a7b7231c3588d71253d4e8e2668694a6f72484463891b08f6183c850874b12454dce6a783751eb13bbe03685670b0a07c409c877f1ddd3fbe7e98fef06ea3602777c917123e49f446383f51dde3a241548f70a42b1dfc2b3857b027201b4463858503e2248448981cf023241dc9d281ff0f5e08d4377921486bf014c1af535d807a01e24a1c5e70bd2250a474c31d063623a2995c1ab0a194c7e273850c8eff) (q (ReplayFast.packedGroup 6 0x60008aeb87622fca000c0010a7b14f464b48e7884e13c423d86cf0a1a4b640eb893109e20d2c47384c5192d2ba62138bec89bf13cc27884de927f11b427785ed162226743cf8069236e24fa56fccb706e2327224ac0c307c5000600084ef09e2268424a8026934313c427688b0892b000427984f1092a137e1fa8ada892b000424a84910996137c65484930a121334267850b09e226841ec86d315370fd456f46d395360ecc1dd8c9516d610cc5d480430da52a6e651842f19c9268627584f107c6070406186c90c7624f44a4c9490bca251a26fc5c3195213c46718cb7193a10bc1b88ade892b000427884ed09be1254458c3f515d5125624a8493092200042e18ca909d6142c28488b107ae0f544d093d125d607145928b27005e2c7a4d0c4eb0ad615cc59486c8916313ac1b3943b0ad62ca226fc001007313bc278802787ea2ba2000c001004e00e485694808073009c00084df00721b6604c839a89bf009c1a38049195213cc27784eb09da06b40d781b10a1622c458384df0c3a0f8c232836113422c3c21d842f177605f436c49a189da009c28584ef15de0dfc2e1846f13422c6c3cfc6a9033a069c83f46d989c6436423f461d8d7e0f5423544df804e13bc285844309be13840ea94208073009c00083950072117c30e81c10d8e0f8a30ec03908c6000427581c5012a31ca01cc027000232a427784eb0072114485683950f3e10bc1da8ae116420dc45b7846707ae071201ccca9004e000401c45ed89e613bc2768b0708da2bea01cd0ad073602543cf83b50a9a13ac5aa8b210072071436c846706e22dba013c0010b8632a427584910926125454d854d280e0e442f6846d0a16142423884cf0c3a2ca46718b790b86338c5948347009213ac9c0802720c207141eb83d908d6515c9a84027995215342e18027007e1b645c0c37f16952c9e2a68b27163e0dfc36c461d809213ac1d98b2b286d17b61a380011536501c2f6846f0c392de65e180390db20ed41b8837f170232dc5a5846717c118762e1804909da222ca4185850e0618742b58cc68bdb32a454d84910bda10bc1d98ce48f3f0ed45bc45ed95360ecc2488ce5153632a41da83b3170e17b42748189030a31e41558bc68bdb52143aa879f0b9215343388ce90bd9501e0008a9b216e0ecc1da8b869537124c2e1804909d632745928a9b0a1211c4a1b5381801e0084085507180164e0254dcadd195201242e18491153632542198ba9164a3274249800109d613b41c8888b280e41c2445c3f5111541c61a3861d20c211ac2b583d520e21612a03c04329012b7627984ed15b92a6e54d8cbb09a213b41fa8af50b4e328a30ec5690c3a14ea663d43f27b932ee2768ae387ea2b8a54dc4930b860124275850908e23274592943680032a6c248838f0a5200041d985c3009213cc2768cbb15bb0fd456e4cbb8a5211c42c28c9c8003170c65484f309e233ec6728ca30a9a10bca4287570e82331c36c8001005e0d6c5a7920f1975331e1b8837f19764e4c5a74a9b8a52170c0248a9b19f6331c2378584998f01242e18cfb194614a46548cc709de13b458784e1076a10ec5c38185178d2a6e29485c30092501c54d84710b0a331254dc4ef09da137c27083b3077650845b580ab1535501e27784ed08da48561fa8aee998f11c42c24cc587663272641c45f08861244639853108392ebe1bb8c8296eb10ec5ba8cc7198a501c5d74bc980862f22202c0410809012602485c119452fce1db8ca28a2f060c90a40498092145a29ec3b319e1145e1d983b119e101261da8bf31952145c29385250a4214f42759489290e10bc36c9485004e00bc01c87570e820d641d9839f178e32ec5958b4f19a206140248091216e00940728be0a90f128c29083b3073e521aa44c3b3170d2fce654851717e52d4e2258b52809313cc278804900b60d6c65d46d9885e1b625f9cbf3086a10bc1d983b5073e52225f9c53d076a0ec41d9839f17e6522436cc34d0db25212a44c521290f33c45c38cd126163392a42c4ef09e217241ff4bf38076520c2aa8bf2a9070ecc67d45178a42147c28b948306fe0df41b88b4b196e483c9e8805b290a2ca41da83b1073e2e046768ccb18d612548565485a6ba0ed45c054838a2e170c64e548196d60eec6514c6b81a61ce25f0c03d215a0f5c0488495038a034c05845178a2e328c1dd83b716d6325c5f0818503122ea41558c6a97c315545f082ad22aa2ea2a3fc18522a9340e04880248a2f0dfc1b885270a4a148428f83b507660e7c5c38b2b19762d3c66890b707ae00f402d93d1215a0244012851701a601e2654cd03195151f604580910e850d6627984f106b151ee36c80e0a8f3010403e40e189de13c40708400a8ef03ac0124d038766340aa3ac015041e0a42a39c55103d9165e0f08596a8e3074c8c3546f8bde17d4158546d866e186c364546b8c121afc15f81ff04fd4d1604d9344a8cb0194a3254698c3219525e9c00d17a5519e007801d016540c6818821e9be337c415682a31c0d51962bb836aa8c70be493c4df19be20a947395453a8a609eaa30d20305252bde57b85eb0bce2b92a2fd45f114a17a445f545f8bd6179c451545d9cc238ec1d28e4ca8b741aca2a8398a8b3098405a45d78bb6175c36454578c3a1b242ed846aa8ab031413e5453818a0962a28c25d045e) (ReplayFast.packedGroup 6 0x239c92e893e91cf239c63483370672292419a8a4b174e24f449fc285186924f635e83350d6a0cdc19c8c01268e324c653832d065610cc34a84dd14a1239e19c833514961af435a830d06260b9c52c8c35268e1a5a454c01b00160422445c3af16d11e7e3e583b5076237923ced06718a51c460e788d68d5333cc3548cc9074e3262354cc9919fa1aa237ec3f715091aa65be83c119e51a9602193388a2b0cec39590470e51143e042850e8a23054407b450f8a2a1444287861d8e22090a28ac1ed0bda1c0428a870f048517e62a28f3523fa2fda2f6c79d03d916f614286110cb2361c38c872112e914f674380cd28c911a60a681d7099e063a20ac10103a204ca0d3c5f90be214ea0cec3390b6a1b22013c1d501560642000c4f1034e067427784f30d5200042f18027082a11a457f85ed08e2266c584853d131227c229ec4f308d2009c277841509e22bfc238846d0a7a00022d2c56b06cd14f68cd860088d314f420a8027000213cc27885a508e2191c56d893d26c211a22d2c415099a132c4a4455b899a07da0aac1550ab5164e01e8d0289d715ac2c24415804e2b7201cca5f0d01009e29e8001089e009c00086430a1211fa013c4ed0072009c000853d089e2b8a01cc0010a7a113c01c802709e22a6a01cc53d0002113c013841509de11c45888ae1133a00042f186a9033a069c01c893e882b11c429e8415000100e61c18082804f00e40138ae88347055c4588421034511360ab81a38cda0c1a01cc039004e13c427681a3133d0fb667284311945068e01380390b2613bc27684f1162a00040d189fd020213ac58c8cf7089a2c8c1f644eb863a19c4278803909da009c00085930202068c4fe84ef162a109c27586050ba2174c60185a7178e061c63c44eb8002154c2de8ca3178e31e4226818719ca10a467843ed89e213b445488ab09de2c54275866128de16920d1c0ff02b213c427688a9115613bc58a84270d4a13ac0d1819d07da2c64330946f021a2c8c2d2cb9f0c721b221f6c5e307d900e601380391ae216940138001084e13ac23d86370c8e24f423492eb0a3e14ac2d986050cc2133436481b10a19169600085e30d4a068c0ce84f113ce264c1f68aed099a239a1f6c31f0b490f662b592ea807300e4013c3ed07b2030c277802688d318745c08c9c87b30fb40d7842700020f64238850d082b133430043d987b20fb437e841507ba0e3c1a38621038213ac000944f0186000427687e30a76154c49e8934882b1adc23484148dfb07040de84eb0d921bf41eb879e8dfb11ac24b83dc87b30fb41ec879e8c3b0df41c18b428a7b2bac29e43ed8dfa0fb4000879f129618dc323861d09d62bac4a286c9092614f230ec391068e13b44458aeb0b7a18724a5c4270dfa11fa4a2cb2507662caa30eccf1092218748308ce5194610c41da8bc700862e1a37ec471084e00044a286008b4b131c37e85a4928b252c00083ed08e235c42f186a9033a069c26684df0a1a4b640d581f708be0f8c4a288e3119a262607f913e92970fb423889891296133428692d9035607dc22f83e3128a24da4a5c4711295262623884df1297109c4a4c6010001251e2a985fc928b00041ea927d127b2b7c1be8bae9177154c2c243ed89da069c0ce84ef0d520fd45778471132a0fb457845bd876616f464e479f8f3e33441cf8ca28f3f0e841d98c888da7169c573455b82a2009220ac1b707ae12821edd1e30675009e1fa8932800313b4000802709de4852024c3dd07be1afc0de846a80031e7c000802707b6156c1a4804909da268444584148ab713c4276874307ba030c22f894487b7251c3cf80270002012427689a113120d141ed8743164206dc45d866109410f6e3cf8001004e26844c4893d0ab632a435c83db224e12840d586d2928f156c2f58ca8927b126424d86b9248d22c60ab91ce8f3f009c56e455b804e000427984f109da22c449e855b16022bf4586840909a24d4a2adc55b127a009c00080490f3d24f6013800109e613bc27884ed162a2c1c587902f08de24f452081390e8522c60138ca909de13b42ad88b1161e11bc2f38b1a927b13b427784f3160e030c4a548b1804e156c65484f309da22c457e846f0bce2c2a458c0490002009c2ad879f89da1e7c3a183dd01860d143f18b208f3f0124000855b0b8613ac35886b90d8e1e7c2379437199632741d38cfa8f3f009c65d4415882a0ac22adc4f109da22c4013c00109e21e7c01384730ab6251c49e8a9a928f137c27883f515d924f601386cf0ab635c43cf800109e613c449e81ab035e142c24f86b90e86266453789ee927b1e7c278893d07ea264a49ec0270d9e14343cf855b1ae224f427883f513cd24f6013855b19521b3c6b8800101fe45545938ba88ab71e7c01c44df8d9a2ca2013c79f000213cc27880270a1200e426684cb09be2be449e8afb07c1137e2ad8ca90bca137a2adc4f309e22c0c57d83e1128d137e65484f309e22c1457d83e11291009e3cf84ef09e2009c00084df2492156a26fc4df0f3f2c7c3cf4b29899a4cac6e74b1f800232a458f8b27876210bc1da839f16e92c7e0008b1e96430f743a1845f06c206dc33484a0963f32241d08ca2931326241ee46698cca19a429d4afb8b86012427586b90d8e50dc6628cfa8f3f170c236847107ea2b942798ad913221e7c03491b7125d)))) (q (q (ReplayFast.packedGroup 6 0xc0a65ec4f109de101a287c0330a1d32ee06082470f66326413c4ca9844a0872653c54d2625328632a88af8d6e1a5a439c87317d622ba407c81f0b7a203a64dc4cd18453266104829495df2bbc5764c978d7e09ea64ac347069221d44588888992721c45f588aa991b3b341508f3099131f7400c8011068a321e03c87fc98f316f44384c6991124b0c4414c4d874e3fea61ac80f17d6205a611c34706924d4a600c4cf17e50f962db8345068e03341f24bf7836a06b40c74bf3829a49525ddc3471b812c263f080ab107122761a283490232046c435478f819a1e3a435c86b17d62272505d45f20491bb69c490f701e207da36fc5db083918f682d9252892f36746d1430186261b7a17ec49705fa16342b59393283e1f3c9759253019a16dc2919121024e0c048d08fc7052e5074169430191d60bf42c6856b25d6125c9c9925322421f3c06687130b6e507c94d852104b2049c2bd833927320d3c23883011612282a180c7390dda0c0431e82d2961301a40e38b0914290bae32c82ea85fb125c02d8bbb05fa01fa5efc3f5281d0bf68d2905b092e0bf48638bdf15352f867158e9d055a3eca5efc2fd0c96431c02d807d007e2fcc6f94afd95fa0aa45764afd95fa37ec14f8dea95fb0a741558e7e85fb15c429e9465234a416c093849706722fdc39c874303aa421c02d834527321c4c5d4848d1a3e3f1c94d857717e62bf417e924f160f0cbc13742fd86720a2c17e912b0d922f843684afda10e0794583847f15fa0a2c5ef912a95fb0a5c5088afc97ef016c2468cc097e7016ca3c4beda4a62f5413f4319863232f2583c6cb160e51a25f0c6430ab12f7e2fd855896372c6c7414bc39c3e3d542188f729777494c5ea827f018201fa24bc49700fd2ebe1919156975315cc31292ea974f39642189010973f33e41e08b7e964f0c4c96e49f5894e12fc25b89f4892f125c02d848d05c65052571d1cb09c90ea61e083a9199d288e238936094372c1416d47cf8ae61864975476ba5360e6224bc05b164e281424b89530ad6507c97585210aaa11c4512807d091a2b8c13783250ed5125e59380c300b6445c9cc848d253603640d887cf0c96194431f8a1b08de0db4294856f0e861b241cd8afb092e115a50dc7cf164e016c2468d1f08ee18fc32880c301b206c4502807d0082005c7e38e8727320b6c5828a1b0b5e01045028a2305162b8a511c1971ba1286e3649203173d1f3e5938a0512a6016c2468d1f12b21f3c2378ba68f9f2574743805b00d20d3c1b68a230ae61f3c3738a1a974f016c59380c3091a03640d88a0512a6347c512801727320d1423b8cff06c22e9c3b58b070ca92e9e365876a964f016c743939900d22c9c9b0836b17aa11c4295807d091a01045d386510f9e28945c38ba912b92e9e7e3847100d228945c3895d174e1f3c5d4d2a914352e9e4ae8a0523be046450d946d173f0b6c582829705fa0bd413249899be226223b5c9a50ed628a25c3ca2507f2287a5c0c1192559033e7fa80ce8097154402546ed85961bb25bed21303aa071406c80a120bd2de61d983a11d452dae929908116d52dd6290932896df0e5c6e046e78c26046c37391c296d741ac13d4b698ba6108a1c9c0c707252d766c18eb91d5614fc7544b558bde17d429d404b8076012a5a1cb430b864f0a5a1cfcf0b823f825a0d25320d52cae81a93c696531ae413d425384ae094c2cf8306964f15cc30c836e848716545ae800504852c9611692e8933f267c6f3899f164a3772591c3b316452c964cf83b31b912c8e1d08fc4964337dc14e8e7a960314c45804b1f818602f41cc4b1b9b360ed47444b19814a41c258ad05304dd2c4612f8bbe961f0b9c525439387261d0a586c0c104fd2c2e03c8041046d2c261fc91f10a0d2c1ea3785f521b12c1631290bc931326247564b038cd60c2a580c24b0f992bfe1e083bb1e312bf61cd8af926992bee2ce849307352be69a28713072d2bc601f93ae95df0a8c15482ad1c092bb657682a1054e3c52576ce2d05363842575c20904fd2ba6307942a8817102c8434ae78a4214c43024ae3801600f402091b48b1714ac291858a95bf480c14c4adda0d6370256dc14105d12a6e0938625210e0b5c10482e282a30544208849a87c3076404883e10d8e16cc0774a9583aa063a542c03f28ed1d7628184410eba1dea176c6a105d9297e28f852b0c0916f618b85bc9493094c0498eea93fb347470a49a1934237a46e683b31bc127c69f28bea93df0ee41db8dca934326841da83c1203926867f283bb1fa5267e4cf83b5078240624cfcfe107763f3a4cecf8b1f0a0ddc7c0499b8b02160c29d47978f2e07124ccc52f0a4e16123cfc3b30f3d26260f58df11e3a0a8471e49758a86386a4a5c3b507823b124a4c5290a4216124a2c1e72861077619b811f03ba24fe30d82d2927b046c54a93ea91cf484c0c5488b866e0ce41428a4884830cd419c888b11ce308c49e8b6903be30d44a2824104c631a41738a1d045e3132120c217128a24fc5a0804d127a077c61a8ca111ce308c2ca8bdf0a9600b40f687010e1e1c2412082850401251665085bf193524fe19a8339189a08cc50e893d03be30d419b8339050a286a49ecca107763232473cca106720cd498d8c8707423232445cca1066a239c8848bcf1116321a473c335066e0ce46118a4b1492) (ReplayFast.packedGroup 6 0xf3443b40398a6e149401585fd0602007c1a380390bca169c80587791fc900e643287e9108e22dc1f280ab1136139c01c889086bb051464d835d10f60c040a2801f068e21341f28bff10ea3fdc43b435d8cc60d74366802b0a6e1494301869686bb0d1c192832708b50c060a2802b10f20c04452835d064a20e21aec6630a6e008c3f08839104e32ec429430180560c0440a8b0917750c06015814510f214dc29286710bfa169c1a483471162227c258815909ce282a0a2c38d0b4e0e340a2802b0d5620541808c01113e12c427f801f0cb20d74a2f867d0f7a1ea43174301828a00ac355838d0a6e14941ae85fd28be228425e8815060211d41a3848f03120c4c7c74475897a19641a3847509da375c0c483131f3913b633e91390f8111d625e839f074e33c48cb4301868e1d420a2c14508ea0e3400f830118f1123e93a8dd71f920ebc6e64145803e0d74355838d08ea203c60085370a4a00ac2fe848f0986179432c8345068e0d24307861109da21b40a287712222012444a448f89864fa43de87a9042511d63c58707068a0d245f5838d0986007c2f286590d5614dc292802b06ba17f423a8c01102e13c427e87870b560d141a383dd1026123c8884475868a0d245f5802b08e91e2e383838d003e1aac61a8c010602324a3b8c3470f16468c3b887b720020ecc33e478b874e1de61cf901c8e0f0e34261801f0bca14dc292802b06ba17f41a387070ea3401c7ef83a720491c1e1a4838d003e179429b852500560d742fe84e7177606240c283171f5113f63db93e8860319640e98300871b0d74355881f09fa22f460088b700562294383889b071a0d1c54188908e0f0f9443244fd89fa121a355c3110e0e128c3a890450d551d461ae815926a91c1e18881590e0e0d749aa4707868e196e36b8f9b1f1a0e947d6435d86ba326c243448f869620421aec707090e1b341a2834723360d7428692d9035e0f7c3e9802b0fc212cc18881cb028a0cec39786fb0e4a059c24780ff0ff10d76251870700560d141a3835d09fe196c2d585ad07ba224a27fc01f00560d141a484fe8cb71d4444983e510a50d7600f84a3090e466c383865b09de0d141a3834906ba30d43bc878b0ea21c9440987c90092205a3bcc345068e16ac2d683dd10250d7618881cb09462eec04e835c8e0f121c0158347113e466c40c84c51b82027418886ab83960d768ea835c89ff183c308886a89db0d141a4860f0c22229a00fc01f090f00ac23f43e99cb210bc719401f803e00441a383e9117e466c24380b11b81121e1f488bf193622d401588a3068a0d1c9bc889907d60e347e0834b111d0fa601588a30a6e14941a28347069219c42d385fd0fce4de444c83eb203a3f44217900e81070d1c1a4900280730d1c256838d06963f0a015c02b0fce00ac1f488b910c2020c40281d1007214dc01185250a6614b441a882923ce0c342438247227632649c5448780560c3c43f43e98072069636684d725b1020e0158345068e4de41f4889880570d141a487d717d6020c3558039068e2ffc0248c890fa21c1c01582f709fe129c400402b89da1c1c1a2834706921df43bc86eb00561ff403481a510021fd43fc857d0b5a40347fe84870f0d06963838b8110de0694434402b8fee00ac433474f83a24f120d2c3f705ee1de43a7838d235206948ef47d788fa020e041803908da221c5ff882d003200441a281d9190d1aae0418039068a0d2464988ab17d6200c42e86ab10361f5c37787af0c6215f444647d7900607241a2834917d621c408c80fd02651aae4388707116613bc649853700460a54941887d0cb60a14355871f1dc91f461fc8ce48f63137422b470789a2308a041c08327bd12a60ea80ab0dfd020e041919b0071020e04184a9004600441a481090fd6115c2f1860f16bd12a622c803909ae11f2041d1db039e046c307845900720d1425485e3010601a423e8bff23361ff440844a988b200e423e802300220d248cd84d722f100e601c8847117e201c43985370a4a17fc1a48a97039e207c254845701f2339c186830f1102052c01387e88953073c43984a309b222f48bb85030efa1bac3d481330556215a1f3c31d205100e629b85250bfe12a43eb85370a4a17fc1a385e7103a0f9401c860f25561d2c3e887b10e621b743f580ab1b8100e629b85250a6614b401c870708da0f9c4014039863a179c1a4874b152e073c3508c35007233cc251845701f212c4535481d8fe61d2c307861110910f9e18e83e7204d12a640292970e561cbc3758781152e20744568cf3117222d4254916c952f008c008834902b21ed40848a96915b109c1a48ccf08ae11b407c88ad02361cda3fac5370a4a14cc29683450692183c308870717d61fd23ebc5370a4a14cc29687ef106a1f5c3a54cf981822baa679c4d317e5324e1a283490c1e1844649445b88b6370244ac345069221a45f588948faf183c30887d690e70d141a4811b023221ca42bc345069218bc955861110e521261a2834910922fac42b4c35868a0d243078611186929ae1a28349266629ac453c8a717d621ba678d3db0ef533a625181d30a021e143989471252a41f426e889099cb0d141a383f126f2220a668c6f506b921762d6889707ca2172667c8a309b22072665c31f24da49da664c8b109c9331e32b868085a3186c1684cc58296)) (q (ReplayFast.packedGroup 6 0x20e60089256906f0044580483580222a12419c0111335069e00881a68b2700442c94669802219a20aac01102a920ae00888e690530044a1948278022485a40fc011242520760089440903700448e84819802251ba40bc01126f52056008921c902700447a248118022486a407c011244d0ac600882b0901b004496b48078022435a402c0112599200e00890cc9003004484d47fb802243f23fcc01120b91fde00892368feb00448e647cd80221f3234fc0110d3d1fce00890d88fe3004485f4195802206523f7c01121751fae00890688fd3004482f47e7802241823f2c01120a9009600880248a77004429d462b8afa18aa15ec72b0e4e1c6c39082bc8fc741ac57c8dd528a91f8600890830b3e069a3efc1f7065d1f7619291f48fb30c3457e47bb8cc21eea29cc553283514d604785348a6714e42994345829e0d123ebc03b28e51f562a889748e23074c38843e5811e0f921c9c5af072500060008bb48fa7000464747d180022d1a3e4c00119b51f060008cd68f1700046054787800230e23bcc00118b11dc60008be88ea300045bb470780023372355c00119851a060008cd48cfb000467045ff800232c22fec0110092452a2d5c1cd2115104e29c84128abb07448624537a80212520b6c1cf02d914d699888368a67187c56a452d83d24232293c3211065149665a8b968113078404444fd898a399a276c0c30e85136e26a802689830e646e044998d9a47da247c3b11f190bb625a927682af000463740498092055c9f982ec82af055c02493f30faa409c0f181e7061a099a0abc15700924fcc3f14487a88a0caa176c15700920bb43f183f10fbd0eb6582847a85db03342db894482c7078c29381e50a5e1624329823482af149c02493f303ca079c9708279035e14e4a088157231637020abc6b103c6079c2868dc1195e519a024c82b05da01240b1884b02ae203419483ad061e121c26d917710b5121e0f481e3079b3ebc74c82a31e1d0eb6176804902ae203419483ad10a2128c29c8021090e216c36683cd08da452407c9258890f01240ab880d0652128c2538859029a009c3ec43cd88e611b442f87f1109e21542be893c875b12dc256885b10b21b348a4415782ae03f43f841578092058c0ab884a82c707a40f383252275055e18d81cb06761cbc37d9143097e216c18d81cb06761cbc37d91430282437c04e81590042007429a800f077e0eb43ec8d1f07320424718404985da218c1e6880d063e126439787270df61c8424388590092212c1978e4502c603e41528156890f050c25a8ccb0fe1058e18f81cb0282058c04e855c879b1f64055916285db0bb429c85270bfe18141e68863063a178c243880d091e212c32c84990e521e8425e868089334a5c3f8448f83d2079c1918cc4890f218c18e84c1180d0bb6243880d09320c94425814105da1fc4247809d22c51266243880d03d2079c89d884b02820bb40f18265013a1fc4247c1cb01fa4322243c3291d9d0fa6232836c85db07a40f3830d22760c3c42542bd85da0af21e6c47310b5055e0f481e315da3a7a024c15700910d2600880c3066e049c31293970e723bdc04680d8868f2d049c5434585120c2a180c5b72101066e183830302bb167c5df40838c6e190c364407d9b7a3e840ae8e26809307a40f3866d061500e618e831b13f5008e093862527b9007e1f588ce803300646a8837b1f1500661ba83731ab1004602483f50072012401180830602007c629807d0692040c29b80190a4a14cc29680111086066c03c401f8092020c1808039003e006400884730fde200c03c90270636066e3f991b30fd501f63fd80398092007c00c8011079a00e403e8083060201e40f9819b1142227440a86cf25b23adc26d831d1149066e03e8011004601241e68039021e0fa203ec3f5009100e600f847300fa00e43f2407d803e11bc23988ab003200441a2834701060c0403e807926f2225c1a8819b09da3d6a1e6c049003e006400883f903a2141c3be86eb01060c042438135255a4aa403e807908de03e407e81150236007c29b802310da20ec40b861b03aa02ac9cb8baf052d020e00f834500d21ff432983cd06ea3d3a024c0490106126424743e982020d2600f83491ca2386432583e88933128c44385ab111a126423b87f719e6046c27e8f508b57007c29b80230a4a00442398c9b021e1fdc44288910c0a13fe08084a58b4e4afa247c049003e008c0088349094a11cc4438889110a043c3fb810107fa123c71a839f1ca112964468083094a126467444a5809211da24ccce50fb9020e02484990105012600f8345068e0d245f5847108de012443388851106223425287f689330d1c1a48481093249545f98c230d5a06ac2868c951022224444687f7062a20ca041c0830fb913f607e881081070d141a3937909fa221c44488830106221227ec01f068e11cc634888c89db0b64438448f803e0d1c1a48e491c62385c217864b1c9d121e8ef90cb0202227223ac37b1e95116e4c48985165d0c0600f83450ffa194c6a283011a8d0f961309462879b0d147a5837f1eb50e366a383731a950d761ba83811eb90c061b88d48828b097c11e4039868a0d1c1f783f926f2225a015c61b05a9007e2438301028a007c01585370a4a0d141a3834906ba17f45dd80391162220442685e50b4e0f947fc900b203a) (q (ReplayFast.packedGroup 6 0x17f2391c5ad0e45301e8a08e6a817318fc32884f48103010405c8081107209fc00a915c976b2ed46038d5306e23542603c37906fe3e02601cd431e720dd479d4c018362070406d4bff81b60704a02499d933a502c7d183731f21204e02488130611208e41193b71ad20dcc6b94bf9a33a4a7a5ddc81d0ca9006600c8bbb1f012fce365869697d3087440f87e9038920a600a882897bb06dc0d7818e97b31adc356865497a334cc5e88d2307063aa25e8c37d06fe34aa5abc18102ee07123fcc0c10672029c0a5928310021fe44cd87e716ad2f3635c8049007a034c0398813102e0c1a5ddcf950702354a5dbcf49055a384a5d7c33904e615b45d74afd95fa3e9a5dacf911aaa0dd47c24baf8b0a2e9640e86c09743225c29d4b9b8d9201e25cbc22723612e462338368971b0b049884b89873e3a525c1c6c5043d2e0644c80b296fb03a40124b7796ee040408188c096ef234407e88e496db16fc80a439d8cd20e725b2c7e708d52d7e0aa849c96b706c40e080d896af03b40944b558a52096a584c02b16120b52583c793160d2d1e33d867920392c2e237846b16131abc35b86c311392c06967931a95fb0ab47134aef910a0a524f9c3ef13e50e762ce839c95db43dc8cf936495bf13d434a8335065d2b5670c82a11dfd2b260a9814f00492ab63ff929895330fe48f24a97995a0c12542c2d924792a0e0ea880090bf2bbc42f8dee94d7040418d8a98849f093c0a991eb04f9292617890f6941717f4140499b80c201740e245df81ea177c5f7498584be4e12225c44b26cd1bf61f586fc92eb05bc0e2494588aa4bf2473cc7d054630c245fc03f09f122f645e88bf1cbe10d471a48bf885210ac71e48bd9cb6398a45cce8726220b6484348b7812e071245ac399072e167424e48b381a603440f081c490cf1afc2b984ed06d500c60188866908f00c442348438062210a431c03110c51f8601887e0810700c404148ad80625182067c031019d004601880108f2f00c43cb48ab806248e2453c03120e522960188a48914700c456f419d806206723cec0310f39077601881dc914300c49b7473d80621cf244ec031286d22660188ff48baf00c42eb48978062513a449c03120612236018946c822300c408847ff80621ffa443c031185122160189202910300c4945480180624a4a3fbc031100103ce01880f28fe700c43fb47eb80624812364c03122011b16018911c8d3f00c434f46c180621fca35dc03121051aa6018907489f700c43f544f9806241b227bc03120cd13d601886c8838b00c40e241e1806205bc83641c38062219c1b541bf8baa31120ddc52b0a4616220d9c25f177e148487640dd8a56180a018c03101ba13e45c140dd8b7e170c66f4035870245fc3dc4031806a1aec0df81bb0d8230bc0188c670366312c15482ab17b22e8455685552402225416a80dd24b906ce6278c630366070c5ec8035185e00c463382ad174203a444084f50d51001e04281e1009a001a27ac45125f9070e6278c63038643cc0d941c398c6148462784f709f60e5427a41b387822d92018c035185e220435481bf0d8213dc27d85d5112e00c40ff82d50eb20a5400d81b311261a4c0e18521073a313c63184f5874e31520e1c5d511021aa42278604836700d461785d50d8206fc44b803103fe0b5414a800d0526155c83186c50d7606ec06ec309271e097c62a8c63075e2d9201ac1b3053a0a6c14f80dd006a2f645568ba111021aa422a888681bb2f345fc889d01b900d644086a9006a19242279124806b220435484f509ee2ab45ab803508aa31ec5ad41b383660a940e18c4b263231fa0e1c1b303860a9463386c591021aa43499390838706cc44086a91796070a19fc8c7020224620e1c1c317060a0c2df888483870a9414181c30aaa43cc362833f17191b164408bcb0d510cfe44283c11955070e07c82831102070c35441b385062204354888d11322e840d981c397960cfa0d9cb570d8a070c0d987930aaa08bca2890f304fa03544764007800e321244fc00924992276633885517f122366258ba5113a22345ee8855155922765d28bb71895225e44088970d51226e32392809133220435481871591225e2278886912b155411290d291272f645d082a7189522462b68ca8911b223463f829b188d223e2b68588911b0a8c1548c3289f313d427c865308f922262be89b4910f191c892486f839e21ba422c613050a211419d474f82361d3a442cc43054a341219fc33f179a2e441518b9a867f0cfc62382a117f1220e0049340910322044418cd3074a3292441c3bd0756322a440c4f709f643044408ca507862db2440c3bd077e2e2243fc4a70a0521f626692d890f71fec41c48799cfa0ab49b64077801601da1abc5e70b4e0d5a43bc4bd28e121d6585807e90ab155442a48738aa6192407d4871855a380a437c11b19cd0bb60a182ec90db2c1416f486b8c1e4e0a20dc6650836300a434c5530c09219e0318bd090cb12f428148638fee0632430c09b0b42095a42fce9f054a39c242ec0cb0049216e1fb8d5c90b3029c9184857815a02943f34855845e434a033c52f0ada15ac033802490a7198434b4851811a3b6a427d0b7116121362d3927290971afc358865490930ca40c948478ada07942a986412106513c2cf853a908715bca1c401180222df241dc01116a9) (ReplayFast.packedGroup 6 0x2e141808a25134a14043c2873114b501de03b8f8107313b6e3658654970f012417e876b1b82505417182db0c7e19443258197066e166403f87cb1e962c7c1348add0136326c1f18c7315f6322476d476b8ed65052302c5d50c0926464c880fd13c9138e0d3883b09c51dae6e082e305b618fc32883370b3201fc3b58f6505fa4a345c34f8185fa4a344764c3594ee225a2ccc59918693dce14682d68eeb42043ba4f6b80da463c5024f6589122c7c2cc859d0171107e248841e905301b44148a048f370a7c1548e76826b04d40e8879a9ebb4d8497585b309d9326664c82da991722346454f51848e0cba6b6c3df07ba4a340d781bd1ad93b5e75582968b3f167c2cd86449b4b3aac9c44b85892a2e1257fcda515fe3b5a729c6cb1775112622481f69bb73e846ed815b1ca53d2e0368a051936463a7a2cb6b1de93cce22693448eeb1dd427a463d8c7a4a3278ad0811e232bec27a4f0f89aa064a10ac24b04293bde04d826a8b1314a4290858893f727ec1354081810228124fdc9fb26353bd69a2844d26353bae35f8ee58d723b6e2f082b093f711349c649f3a6b227cc4f449df93be0c4c4fd4ecf8362062a714c2b107c5187e3fd827e842b085429d45cb8c3e206a044c5cb0111383671482a705363832714cf11054238a2699c1ad031520ae024882a99cf0984699484d8962213241cd2e1107120de29088369007012440147cd80921f32122c04704890e5e2ee839698df097c637424f818a093a43ec6cd10f91b160ff86c48b2f073c673416382c626621a0c3410b2d20560f4881496274a7458989f69d3f0a9c1548e22993f3a7c1d98c9e9d3f3d9c1cf8f6e9ce33a7c7384ecb9f4e3e1421d8e269c37175470d4eb99e4a11ea759c2a9053e39e241ec2d3107a1fa2644c2691d56096a122c245275110b62168c891fb53a7e74f83b1076e3d5a755c26905e209ba751c7f51d4311f48ce8bea903720f440d4e9f9ede3d3c1de8f6a9d3309749ca424d849a0c2a73fc3a71ec939f67a38f3f07663ce273dc5690ad611fc23e87e708d610340334e719eee3d4c1d98f6a99df03c40e24b858ed637025bdcb7b077a0efc5c24b7b99de0f045bd4e6f98c209041e08b629cd71754a234e6793560c7c51b4a9f8036054c54f4b13898a13245894e5f829e1fd21edc1cf063a0f6a57ac29117ea0a4a0b5caf513d24f9c1c484c9244605aa72dc5e70c59393e33485e09c9b09bc11680d69c9339246ab4151894628040a8929c990f407c6438fd5117939267d58e990bf23e4a722cd7b1f9a0e048094e43a2264e4c8df4e3586f23d2a717cdef1bad38b60ff821700b23af44cd4e1f839e145618e85149c37174c07b4e17a16a188c1538018872f0bd4149409981320e5a70ac0a1014e00926afc3a11abd38461018a8c9bf711f423f844717d529be6fd820314dd381617a873c9bf745dc5374a8386662a0c1964df788b629d26f9c125104d37c618f90269bdf0c6c4df4deb912e4c0a6f4c981063e25426f3ca7f063e26fa4e5c31d0636272a6f2c43b08663e1a6ddc3b3077636ea243c4870665378e1bc8ea08d8b085c3624dd7a04e29ea6eacb051d0e2faa537caa312fa2a3453789c6840712dc1014dd182aa126a253c4a7097e26c26cec4bd1b39373e19b87e9004a071407882d69b97139423984e68db3055436c4dc9892619ba410c1191041368e25f84b71359290652084b31365367626489b29b3318842bc4d97866a07126c9c04910761a5a6c7c0430221352e9ff8d4b07060dfc7aa4d4b9a8a0df46a54023804611f2170c7e905c136362cf84f48e7f444c39f81c2972300c45c881c49ae7214c2744d7185120cb26acc86d08f9340e0698d029aa73f4c8d38e329a9306f4837827e9a8f0334a1a928c9a670bc414985310a3534ae30f82d69a3b33a411a4097812e0962207c40f09c934162aa90c29a07034427b87e48a9b15342a893f51da533f62a98689113931e6185866718f11aa629086a899e715549004cf1983243cc11a4ce98ada224a428c04310a133963ba81f9114d2ef60c18bbc99c315548794cdf84e608d241ac83516a203ca335c6670cd620ca66ec6670615168e35b85a299b700f495780b299af227c9374cd5959e3ada669d36124d1333e8a986550c36087a413c0a1104d168e2d1861e999719b476545258a4a3bd47998eb29987226405b4cbb829e0714076830a984711bc08640138026308a65ac1b103820352313c8970c06147c3134cb183aa0632657c6b705ea0b5a656c6c5112532ae45a858e988f1a2c6234829802620a2654ce911cde0a946f64ca589d2139422188b098633a3c6188e2099374a3456e4c998d96223264ac1ff1841324e3858830991f09c416b4c8b8d8a0872644c4371179321e45e843b203d20a60048828990b2cbc4c4837d1a5d31fe67f845708c211f263dc2f9065931e6335853a98df01149654c69888a06a2633c6cb28d1318e9a2858e98b310c421d8de298ab175c627c0f32231312e6c68d99085e364a623c69109e931169dc8e4c988736346cb83a71b1d30e6421836a8c47188c71c8d1b06ea390a311c62307020dcc68a46239a260dec717461f8c46187c29d46398d96012431c819d107530d62ce84f498671b3c2864c3185423c12617c075016d30a68ce80f68c8b18e432284f49847006c0944c0b81ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41d608780e7032141ce1f5892ca0db079c1068273174941a611c82d92621419e80390d4a0c3029482fc0ad00493976160931c93eb010c41893b501ce0c0a1e8c9f51cba0f4250ec9a506222872555c30f155526a618789a8a0bb0b2416f50558e2651943e6942704f1414e02393171ba54146023922ea08f411c70582ab1e59411e14e829f1cb10c1601c89e1060a10b2436c86d08f141165e08f30a063082411c4faba6d243ec07282d69a572dd469582de981709e40db81bd18153dce0db81af0315325e64b8f729f1307fc10b4edf84720b6444942f3836a0bcc16b4d579dbe355c7c48c251f55374e13d87cd04f21afc35c85fd01d2374a814c5fd04f9407e494810f0fd203a416b4f738f9a09e40de8f730bf940766b583831fc537d614e8df490bb3e8c6aa8e970bf23e422dcc5b909e9031e063885ca0230c3c4ee500da0363f4c1c08d809053012c41490029483129c5204829809620a26ccc3611b312f6e3e582a9054e4142473c8e717b51e6e3cd93caa00f05f40b981c497fb0a9c1548e3c9253002c5fe45b98d8a16e2472c8e5062224a2801ce931e120a8c7c74fd7a4ba415c2ee928e85ff071417f8e729e631fa416b4ed188be1072763c2930ed51b7e33086de9d671f542a785451fc52b5e00a8c128bb7131426189b689fb0c741878ad687a327d427e4305a6be4f9418283030bb60f4272ec4ad098a27fa52dc66311590f3652d83cc8f371e6c9e74a5b9d663b3414d8f3093df296c14a47cb8f9627bc76382ab1be937362ce90b6970305e45c040cf830205dc06749e393c63f5c72e842f1c7137169e98ed11f7e0dec7f144a18cd2128262cc187225d312e6258c591b8a37327c1c3b307423e0a7e3cfc71e853e4e22993029bc71fbc34b40938062071404980249a4b01142aa9062916f024c45b4d238fd63e4a5f2c00d248111d623a8de31a4511d61b8837f1a490d9e1b383690a522f921c6c47106d10d7623a835d07193fee1da900f0862395a7fcc37f027d3fde85b8efe9a2b0dc468a4fb3a63609aa61cc477187211aa30bc6171f653dde1b08476981330247bf86791eed3fd62cc90ac819704940654f979f0a3e5c1d38fa49aeb0dc46ba4fdf92fa25448c4897a9e8b026c7a24db7830a47021b1d02711f1032e065836282cb2314487890d02ca24026c6cbcf1b1a146a23acf5508ea35126d9c09507350f0e1e18db3077e0f047bb4db39b6e0ef46d94fdd8cc60caa7b3c45109d139fe29190629c070a7c1558e029b573d9c6d583bd1cfd3f6e35b85789fab04140b7803100493d9e7ab8f77074a3d9a7a9c5f30bf614ea7a6c0ad014a206a6d5cf5307563d321e1cf571ea60f0c6d54d119a9e0ab4688441d8bae10727e4cefb1d060a8c7ac4fc79e720ef47a34fc5808a44527c5cccb09c93bfe64f8f5728263d3a75fc4551d7e1aea16ad46505a92fee0258f3890d33e2c77f47e183ce1f844344573910e14ea16ac35506ce2fec2b982d49f5f16dc7d74fb38c320db27d7c0cd05013e4e8fc853a941b28348874ca7809e329a79fc2a91e7d3c167bf8e8f055a0a8c71090571e093e2e7b882a31d1121a632086350d82225c4344ebf8ba21a1c4344e9b81824df25dbcbb71d0139ce21c82969b8f0ac41ee4d97889e13a2699c3b51f19313e22892d893db0c7418d89ec827704ec1b6485f90be373a57ecf0b0542389a4fbcebf086237d24f7c2a927791f2e57e8e968f3f1f2c3cf89ee93bf277c18f831115ad27be4f78fdd0776371a49dc3eb127513f627e89f694633f4c1518f18917b0b0c17981c490bf006c6cb81c48fb31f64414c2a905363c723eccead053e39ca3b5c7d910bd12367068e9a87e74b543b5413ba1ca210a03bc1b51a65005e00b8339143e01dc1fa8c5680ef4cb400bc077091a015c03f803d1166005a040d0e3226602e200bcfc300ee01fc069848d0d9203441f9847108e6005c0dd86530c8e313c03b807f01a61b3c286817708e601a44fe8f8a802f01dc03f80d3091a1b241f98fc30d9e14340bb84a308e604ec414807f00ee00f49d78017013a01a404088bd04be4e2a414c07700fe034c24686c907e63f0c367850d02ee128c239813b00b60274034882924d225844d5917d146120a67e1807f00ee0fcc32580d3091a1b24367850d02ee016c4148fc70a4922f64ae88bd134920a603f8077091a20a401e93af143e4e2c7d7826114562caa1f9cfc300ee01fc0348fb301560fcc32986470f263e4c1fa92da87e701fc03b8fb30156123402d803d275e3f1412f915f12ba287c4d28a2507e603f4a0c4fc580ee3ecc246805b1f8a49a403b848d00b63f0c7d98fc50a4a192c7e3ca8707ea0ab4a0c4fc580fe01dc05580691f253f0e2c682e324d53ece03b882909193ebe03b803d048e457a0aac15509413e760bf817503890b3e19b8439059d168e35f85a29f2b147c8ac4cef852e29dc39e4c8783be10e245ed17d144110e60768cee885b321c45e843908593e4e4b081f313553e2e4b181f313593e1e080886e9f03167c0d34c4595ba09a2621cc43188a0ebc1e08e309ecb4be49d64f518a8a47fc0f64f4b84d23d441374d9785ae054c9c44b878b320e525c2d39f0baa296e07880ed1b2e0a4a4a5c59907351dae752894b1b4101de5c3918d0a4243fc17e876b1b82429403b8b1f0912036488381c72536) (ReplayFast.packedGroup 6 0x3af49638221271602ac54141f5881a035c1108ebd03ea1a7454a8b111d7a2a5434e825f1d5e2caa0fac40d01ae088454f8ecb03ea2c464e58b109d9702ac12f84e726be3a664f08b2a953f10341108a9f10163a62588d141206a3b2a54fc221081a3af406b80ab04be4b1c4058b0d1507273459547ff9ce60b5a206c0d7008a078c13190f30a3e148454f8b1121b6115c4838ebd061a0ccc541817f25be1ffc061880526fa103407a836f19661ff4356850d2295436e54f80d704c60ccc0fad2df03e92c4654f80d704c64f6254fc0d721e6148428f8263008a08840f18a9f0a322c3458890db2192241c75e8457161a0c34556914902fe385439c840d06de450a8a5d0331e0d452622b830d090e02dc048947d15da117c8a1d0330ffa3c1a86dca9f01ae098c11085191d332c340fac1f512d92a7e06b90f30a46098c02281890d221a2c05b90db011e0cac2438a9f00da43f230ec0530c392b3e74c833293272b3c4c9811d131945060368b0d14a144fe2cc8b1e9ae7202c6df47919ae613822bfc7910afd44ee32391268dfb1bf469751278b164c0a84dcebd2135385e70b8a4ca24b0884877512185e2422a316c6a10c593a5674a83a11d39446633190f98d9a1a5a872c84306d9404618d9010a1a301242ac8de2a0fb316c9814b558092446c5aa8de29ac7358c7525023a85e03da7f9c04d1a853f76110825f04f11276270879e87a31af40dc849d07a2317271ac47510d24dcc71a82a306e23bf2797d133113918ce2be863293e327c48434d1d9a3a08f273fc2910526003473f4ed3931234bc1d9887990f23cdc76982a11cd115362a690d09e3f07940328024891f0edc2474ecd8d2a3f7434e4e118c8e1632101c2031c21037628f80dc9d9312ec2d54ebb8afa2a82758d0c720f92a4e5498dce93d30fdc4f44ccd8d5e1adc666920a8a933e146aa8fa51f2215249594e3f86ea38fa73cce791a7e0df469b4e7987060dfc78d4e359c6a351273bcd811a4e0a8c69d4e6da34a169411c4e0d88e640ca590cad51d1112367068b21091934a68d282811f5e475a3efd2cf0fbd15062a285410a7e3b4a044ce771a5237d42b083871cf239b476680891d7539de764902305463cba6facf1f1d620a8c7f94afd8b4e28da53fcafd1cee37d474b4a7994f212c453f485f866e217a3ecc79b079a0ec43ec4f8f9f1e3c241528e249fb701140fd4dbb84be09ea699cdbb1a65342e1d98d0a9b7f1a5c7ed8de29abf357c6b44d339a6636fa0adcddf1cae056c7d24e4b877a0e9c72544218842446408f939695d701b457588fea007082492947d98fb2400a7c5c06d11fe0ce427a4ec7865a3b1a793cda11bc20ab46c84aef97a62c72551d0e515dd080e10184c315452e0605a804317013bee4ff849b916a126a0b8c1710211109621284569b0b3e2c1974d3d9eb20a8c77d4d299a5236141518d3c9b3b43e41974b1d8086043a522cf431d160a6c7804a039c9e44d2500cd9d148a26da4ffcb1d1402280c25889fe971342dc5c44a45897e2912727c1050d3d103e272840f1c9d38a67938fa105363b0204ac0951c511176144845c9d5f043418245f99fd235ec76085f920252ab65568882805306e40144035805e00d223ac4751d5d44769448bb6a1af36d486b4b1d897e2c727c9c6471f25136e0a684da8c3f012430f4e058d5a38126ccc5b31b3139ee22a8824906f012441b4b7d83d22df267ec52f1cf51cfe2b5873e906b008441a4be983ca2fa2313c6af0c4d2ebe0f28bae8ff302843fc4011866e00425e6c68f19f922ce0688bcc83c3010c459402983560782003c029000d211618788449c0b1ae47024d938d96364a88bcbb7276a40da82bcbb720ae40da0c8c81f0321052649481491315376e0838105004901f603e8dda884b063c0a3814d08493dc618d89c69057075c4154f3f80da3a7e13d88fe96832d044304ded87ee243234fc1ff042e1a7a5dbcbb71d3e3a441558dec9d033dc479f8e8897f72fec7405111a0664b6a845c43905212c762648b1c8383070436387429cc71d0c1ef85b306d932366468e6299933324197503b981e09f45ee80b09fe30b6411c82731dd132b61cb8ff11959117681d80248807183c08d840308b905861fa908a80fb058403e510fa37a0cba581d3b51605411e1059046a203082c4034b0382120cbc0738b02a08b00345f7852b18250eb61d682de9d67205418386b720893ab60bd81710d9119ce00686729d534f5c23d47d59d661f5475685411d5143fe02590bca1fb0b1417a84f4929b0fdc4a640c7818e0f8a518ce25055a3e3a2e4ca311d49101e2e48406a1cb0cd414850d9849242323cec79d0315435e02493070b2543561598b50a19b08e417150c98d9a4b624fac9f513c14076065847ca01b41549884d3986e634e26c4d00d203a0df41bf8d88a0eb41d40c950558e264152863d435019203341b450c58f9a46f484650c388e20b7a85fce331caa0e0468b5055a0aa519428f93e2a17b38cc1568fd2a17711b492c4fd582f23f5258ec4b3163935b698d8d6c82c3057c0b08d90a14b2d0498d4afd95fa0a9c14d8e0aa137224c11c508d8bfa09e2823c273100d3c2e8238e271f4e0a94785508b87ee24d25c4d06b04c91b8e371833a9053400c4148b88a107076437f4f118a123c4283fc1d7031d41f638993450f1d)) (q (ReplayFast.packedGroup 6 0x4b3c85681510111117629486a8889b252458f8dc0806300c406b440da2aa1a72185c4d70d39070e27a82c9170500c64838ebd004600c402480430386324c55681d50142061496f8b7d1c2a1ce434e819b01d622d418543b98b460b5a185ca710cb5070e01180ab106200c40e18043276a08a442a82671e8a227c086890705be0b5c3578867189e3a820e1c03100460c2c64981850d3a02840ea88510092010c48380db155a1ce44028b7d1bb603ac45a849b068a418c28f81c30ffa34b457b91c9204a0e9480543458d3a08e4a3287fd14f20f32185c023015600c41858221068a010c9da8d58868b043462782df0d5e3eaa185c04301564ed411c8267061608e475e82df206214d477a84ed28ca1502185c10d084e010c9da8ebd03b246dc627882d28ca41ac356830713c20064414854884230fd453d40318062008a0b1c3751fd100c60c18c9310620394073889f0a2e0b7c018822906160b5c1a9912e8063060c64982df04c640c40c1883101d6027428b80e71926098c130810d00620c3407c91550fbe058c78389e921be067c0a187491329058e6c48bd1054603d673c8d3b1e520e0478c403183b2313c41686ad2729008e018865301ae03d401880cb045e058c1a282df1d7a241c556802301862d5c3e589ed0421008e8898022868b058c07a80311292032c114822f015602a413382df1d7a0ee49298cb9068a407440a43b98062058c065822f20661f2a1a2d11b089a13920b1c0311292032c114822f03b2058c1a290b9177d0d169c587cb07ea29320b1c1d9006225240658049045208bc054826705be3af406d90b9017e3acc65c40f5819600c40b1822f1d7a2a5438580f505be1a7475e8a95139629bc22b847d08be0ee207ac9071d7a252462d81d9236e4b6472190b70d5e1ab424f80f521764e1a0b1c031045e032c13380a901562524114890702c60b7c1a2847f08fa115c582845f26d620521a2c69d13c2429432d41639d7a02a402481d90c9e4b6406d8cb90d5a02fc183845d05bd03d685d847a8197035c01880cb045208bc07a865302c611fc23e8c5b05be049c58283c7155a0d14206832721ee1ec2206c47d0c4a11fc1dc845f08ae01b462343b98046487c29b90c1206638bc75380af0abe0ef485e4345865a0ccc1448e1481eb07648db873f0ca6058c4a482df216e44f41a2847b160a2fac07a93e51c2a137c199434583b211b4416832d27b20ccc8cf8457014e028470a93650fd203cc65780c126fa2a5a065c0310ca6058c11482612716028c05482df0fd20d1423f847d0c4a2c14065832521ee199c22b40cb98b60b7c58283c701560cbc368830b195e43f40658f2e868b058c32982df045209849c580ab03b246dc1a2832f0d9a4324416868b08f622743129133188d0d168db81d9014602a43f48261045208bc65783450fea201489e88bd160a39b2185c26101560b7c1978caf06160d140f487f4872f1b2c4058a5b17e508461fb89c712fa084407e83b92376165a108c7b512f904fe72a901b055a3b0a018c0d7072e02ac018823925be04fc10893111c2d084609f803104720b043b5413f872e4b7c0188239015606241089069027e177c216845714a1084601883970472075475e89070e72266c16f903f04220dac09f43978062103437e82d90bb20e5c94c870b04721b2c4ff8b83229a1daa4ffc239041a434237ec5d900621bf24f6c31b132f0fd44f4484f94623a4a37ec239207e1daa2ecc5d9081a0e5c195866300da02e237bc08f2465176601882391d7a0e5c20682df05820824164832b090e198c04793f910c213d427686cd0df90e5e1cb8031047210342ec86cb04ce2fcc868865f041a198c65c45d9847207944838ebd05be40fc10782110fea30a436690d0872f00c411c8907081a098419286f70582177c81f9475175639741cb86cb0bb2193c8c785b717aa40cc3fe8c39084e43fc75a46f784c200c411c86f705b2403409f46f7806208e40f289071d7a103416f820f05921fd4614823904124324333c139188d103642786f7081a00c494c870b132e0b64328829505222a8c3338ebd1fe20c224cbc40d00624a8a427c0310472103481f86f70ca2213c5c687cb0ffa27b42e08be0909f099c11c820b05823fc412388ac8def0ccc206803104720b041cb85df120e3af4186809d207e194431f80b90d8a2bb44278b8d1dd211ac00a8bef14ee14dc3ef84a30ffa264c78389e922ee1bdc4cb484f865e028c13087130b620c044278cc913fe40cc2af440d806210343b54b119c921ff44f6440d80621034199832f1d7a098411c81e50422156463c440d866600c475e8261014608e416f832f0ca218fc1728ccb0616252c1f29311081a0764239931e881b36144ff840c94f70fdc53d4aed83b2193c84d4a9f8ade4fda4f7c2c113dd29f653e8a5d184225ca2bcc261221d0f9635c83e5231d15060f282df041e3a8a206cb2f0a8202221c3ca5d14fa29ec6038972827f04fc5978b35070e16fc91641f59f463e1476e80351aa900c60fa840d01ae0884018804520c6147c4838ebd00da2c34595857903aa2a5406d873909ba3fac3fe94288af30c6c4dc403183ea103406b822103c602ac0f8825f153e3af474c935f28860c0c18486b70d5a1ae469184ed0af22bb427281d9006211b41b44aed88ae117c5764a9f84be) (q (ReplayFast.packedGroup 6 0x1de03b8329101602ac211826711da1554447827a884701dc194869d030a02ac8cd825f02c21f2a03bc32900ee1554137407780ee0ca4a12858c80ef4bbc8949115001a108ca0f807688470ca421181b91d9d108e89386350652064c343868d009213d444392ed107501de19484230d9622bc19480771e1e466c0dd93ba88470ca403b8f0f2336161c2c58569084650222b9c68d0d0e225c2b9414797fa213a033c1b7028e019a2bcc6630df1152606e855717411506694878e8a6b1a7434d80dd0aae1fba296d45d1c9638dc1d58e3089431a54250865f0cba20ca272c237002d12865ec8694893b01246f9904a8917192c9404099a18202640c6444d80463e2411c44198a46147c56b8bee882b425c967927088271a74a31943c881f20043ff43e38456494a09bc951026e271c1f183f71396409a1f1c9a3081e0f8c4e48137138e07448f2877d08262a744dd441380da237c67c89b887c70f8c36585f7082611bc4e2840f082a26ec30d82d90ca9105609b89c723ca409c3a7877d0e360a7492844138d9604dc4e3806d1012160c2c083f70fde237c17b888d0efa26e44dd871b0672030408c946b0d810f8e1f188de881f04dc4cb43e3938604dc4e383f7026e271c17b877d0dd6268c09b89c700da26e458682091376046420a41379372237c4d181cf07c6271408d806d161a08244df81ff1376184c960871d0eda1bbc9df8137138201a48db43e387c611c44e443e3937e01b42be89b911be268c58681ff041241dc4dd43df80e6005a1e8c01701ad0ea600b80da8043003c010810e8727347c51141a787521d6c5b9415d8a9e15447ac4121802e08ac09081a702ba160c2c08dc116b60d1c672415d8242191c0ae41c18af20cca0aec1c1034e005c0ae8231046640cc06980d125b6315c45f438f8c322d920e0c1a7002e057411882332066070474080d1220e40cc05086a525b50a3e0248de28383191c09041a78242191c0d3801700e60a3c1c781c10092164a1c7c017024216040d3828f01a601cc03a80ef00920092147c1a701a602740618c87002e08c40618073034e034c00d809d106a048403a858300420a3c24a83d90fce11bc3e784ed04660e3c408910701ee1a9481b438f8242193400b80730186034c00d80210462027441a815d04660e4c35e8b510bc220cc1c78aaf07a10e4e00b807301a6008403a81c50b321b62147c6bf102e3b920d3c0c3002e04842c1858102ba01cc03a8cc116b603640ea81a700360084323839305620f7c209846f051e398c35886bf12962844583806c87bf008415880c301b2075466084771e4a106481084a109390e4e00b812116b6069c010801b09da0e4c29888a70cca0e6a1c9cb5b09da20cc2ce88a6834f030c06c81d50242005c119822b108200ac2c1858102ba08c402487e5072620cc1ef83e3034e13a43cf43e3802e08cc11881210b02160c11588410056030c06c80490fca0e4c41983df03aa103c1f1806c881f048400b8233046208ac0ae8583108200ac06180d900921f942c0839310660f7c326881d03aa2d6c442840f0f3d0f8e1348af316290f7e00b87e5072620740618b5b174a20ec405806d0cba09a4192809b05220f7c98485e08243057400b822b046208cc09093932066122a090c44d133225240ae8017045601cc11880750466494c06183e307b204e427686d9282a39c404e87f50242435463543e382720f8a226c017046601d40ae8999282a034c068821100e6315c77f809108fa1fc48c1419b8aca18720aec01702ba347c24480bd033616042c186cf0c762d6c1a2c7751b81066e0ae844d091105760ae8017012208cc77f415d802e057402487e482bb005c118815d033608cc1a2864709ca06240c28bb689cb30bc00b4345802e08c4039815d0336008403a80b701a202740ec84d9030a11ec5a887f082bb066c9f081d9002e08cc11580d1059e0574118850d0d5a1ad43678cbb09ee316c8b48ec68337076400b80d102ba08c4055826703360d1428686ad0d6a32ec19744df9fa23f041d58fcc893f0ef462643458336005c118815d04ce2ee41a2445d98ae0ecc630434581a207640cd815d002e08c413380ab04660cbc65d8afb1dfd066e00b8231013a057413382330d9a069443e90c90d662d440cd8949215a3bfa0cdc017046618ec4a58efe82bb005c119822b05ca05749298b0d0b363fda0aec2e5002e079c0cd801b046205740558345013a1ad45a8840d989e04321a2c01705ca03440ec81e70336006c0ae8261046608ac21c8f451dfd05765df8f5f179e057422e42e59a3e2b720cdc075100a1f94047848882d70ecc1d38fe682a313d416288ac81133aa403c406f805a01ba040c05b24dd00c65548aa71e062ad2011c0310ca6008c044815101021a740c280d68103035c018863f0ca2008c044816f030a02ac02181d52172054402482d9120e036c5568739100a14b489f80eb033637441a2808120c5054604480230306035a044c0310046035c044840d22aa02244548043016e0434418846f01ce03ac239889f02a2097c4fa8b2a82a318a413382391fe2469424a8efb162102264548043016e4ed40868473084e0b641318261047240343fe80890d961eec29b90330b92012c75a40898ffa22a402180b704c61f54130883101d64ed404e80f9065e2c0c6c2816b05ca) (ReplayFast.packedGroup 6 0x4c3c02a805716ad01760ff82171b6a01740308b568433114c99e810d23361b6a02fd1a51f5e017c69440b3816a114c0c18043259602245c081b1016611b409381611fae1e6a059c183008602cc0488089170206f4965888308a205e4908816f0f2e08642868dab0d620b1c50588fe8433114c0c181b102c23a0423e888302f202240b78b81037a1e5c02180b30122398c1b492af0ca60b643fe88f0836331bc0728bd3008606c407290ef0442423447f41b181ca4dd49008523036206140c1821921de306413b808902de05e44cd818300863314428928f16fa0b2c04582fe84ef1a745388fc6843306c40bc816f0112010c5cd41b1816a03960d8821901ca09dc11081f104be098c829827b279236dc89186da8433039413b822103e2097c1318049008606c47ee871320a6325c3e6827b2792168c0db84550eb217c48558be3043118d60c2869c8b4705e40c280431c9e484484645358c8e1802223c45120e103968b5826301ca44d40c2869d05b619d447e40e581ca09de89a81851ce103960728a0301ca0b8c30d825f04c6010c7d5818502f2484484681b081cb0b8c30d8fdb0a46148428f916b04be098c0248089008648bc0868b1d25e22c64993901f030a05bc0bc8cc501ca13dc83c869d0e2609dc24d866f0171106e11d900d00310ee616f82e30442407a0d8c1b1077223b4074825f04c601240448043245e114c22388c721f6508c0528fd71faa248c16c8beb12420f3648d860f0e950ee60d880e904be098c87d85df030a3f5c34f85a320b21a7433a892285cf482c89186c0843343ec16f80e5077106c60d8913504be098c66280a511da010c10c822f045a18d4024808900860b9c0878fd50ffa245a173c923020a24642f586db1b12245a10cc8ed04c602940f880490112177c491867508a606e43009447163a190c20d894b1b5506e635786b70d7e06520d8c18508a24c1c97e40898112043422881b1079a1ad42864089830a14d45f382410112005c1168218811302240c2809d0a6a2f9c0ef867b03721a649a7833506721bf461582e7021602ac52541b9813a14d45f381b903be02243ad46998cf60f348cd83390cf2248c0558a588cf7061429a8be703720904044821718fa2cfc6388435006a31d442a8c488a6b14d419b82df079a1ad40d88473021a061428645358a6a07ac0448335066e447229ad3c108a214d21e6d47f079a14d60c180890d7a1b1c35a86c315bd0f3604485350cf602740ef83cc8a6b1ad404486bd0d320ce43ba853514aa2b2c05584c913a514d619c809d0cf61ad404486bd0d321dd40ef84bd097e275c05585348eeb247c25e89228eb733d461d829f18e119ee0dc934f013a077c044875b11be090410b867b187e30b46128789045a2ce20dcc09d03be098c0dc467b84821af435a869911ce1dd433c867b1a01239e10b8c75189230943c4822d167d1dd63ba829f18551dd619a83390ee9237e3ad934f013a077c04486bd066a1ad419c885519c21a646328c49183e30b433c877585ce2ac23adc2410eb6215462e475b842e33ac6128b49002e08b462e4535866a29c4473408981124dd44c2939d0eea02243ad9375273a078c35a84530c8e180429a8067260e251245ed39d0ee91d6e044875b164a4cdc62f475b811245ac10b81ff260208ea085c33506722452044c8bd01124cb40858c5f17ae085c59d875b048122f6044801682173844044c21703fe22f498088df117a191c22993010aa6085c0ff86c3008608d4085808908fe466c60b48df824208d245ed301117906e65e781b9115f060c243410b8086042c3398121115d22f695c82168ceb30247a48f430cea3d1a457c0d301a2363c7c484e49037092413986bf19be07bc40d48ad9e620b5c05491d2911f4d7402cc05909c9221e339935d08fe40ac02b805503ae25d2442c0c10751146e28d8097031521460a58fd70605213e7ec8fe5086638ea41ac04b1a423a146538e9082e3039c0b8483380460b8a414cff31db120766a782a31a692026011823c8fd7012456487ea90032b2488647ff81fa4d223efcd3324511f5631f847a8f671abc1628aa28f63102426592ce8f1f48843d9477588a60434055826a8edb089444742078aa64cd208bc117040d1d6e3eb87010e124eca39fc22b002d01be2a2837b009e01ba39cc37926451c768d2908720191c2e090807e8dfb3c7479b83b31e591be611791148ddf12449a246a98aaa08bc8b846a5845a005a34ac227002d00a644f8055001200a40bc86c88ccf08b40114665a1ee2fac57a45738aa6191c2278573128d18d68cd81850d3a192c0fe8453275621b230ec22105c5177e30e85df282d065627a8083245606522efc5df1ce23bfc26e84d50d0e42b4860922b0b5e020c22ec45d04811876a0a80a501563d5c64f8e7109ba13540c28af9067e388230cc45318a5184e67b839a8bbf019c19484231db6165a2ecce031df2388a2e4c3c118ed168e30d8f4d209600aa067c0ab019d1666111826e80ef1fec9524067865201dc03385990b3b012436585810b06378a2cdc1212469166619480670b2f508c2c9d19b08fd161e96982f680cf191c62d80670b0e3e4c424406780ce161e26e907c80cf466c05280ad0aa6161462d8077065239c411985871f262fdc033818e8b0f06bc67e40779c2201da211c6af115d)))) (q (q (ReplayFast.packedGroup 6 0x155401dc0070cce08ea003c03b013a02245a8800708ba1a9410b8241066e0b7c314857f0b7e2d3201dc339066a00ec98d81a7048100ee003857b042e07fc19b810b00a600ec11c82da8077042c5f3805302160cdc16f803b03be265c363403b842e001c2b182410fae170c3808709007601a4029810b0d7a1ad436183390c523d447b2864b04d23e2c4b680510726295469892a9022d014610b8cbf040a0aa40288eb680a7042c00382170af607fc11b8287183e2d8c5eb82fd0a1e014c628410b82161172143c0070af6085c0ff8339047632d4476410b800e090419c86a502162cdc1c0803082171a9400382170ac609042a1833d066a0cdc19c8cb50216244c1428287165a2d3459c930521110a1e0038241184a085a003c24119020b440038241066a0ce41438fb3034d0a1e2e4809d0112077c5a882870f2517260038c751116001c2e4824085a3001c12082d118ea222c2e4c5c916cd222e04e808916a20a1c62442d1866a0ce4168809d01124bec0ef8b511116309c5878c3e91170a1c60f833506722c3c61642d184822e7c16889b88f272e7414e8c2c800f001c44583390f262d4404e82d111fe2d4404e8241066a0ce44cc479391161e4c4d149b9867223fa4d1c2871cdd1e4e44586bd0d6a1b0c1318c0518023e2a143c22f2695001e445808905a24d0c120833d066e0ce4143855510aa48043c9825d12262d8c6308217185a307c0038b3a933309a498d81a6850f0a1c9a1808904821b1c1e089991a020a8c5f84999a6863102363cb6116b20a8c5c542d1824232d2143c08904821b1c1688b7a800f0a1c003488b8482222c04e8b9e91170cd419c81df16fe30fc0448b5104c6222c525457f809a00bc2a18563070215fa4cbcb9901122d424cac6870d1a1b124c9c56d1419122e227848a9307011c0f1864b08a606e41dc4975968625461179362883f117c20f49479e664422221c04504be4ad220fc443083e006c641493fa56228da473cde51f5119e633c8e6086cb42fc9fe90bf07060d92311c62306fe38fa311cd151a2d0fc61f882f6803300646e282ab0c45237e5d482d6916f02c458a80b490eb21d41d083a71f9d21d65918ffc90a31a4c6cb4829905213a4270847f19fe1b2c62388529053113c6cb868d0d0e33fc27a4827805249ba210c6bf084120060448d02868b07541a247f9910a459a3fbc049100100a6044802880ef079c03b4541819a15023f0c3351975127e1d9849e85ff1af417f42d197460b423dac0890fed0a36366828c872b12e41ca47b38d7e1eca126c2d9002d054e0a9824c89b70ca426d47378d7a381207dc0fb1a55189e76f823c860b0c341824605861a2f6a2dccff1047916a60218fd48b330ce483640218042407a27dd069047912161e08ffa8127079c049444d83aa209a210c6c30c4d0d160f287f8832301240c842ff8bba0bfa17cc5530fc10b4675f8e7a842b079c10a41dd907650f2097c5f7287900c64c1812f157600c455c81cf0a2a16fc2a3412f922e287c52681dd139e260c097872b0e5e1bac37d831b03e6367c832412f922e287c52681dd0dba273a018c031025e2adc8cd89cf08e62acc26287b513050a3633093a2825f00c448b8a4d143e07744e784bf025d077605585df06523932097c9171306073c18d80fd02da0cec04e872b0e5e1bac37d80d7090a01a4097417190224a42018c031156e2aec4c183f7213900c655d831d0062191c0ee8917149a00c40908a1f157605c411280d704c63d1c7a48f391a8620a42d4924282e3077448b80310242287c2c185810d9e076411a817103fe085c09091b70d9e076406a9291017a224c30d834482e3245c55d8049149a287c05580a90146445c130832f051a31e40b885a718610a360ff8217195a0b341448bb1004907763298031922e2aec4c18a1f03ba0b6494b872b0e36192c238828d0cce0cd4018428d922e287c0ee8abb13060c7416c844d08e201a466a41dd8d9e245c0248a4d143e07740f8828d0a5214aca268bba851b245c5268a1f009207740f88abb063a0a3411d82f90d9e186c16884730c0a195217cc069063a11c44c98eb713050a3648b8a4d143e01240ee81ef03e22aec111828d04c6169c7a3428d83fe085c36781d901aa4a448e980bf100a224c49f8ccf051a51320eec4710d9e076411e823700e601d40ff8ccf042e11cc31b8ae714be087c0ee8d1f0b3209a461a85b909f60be421090e3065e133c39b41dd8fea03440ee439583a2140a12bc8b704ad095612a82591a9222da04ac39b012a0e523cbc3b307620e7c8024789a1ba08ea3bbc2df20620b8a3bac02305b51dbe04793e08edb11948634767863a0c6c4db475ba85a08f239bc1e7259e4c6c6e8471f9e620b7a378c0c10c3d1b9e060880287bb22a45be43659a360df46894361855a3f8a08ec5b309da40bc47685b30e8606bc1ee836106ca15ac2bb834f09da40bc08e8737026504762d983dd06c211f42d983dd06c20d942b58577069e13b4817891b023a04ce43a823a823b245c32582d91226231c388811d238a1b9c3b780690e3e1bc49288133054a362239bc91b0eb60b642398913118e0cfc08e91c50ede1bc439b475b9236248430788c708f64b4441687671b0e248a3a5ce591cd20ecc71e469985823bd233dc5550ed919be11180168b4700f43bb4277a6ba) (ReplayFast.packedGroup 6 0x3cf2391c6010d6a0b7c06081d90d8e082c3ba843924b61fd43f290828d8f030458686c704f11ad60ec80c1059e082458685c90d7e16d435a8723206222ec011472380e601d46e746b583e207bc33392811e61136e06082df09b607c440185310d6a092412e825f1e8e12641cd87828d6b03040f8880318b60b7c35a871327164154111908306ba098c24c872289b703040ec86b514060b7c086925b09b609f413383011b5620943ba44db84961b1c26d8261093242b479e44db9a3e516c6864217842e136c5618749130e21344e880fd08e221fa426c21714a2136c5618749130e073c19d87290f4201248cd80ab02e22b1c4268ac1099e32c423880f910ff21bc55f44db8e9229444c381cf06761cbc3c083f71aba219443f89d109b62b1a3a4c30d14a22aac18d831d13a22b1c0ea80ab22ae4a0c828826e89b7136c560421793e22b14559857d0e92085c23f9019133e169c43a90c110fa2b1a4f8cac5156615f43a4813914a2085c24a84ed08fe11ec80c899f1686119405183bd13e2404a3a4c3f51565085e4c382170a1e294403389d0842f261c56392970e5e1d4c3c08121042e2acc54c8ac3236e11c455e8abf02363e643a480bb14a248d44e84217930e2b1c94b87290f421cac3d4831d0af62b1497185a7042d296e455803f00860352526c12100461632525c06d04fa23fa30fc20d0c3d1dd665487750e9621c615086fc8eeb0a8c4384723959a2b9456c8ae115a61844391445b88b600c2003c0070ee9260e003898284ab001c12a4829800e20a20dcc007037128c60038eec8223001c0884887800e221a404c007101120ce003883285cf001c1734277800e09da517c0071d59033e00380ce8a93001c2a44195800e0652333c0070ccd103e003840e8ae7001c2b9449d800e1272065c0070195008e0038022872f001c1cb4151800e0542511c00721c9070e00381c2943f001c8904a11800e363a506c0071a39282e0038f809407001c84549ff800e43f23cec0070f3916a600385a893eb001c83349f1800e3c424f6c0071da127a600390068c4f001c313441d800e10724e9c0071fe9273e0038dea9393001c5ab4093800e024a09dc0070275271e0038e7285f3001c17c494b800e252a21cc00708711136003844c8b3f001c2cf49c5800e33ba4e1c0071f3927060038f14937f001c5c349bb800e322a4dcc0071721268e0038c469337001c5e64999800e330a4cbc00719d119160038644928b001c4cd48bf800e2ab245ec00717d1078600381e0916b001c45f4843800e210a431c00710c5020e00380829157001c45548a5800e2292451c007114522be0038c6a9143001c450473d800e1cf244ec0071139226600388988baf001c2eb4897800e225a077c00701dd2206003888081e7001c07947f3800e1fca364c0070d911b0600386c08fe3001c3f846bb800e1aea27cc00709f113de00384f689eb001c27a41c5800e0712453c00718a9224e0ec86d0908f001c13988469117040c40dc5e90e951fe62be897e8f470c5419a461fa8a6187a3c9c7fb231d0a7614e829f0e951e3e00388a68e4b200400b459b8182166a2e4c00b0b911c3e19182470d7a099a373c32303bd1b1e2db90dd19be048411b46c39f2a22ea35ec22103e207bc12040b9800e02e235ac325029d1a0e2fa85ef0dcd0aee11f86a1271607fc15d4657901a202a0a7c0c10092053a167c0c1009248f410482cf04922c343f2881a8c5b075c26c912d2422417c0c945c9803643622bfd4650cf61ff22b1d1011071150e23789f0842b17bc2fa821505b5143e07e874903e6067c03490af21bd127e0068289107900ee11c823b0c9600ea22ec6930666091c3d144198ba631a21d7c00702f24c6c852827109ee1a7a1d5c221083207ea1d2cf971ac6370415383a51fa23f0471983ab07263f321d2c36f072647a4723439381d225121b7c49f1ffe0e9480a433d9c52196c753829b1e320ef479543398c3e23b2121c70f0e12090a19bc37526490cd67158e2707663892168c12101ad0a1e0368905231e00c2132c301231d095e0038256829f091c13e827904161ae40a78e5f0611090612390c4828712d432b814303961cbc39486fb0e4a1e840b491a3075e1a0a10bc62d0cfd0816192911883bf091c18181b70f1d053e0248247049e0c24132814f03de00940d9c20b2119069e324927c822f2c54986826e821701440f18045100a030c0de81af036e042c70d81170352192c878882d2065045e085804500a2078c40281bd036e386c06080d1018602f437c864b0aae180c2278445116a42cc0188b43093e0e0480c410b800e011437c80d1004607ec28f80c301823fac0d3408987ea28ba028c00703c6011440280e901a202f40d780510112008c8f781fb0a3e1fe416d88330c3622b2044c00700a2155c4c14051818206cc04480c103c6011440280e901a2030c05e810b20860144055810d022e077c102823a83bf07ec29081de840b042c0f18045100a03a402880ab0186410c08682050aaa38342c242058a52077e58f8efe822f225408b883d2622069e3fe8030822f1abc627903280a3001c0d781e3008a201407480bf01a2030c06081b721da33cc028851f1126421c1b7835d0061042e06081b303c6011440280e9036e098c4574089917a4dd2029c2251a09014606890ef21da)) (q (ReplayFast.packedGroup 6 0x154c2b59334800301c43e9877902ae000400186810c96111422f847a8007000c2ff400182ae1dc410c80010b9a4c543eb40718ef2055c5928071169616fc5a7407181c201c42798157130a01140fe841901c630540758c0c81c7000c0ab80e3196e33ec671843120aa085c22783bd19d903ae218947b0f71038e01a85bf07d9038664e85bf194501c60ab855713060002027c0eb00864584024816f02f2385440281250389000e00184f30fa61a0402785210e0e0e9c35583bd26161f02027c0030d021f4c02787d100e20dcc07187c880e3013c3e880e10daa1e3400186810fa6038c3e48561220a18a40ab8445182e1c1c0ab84450ba613cc1d3807081c7055c22284f30c8e048460b80490e0e0e9c30a86ab00ce168a027c15700061a0422287d3009e1f243238c170e0e0ef43e086870d1a2272027c7d3009e1b543c6837502ae000c34084450ba6158499d40e18fa6055c1af835b0cf901c635583bd01221f042488359265d000e3e98003085210c4213807101c61d5c3a0868280e301c407085bf178d038627981570f0e0e4c3e0407189e6000402180e1030a01c43c340e182ae33b461e85531135000e00187350daa1d5407086828007055c27784f10256038420083ff0006037c28985c7069a0dcc1ba861916623e4c5a54619800218640ab412b8eae1d04095868386b60d7c27981570d061f243238c3702422e5422988868d07013c598815704322cf2095c7570e820d7c027815702561a0c5a58b330aa6191ca248b3c8d0704ac3ab874106be055c33ec78b186e1f222e6c43101c113ce27987508b6b119427a45b1899e05340eb818c81c717340718cbc86b31184346894a82570dcc1ac812a82af1f4c33e84f30ea216c43b882ad00020a8c15487870a2e055a2d8c5b109e61d44383867d0b6a51fc0004615874e1aac04890d701a2034c00b80f30fc916d602283a70d560aac048815704c642422d8c7070f820ef43e944f38e0e0f043e9435f89e613c41af4359a11e0d621adc37306b1013e27984f1009e0dd41ad42ff8d6e0bfc16940cf830205dc36480ce8b3708a481886988a37013c39c44db90ea406224bc6ad19650d1635e910a84a300ec4794217807624620eec5e701fa1d2a09ec1dd02d900ee09e803b1442085c0b88a38842f030400b9235042e26b44b181cf07ee12fc8c34217863626b20eec09d07a10706012841716bd05c60ec8884827b283c01dc217007604f48a0820914c207fc4bb8a751a822a3c325806d231e45044bb81ff0412298453a8d41151e211c9354155889a476209ec049042e00ec0aa817112b204f4546833b0e5e1e0454c8a7482e3055406084890c9e05c434a8223038201b460741c183b228443f284390ee905c632780c109122c3485193c911664f84199415582aa07540608171214643820b8c17102aa0754060820b21c21134196919b08ed05c60aa81d50182296c0b88b0d04f216c428d417182aa04f40ea80c10412280c52d92df0d2a2b420aac1d50182052c8a0820d041605c41278a5b10b2009421c815520721f1c3f5853b25be0484111855882e3450410581d501820c9c0b891d9014206241f28e150fc203cc1288d0f0736008c6d5417183aa05c405090e082e307540608a5b2282088c03a812104161f943f88439218e37da0aad3f912a904f6186813d02aa070209eca6d027a0c34127817103830c74548417183aa03041a2928323b210e43f2413d863604da01dc217009204f401d415590162c3209ec30d029e030409e89df02aa494c5868279106e172435c85b51016364c0b886c703e2200c0e0920f1d721f920e0d07d0f1105c616f86b52679055610481550d2a0b7c325800682ab0c340a7813d13be05c40aa908304de089423f84770d06319a0aac171061a053c09e89df0c9e11fc67f868302aa3b6a0b8c30d029e04f44ef812103ba40444fc857d07ea3db209ec0c103aa12a405581710f3900ee10b80c1220e085c01d820b09b6012409e80750d2a088c0ee80c124b6009420d832f2342091c0e080d312a9106e0908b2a83bb048406086831db618548b288028383091c134413d842e00ec26d8049027a035c0aac1550182160c40185310452082c10488910fea07045d7871317ea193c23b41c1821a07045db41558182160c401820b04122244341884702aa1fd40e0826682ab4a446ce826e827b136c10b813d10121a0c36d823c827b043410b803b0412136c0f8822102aa1a0c09e844321e6106c3698f4682ab212c8c7825f213d04f606081f1100617542e881ef23a64a4470d8acf208e09aa01dc4db042e012424b813d018209e4586803b02aa1b1c16c81a7000d055612f80d6827b030413c8247161a16d435c883724a605540ee832f027a40cc5898fa0827b04f458641558b921f9403a8073018209e458685b50d7220dc929859b03b241ac079815509ce3bbc6c9459ba4a640cc2e487e5161a16d49078075021a030413c8247106e11dc91d8bf515ea0e3c401841703e2138c6974497842e030413c80ab0952075402481710f3a09742e48b0d00e601d440b8a5b24a616d4907859b20d62d7424b8c4327da0a843808aff0e120f246d48f2307823c5a26dc2170182441c024821708fe043406086b505be136c39181f1100614c43a4822304f20d1c12e8f3c8e9346dc8418263216e) (q (ReplayFast.packedGroup 6 0x5dc0568267162a0084343868d09ba019c0538049132a0174062824b04e209cc31c81670fe213d41048420818b086c5cb81c30c4e04e2049c0670652008404980e504de099c34a80c505c640fc09a8daf2506393c0a440c581260084072832904ce09642fa859f018a059209ac69505c60b7c2cd817a81cb155c11093171fb62122049c0e501250146820805117b9039619491230042466c704827b24a609fc8208bdd04be0ebc9d590330679024e0338021014e466c476891f118e039411c8069012617ec48c833f096e04d2049c0a700ce0ca48cd8711118e23b4072823900d200842f1825904ce059449082b5123609bc056804905be1fa49058281031a180c0db81af0e2a484404940e58652096401080a70092155c10a826b01ca095436585f705ce42c419f8529073614b212ac0a704aa2482140c5d50bde1c7a10ac0a7065223b40f78021042a09660528ef70b1d095601080a7118e178c8cd891f006205842be8586842b0ca412f858f032616849798612831b019c19480a7118e466c388920b0042178c024826f162a099c11c806902ca0b7c49086030fd2103c15a8179123646449a2817b9d4e14b4153865a82cb1b2c2cf857904b505269158cb8818b166410a4021818a008405388fe81732df441e4081846e424c11e4021817214640a480b901020084897923e829302042ef8021014e466c0a4832702f6493c819816482f7020405c8021009205ce36584a082931a7405cc149205e031405c8081014e466c8198e811b8201145e98c6f0bfa202c13e414989aa164438987e2818b02042ef40b983120c9c19484d5249e1f8c6e04081a3360204062814906520c9c0bd924f01721a44345903300da054469740b982f605241938329249e05cc06280b9010200848cd851902fa06340db919304fa082450f90331a5d05f60d786f304fd05ee0538149065223fa0a4c0a702e60204062826f1ee602e40a4802082e70204053817306520c9c0c4817b21ee115c216890882f705ec0b98329018a0204053919b11fe03348ad8d2e82f705cc05c919b19b2270a0b9c69d018a02e40408021014e466c0b980670ed640fc13b823882e737b43e5414995d60b7a062c021044208bc11680b9014e466c06287fd02920ca4a11847e829301b447f905518de0952062c0a7006224142e48b6b065237044058dba8173194c01082d90d960204024919b01720ca48b2942310162fcc1cb828f0cba197c06282211b7e3ddc8198f0a818b0ca4147880b28461a748548173004201241378267015a05dc65c88030ac608340de80f713da36fa05cc63f0d9605cc01080a7009203140cb88ff00da02e4360865d0cbe187a062c6cb02e600840538221029223fc28c827b04fe031420941738cc64e6a0a4c63f00420b6404080a7233639fc0368ded13463c2a040c259020a008402480810652019c8b2826f04d640b434e94231016011c0be817320a205241dc86cb04aa2d52040c0a7004205ec040919b05020acc34e4081845a08cc11380490d96156414080811ae50a06517926e84b33164211417b8042029c8cd817b05b20a04a11880b17e60e5c49486630cbe09646f688ff04f641343cd4281820a061c3cf425584f6494c56e417b8b2e00841408229030e14640bd8327014e3a7c4a482548503061c89783270042029c1409201209a148c9d482df05ae06f457542818042029c6d788fe82cf09c445e40218042036605388ea8043029c47685df05b60ca41718bf30042198c32e869d1016029c024919b01b20294056817703021fa40e280cd2066059c13d8bab1e15059e066903318de1f2a06cc32904d616446e040218cc60ca421194230d3a04140be892904de09ac02391fb115609c401040a783aa029c06c80bd0186059c26a8b6e82cf029c3cf4105830618d2053c2810182029c0b380ab06b2012440281051d364bec835852125060c9c0749063074a1f2a082c281014e02ac1ac8049100a02fc0de835b22263dac03681050b020dce2c183698c761b02082c1d5233611fc5fc84dd242204144cd8c7e86b70a0405f835901560d6c1b585771ed60d7e0688239021608ea1adc28101a202ac3fe828685030d7c1ad80a106b207541d480db0156012403980a70fe20da4090919b050e49a41138a5500da0a021afc0a103aa0ea406d8167015601243f28439250601cc0538011100231b4113914716410d6e0ea83a901b601cc05080a700921fc4408880123360d6c54a84dd08ed0d6e0b3918086b302ac0b381d52336030c1d480db00d20d7c1ad89c3022a1fb48ef883e82cf07548cd816706b2030c1d480db28060d6e1af8175031201cc06180a1014e07543f287f101e6398c0fb835a86bf01cc06180a1014e0754024880110221fc454a8e6309aa0d6e85685370a524baa1acd19b2065059e06c80c32065055e7bc8e8b05463c02028c0510361032e0ab81c901fe032c4868bc5097614040cf877b0dea0c6c0b340cb82ae032c036835919f229ac52a435982ae29ac50a412b80da25b467c895a819704ac0ab8a6b121a299407f842702b201b4086882f154229547b88b0d066a1a54199832b0196198c322415792fa12ec8ca87850e621b72095c95b142a3dd450341258a0a2f12075cddd0b7e377a071c445172503860598aee8007154c44b853a80030004001815700e3) (ReplayFast.packedGroup 6 0x41bc1c98774874b07ac2b68061043a0b2c837842707721dd41d28d3c877301848d781bd075f154c049d1310aa6024a1d2c3930ada2bc48948061043a0b2c08f812720de114c81b8bc9103a012c1ba8451234a36b41df8df48127211c2f8809304f90e4e2b68061043a047c8378b1d050244a413786b307850de6121870086b70b7c1e190c11b5506560ca8fee859f2864167435983a2141c3be876925a21bac30791ad06f64e8219ec78f11390ce636587ba8353193431d81a8865312f43b943279232248419f881a85f748bc3cd42f5854e0aa43a542c18582339c80642e799320b8a170d28d1ad90b5e19a86770cf10b56335878e859b469411a42c585ea372215ac03d008209ba159c5a712d50ac66c88e330782395a147c5c916d50a064758a05002e256c28792df026d049607f84bb024909d66888d2084b304040818956832b06541bf8d7483271a1c34684f48323075490880491c2a064c08381908383453c03281c084af265452f4255804608d210ac67b21ba09a20fdc10d03aa296a02bc5b904cd01566da805700a907e63ff894f0206258a0fac8370b9506be13782690646061c98d858e835313d4334894a833b0ef41d98ec0832b3f4c7df83791ad5063613488612256168464485e0830308cca0a417d807e49bc517810880ab01544e1416786de137a0b2c9cb1c5e0ccc60141518086083c093908711322df20a4c451078503b65f2902a817f23ac476824704cd01f618d89a880ef07a403b851f0aa617d42fd855705be40fc1718133058a0b0c039807500fa217c0ec933c80fb01d40f480c3100a483c144866508f501de04b80ed0baa198c5d586f1052e006c8fd800d05264eac0f487ef0d0e01dc0ec81af00420524133864b026e01f40908cfc80fb099c0ec813301a602fc03e80311b3235da0a4c0ed0baa198c5d586f1052e003404b80210df22a0a076c0770356025c01085d501da1b2c346903f05c6180c378842702924e9c11780d7130a0c244e681f5091e355a0a4c5d5012e03b4365903f0de201dc010814900d2034c137813703e625b20a4c0ed0d9601dc0ec81ad026617543018445040e11f42b58b0a826740fc86640ed812e122c34d40bf81ae093423e40778baa025c03b8b85138e0b0c33181c505f6036c409801680ef1754076809703d202fc099807702161fd4133864b05be40fc17180e512920d7a03bc133017e025c137826b00ee192c16f82e303de205203bc097026609ac05e85d501da01dc8fd931b02a21a342c74133836e025c099910d029243dc06180bd036e122c65541498baa06dc04b8133221a0a5c0068021037a2662099c0bd037a17540768257114a14a42cf903f05c604cc2c2835e82670b7c14481e905c61f9406b40ed8de203044f740e580360a2412d40cfa15a13b204bc6890d1e1a4c0a480cf25b20394446809681cb1a3c34980cf25b203949ce81490d1217540f4853901da0ac43fd8133025e192c23b82d508160d542a186c503f2467a099c47d08fe1c54421920f05aa519486640ed8bea17ec23f40cf82921a4c34785d5019e059419282970dda006c07682c502cd03b60b283250d261bb406780ed18c609a2076c5d502ca0c9414b800d01da00540a4868f0d12155c0fd817d00562274099417d8baa1a3c0b28325052e006c34986ed019e052416681679296163a0b2c0cf0d260f0c010832b02921a3c03689fe8293039460d8325064e1a4c20a87590d1e0c3404e80cf25b24bfc09b8fdf01fa04d670c85c11c410396349879e819f008406783250169036616c8234819f175401089d4818b0b342ba821d002a228a053c36517a20a9c9fd409380921fea010c0210126036204bc47d0c4a020a000c00125c9020e347868909e9008604980a7120a466c6f68021010617dc48785e3121a47943be87a90c65020e2c98097019e024c01080a700921b2c2fa85ef0af2020c32f87ef0c3e23fa041c021019e020a04bc0cf00421a3434384dd0092025c2ab8194812f033c01086870106029c04980cf00421a1c34684dd018a04d427a80e5012e06bc52588ff0b2205f468640978042137491586930126029c0a481b70296025c525414983161b249374135819e0084346868709ea137404980a7110603149c2935d01cb08f411c864520b9033e049806c818b1aec4e740938bbe008404984dd018a06a406280cf03de088404980210d1a01242e785ef112e04e42e48280819f0314010855701261a1c19480a721a63f6c1358f73019e04d417140cf8a56265419c40c58042024c343868d09ba135419480a7009209bc58a80ad030a05dc06280cf01ca147c294852b11da18e40ce887b05c24a04310902281cb033c049832904de06140568267162a0084343868d0092466c09a82e113920394704827517be054453f40e5819e029c47640cf8652099c01080930d0e1a3425185e3014e466c07280cf026a04e427a891f1242182431791390f5d04d62cf8d92819f03941948b15009209bc056809302ee060403380c504721b24012826700421a1c26e851f0a5214ac12d92830512492c94080cf10321912072c067018a08e4049919b00420ca4133824b0d0e18e47048b15009209bc056817703021b2401281850d1a137426a80e5037a09d427a815101ee118420e40e580921b243f88478818b024c194826f0302))))) (q (q (q (ReplayFast.packedGroup 6 0x23e0088d4a80270044009808f00da0a0410a8b0d041607fc060804902ca193c23e8155026e35045098aa482cb01b41408cf9161a07fc00983870022193a047c01300da2c3404781210d2a25cc3fc92a11ef5023e00980d7013a08544bf861100da463c11f8281161a082c0ff80c10092023c226897925821c643d28ae912e5023e4c081371bd2072c1c4872b0e5e1c9c38d86fb0e424b0415f82ef12f2067c4b88169202e131c25a897d12ee1ec44bd4013811e05944be83f7002505960478473007625cc1fa92a123b9023e0478473011e0a040368b0d041a463c02481fb02ca282c011416583f64b7c0b2804900da07ec14086ff231e094c10e416583f6023c140806d161a082c0ea8211040611bc97b81648407075404781fb042211bc10190c706b909f616a92790f1d094e32682d50c76363210ec4430479080e6f38dd683f701b410e8b0c811f03040fd803b050201b4586918f011e032c96f813701fe094c10181d9236e1bfc6f3906b08860cd4296845d1011094e14082290269080e101813701fe13a46968e6081971a540808134811f004401d808f050201b4586820b01820124065815508ed032e108813701fe032c09a408f8502094c04786db0045094e140806d161a08348c7825305f211c4863926884a700ec1a586cf03b201b40608471114e0fd46a9421580da2c3410a821d82421a54935421580da0a0467c896f039e087410a833b0e5e1e0454c864f14c90876036828119f2297210ac28100da33e46d38021063a29a20fcc28100da0c6c529890b19f22c3464a8a6283cf43bc9c286668317005c039840482bb11b4273413b88da28fa095c5a70bce04ec19885c50d4204aa09dc5e70d4e1a8c73a8e5a82571e5433f41298282498208fc55509d503be12c8990817b03bc05b4011802204849354013a3ca1e1439880bd07ce2602008c013011e084408f869502420b7c09580111d7629541a384da8023023c00982110092005c16f807300ea01a48ef90cb022a03e407e813700420754008881101a220140c5832d051230a208fc0130422004c6eb8e2f004250a2047c24d0d2a004c108806d161a295404780bd8042357409b408f80d229544b682f725521e144818a688027005c03a813b0252023c1268013091202f408f401383b211c40094129825204ec04781d9002e01d416f815d14e626620aecd1f02ba023c34a813b0252079c26682df0d9a11ec31289bf1b81079e3668ecd00ee0eb20aec13b0429004e05b8013133104a609d8121034a04a209dc08f002e01cc03a813b01a2057423982df009200420aec1e7011e04ec0ec801700e61434024865102b9079e010808f02761b6c06881fb01424f540ec801727b20124089876a8277122401081d9002e01cc03a81b7017a04ec26c898b036a218c0f381f8827702f4010808f0d2a005c0398075023e0b7c1d681e9245e20146b8882a823f347c367863f25b227046e0408f82760b9400b812126b6087409d811f03b201cc03a80d11c2a113400880f3011e31ec9ec8d0f0a1a4d143678e6306b5023e10e801701a204849ad807303b204ec0478113089a1ed4408811f08d2094c4a38eb11e7a334ca14413b8276087608f82158666272c20d413b8276347c24480bd042a359c5b742158276122405e801702424d6c4088d1f023e01cc03a81f9099e2dba0fcc1d90a1a32c43568b7d196506d626c92648277047c00b812126b6076403980d1027606d426c8e150a1a064421c8496836b034408f81d90242005c03a89cb066602dc04683e1050e26e44ce413b823e005c090935b00e604ec367815d02530ccc094415d81a2113423d413b81a2047c00b812126b60764039807525b24f645048129099e38542268439060629c409d899d050d04a64e58b2a823f1b34010811f002e01d4090935b00e60cac564815d090e025c76684d7081a04a20aec0210d9a10343b78d1f20d606d43b78d1f20d607e208fc0210d9a103424c811f268a1dbc0ae81f989ae163a0dad3f1188505760108129a7e204d208fc01700e601d43fb80210d9a103408f81a527e1047e4de833482271f94068843881ab180425240939eb20ab47414061812608ac112806120de06f40d681b50ada03541658439052a2e141488a0d0252148c2ee811322f6091c389858508de11c4086911082270354165856d035a06f421c82950bba148c2c2806d0f1d03562b68207012608ac112906f0ada03547488775206e4f441a98fc924ce055c21a883481ab41bc0498225045603542b6811327a23f240ae83371ec1044e8378093044a08ac06a856d0a9e0a8c08993d11df9044e19b8d3c81ab207469040938ada018410e82cb235e41bc0de80d5023e044c7e280930bb22b4412e8713042a09f2049c1bd023e15540fc8061012646ba08fd06f01aa15b40fc8061043a0b2c8d781bd075e1dd206ac56d03f20354030821d0596047c837912908a640dc5e48b1a83f303542b68061043a0b2c08f906f03f244a458e83b91b363f2481b86b3077e055a0fcc56d00c20874165906f03f244ec3ba41f98ada018410e82cb235e41bc0de913b0aaa044c2ec8ad104ba2a2c13e40d5874a15b4030821d023e41bc0de81ad03ca0e4c1dc81350502035483081f881ab005c06a88f30202230a1dcc10d004214d21c9c56d074a07ac030821d0596) (ReplayFast.packedGroup 6 0x23cc07084a3096623dc41681ab03ee111414640e181c226b425689b1010626cc43e88dc81c3020c4d981a511b9020e25184bf094e368c330894f03a204bc07883f70a0e1df43a287a9135622240418359274a0ef44d789a7070a10249f7408381e2222495e404f8c8e081c7ca85690ace020a021cb012689001e003804f08f6010c0bc81850ca21432021c007009e11da003c043000e013c070847c8087114c082817903060614908804902de001c05980a50fe616a40218473057e17f4050c9171242248c2f38194800f114c0c18049030a05bc055819101421c9445f8123000d013e02482c70432013c23780b301421c94419404f8432060c024818502de05e4021922f0596044c02780a10e4a071401180c11baa001a165caef058f010c90482cb008611b405581b10306061416342cb814a0124165846f0b5237ec16f42cb8156209c0d8817902de012442b81c5014a010c917847f0ca60e3c165853d14350b2e16c823909f609c480642c7a45e08643ec42bf82de05e427b81c520c2048c16f40e181c205e40c286510a1a05843298629104e08640c181b10092010c0528105057e16a417d42bf8bf21ff442e8b4712710a56133818304d10a268b28e52804b00941058838843b08744624129862a04a2143c32105d9031635780c484fb1e5c1b741b3801206ca0d6c0490f25044e0d68112836b075c0da42538bee0ce202ac3df00a907b601681ec8037006c24f4243839e0cea10ec07512d90856947814b0bba0c0a101d18f207505c60f58604827b078c2a44113837a1272079c04910f503c651388fb01e205c452140f181e204f408940f191f6080c50b8325027a26d400b8a2703be0d0c07982e301e24a4418d88311c25080e516813d136a050418883f7097e03cc2d541e9897a45420f0c017095104f61fb8021148e21dc18e8a46822725a44da8a4711f6132409e40f392d203f44da40d392d215f44b040d1913e003c1ee40bd815a393c0bc88aa816f0d447f44073865a00841954037802e02f404890d701a2034c03988b5006d01ce06981e9022500de05e809121ae005c039822716d600c41fa803d017a024405b90d7002e01cc1138b6b01e6048401b81e1054238020f0c0bd21ae048400b803d012202dc039822716d603cc01b81e1054239520f0c0bd21ae048400b803d012202dc039822716d603cc01b854503c21f5c9f68e3283c302f486b801700e6089c38082a11cae090c6ff40379c163ca476a8f2b1de200dc1bc873281e7098477a407381a601cc0688121012200f49ad8025022620040798ad507ea170c7aa8bc3009502f698780bd0242136c43a9009073e3f8205ec203017a07841be83771f6a0e847de41e18af616fc1e740bd802e07ac2bd8203261e034c10a822700e6034401e8f5d10ce02f40938899152502f600b930f03d615ec10180d3042a3d7401e80bd09da0784233899883c32a24069857b03d6028c400811325fe321205ec017261e01cc0f5857b0406034c10a822701a22fb401e940d0ade02f405181e1102e0df409c836f0c9645545a241e181a6085401e80d300e6034405188171eba119c97f81e1131108560399269046e3d74a3284ed205e0d247744203a61e005c2df85c31ede089c018938b00ea053c1308fa4801b011c021800d00163b5c7558c890b16400c92e41f9858e09c40e24169837a323a0abc27f058e07120a4ced70a623222007c043001e011c083c26f06a61e7a047c5a11b8100fe41b92530981003e007828100da05a401f88c5011e160c2c0890502220da4488408f82d2055c01f88c511fe15ec0838137039603e4487808f171e07e201fc28102d2055c01f804323a6067c0a441f988da07e20fdc61b0b061b020cfc2290046192445d82df1f2a01dc96241698502011c01f823d02d208640114169807e0a04023823d02d21ddc47f416982ae11cc0b2c08f11fd055e0ab810d0042231448881111209055e0ab8281008e00fc021929100ea008c08681d50042297c30086490c4d055e01f804301ae00fc0238281047a08d42b6806d0086003c00588ff02ae160c13e878f0e260e746e04157850200fc023823d046a23fc104890103fe15ec4879077118905562b688bb108e00c20a7c30d029e4042088c1110afa151a088c1110ce2004e487801314ad04460ab811108e60554261890882ab055c0888473121217ac080834b02a9055e08884730ce2004c8f98a5082ab110448187648223044418e8211204d0446338890d00262952065cdaf0061023e03a8ded00ea023c18d831d026e0084488408f80ea409c486407580ea023c009802100da2c340ff828119f237bc53e40758026023c03a8021042238ba03ac08f00260084140806d161a03040ec847302aa25cc01d80750222032a047c01300da0a040478157002205560108b0d041a463c024816502aa008a0b2d18f03b21bfc2218c0f009209f411e4157811e193c009808f00da463c0ab828d268a2c3434a876f1a19055e0368281011e004c0088b0d041a22ec0ec8021231e1bfc2218dae811f004c140806d161a08348c780490022023c1148221004636bc0aac59f1075023e009828100da2c341068049011e0dcc140806d19f2463c586820d0026004404791451176316c23e81550422120a0aac02100da119482b937f1f923c144d183bd02ad)) (q (ReplayFast.packedGroup 6 0x67a027c647040e159c29789490a5615cc7384043809e07dc10385670a5e191c4a4852b0ae601c4021856d0a5625242a9806b0b1a1e7c05a80f3008a099c11a81fb0a5e14ac2a981c51b8e0b8477a920710e507ee85b816707ea41ca079d307016203cc048816707ea245a063c92309922382021c1f7040e159c2978647129214ac2b9856d00e2154c0b081670f3e02d4983818d24a6031c022826700863d14222928083ef081c32380211f29079601084e0831b40cc85b816682e7034c86087de819f413c6bf40658ada01942c2408f811e09a2033d06b01890196a0e806180c21484032806700ca1554134827300c20f0c4d1876d1935019e13087131fed018606780610452019c00690111cf90186067800d00ce0184405852105ce198480881f480c31484067855504de099c65c81730846018431e8b891dfd018603082d282e71a7406785550a46447c13390f727523bfc4fe934509a20942067c55522160196018800d8cf606341148173001a0824a3285b720aa092c5d7852320aa415c130879f0eda268a006c17300ca51948d2818d045208ac2b681e500ce4c44843800d064a43dc06781fb0b06308c23785af03ee27f448c41f7901e035a067c325210e43dc3128c5b12920f1c9d48139134610b40fb8457019e2462006c229234a4c44843806528ca19ec0c0826f04ce252465c8815001a2eda0b9c18d045619ec23a819502e60aa45da4173864a0634114822b032a19ec23a81e500ce05cc62d82be82e705cc156915502690636035858d0d96019c14491a520b63a1c29e80650ae226ec0c68471058e049c0ed936305fd0b1e1f2909e831b1a742c686cb00ce0632144c58d0d9616242b681e526c618ec1648009002a0b1c4058d930512031c33189c513250b1e9b181bb0cf60b1a164c67b03764d8c8d78289058f0c9415fc19508ea38d415693a902690a26033880b176a1f7403e4253a16635e46af41f58fbe42b406941e188ca1f520e5c14103960c6c08c8285057a0cea0e8c6731b5d07269468030838b08349294199a07a337206ac67101a9063623784710f210606365859d194105f60868b770269000e0018641117505c62ab8fda82b3056469c8d3e82b30dd41c08f20818b40cc0b3409f87b20b32035c01700d608cc738812104ed020e1348f3e80d7060438540598c3611ea019c5eb0cb20c5c92f4005861a0f5417e8005236e035c130918f007651c4512400585fa0f541eb817111da494c389826104ba35f40758eb502fa1c1437286e1006623bc02c81590042027c47e803b0b4e001432c83db00d50166476863d065e03140418058818b268c34980c5059221a20becfbb1e6a40620b8d1a111d901665b6901280270164009801d11fd01660b88059193505c60099269003a1ff4a258f3e8293007466d87fc80271ff40c6926900b200743fe80130c9619cc957817124de09a464d814908b505c63fe80130c960074957867300b2012400482691b821e7c6228197193605243778eeb018d016600e87fd104e05f402a899d0332149402c80130c9605c20ccc7fd031b1a94934417d803a4d743fe405980b21ff200ec01d002649a200ec17d092a16bc2d986b90d7e4de494687fd00220074934818b0c96065c29281910f3e31cc0c6401d92a6005c00e80a30722026c68f879f04d2372c271818b051105f63fe801124d21ff40c581990a49057e7e583c11bb1004e3fe8017045a1494009928d02be066403a415f80264a343fe8017045a4abc0e2806d02fa057c134417d8ffa1a54009928d038a01b40be86b1002e08b42928277233200da0bed2af0ce640cc01f803d02fa42320e2c7fd255e19cc009928d0092005c34a802504f600f40af40138ffa005c00988ff0272248446382df038a2a1c0e489230db61c541e641c98ffa005c09c8013045a149447f8921038a2a1c01081c9012e045a0e4c0210d2a0eb422780370f3d07163fe8673002e08b429285e30bd2179c154891912462674192812b190a1ecc87b89a308ad004e3fe8017027212541168525038a2d0c1fa83cf00260f042df88750042461407541c5802e08b40cccc45032302ac01b401394b2004c2be85a707ea40620bec27720d6059a0afc08f09810536007922e827714c4145825a825f0fe446b412b8ce605f2089d23d049207d2067c0cf01ad04161d58009208903866838d0b214d034e7cb8f831f360e7c7c6403b81c20084013c0270076130c47e403b8076009c479403b8076034c01384bd11f1034e01d80270226230a01dc8fd004f0384069802701c212f4140801709522892013c0270076041449f84c3147500ee25180e103aa00ec61980f0820b03840ea84a3186500ee0138105098600ea082c027147a28dc314834b0b1a0662013c0e1004e034e14081e11451009e070847301e2128c258802701a615f457e8e1e804f11cc07880270a8e2592013c47301e211b40a68027020a2584091c3f50255041612181050e561cb451987a90f320fd42d392ba804f0c340139218820b183c0e7893d1efa03e4186846881c3020c50080e1020a13244a7811388e6169c0e7851501e104160418a0101c226dc4b581c9027611cc078860f127e3df40af8b8e81c3020c2ed89ad099228f2041c4a3010603842628105148228e447c8253002e3af4224410589461b3496c80e1098a) (q (ReplayFast.packedGroup 6 0x2a426d86f91dfd001600180cf00d2097c1318ebd014602ac018918f04ca1ae406983092021000e00180a3019e01a4002826100362f446b182650061006e00180cf00d200147628261014602ac0168d63033a2bec132803108ea15ac0cf80430f1e2ffc2c6894918b629343ad81d900fa018404f871d08ca07ea002c0031d8a0014021801b006200b40018e97014602ac0ce82671ac6091c1808afb068e27843c78064803700140168003014602ac067806908ea15ac5ff82671d8a358c0ec819d268a067c57d88290f1e134423e88930b6900160018e970156033c0348bd11d7a00c40a780f6800707ac05180ab0152033c034800304c200140168551066e00bc025807d1e3e4c448d280310702006c80c83bd01bd006e31280710036010c006832e81bf202427d90e91c8901f610382388097033c034800304c207ac002802d0aa20cdc01780a301563fb41de816b01f62bec02584950732148403e850900620cf4009407d90a20414404404b9c8246dc42880231eb500be82a918f0e263fb4720816a800b000c13080cf00d23af4002858d005a154419b802f06960944239804b12ba071c82a8fec809700142c68003005a00bc1a5825108e606ec01d8261061a07ac055804b144a269407e87c48097033c0349055035a065c241402f805a1f5c382873b0aa2033c03480ab013a25844d5802f006204943278a34800b033c00180ab005a360c3eb87050e7600144b089ab005e109c07f810d1cc90016016803b04c2033c03480a30702004c72284db2032415400290810b4e0d9c23289a31451000e05180cf0096000c595803b1f4216342c4802d03ea034c2a8833709263e440cf878e8007012c02481eb014602a40678069005a15443eb83370e023e443aa8b2b00e2081c2b5809f04ce034c78f84590b420e6c0cf80df0006120420b8fa7080e3e7a025c0cf00d207ac03e82670096051403880431d010516067806903d600b4404814504724cf403491b70c9e519458b8030809707ac067806900fa00b4213804b0702057c80c8809077a113c809415f819e01f40348071008607ac740407d83d602ac3b380ab019e01a475e80f7005a0d2c1288267034a00ec055809d00fa091c4d2895d0aba289207bc03114560d0c73340cf805a033c07b812102be064476185bf1d89057e00b812113b503de085801719822104137815f044e458c134879f1b82429404d86ef05e21f941a980f682bf042c090815f00260724622415f8242042c27291a508b251944a98d1f002e3704810935b07e609a43cf809b268a1bbc3f2848101be057c213882882bf1f5c38087550802057c80741fb89d20b1423782548217062ca0a40cf8216035c6c080cf1a4e07ec1568d170a2e39da0fdcd8105523552067c1e30216360406b80ab0146098c12f8d55120e3af46bc80cf15f60c244f08bf3084635f414f8a4d18b625242aa8d3b03f614ea085c0431af903ee76083371fd101de02480230c96241c05181f10c3a042c16f80fb01b601dc0ec88ad199a21b20e3c03b01820ea40e380ab013a253c15989670686140c4af8cd10ef507ee295856d26ed066e19789e1066903967bf8f59074e3da2017c02f069903262db91b8810b039476b406394be1952016c0c9033602140fd856b005a09cc6b08f4f045e010c1148ea51fa6433c771925303da013438087090eaa080415b827f08b20dac82a8feb002a018c123865308be316c7e582991e324bd42138433085638cc4fa8fcc84ff066c0fd8f4f0452021492985a484e70f8c9c9419b84e63a940fd857b010a0d3c0cd8f4f0086433c06482330452358477181ed0e021c24329803112420e143a387ad274a18c4306927a84e707ec04286a91e9d04163c78948810b09cc7a78085045e2d0a042cb4304e63d3c01680431fa621547198fc51b863f4415282ab1e323e14082825d010a3bca139c0c91d4a3d3c7db8fd10a9609cc6b081ed0e021c241e485bf1dc608a47e74273a12a2d0a12ac6d109e9066e0cd81211685090646f82de833703247a7802300862d0a064cf4f26c62d0a016c1fb050200b41148f4e805b0a040368ee303f6066c752824124a609fc0648f4f008608cc8678d61009a00b42f6856522263eda120c28103f6066c47f82078242010c12a41fb83f63f420cdc20703363f42103c55500da09ec87682d111fd066e0fd82251a4a066a0fdc5bf1f9d066e5a08dc0810b3b8c2ca8085047e02741e8819b1f6e415447641af80ea29620c1c9e10482421208dc6dd12ad0356213810d0042248c0e780d51236046c374803081ab0354213810d0042248c00781fb125248bc024838f08e222e448f8b051042244a06ac1cf084e04340108923124223fc007922f02022dc45d689131236421c58280070c3a06ba019c033124600841394033884e04042f5874b01aa130c7308183123e1c4410380330eba0fec48a83c10c6e190c967852d13a636520c1c18304e7238470e8030830700844918101030600c41a584c31c6d060e0108923084e003c91782730362001c0c184c3148909ce21388ff001e075c01089230bd641d419189150cb2130c9b8422b8cc60c945f94207897217ac21f839483f7003c97841f7848e332a0e2cf8f053a1bf41558e06833f0c0454f40f390321b02027c00f09f1010e021804f0c8e16340908071920e) (ReplayFast.packedGroup 6 0x46e00188e08233000c47f41158006248a089c003123d042e00188ce820b000c46d40ff800624ba07dc003119903de001892c81df000c47c40ed8006230a075c003126d037e001894081b7000c48d40d78006231a067c00311ad032e00188d28193000c46440c380062362060c00311f902ee00188c08173000c46a40ab80065164171865311da02a682a801080ff0104001888e80f3000c13b40418082000c03c805b00fe08c400840a391c2246448a81030f45027e001930e811f356c6a883b31aa90226150833480fb056478d8f1706f634da03dc00701d901de2a2853f1d3901d608680ef06690196001826301690186158843b1341013e99f8fb0806f2e9c217843b1ca100be0178de1006e1e7c030804e805f00bc03580ea805f010c0174037806e01940174071a45604f2032c065006e276a032c3d1003600dc6848013008201ea030c3531e4d013e0278da080a72f2c3cf404f855236f201bc9511b6100be684801a804704bc46640118026006a001c011000601d200ec66f0afd004601180d700220074085826e803b008c06b810b00461e7c011801104d2458c00d802f07a2035c42082d1003a37040478c450f9e408404d93450dde478468f89a30fca32247b38510805f00bc0119414805f008c1e881390022035c420818b0d2a09a46e0809b20d61684644824109290046011801101ad008e00d800300da00dc24a8a4f07de00bc140802300e2120a01bc02f00060a040118071006e3064876807c806f000c0178023050201c403694652622083c8d2947d0c4a00dc00780b8806f008c021800300a6006c017856b17fe076452a83f9050201c496d4023805e006c01b8003009e0a04030946501861bdc6be8b43070249ac14080611d7a008c8928b8d0432121c24640618476079c11c404f8006052400d4037805e3af448380030502006c0ea80211462036c0d7835f0b4e5194411402f8022000e00183f50037006c017803100ea030401b80d704de1224337925300ed00de00d804f005e00c403a80032366097c03080370d2a193c5ef8229029e2caa01bc0032366494c14780770112193c0a780371d290186027801b006201d412f800300c2494c363808880c3006c017803100ea02a4027825f0492092c0248061000646cc04f807717be40bc6a3820b0db21f9c457823d1cfa05544f0818100c9027e027801b006201d412f91b30c9e048401b8eb4809f006c017803100ea4e2c38980770c9e19bc133402f803600c403a809f005e1a5406b864f04c2013a04fc0c124a609e403b82610911013e3898076805f006c186803100ea00bc02480612366013c4c78961059e263408d82850e561c9c38d872115b60aec094404f803600c403a91b300920184197830d005e000c06080fd013e0764327848910fa013c0c8826301462be45bc8df8813f006c0188075061a00bc03b871304c2035c03481f280ef40cc0014061800603048dc80c9048e4e2c81981d90912255471687f4805f000c8d989ab254e0b3c19d89d90e561c6c01789dd01921eaa017c95702320a1478182b9183a279c0ff89eb08e2494c4f9402b848e2ca48bd401b919a00bc4788905003600c40158247150a01dc49c92950e5e1d4c37d872b0e3624948b9806105061b9c0fb88e3050e24ca030c92d0b5a494415c893103fe1c3413c80bb07a611c4819402b805e006c4788031124e0c3c0158713150a24b449285ad050a0cec395872f0e361d4c78188cd02320ae415e870d0342027a017c1cf119900ae11f802b119a249449381cf00c200bc065402b80622414493830f003623c4024820905b200ac02588cd022a08d40348eb6805f0a1418782eb2529006e4828031005e006c03b8939063a02ac37381f711c624cc0a186dc815724dc01888f1120a00bc00d8077127202ac38780ce815724dc017803111e2241400d8077127202ac8818323019f0d5c47140ab8d8641640e8939e80ef0d0c1928663035606dc0ef91ed170a1a5a00dc02f0036008403b402f91e224140188049041200bc025823500d63d8a017c905006223c410482d9005e24dc4668927068a1c3c49c88e911c61b8c2f380ab01fa04c2065c9390042238a017c031061e23c4104900305b224b449b88cd0b5a090c395872f0e4e1ca438b87810ea61c843d083f1126a02ac01781a10282238c01089390bce196495b8001055e19fc306860b0a9617041a091a88157073c1418b051262183c43782a5176500be1749099259208fc499893904f600bc0d3828c80ef01dc471409f87d60f4a03bc8cd00c324940e58926805f00844828031005e01840f782210b9220dc92980b10981018601080611b6a4d740654061805e241401882df20063112017c905006200bc0309415047a00849874061804201240f881ef282a4c1c87986570ac5012e0f781f10412044a017c92f00425054983902b04b204d200dc925126e249c2de8938800b239c19a4003819e01a406b80cf00d202ac0518ebd0006098c12f802d000a0e041ba802f0036012c7d19019077a404c57d8309143a01dc6a5404b800602a488a80610006098c021859d0095018606780690152000c37c8555000a16142b584828097160400180cf0aaa006c12f802d000a0dd4017826303c6028c055864d0c7606a44a58a9f26be27847c8401b800600b406780050702)))) (q (q (ReplayFast.packedGroup 6 0x17400b8653021a04f4081836481cf039c02e863f0c9603b407782db01da0084060828104a213fc007814d000e0a540878169110209ba077c05d002e192c329847308de006c8638bdf01de050c85a8dc5055a1d3a073c05d0c7e194c09e80f3001e0344086810911520b6c0fd84730152039c0a781f881e703b402e865301fa399203bc1c70269017607680770042030418e805d08e211cc0a18f8704a101de0be813d08e60c6c02ecbdf03a100ee07981a70492013c2df808f04de01dc74e81ed0e021c14384873b27663b8474e808f009e3e343dc803b084e3eb40ec805d066a2f8415082571e8e304c78940f384ba2caa070cdc1265e1e7a05fc0ab01c20eec6b440ad89222d4c225853108c631cc6d989e9088d02ae07083b5214d028e85690c10a5214849158ae7037203ca050c1351d160a9c7a1407b80f6009c8cd84d7031640ac05a84cd0d9a0814405873d003643e432f8205233602841a581c480eb01d44f2831515a501ee019807a800b028400289e31a3240441c083831aa502860ef81f48117006c26b919b031640ac0e383f5241901ee34686872336068451180430021019e081833480af0fac07b4033804e00cc02b8045130a00840d087f680af00cc3318043004e008412181a1031602d415a910b04ce01ec11c808b060e3bd40db805703861a34366874300cd015e8858057027101ee0198027017d00ce0138033004206840c5938900f602840b88b1504ce47ec952825b0c8a14a416e821b1609028603d80330042068402180270142028c3668117162a099c11c91fb254a070a051c0270042075403d8003089e028403d80330042062c9c4802704ce3bd40b081668143008402280b10122062c9c48221160a430c59280430133058400d802d09b60e04129407ba5fe00840c59389160a08248754033804202d2013c07b00420624003817f006645bc14081a704c202b40528713014230cc013903300860262013cc332066009c2af40a185c600ce03d80a301561ac4357817502fe00cc05082df02ae082403981bd2642083a050c2610de609ea019c07b0146008405586d10312001c08a815501ae179c019821708da006c02a80db08060d3c0098043014102ae32880a381ea01ec00380ab0312028c06b8033042e008408a817f18660c8c0a2865905b206940f7846f108a036a07ac07b02fe028c0c48c33015602940568261000e1c4c81980f50133059c00880991b9a07045b540f584520572051c07b01560984010818902fe0c3405182290a1a03d4389815d906e063207ac11502aa044c2f3924501ad028e051807b004202ac130818902fe0c3428681ef01ea031a0a9c145022a05542de81a481eb2dd4389818c818f044c08a832902a9028e05580a304c6015409940a380f602ac13180210312001c0bf88791a5e14340f19285076e028a055c07b031205fc286816480ab01540ce408ba6ae397203dc0b500f60c9405581d504c6062c04f808b018e0a4414b82d918b5031e0218ed28117006c05a80ab03aa098c11c801317a20d9416082a101e901ee03d803d0156075405a82630342022c063815325ee006c021819508ea0ab4311415384724694093c7fd0035031e00d80c587ea00b2046c01b201a1ff2045c07b007a02ac0ea80b504c606b40c581a1065e022c0468229018a035c08d81150a4e044a062c713041a0dac008408d8472010c329832f05be02343128b0505e61c4c147873715c60312045c0b5011608e4021847105be2c14145808d0e261f3413c828f0a3e3fac00d83f508ea0654156920c811b035c08d811503ba0552045c09d045211c46d780d7018e05b408d407b8156075405a8263035a062c0d080b101160234048832f02a6049c0cc8227045201ec238877680f701ec06b811b0cda03f40ae852c833309e404f823901ae045402184ff08da085a093c0b1029e226409382df012211bc65281c70a59054e058808b035a0c340a98279013a06620a9c0b5016202440558263061a0274113822902a640c40ccc0db018e046c3bf80d682a702ac11481ad0342054c389811d043d054e8a780108147179c646407b865e054c0cc8bee8007000c051404b800601ea011c00300450126024804a8487000c45b40f3809203ca06ac00301a900ce0018032818f000c063416580060592041c003010505f6001817c8257000c095402580920092050c00301410906001890e8463000c488422f80060c9a0d4c0490351083e0018f3e810f000c04340818006020205fc003017d082e0249060838301240e0401f8006007a08bc003022d081e024862c812b012404a41ff80922b2202ec00300b906e602481b88167000c05941b1800606c20fdc0491e6107ce0248eea83df000c38841e7800619ca0b0c00302c1078e001894c83bf000c47241db800624120ecc0031b6d0756001913483a3000c1b141cf80923d4a0e5c003127507260018cd6838f000c5bb41bb80060cfa0d7c049103d06b60019458834f000c47641a58006244a0d0c0031b690676001935c832f000c4a1419180064aba0c5c003260d05ae024880c82bf000c937415980921fa2058c003016102d600180b482ab000c490414f8006076a0a4c00311a1051600189148287000c47a413d80062372098c003121904be001892a8253000c4654125809214ea090c0031239) (ReplayFast.packedGroup 6 0x8483d8035021901160428268807708a4a0a400989b2075c9088a810ac6002400782068017010c008868d0d2600ec00584d10272024406e819f032642c40d083e8801700ec09c868d0d2642c400584a30bc6011403681930c12076c09b8241026215f406d9136808b04e4349868d001600ec26890b1009209bc022807080930e4404d9071206609ac0178049026d0116180810880774d143498139008a48ac26e804b007609aa025c139008a48ac26e845500161a4c05a8137042200bc024c02d0782056a022c00b008a17ec0f2404580161a1c34681e50be601240e7400b8d2604e426b84cd23364d14022922b0a3a0e6c886800b0096155c1359062809709b44de81f48093210c04a4045899a4d148cd8693016a00ee048814304d500e62be8122804b009400d403582ca008436684d71d9900ae00b8fc2803b099c001c01d0042097c02282630362062c0d087f70006035c08d814501fa1e8a001c01d0006097c022902902d61f6a00ec04504c600ac00e8e7d0df240d200ec003006a007408a80d708e64274089401d8056007412f804504c61c4c087803902ba034a01cc003008a098c052820b035e00ec0b94035805600740f8800304be011413181b100a200d402480c11e7a012c7a48b75215900d619a84270df20884116804f192e023c06b803501fa04b408d80c709b2075c36b846d0071014616f802b04be011413180511e7a3f1c048815d15f22bec947815280a300ac001804504c6012e79e8fc709a6057201ac975006a3b82015c02b063a0c3c097403b89a6104424d402b807600740f8800304be098c0d8935f198a08540a5802b23f2510c092804b09b241fa025c04b0082160404c404b808a030482c80e50df208b404c403b808a098c05889e1049e421201cc18f01ce412200ec17104c63f140d8804101de006a001c25f008a098c0d8801d0006029497380211cd63314a2385d3007214cc01d8057181500ee08a8145042e069418b8285066a3c242188f0c8073511c2e98e6b03fa302c08a814503760c5c19a4003803a155c12f804504c606c4058818b0076012c002803900a2180c2e785d10006064c084908d0412015e11182250119000e34d8607000501460b8801c809739ac5e089e0807701140ae826301a500e600285570075007612f804504c606c400e804b03e200e402b8051038e016419a819b021e060c35e81ff044a2f64184405180ae06c4131825f003a012c0228067021e01440e386b9033607fc93f4067836208ba02bc1b104c6097c00e804b10160014028822e807300e4405821700a309ec0e38221026900e60e380390669012e00e81b101e209442f4874b020604f200ec0210362007410b81bb094a045200ec051002e00740bb81f10096097c13181b100561c4c2518021005a015c033834b0035019e06f84fd28e1015e234801b02e60d2c27e40518042012c12f8263036211fc234802d00a207c400e822f02ee1c4c0a6802b02e6483427e843b01ee0e9c8004051834e0b8c0a68efe8057085401591f9041a0492025c04b04c606c402b8021000a014408d888b02a9016684280670235015e025825f0362015c389811509fe035a028c25f008a098c010880b031640a2025c25f042e1c4c0e5401d84c61a7412f81b10096006c131825f008a06c4052805100b206ec389801d04f1016634e852d0e960b5c08a83010405012e18280a8807743d430140258462044410e4007815a0094083803b004a006c0568043000e0984a3f804b022e08d428b871c8097153423a804b00b20ec41db816880b3059c1bf83711add012e01680af077a058c6bd4007807602b40128b15001e012c059800702f205bc11a8945132e393c5be80f300b220f2059c0ad001e090a025c0ad004a012c08b82348097099c0078271017a090a012c043004a02cc5de804b192600840c2867504610096056879f06a637040368281001e046408f80e92052026c012411f9b82010c4a38083283a40da056ccf3015a19ec0d8826b0f3e370422890511e8902b633d8555008e06c4021825d222a374c08f85810f3e370422880ad030e05b4828907103e606a208fc25d0aaa16142b48703023e19ec02380431ba606c400d879f02aa065422889a3032d05b6228905103621acc4fd41699ad2146c7de41679aca146c7dc416185361bf2038c89700e20014a23415d812202c20abc14f00d63d542df8f5682a30ab409a414f9a8a32446a640eb8bd203aa06cc2d90412036402484e4829b024457c414384ce01140584065805e075403292da800b008409c869d17e6001404f819115f63702002c017028604e434e802122aa0b641cb800502c23c2a002c01702721a742ce802122aa2fcc32f86630d96214c18584710dbe00120a1c017030204e62fb80210c9605f208bc00703a9043e00a81b281e3005c07841098272069a07bd47f244903d61fb81e881e705441aa40ab933e00b41c080aa81df36241b282ab27f5039e2988b750849036610480d905b2012206dc1cd0261030608a85e702a902a60e3833480af0fd402b407d80b6057a02ec237008208ea01dc0170b19006610b846d01b5005e0d3805d01ce192c3298281002e006c060846f0152431c123825d0076371400c829f048a01f2060c01b00ba005c325865304a203bc01080c10bd63622077c2510036)) (q (ReplayFast.packedGroup 6 0x13404182f105260adc100402d803600c40248383005900ce77382ad1bf900c600c8d13055a35aa017c1511eb100260f58009026a0ab404983c11b7100a605f90a6803300a400c8043033a016c0084019803207ac137802582ca00340124029800e006417a81eb000b00145f08335055a0ecc7d34021855a21c200fc24d05220bc40414019803e009c00f80530031007e02a94148033006409581eb0eea006c84a8c848033079c0f58019003e1a5401381bf0105007e0f38019273e025c0c8802b003e00f403f81590d861cfc2c18b08803f079c00c939f037e07ac6d2802b247a046200cc12b0032009c095801903d600840f387b30d2a064416f801f05860bc4524829700e614ac09d9253241e11ac23e847b001a115c26c8f4a804304ac00c869503ce093414882f1004e007e0f58082803307ac03481350012055c15683bd1ef201a40ab83c100f236e2002c1eb028d00060028001003e044c006811502aa4a5c39587a910d6299c00c4005805e074c00d83f9000a4ec401784bd000b00840178005023200a40188033097a275a019c02f097e00c60178005023200a400d83f903a614043c28731022a4a5c0004029827208aa002c02f00360fe40a28029000a1b2c09c830d0236050402b82170f7604842559470805f00bc08980310b4e11cc10b8001063a1d8a017c115001a044a014c115028a19640e9831301e9007e00f885b0235007e00f80218042045200fc1d322ea219200ec007176d003e09a8007800e00d40124007803a003c015801f005e010c0038029046a00cc0439037222e03a434f40338056007c017801d005200ec11a402f803a0202003c01d000e0a540e4401f803e0d4c08b879e803f007400f4029803a057c095802904dd007e08b826e803b007422881b10f3d0076828802f003e007430e83ac803f00bc0068025005e4c9c020800f021a075c0d7801f00a2006c01b80ad006500de020889528ca0d72019c05d005500be01781b11252059401f801e805f22540d880410047006c1fa80aa803b008c238801c804711cc993815f0ca6049a00fc21701aa035a00ec473234a01f4863801d0ca6043499381d7071a0db40d38239008e22ac1eb811c803b11cc367800d264e4bdc1b6861700c5002674781511efd000600080cf07ee007a000c00d020a169c01180090172000405d831f0f86087406b801d0215008e00480b9000202ec25584b5019e00340824009843a035c0048105001a033c1fb800d019e007e0008d5d0175002600080bb0012033c00f85a7004604a40fb824706ae030c07680d1150a395c20a84cb038d008e07d8001017613242d3801f0012033c18c823f004611b426580cb00be1c4c05b810a804703ec0368148803f000405d801f0b4e132400ec5b7019a000405d8713234208fc18c812880130fdc0008df10175000600080cf004600849e6810480030034082831d043a035c0768033017200040a4801d005e12bc2f58129198e1edc390926321320324141923b15350006006810508e6030c2f3800908da0c8c07d80cb025218ac30787a50f4e1e84000403381da035c10e81d7099e00cc0a480370d5a1432019c00d020a00bc2388032806f46ac6088129001a041423980c30b7a012c064403381860c7401c80fa805f169c2f580cb005e00dc00e81290cb20c7433f87bd0f7e1da43cc80fb0066042c2d691c70b8a0324076821d0af6036406b402f803a04a432c831d0186179433f87bd0f5200ba00ec21d003a035a01bc3f501f500ce07d834b0986109c1fa85a700661d843af874d0f7a0f143429287164e0e2c18680b9034604a2019c0cb01f60d2c26185a7087a11041fd83fd01f202e4019874d0f7e1a14186831f08d202ea019c0fb0696130c1fa85a707960f1404e838b0b6222c405d8129063208fc2a080d6805f183c109401d8646091c00e40018cb200042dd867e803b0074135400d80b2466c006847309ae1e7c05a818b000600ac0ea802f008617ec01980a7003500ce05a8003004e1d6a017c4d70d9a0a3485084570bae42ea006c07123360434032800d005e0a3401980b50006018401b842c80c34f947694037a3360034032810d00e200bc019807b13f900ce07589a0805f00cc01b800b005e022c1d14037a3360434366850d0f3e06ac05a80031ce2156c01380a302f500be8cd810d00ca0034366802d00c200dc242922b005e02d400189f700ce143413e81ab0ab642b2033c4cd0d26002c033406180c200ce0198dc100161e7a019d19b03162da407184cd006639c2030d19b021a019414693e500c202d40018ed280c30184016407180ca01b61a580c480cf01b40fa4065a336019c8cd818b20560194013807680cb01941fa919b031640ac05a800300b21f2c02180a680cb466c0c5902b00ca010c0e38e6480db0a9c9064065a336019405a820500e90196013817c801b466c002800d00ce0274013801b000a04e41fa806480cf043407f83f5038e0ac2006d19b021a04e4146847100b200343cf8dc10a16019c07088a10a6236ca033cc4b090a00b41dd884e801b001409c80b50006009c00b801b19e2003411e4059a3360724366805909ae133403b8191013e01ac6e0801b129607840094059a336027c3cf405782063b22028c00f0b6e033492984f7128a201a025c209051d01261b08e38806b) (q (ReplayFast.packedGroup 4 0x62009c06b000b006c009801d00b606740024009802e006c00a8009000601043298022802b0024329801d00120b6497f8653044e004c0f380070ca6016c0ce8c85003e09ba004c009001f000ca0a400980120064035814f06fe003a004c0090b7e0052000d0550001001600283f2803b00145e84019800a3a0a00ac0051d19003e0028e8880133a3c002c02b03d60064004823d00860014010800e801300140f5801d002a002402180070ed5002600281eb091a013c10c8008803b005400380290b7e0072014c29b011100760028f13054e383a00ac007002a2f2c013879e802b009c002802103d621e43a5898905460f046c54009800a0aa40b04005802a00a400e8009000e001200ec009000e07ac17a804f0b7e2f82002c1eb00860bd400240158012001c0f580150086007200ac019029e04d41538f39009e0e040f58bfb020210c421b806f1e82028479e841f1e7500260038009002a00a63258043003207ac09940158012010c00c81eb047a00aa004c009004e006c017801903d609d41bf92da801300a400481eb001b194c62d8949283a4d8c04182f100e60a4c14b80452006005488986651d4211ec00681b51e9500a600d802d03d600a41c0837f027d00a600c8028805b07ac004854d006207b43808709005a194ca0e8c5b0066) (ReplayFast.packedGroup 2 0x9401580070002001400180090f3e370400590e680030014020800d12a2006c077800504ba00344a88001002100360078005800a010c00280130466006c00683f50f95003600d8015004e0034137401593123fe46974013a5b6006c009827506fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33838 : (runProg 6 (evenMask 217) (s33838,get4 s33838 0) p33838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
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
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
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
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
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
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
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
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h28 h32 h38 h56 h76 h88 h90 h96 h98 h100 h102 h104 h108 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s33838 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4104 u76 76),(R Z7802 u104 104),(R u1 Z3 1)⟩,⟨(R (R Z938 u20 20) u23 23),Z5186,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z2105,(R Z6246 u28 28),Z2105,Z2105⟩,⟨(R Z3014 u90 90),(R Z7075 u104 104),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4512,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1181,(R Z5390 u22 22),Z1181,Z1181⟩,⟨Z2295,(R Z6534 u98 98),Z2295,Z2295⟩,⟨(R Z3200 u64 64),(R Z7227 u28 28),(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4786 u8 8) u22 22),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1493,Z5824,Z1493,Z1493⟩,⟨(R Z2476 u44 44),(R Z6710 u118 118),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3488,(R Z7574 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z712,(R (R Z4951 u22 22) u76 76),Z712,Z712⟩,⟨Z1834,Z6091,Z1834,Z1834⟩,⟨Z2682,(R Z6868 u104 104),Z2682,Z2682⟩,⟨Z3762,(R Z7688 u98 98),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4190 u20 20) u22 22),Z7841,(R u65 Z31 65)⟩,⟨Z998,(R (R Z5215 u20 20) u23 23),Z998,Z998⟩,⟨Z2133,Z6306,Z2133,Z2133⟩,⟨(R u127 Z3061 127),(R (R Z7116 u28 28) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z275,Z4660,Z275,Z275⟩,⟨(R u26 Z1296 26),(R Z5413 u22 22),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2347,(R (R Z6562 u98 98) u118 118),Z2347,Z2347⟩,⟨(R u63 Z3237 63),(R Z7248 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4811 u8 8) u23 23),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1519 26),Z5879,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2526 113),(R Z6752 u28 28),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3589,Z7602,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z732 15),(R Z5047 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1927 38),(R Z6124 u28 28),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2745 113),(R Z6910 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3847,(R Z7714 u104 104),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4300 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1045 u22 22) u23 23),(R Z5303 u20 20),(R (R Z1045 u22 22) u23 23),(R (R Z1045 u22 22) u23 23)⟩,⟨(R Z2162 u44 44),(R Z6442 u118 118),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3108,Z7141,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4733 u8 8) u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1369,(R Z5489 u23 23),Z1369,Z1369⟩,⟨Z2364,Z6600,Z2364,Z2364⟩,⟨(R u127 Z3258 127),(R Z7274 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4885 u8 8),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5990 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2543 49),Z6817,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3644,(R Z7637 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z754 79),(R Z5080 u22 22),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1943 38),Z6158,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u56 (R u24 Z2875 24) 56),(R Z6993 u98 98),(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩,⟨Z3878,(R (R Z7741 u98 98) u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4364 u23 23),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1110,(R Z5345 u22 22),Z1110,Z1110⟩,⟨(R u108 Z2218 108),(R (R Z6486 u28 28) u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3153 127),(R Z7168 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4753 u8 8) u23 23),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5769 u100 100),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R Z2396 u102 102),(R Z6651 u104 104),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3357,(R Z7351 u118 118),Z3357,Z3357⟩⟩,⟨⟨Z691,(R (R (R Z4927 u20 20) u76 76) u100 100),Z691,Z691⟩,⟨Z1808,Z6050,Z1808,Z1808⟩,⟨(R u49 Z2597 49),(R (R Z6841 u98 98) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3712,(R Z7659 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5137,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2027 u104 104),(R Z6195 u98 98),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2961,(R Z7021 u104 104),Z2961,Z2961⟩,⟨(R Z4024 u8 8),(R (R Z7766 u98 98) u118 118),(R Z4024 u8 8),(R Z4024 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4126 u22 22),(R Z7815 u118 118),(R u65 Z19 65)⟩,⟨Z948,(R (R Z5196 u20 20) u22 22),Z948,Z948⟩,⟨Z2110,Z6264,Z2110,Z2110⟩,⟨Z3018,Z7098,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z213 1),(R Z4572 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1273,(R Z5396 u22 22),Z1273,Z1273⟩,⟨Z2314,(R Z6539 u98 98),Z2314,Z2314⟩,⟨Z3210,(R (R Z7231 u28 28) u104 104),Z3210,Z3210⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4792 u8 8) u22 22),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1497,Z5830,Z1497,Z1497⟩,⟨(R u108 Z2492 108),(R Z6724 u104 104),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3498,(R Z7578 u98 98),Z3498,Z3498⟩⟩,⟨⟨Z717,(R (R Z4962 u23 23) u76 76),Z717,Z717⟩,⟨(R Z1844 u44 44),(R Z6096 u118 118),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6882,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3773,(R Z7693 u98 98),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4248 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,(R (R Z5221 u20 20) u23 23),Z1005,Z1005⟩,⟨Z2141,(R Z6344 u118 118),Z2141,Z2141⟩,⟨Z3071,Z7125,Z3071,Z3071⟩⟩,⟨⟨Z285,Z4678,Z285,Z285⟩,⟨(R u26 Z1306 26),(R (R Z5444 u23 23) u100 100),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2351,(R Z6567 u98 98),Z2351,Z2351⟩,⟨(R u63 Z3242 63),(R Z7254 u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4842 u8 8),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1546,Z5943,Z1546,Z1546⟩,⟨(R u113 Z2530 113),Z6760,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3615,(R Z7615 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5061 u20 20),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u38 Z1931 38),(R Z6131 u98 98),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2770 38),Z6962,(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3860,Z7722,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z88,(R Z4320 u23 23),Z88,Z88⟩,⟨Z1052,(R (R Z5314 u22 22) u23 23),Z1052,Z1052⟩,⟨Z2168,(R Z6450 u28 28),Z2168,Z2168⟩,⟨Z3112,Z7146,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4738 u8 8) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1376,(R Z5502 u23 23),Z1376,Z1376⟩,⟨(R u38 Z2368 38),Z6616,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3263 127),Z7287,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4893 u8 8),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6014,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),(R (R Z6822 u28 28) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3660,(R Z7642 u28 28),Z3660,Z3660⟩⟩,⟨⟨(R u15 Z759 15),(R Z5086 u22 22),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1948 38),(R Z6164 u118 118),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u49 Z2920 49),(R Z6998 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3882,(R Z7747 u98 98),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z141,Z4440,Z141,Z141⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5351 u22 22),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2229,(R Z6494 u98 98),Z2229,Z2229⟩,⟨(R u127 Z3164 127),(R Z7172 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4767 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1468 u31 31),(R Z5774 u100 100),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R Z2400 u102 102),Z6670,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3433,(R Z7380 u104 104),Z3433,Z3433⟩⟩,⟨⟨Z695,(R (R Z4935 u20 20) u76 76),Z695,Z695⟩,⟨(R Z1813 u100 100),(R Z6062 u98 98),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2622 113),(R (R Z6846 u98 98) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3719,(R Z7666 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5153 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z2032 38),(R Z6207 u104 104),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u26 Z2981 26),(R Z7036 u118 118),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨(R Z4048 u8 8),(R Z7778 u104 104),(R Z4048 u8 8),(R Z4048 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4152 u100 100),(R Z7822 u104 104),(R u65 Z23 65)⟩,⟨Z952,(R (R Z5202 u20 20) u22 22),Z952,Z952⟩,⟨Z2116,Z6280,Z2116,Z2116⟩,⟨(R u63 Z3025 63),Z7106,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4588 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1282 u90 90),(R Z5402 u22 22),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2326,(R (R Z6544 u98 98) u104 104),Z2326,Z2326⟩,⟨Z3219,(R Z7237 u28 28),Z3219,Z3219⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4798 u8 8) u22 22),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 Z1503 32),Z5845,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2510 49),(R Z6736 u28 28),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3519,Z7585,Z3519,Z3519⟩⟩,⟨⟨Z721,(R (R Z5014 u76 76) u100 100),Z721,Z721⟩,⟨Z1912,Z6104,Z1912,Z1912⟩,⟨Z2700,(R Z6894 u104 104),Z2700,Z2700⟩,⟨Z3799,(R Z7698 u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4276 u22 22) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1012,(R (R Z5270 u20 20) u100 100),Z1012,Z1012⟩,⟨Z2145,Z6406,Z2145,Z2145⟩,⟨(R (R (R Z3096 u28 28) u44 44) u64 64),(R Z7129 u98 98),(R (R (R Z3096 u28 28) u44 44) u64 64),(R (R (R Z3096 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z295 u102 102),Z4694,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R u26 Z1311 26) u28 28),(R Z5453 u23 23),(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨(R u38 Z2356 38),(R Z6575 u104 104),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3250 127),Z7261,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4862 u8 8) u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1550 u96 96),Z5959,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2534 113),(R Z6772 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3619,Z7629,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z745 79),(R Z5068 u20 20),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1935 38),Z6140,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2847 127),(R (R Z6975 u28 28) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3864,(R Z7730 u118 118),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4342 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1064,(R (R Z5320 u22 22) u23 23),Z1064,Z1064⟩,⟨(R u108 Z2175 108),(R Z6458 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3116 108),(R Z7152 u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z380,(R (R Z4744 u8 8) u76 76),Z380,Z380⟩,⟨Z1389,(R Z5613 u100 100),Z1389,Z1389⟩,⟨Z2380,(R Z6623 u118 118),Z2380,Z2380⟩,⟨(R (R Z3316 u96 96) u120 120),Z7291,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4905 u22 22) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1770,Z6026,Z1770,Z1770⟩,⟨(R u49 Z2551 49),(R Z6829 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3684,(R (R Z7646 u28 28) u98 98),Z3684,Z3684⟩⟩,⟨⟨(R u15 Z765 15),(R Z5095 u23 23),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2001,Z6172,Z2001,Z2001⟩,⟨(R u113 Z2943 113),(R Z7009 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨(R (R Z3976 u8 8) u76 76),(R (R (R Z7752 u98 98) u104 104) u118 118),(R (R Z3976 u8 8) u76 76),(R (R Z3976 u8 8) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z4456,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1167,(R Z5362 u22 22),Z1167,Z1167⟩,⟨(R u108 Z2274 108),Z6518,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3177,Z7216,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4774 u8 8) u20 20) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1478,(R Z5781 u100 100),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6695 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3439,(R Z7416 u104 104),Z3439,Z3439⟩⟩,⟨⟨Z703,(R (R Z4940 u22 22) u76 76),Z703,Z703⟩,⟨Z1819,Z6068,Z1819,Z1819⟩,⟨(R u113 Z2633 113),Z6853,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3733,(R (R Z7672 u28 28) u104 104),Z3733,Z3733⟩⟩,⟨⟨Z903,Z5167,Z903,Z903⟩,⟨(R u56 Z2038 56),(R Z6226 u118 118),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2994,(R Z7043 u98 98),Z2994,Z2994⟩,⟨(R (R Z4062 u23 23) u76 76),(R Z7792 u118 118),(R (R Z4062 u23 23) u76 76),(R (R Z4062 u23 23) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4172,(R (R Z7830 u104 104) u118 118),(R u65 Z27 65)⟩,⟨Z965,(R (R Z5207 u20 20) u22 22),Z965,Z965⟩,⟨Z2125,(R Z6288 u118 118),Z2125,Z2125⟩,⟨(R u127 Z3050 127),(R (R Z7111 u28 28) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4644,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,(R Z5407 u22 22),Z1287,Z1287⟩,⟨Z2342,(R Z6556 u98 98),Z2342,Z2342⟩,⟨Z3226,Z7244,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4806 u8 8) u23 23),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1510,Z5859,Z1510,Z1510⟩,⟨(R u49 Z2516 49),Z6742,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3572,(R (R Z7590 u98 98) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z727 15),(R Z5030 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1920 u102 102),Z6118,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2738 113),Z6900,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3829,Z7708,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4288 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1019 u88 88),(R Z5294 u20 20),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2155,(R Z6423 u104 104),Z2155,Z2155⟩,⟨Z3101,(R Z7134 u98 98),Z3101,Z3101⟩⟩,⟨⟨(R Z299 u102 102),Z4716,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5471 u23 23) u100 100),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2360,(R Z6594 u118 118),Z2360,Z2360⟩,⟨(R u127 Z3254 127),(R Z7265 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z4867 u8 8) u100 100),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5978,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),Z6809,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3637,(R (R Z7633 u28 28) u98 98),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5073 u22 22) u23 23),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1939 38),Z6146,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2855 u120 120),(R Z6981 u28 28),(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3874,(R Z7737 u98 98),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4350 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1074,(R (R Z5326 u22 22) u23 23),Z1074,Z1074⟩,⟨Z2189,(R (R Z6467 u28 28) u104 104),Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R Z7157 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4749 u8 8) u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1429,(R Z5761 u100 100),Z1429,Z1429⟩,⟨Z2387,(R Z6642 u104 104),Z2387,Z2387⟩,⟨Z3324,(R Z7332 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z671,(R Z4917 u76 76),Z671,Z671⟩,⟨Z1786,Z6034,Z1786,Z1786⟩,⟨(R (R Z2593 u98 98) u118 118),Z6836,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3703,(R (R Z7651 u28 28) u98 98),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z793 79),(R Z5117 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2019,(R Z6188 u28 28),Z2019,Z2019⟩,⟨(R u113 Z2953 113),(R Z7016 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R (R Z3990 u8 8) u23 23),(R (R Z7757 u98 98) u118 118),(R (R Z3990 u8 8) u23 23),(R (R Z3990 u8 8) u23 23)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4488,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1176 u88 88),(R (R Z5377 u22 22) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6527 u118 118),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3196,Z7223,Z3196,Z3196⟩⟩,⟨⟨Z459,(R (R Z4780 u8 8) u20 20),Z459,Z459⟩,⟨Z1482,Z5817,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6702 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3455,(R Z7567 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z708,(R (R Z4946 u22 22) u76 76),Z708,Z708⟩,⟨Z1825,Z6079,Z1825,Z1825⟩,⟨Z2645,(R Z6861 u118 118),Z2645,Z2645⟩,⟨Z3758,(R Z7684 u28 28),Z3758,Z3758⟩⟩,⟨⟨Z913,Z5176,Z913,Z913⟩,⟨(R u56 Z2047 56),Z6232,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3005,(R Z7051 u118 118),Z3005,Z3005⟩,⟨(R Z4092 u76 76),(R Z7796 u118 118),(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4108 u76 76),Z7804,(R u1 Z5 1)⟩,⟨(R (R Z939 u20 20) u23 23),Z5189,(R (R Z939 u20 20) u23 23),(R (R Z939 u20 20) u23 23)⟩,⟨Z2107,(R Z6248 u28 28),Z2107,Z2107⟩,⟨(R Z3015 u90 90),(R Z7095 u28 28),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z194,(R Z4560 u100 100),Z194,Z194⟩,⟨Z1235,(R Z5391 u22 22),Z1235,Z1235⟩,⟨Z2300,(R Z6535 u98 98),Z2300,Z2300⟩,⟨(R Z3201 u64 64),(R (R Z7228 u28 28) u98 98),(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4787 u8 8) u22 22),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1494,Z5826,Z1494,Z1494⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6711 u118 118),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3489,(R Z7575 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z714,(R (R (R Z4956 u23 23) u76 76) u100 100),Z714,Z714⟩,⟨Z1837,Z6092,Z1837,Z1837⟩,⟨Z2688,Z6873,Z2688,Z2688⟩,⟨Z3763,(R Z7689 u98 98),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4191 u20 20) u22 22),Z7850,(R u65 Z32 65)⟩,⟨Z999,(R (R Z5216 u20 20) u23 23),Z999,Z999⟩,⟨Z2134,(R Z6310 u98 98),Z2134,Z2134⟩,⟨(R u127 Z3062 127),(R Z7117 u28 28),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z276,Z4668,Z276,Z276⟩,⟨(R u26 Z1297 26),(R Z5414 u22 22),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2348,(R (R Z6563 u98 98) u118 118),Z2348,Z2348⟩,⟨(R u63 Z3238 63),(R Z7249 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4812 u8 8) u23 23),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1534,Z5883,Z1534,Z1534⟩,⟨(R u113 Z2527 113),(R Z6754 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3591,(R Z7603 u118 118),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5057 u20 20) u22 22),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1928 38),Z6126,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z2750 u118 118),(R Z6915 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3848,(R Z7715 u104 104),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4306 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1046 u22 22) u23 23),(R Z5308 u20 20),(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨(R u108 Z2163 108),(R Z6444 u118 118),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3109 108),Z7142,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4734 u8 8) u20 20) u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1370,(R Z5490 u23 23),Z1370,Z1370⟩,⟨(R u38 Z2365 38),(R Z6603 u104 104),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3259 127),(R Z7275 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4888 u8 8),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5991 u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6818 u28 28),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3649,(R Z7639 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z755 79),(R Z5081 u22 22),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1944 38),Z6159,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u56 (R u24 Z2878 24) 56),(R (R Z6994 u98 98) u104 104),(R u56 (R u24 Z2878 24) 56),(R u56 (R u24 Z2878 24) 56)⟩,⟨Z3879,(R Z7744 u98 98),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4366 u23 23),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1119,(R Z5346 u22 22),Z1119,Z1119⟩,⟨(R u108 Z2219 108),(R (R Z6488 u28 28) u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3154 127),Z7169,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4758 u8 8) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5770 u100 100),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2397,Z6663,Z2397,Z2397⟩,⟨Z3359,(R (R Z7355 u98 98) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z692,(R (R Z4930 u20 20) u76 76),Z692,Z692⟩,⟨Z1809,(R Z6054 u28 28),Z1809,Z1809⟩,⟨(R u49 Z2598 49),(R Z6842 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3713,(R (R Z7660 u28 28) u104 104),Z3713,Z3713⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5149 u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2028 u104 104),Z6200,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2965,Z7026,Z2965,Z2965⟩,⟨(R Z4034 u8 8),(R Z7767 u98 98),(R Z4034 u8 8),(R Z4034 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4128 u22 22),(R Z7817 u118 118),(R u65 Z20 65)⟩,⟨Z949,(R (R (R Z5198 u20 20) u22 22) u100 100),Z949,Z949⟩,⟨Z2112,(R Z6267 u104 104),Z2112,Z2112⟩,⟨(R u63 Z3019 63),(R Z7100 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4574 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1274,(R Z5397 u22 22),Z1274,Z1274⟩,⟨Z2317,(R Z6540 u98 98),Z2317,Z2317⟩,⟨Z3213,(R Z7234 u28 28),Z3213,Z3213⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4793 u8 8) u22 22),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1499,Z5833,Z1499,Z1499⟩,⟨(R u108 Z2493 108),(R Z6729 u118 118),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3500,(R Z7581 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z718,(R (R Z4964 u23 23) u76 76),Z718,Z718⟩,⟨Z1871,Z6098,Z1871,Z1871⟩,⟨(R Z2697 u100 100),Z6888,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3774,(R Z7694 u98 98),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4254 u22 22) u23 23),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1006,(R (R Z5248 u20 20) u100 100),Z1006,Z1006⟩,⟨Z2142,Z6346,Z2142,Z2142⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7126 u118 118),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z287,Z4680,Z287,Z287⟩,⟨(R u26 Z1307 26),(R Z5447 u23 23),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2352,(R Z6568 u98 98),Z2352,Z2352⟩,⟨(R (R u63 (R Z3247 u31 31) 63) u64 64),(R (R Z7255 u98 98) u118 118),(R (R u63 (R Z3247 u31 31) 63) u64 64),(R (R u63 (R Z3247 u31 31) 63) u64 64)⟩⟩,⟨⟨Z567,(R Z4848 u8 8),Z567,Z567⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5947 u118 118),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2531 113),Z6761,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3616,(R (R Z7616 u104 104) u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5063 u20 20) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1932 38),(R Z6132 u98 98),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2806,(R (R Z6972 u28 28) u98 98),Z2806,Z2806⟩,⟨Z3861,Z7727,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4322 u23 23),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1053,(R (R Z5315 u22 22) u23 23),Z1053,Z1053⟩,⟨Z2169,(R Z6452 u28 28),Z2169,Z2169⟩,⟨(R u108 Z3113 108),Z7148,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4739 u8 8) u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1381,(R Z5505 u23 23),Z1381,Z1381⟩,⟨Z2375,Z6619,Z2375,Z2375⟩,⟨(R u127 Z3291 127),(R Z7288 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4894 u8 8),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u38 Z1723 38),Z6019,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2548 49),(R Z6826 u28 28),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3672,(R (R Z7643 u28 28) u98 98),Z3672,Z3672⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5087 u22 22),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u38 Z1950 38),Z6166,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u49 Z2921 49),(R (R Z6999 u98 98) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3883,(R (R Z7748 u98 98) u104 104),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4444,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5353 u22 22) u100 100),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2241,(R Z6495 u98 98),Z2241,Z2241⟩,⟨(R u127 Z3165 127),(R Z7186 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4768 u8 8) u20 20) u22 22),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1469 u31 31),(R Z5775 u100 100),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2401,Z6690,Z2401,Z2401⟩,⟨Z3434,(R (R Z7381 u104 104) u118 118),Z3434,Z3434⟩⟩,⟨⟨Z696,(R (R Z4936 u20 20) u76 76),Z696,Z696⟩,⟨(R Z1814 u100 100),(R Z6063 u98 98),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2623 113),(R Z6847 u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3721,(R (R Z7669 u28 28) u104 104),Z3721,Z3721⟩⟩,⟨⟨Z864,(R Z5155 u100 100),Z864,Z864⟩,⟨(R u56 (R u38 Z2033 38) 56),Z6210,(R u56 (R u38 Z2033 38) 56),(R u56 (R u38 Z2033 38) 56)⟩,⟨(R u26 Z2984 26),Z7040,(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨(R Z4052 u76 76),(R Z7779 u104 104),(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4160,(R Z7827 u104 104),(R u65 Z24 65)⟩,⟨Z960,(R (R Z5203 u20 20) u22 22),Z960,Z960⟩,⟨Z2119,Z6282,Z2119,Z2119⟩,⟨(R u63 Z3037 63),(R Z7107 u28 28),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4624,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1283 u90 90),(R Z5403 u22 22),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2329,(R Z6546 u98 98),Z2329,Z2329⟩,⟨Z3222,(R Z7238 u98 98),Z3222,Z3222⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4800 u8 8) u23 23),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 Z1504 32),Z5849,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2511 49),(R Z6738 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3524,(R Z7586 u118 118),Z3524,Z3524⟩⟩,⟨⟨Z722,(R (R Z5015 u76 76) u100 100),Z722,Z722⟩,⟨Z1913,Z6106,Z1913,Z1913⟩,⟨(R u49 Z2706 49),Z6895,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3823,Z7701,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4282 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1016,(R (R Z5271 u20 20) u100 100),Z1016,Z1016⟩,⟨Z2146,Z6408,Z2146,Z2146⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z7130 u98 98) u104 104),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z296 u102 102),Z4696,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R u26 Z1312 26) u28 28),(R (R Z5466 u23 23) u100 100),(R (R u26 Z1312 26) u28 28),(R (R u26 Z1312 26) u28 28)⟩,⟨(R u38 Z2357 38),Z6580,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3251 127),Z7262,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z4863 u8 8) u100 100),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5967,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2535 113),(R Z6786 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3620,(R Z7630 u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z746 79),(R Z5069 u20 20),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1936 38),(R Z6142 u104 104),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z2849 127),(R Z6978 u28 28),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3866,(R Z7732 u118 118),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4344 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1070,(R (R Z5321 u22 22) u23 23),Z1070,Z1070⟩,⟨(R u108 Z2178 108),(R Z6460 u28 28),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3117 108),(R Z7154 u104 104),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z390,(R (R Z4745 u8 8) u76 76),Z390,Z390⟩,⟨Z1390,(R Z5665 u100 100),Z1390,Z1390⟩,⟨Z2381,(R Z6624 u118 118),Z2381,Z2381⟩,⟨Z3317,(R Z7292 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4906 u23 23) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1771,Z6030,Z1771,Z1771⟩,⟨(R u113 Z2569 113),Z6830,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3686,(R (R Z7648 u28 28) u98 98),Z3686,Z3686⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5098 u23 23),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2002,Z6174,Z2002,Z2002⟩,⟨(R u113 Z2946 113),Z7012,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨(R Z3980 u8 8),(R (R Z7753 u98 98) u104 104),(R Z3980 u8 8),(R Z3980 u8 8)⟩⟩⟩,⟨⟨⟨Z173,Z4468,Z173,Z173⟩,⟨Z1168,(R (R Z5374 u22 22) u100 100),Z1168,Z1168⟩,⟨(R u108 Z2280 108),Z6520,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3186,(R Z7217 u98 98),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4777 u8 8) u20 20),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1479,(R Z5784 u100 100),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6696 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3451,(R (R Z7446 u98 98) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z704,(R (R (R Z4942 u22 22) u76 76) u100 100),Z704,Z704⟩,⟨Z1821,Z6070,Z1821,Z1821⟩,⟨(R u113 Z2634 113),(R Z6854 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3735,(R Z7675 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z906,Z5168,Z906,Z906⟩,⟨(R u38 Z2041 38),(R Z6227 u118 118),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2997,Z7044,Z2997,Z2997⟩,⟨(R (R Z4064 u23 23) u76 76),Z7793,(R (R Z4064 u23 23) u76 76),(R (R Z4064 u23 23) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4176,(R Z7831 u104 104),(R u65 Z28 65)⟩,⟨Z966,(R (R Z5209 u20 20) u23 23),Z966,Z966⟩,⟨Z2128,Z6290,Z2128,Z2128⟩,⟨(R u127 Z3051 127),(R Z7112 u28 28),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4648,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1293 26),(R Z5408 u22 22),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2343,(R Z6558 u98 98),Z2343,Z2343⟩,⟨(R Z3227 u118 118),Z7245,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4807 u8 8) u23 23),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 (R u26 Z1512 26) 32),Z5864,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u49 Z2517 49),Z6745,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3575,(R Z7594 u98 98),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z728 15),(R Z5031 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1922 u102 102),Z6120,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2739 113),(R Z6905 u28 28),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3830,(R Z7710 u118 118),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4292 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1021 u88 88),(R Z5296 u20 20),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2156,Z6434,Z2156,Z2156⟩,⟨(R u108 Z3105 108),(R (R Z7135 u98 98) u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z300,Z4718,Z300,Z300⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5472 u23 23) u100 100),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2361,(R Z6595 u118 118),Z2361,Z2361⟩,⟨(R u127 Z3255 127),Z7268,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z618,(R Z4876 u8 8),Z618,Z618⟩,⟨(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R Z5982 u28 28),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64)⟩,⟨(R u113 Z2540 113),(R Z6811 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3639,(R Z7634 u28 28),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z750 79),(R Z5075 u22 22),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1940 38),Z6147,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u56 (R u24 Z2863 24) 56),(R Z6982 u98 98),(R u56 (R u24 Z2863 24) 56),(R u56 (R u24 Z2863 24) 56)⟩,⟨Z3875,(R Z7738 u98 98),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4354 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1075,(R Z5340 u22 22),Z1075,Z1075⟩,⟨(R Z2212 u44 44),(R Z6470 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3140 63),Z7159,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4750 u8 8) u76 76),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5762 u100 100),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2390,(R Z6643 u104 104),Z2390,Z2390⟩,⟨Z3325,(R (R Z7336 u28 28) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z688,(R (R (R Z4921 u20 20) u22 22) u76 76),Z688,Z688⟩,⟨Z1787,Z6036,Z1787,Z1787⟩,⟨Z2594,(R Z6837 u118 118),Z2594,Z2594⟩,⟨Z3704,(R (R Z7653 u28 28) u104 104),Z3704,Z3704⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5120,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2022,Z6190,Z2022,Z2022⟩,⟨(R u113 Z2955 113),(R Z7018 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R (R Z3992 u8 8) u23 23),(R Z7758 u98 98),(R (R Z3992 u8 8) u23 23),(R (R Z3992 u8 8) u23 23)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4496,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1177 u88 88),(R (R Z5378 u22 22) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6528 u118 118),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3197,Z7224,Z3197,Z3197⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4782 u8 8) u20 20),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1490,Z5818,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6703 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3456,(R (R Z7568 u28 28) u98 98),Z3456,Z3456⟩⟩,⟨⟨Z709,(R (R Z4947 u22 22) u76 76),Z709,Z709⟩,⟨Z1828,Z6086,Z1828,Z1828⟩,⟨Z2647,(R Z6865 u104 104),Z2647,Z2647⟩,⟨Z3759,(R (R Z7685 u28 28) u118 118),Z3759,Z3759⟩⟩,⟨⟨(R Z914 u90 90),Z5177,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2083,Z6236,Z2083,Z2083⟩,⟨Z3008,Z7052,Z3008,Z3008⟩,⟨(R Z4096 u76 76),(R Z7799 u104 104),(R Z4096 u76 76),(R Z4096 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4116 u76 76),(R Z7813 u118 118),(R u1 Z8 1)⟩,⟨(R (R Z940 u20 20) u23 23),(R (R (R Z5193 u20 20) u22 22) u23 23),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z2108,(R Z6256 u98 98),Z2108,Z2108⟩,⟨(R Z3016 u90 90),Z7096,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4564 u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1236 26),(R Z5393 u22 22),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2302,(R Z6536 u98 98),Z2302,Z2302⟩,⟨(R Z3203 u64 64),(R Z7229 u28 28),(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨Z492,(R (R (R Z4789 u8 8) u22 22) u100 100),Z492,Z492⟩,⟨Z1495,Z5827,Z1495,Z1495⟩,⟨(R Z2478 u64 64),(R Z6712 u118 118),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3495,(R (R Z7576 u28 28) u118 118),Z3495,Z3495⟩⟩,⟨⟨Z715,(R (R Z4958 u23 23) u76 76),Z715,Z715⟩,⟨(R Z1839 u44 44),(R Z6094 u118 118),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6880,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3764,(R (R Z7690 u98 98) u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4192 u20 20) u22 22),(R Z7851 u118 118),(R u65 Z34 65)⟩,⟨Z1000,(R (R Z5218 u20 20) u23 23),Z1000,Z1000⟩,⟨Z2135,Z6316,Z2135,Z2135⟩,⟨(R u127 Z3063 127),(R Z7118 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z281,Z4672,Z281,Z281⟩,⟨(R u26 Z1298 26),(R Z5417 u22 22),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2349,(R (R Z6564 u98 98) u118 118),Z2349,Z2349⟩,⟨(R u63 Z3239 63),(R (R Z7250 u98 98) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4828 u8 8) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1535,(R Z5915 u98 98),Z1535,Z1535⟩,⟨(R u113 Z2528 113),Z6755,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3613,Z7604,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5058 u20 20) u23 23),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1929 38),Z6128,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u56 (R u38 Z2756 38) 56),Z6919,(R u56 (R u38 Z2756 38) 56),(R u56 (R u38 Z2756 38) 56)⟩,⟨Z3858,(R (R Z7716 u104 104) u118 118),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4308 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1048 u22 22),(R Z5309 u20 20),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2165 108),Z6446,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3110,Z7144,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4735 u8 8) u22 22) u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1371,(R Z5492 u23 23),Z1371,Z1371⟩,⟨(R u38 Z2366 38),Z6607,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3260 127),(R (R Z7276 u104 104) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4890 u8 8),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5996,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2545 49),(R (R Z6819 u28 28) u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3654,(R Z7640 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R u79 Z757 79),(R Z5082 u22 22),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1945 38),(R Z6162 u118 118),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R (R u56 Z2880 56) u64 64),(R Z6995 u98 98),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩,⟨Z3880,(R Z7745 u98 98),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4368 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1123 u88 88),(R Z5348 u22 22),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u108 Z2223 108),(R Z6490 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3162 127),(R Z7170 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4761 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,(R Z5772 u100 100),Z1447,Z1447⟩,⟨(R Z2398 u102 102),(R Z6667 u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3378,(R (R Z7360 u98 98) u118 118),Z3378,Z3378⟩⟩,⟨⟨Z693,(R (R Z4932 u20 20) u76 76),Z693,Z693⟩,⟨Z1810,(R Z6056 u28 28),Z1810,Z1810⟩,⟨(R u49 Z2610 49),(R Z6844 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3715,(R Z7663 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5150 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,Z6202,Z2029,Z2029⟩,⟨Z2977,(R Z7032 u118 118),Z2977,Z2977⟩,⟨(R Z4036 u8 8),(R (R Z7768 u98 98) u118 118),(R Z4036 u8 8),(R Z4036 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4130 u23 23),(R Z7820 u104 104),(R u65 Z21 65)⟩,⟨Z950,(R (R Z5200 u20 20) u22 22),Z950,Z950⟩,⟨Z2113,Z6271,Z2113,Z2113⟩,⟨(R u63 Z3023 63),Z7104,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4576 u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1277,(R Z5399 u22 22),Z1277,Z1277⟩,⟨Z2318,(R (R Z6542 u98 98) u104 104),Z2318,Z2318⟩,⟨Z3215,(R Z7235 u28 28),Z3215,Z3215⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4795 u8 8) u22 22),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1500,Z5834,Z1500,Z1500⟩,⟨(R Z2504 u104 104),Z6731,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3505,Z7582,Z3505,Z3505⟩⟩,⟨⟨Z719,(R (R Z4981 u76 76) u100 100),Z719,Z719⟩,⟨(R u38 Z1873 38),Z6100,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2698 u100 100) u120 120),(R Z6891 u98 98),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3793,(R (R Z7695 u98 98) u118 118),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4264 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1010,(R Z5256 u20 20),Z1010,Z1010⟩,⟨Z2143,(R Z6402 u28 28),Z2143,Z2143⟩,⟨(R (R Z3093 u28 28) u64 64),Z7127,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z290,Z4688,Z290,Z290⟩,⟨(R u26 Z1308 26),(R Z5449 u23 23),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u38 Z2353 38),Z6572,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3248 127),(R Z7256 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z576,(R (R Z4860 u8 8) u100 100),Z576,Z576⟩,⟨(R (R Z1548 u90 90) u96 96),Z5954,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2532 113),(R Z6762 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3617,(R Z7617 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z743 79),(R Z5066 u20 20),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1933 38),Z6136,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 (R u56 Z2814 56) 63),(R Z6973 u28 28),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,⟨Z3862,(R Z7728 u118 118),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4324 u23 23),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1057,(R (R (R Z5317 u22 22) u23 23) u100 100),Z1057,Z1057⟩,⟨Z2172,(R (R Z6454 u28 28) u98 98),Z2172,Z2172⟩,⟨(R u108 Z3114 108),(R Z7150 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4741 u8 8) u76 76) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1382,(R Z5610 u100 100),Z1382,Z1382⟩,⟨Z2377,Z6620,Z2377,Z2377⟩,⟨(R u127 Z3293 127),Z7289,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4900 u8 8),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1736,(R Z6022 u118 118),Z1736,Z1736⟩,⟨(R u49 Z2549 49),(R (R Z6827 u28 28) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3675,(R (R Z7644 u28 28) u98 98),Z3675,Z3675⟩⟩,⟨⟨(R u15 Z762 15),(R Z5090 u23 23),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1978,Z6168,Z1978,Z1978⟩,⟨(R u49 Z2932 49),(R Z7000 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3885,(R (R Z7750 u98 98) u104 104),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4448,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1127 u118 118),(R Z5356 u22 22),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 Z2269 108),Z6500,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3166 127),Z7198,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4769 u8 8) u20 20) u23 23),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1470 u31 31),(R Z5778 u100 100),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6691,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3436,(R Z7382 u104 104),Z3436,Z3436⟩⟩,⟨⟨Z697,(R (R (R Z4937 u22 22) u23 23) u76 76),Z697,Z697⟩,⟨(R Z1815 u100 100),(R Z6064 u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2624 113),(R Z6849 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3722,(R (R Z7670 u28 28) u104 104),Z3722,Z3722⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5156 u100 100),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2035,Z6218,Z2035,Z2035⟩,⟨Z2986,(R Z7041 u28 28),Z2986,Z2986⟩,⟨(R (R Z4058 u22 22) u76 76),(R (R Z7780 u104 104) u118 118),(R (R Z4058 u22 22) u76 76),(R (R Z4058 u22 22) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4164,(R (R Z7828 u104 104) u118 118),(R u65 Z25 65)⟩,⟨Z961,(R (R Z5204 u20 20) u22 22),Z961,Z961⟩,⟨Z2121,Z6283,Z2121,Z2121⟩,⟨(R u127 Z3045 127),(R (R Z7108 u28 28) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4628,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1285 u90 90),(R Z5404 u22 22),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2330,(R Z6547 u98 98),Z2330,Z2330⟩,⟨(R Z3224 u118 118),Z7240,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z512,(R (R Z4801 u8 8) u23 23),Z512,Z512⟩,⟨(R u26 Z1506 26),Z5853,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2514 49),Z6739,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3525,Z7587,Z3525,Z3525⟩⟩,⟨⟨Z723,(R (R Z5016 u76 76) u100 100),Z723,Z723⟩,⟨(R Z1918 u102 102),Z6107,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2707 49),Z6897,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3827,Z7702,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4284 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1017 u88 88),(R (R Z5273 u20 20) u100 100),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2153,(R Z6410 u98 98),Z2153,Z2153⟩,⟨Z3099,(R Z7131 u98 98),Z3099,Z3099⟩⟩,⟨⟨(R Z297 u102 102),Z4704,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R u26 Z1314 26) u28 28),(R (R Z5467 u23 23) u100 100),(R (R u26 Z1314 26) u28 28),(R (R u26 Z1314 26) u28 28)⟩,⟨Z2358,Z6588,Z2358,Z2358⟩,⟨(R u127 Z3252 127),(R Z7263 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z4864 u8 8) u100 100),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5968,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6806 u28 28),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3632,Z7631,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z747 79),(R Z5071 u20 20),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1937 38),(R Z6143 u104 104),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2850 127),(R Z6979 u28 28),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3868,(R Z7733 u98 98),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4346 u23 23),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1071,(R (R Z5323 u22 22) u23 23),Z1071,Z1071⟩,⟨Z2181,(R Z6464 u28 28),Z2181,Z2181⟩,⟨Z3119,(R Z7155 u104 104),Z3119,Z3119⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4746 u8 8) u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1392,Z5691,Z1392,Z1392⟩,⟨Z2384,(R Z6631 u104 104),Z2384,Z2384⟩,⟨Z3318,(R Z7325 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z659 79),(R Z4908 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1772,Z6031,Z1772,Z1772⟩,⟨(R u113 Z2571 113),(R Z6832 u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3697,(R (R Z7649 u28 28) u98 98),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z786 79),(R Z5100 u23 23),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2015,Z6184,Z2015,Z2015⟩,⟨(R u113 Z2947 113),(R Z7014 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨(R (R Z3986 u8 8) u22 22),(R Z7755 u98 98),(R (R Z3986 u8 8) u22 22),(R (R Z3986 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨Z179,(R Z4476 u100 100),Z179,Z179⟩,⟨Z1171,(R (R Z5375 u22 22) u100 100),Z1171,Z1171⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6522,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3194,Z7218,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4778 u8 8) u20 20),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1480,(R Z5785 u100 100),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6698,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3452,(R Z7454 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z705,(R (R Z4944 u22 22) u76 76),Z705,Z705⟩,⟨Z1822,Z6071,Z1822,Z1822⟩,⟨(R u113 Z2635 113),Z6855,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3739,(R Z7677 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R Z911 u90 90),Z5173,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u56 (R u38 Z2042 38) 56),(R Z6228 u118 118),(R u56 (R u38 Z2042 38) 56),(R u56 (R u38 Z2042 38) 56)⟩,⟨Z3002,(R Z7046 u104 104),Z3002,Z3002⟩,⟨(R Z4072 u76 76),(R Z7794 u118 118),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4184,(R (R Z7832 u104 104) u118 118),(R u65 Z29 65)⟩,⟨Z967,(R (R Z5210 u20 20) u23 23),Z967,Z967⟩,⟨Z2130,Z6292,Z2130,Z2130⟩,⟨(R u127 Z3056 127),(R Z7114 u28 28),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z247,Z4652,Z247,Z247⟩,⟨(R u26 Z1294 26),(R Z5410 u22 22),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2344,(R Z6559 u98 98),Z2344,Z2344⟩,⟨(R Z3228 u118 118),(R Z7246 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4808 u8 8) u23 23),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5865,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u49 Z2524 49),Z6747,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3578,(R Z7596 u98 98),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z730 15),(R Z5037 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1923,(R Z6122 u28 28),Z1923,Z1923⟩,⟨(R u113 Z2743 113),(R Z6907 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3831,Z7711,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4296 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1022 u88 88),(R Z5297 u20 20),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R Z2157 u44 44),Z6435,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3106,(R Z7136 u98 98),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z328 79),Z4720,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5481 u23 23),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u38 Z2362 38),(R Z6596 u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3256 127),(R Z7270 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4883 u8 8),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5983 u28 28),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,Z6814,Z2541,Z2541⟩,⟨Z3641,(R Z7635 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z751 79),(R Z5076 u22 22),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1941 38),Z6154,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u56 Z2871 56),(R Z6985 u104 104),(R u56 Z2871 56),(R u56 Z2871 56)⟩,⟨Z3876,(R (R Z7739 u98 98) u118 118),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4356 u23 23),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1107,(R (R Z5342 u22 22) u100 100),Z1107,Z1107⟩,⟨(R Z2214 u44 44),(R Z6478 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3151 127),Z7160,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4751 u8 8) u20 20),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5764 u100 100),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2393,(R (R Z6647 u104 104) u118 118),Z2393,Z2393⟩,⟨Z3351,(R Z7346 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z689,(R (R (R Z4922 u20 20) u23 23) u76 76),Z689,Z689⟩,⟨Z1789,Z6040,Z1789,Z1789⟩,⟨(R u49 Z2595 49),(R Z6839 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3708,(R Z7657 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5128 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2024 u104 104),Z6192,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2956 113),(R Z7019 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R (R Z4012 u8 8) u100 100),(R (R Z7764 u98 98) u118 118),(R (R Z4012 u8 8) u100 100),(R (R Z4012 u8 8) u100 100)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4500,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1179 u88 88),(R (R Z5380 u22 22) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6530,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R Z3198 u64 64),(R Z7225 u118 118),(R Z3198 u64 64),(R Z3198 u64 64)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4783 u8 8) u20 20),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1491,Z5819,Z1491,Z1491⟩,⟨Z2454,(R Z6704 u118 118),Z2454,Z2454⟩,⟨Z3458,(R Z7569 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z710,(R (R Z4948 u22 22) u76 76),Z710,Z710⟩,⟨Z1830,Z6088,Z1830,Z1830⟩,⟨(R u56 Z2664 56),(R Z6866 u104 104),(R u56 Z2664 56),(R u56 Z2664 56)⟩,⟨Z3760,(R Z7686 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R Z915 u90 90),Z5179,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2084,Z6242,Z2084,Z2084⟩,⟨Z3012,(R Z7058 u98 98),Z3012,Z3012⟩,⟨(R Z4098 u76 76),(R Z7800 u104 104),(R Z4098 u76 76),(R Z4098 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4120 u76 76),Z7814,(R u1 Z18 1)⟩,⟨(R Z941 u20 20),(R (R Z5195 u20 20) u22 22),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2109,Z6260,Z2109,Z2109⟩,⟨(R Z3017 u90 90),(R Z7097 u98 98),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4568 u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1238 26),(R Z5395 u22 22),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2312,(R Z6538 u98 98),Z2312,Z2312⟩,⟨Z3209,(R Z7230 u28 28),Z3209,Z3209⟩⟩,⟨⟨Z503,(R (R Z4791 u8 8) u22 22),Z503,Z503⟩,⟨Z1496,Z5828,Z1496,Z1496⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6721 u98 98),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3496,(R Z7577 u28 28),Z3496,Z3496⟩⟩,⟨⟨Z716,(R (R Z4959 u23 23) u76 76),Z716,Z716⟩,⟨(R Z1843 u44 44),(R Z6095 u118 118),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2695 u120 120),(R Z6881 u118 118),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3765,(R Z7691 u98 98),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z35,(R Z4228 u20 20),(R Z7852 u118 118),Z35⟩,⟨Z1004,(R (R Z5220 u20 20) u23 23),Z1004,Z1004⟩,⟨Z2136,Z6338,Z2136,Z2136⟩,⟨Z3068,(R Z7121 u104 104),Z3068,Z3068⟩⟩,⟨⟨Z284,Z4676,Z284,Z284⟩,⟨(R u26 Z1305 26),(R (R Z5433 u23 23) u100 100),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u38 Z2350 38),(R Z6566 u98 98),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3241 63),(R Z7253 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4839 u8 8) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1536,Z5931,Z1536,Z1536⟩,⟨(R u113 Z2529 113),(R Z6757 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3614,(R Z7614 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z737 15),(R Z5060 u20 20),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1930 38),(R Z6130 u98 98),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u56 (R u38 Z2767 38) 56),(R Z6925 u104 104),(R u56 (R u38 Z2767 38) 56),(R u56 (R u38 Z2767 38) 56)⟩,⟨Z3859,(R Z7717 u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4312 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,(R Z5312 u20 20),Z1051,Z1051⟩,⟨(R u108 Z2166 108),Z6448,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3111 108),(R Z7145 u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4736 u8 8) u23 23) u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1375,(R Z5493 u23 23),Z1375,Z1375⟩,⟨Z2367,Z6615,Z2367,Z2367⟩,⟨(R u127 Z3261 127),(R Z7277 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4892 u8 8),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6003 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6820 u28 28),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3656,(R (R Z7641 u28 28) u118 118),Z3656,Z3656⟩⟩,⟨⟨Z758,(R Z5084 u22 22),Z758,Z758⟩,⟨(R u38 Z1946 38),(R Z6163 u118 118),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2912,(R Z6997 u98 98),Z2912,Z2912⟩,⟨Z3881,(R (R Z7746 u98 98) u118 118),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z139,(R Z4432 u100 100),Z139,Z139⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5350 u22 22),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u108 Z2224 108),(R Z6492 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3163 127),Z7171,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4762 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1452,(R Z5773 u100 100),Z1452,Z1452⟩,⟨(R Z2399 u102 102),(R Z6668 u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3432,(R Z7361 u98 98),Z3432,Z3432⟩⟩,⟨⟨Z694,(R (R Z4933 u20 20) u76 76),Z694,Z694⟩,⟨(R Z1812 u100 100),Z6058,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2621 113),(R Z6845 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3716,(R (R Z7665 u28 28) u118 118),Z3716,Z3716⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5151 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z2031 38),(R Z6206 u104 104),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u26 Z2978 26),(R Z7034 u118 118),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨(R Z4044 u8 8),(R Z7769 u104 104),(R Z4044 u8 8),(R Z4044 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4140,(R (R Z7821 u104 104) u118 118),(R u65 Z22 65)⟩,⟨Z951,(R (R Z5201 u20 20) u22 22),Z951,Z951⟩,⟨Z2115,Z6272,Z2115,Z2115⟩,⟨(R u63 Z3024 63),(R Z7105 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4584 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1280,(R Z5401 u22 22),Z1280,Z1280⟩,⟨Z2319,(R (R Z6543 u98 98) u104 104),Z2319,Z2319⟩,⟨Z3216,(R (R Z7236 u28 28) u118 118),Z3216,Z3216⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4797 u8 8) u22 22),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5843,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u49 Z2509 49),Z6735,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3517,Z7584,Z3517,Z3517⟩⟩,⟨⟨Z720,(R (R Z4992 u76 76) u100 100),Z720,Z720⟩,⟨Z1911,Z6102,Z1911,Z1911⟩,⟨(R (R Z2699 u100 100) u120 120),Z6893,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3794,(R Z7696 u98 98),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4274 u22 22) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1011,(R (R Z5269 u20 20) u100 100),Z1011,Z1011⟩,⟨Z2144,(R Z6404 u28 28),Z2144,Z2144⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7128 u98 98),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z294,Z4692,Z294,Z294⟩,⟨(R (R u26 Z1310 26) u28 28),(R Z5450 u23 23),(R (R u26 Z1310 26) u28 28),(R (R u26 Z1310 26) u28 28)⟩,⟨Z2354,(R Z6574 u104 104),Z2354,Z2354⟩,⟨(R u127 Z3249 127),(R Z7258 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z586 u28 28),(R (R Z4861 u8 8) u100 100),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5956,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2533 113),Z6763,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3618,Z7627,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z744 79),(R Z5067 u20 20),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1934 38),Z6139,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2846 127),(R Z6974 u28 28),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3863,Z7729,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4330 u23 23) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1063,(R (R Z5319 u22 22) u23 23),Z1063,Z1063⟩,⟨(R u108 Z2174 108),(R (R Z6456 u28 28) u98 98),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3115,Z7151,Z3115,Z3115⟩⟩,⟨⟨Z349,(R (R Z4743 u8 8) u76 76),Z349,Z349⟩,⟨Z1388,(R Z5611 u100 100),Z1388,Z1388⟩,⟨Z2378,(R Z6622 u118 118),Z2378,Z2378⟩,⟨(R u127 Z3296 127),(R Z7290 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4904 u20 20) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1765,(R Z6023 u118 118),Z1765,Z1765⟩,⟨(R u49 Z2550 49),(R Z6828 u28 28),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3680,(R (R (R Z7645 u28 28) u98 98) u104 104),Z3680,Z3680⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5092 u23 23) u100 100),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1998,Z6170,Z1998,Z1998⟩,⟨(R u113 Z2940 113),(R Z7002 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3886,(R (R Z7751 u98 98) u104 104),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4452,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5361 u22 22),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u108 Z2271 108),(R Z6507 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3175,(R Z7215 u28 28),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4772 u8 8) u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1471 u31 31),(R Z5779 u100 100),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6694 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3437,(R Z7395 u118 118),Z3437,Z3437⟩⟩,⟨⟨Z702,(R (R Z4939 u22 22) u76 76),Z702,Z702⟩,⟨Z1817,Z6067,Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z6852,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3724,(R (R (R Z7671 u28 28) u104 104) u118 118),Z3724,Z3724⟩⟩,⟨⟨Z902,Z5166,Z902,Z902⟩,⟨(R u56 Z2036 56),Z6222,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2992,Z7042,Z2992,Z2992⟩,⟨(R (R Z4060 u22 22) u76 76),(R Z7781 u104 104),(R (R Z4060 u22 22) u76 76),(R (R Z4060 u22 22) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4168,(R Z7829 u104 104),(R u65 Z26 65)⟩,⟨Z964,(R (R Z5206 u20 20) u22 22),Z964,Z964⟩,⟨Z2122,(R Z6286 u118 118),Z2122,Z2122⟩,⟨(R u127 Z3049 127),(R Z7110 u28 28),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4636,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1286 u90 90),(R Z5406 u22 22),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2338,(R Z6555 u98 98),Z2338,Z2338⟩,⟨(R Z3225 u118 118),(R Z7241 u104 104),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4803 u8 8) u23 23) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u26 Z1507 26),Z5858,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2515 49),(R Z6741 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3566,(R Z7588 u98 98),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5017 u76 76) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1919 u102 102),Z6108,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2719 49),(R Z6899 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3828,(R Z7705 u104 104),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4286 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1018 u88 88),(R (R Z5276 u20 20) u100 100),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2154,Z6416,Z2154,Z2154⟩,⟨(R u108 Z3100 108),(R Z7133 u98 98),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z298 u102 102),Z4708,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1341,(R (R Z5469 u23 23) u100 100),Z1341,Z1341⟩,⟨(R u38 Z2359 38),Z6591,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3253 127),Z7264,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z4866 u8 8) u100 100),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5970,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6808 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3633,(R Z7632 u118 118),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z748 79),(R Z5072 u20 20),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1938 38),(R Z6144 u104 104),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2852 127),(R (R Z6980 u28 28) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3873,(R (R Z7734 u98 98) u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4348 u23 23),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1072,(R (R Z5325 u22 22) u23 23),Z1072,Z1072⟩,⟨(R Z2187 u98 98),(R (R Z6466 u28 28) u104 104),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u63 Z3127 63),(R (R Z7156 u104 104) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4747 u8 8) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1393,Z5692,Z1393,Z1393⟩,⟨Z2386,(R Z6639 u104 104),Z2386,Z2386⟩,⟨Z3320,(R Z7330 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4911 u76 76) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1783,Z6032,Z1783,Z1783⟩,⟨(R u113 Z2576 113),Z6835,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3699,(R (R (R Z7650 u28 28) u98 98) u118 118),Z3699,Z3699⟩⟩,⟨⟨(R u79 Z788 79),(R Z5101 u23 23),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2016,(R Z6186 u28 28),Z2016,Z2016⟩,⟨(R u113 Z2952 113),Z7015,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨(R (R Z3988 u8 8) u22 22),(R Z7756 u98 98),(R (R Z3988 u8 8) u22 22),(R (R Z3988 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4484,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1174,(R (R Z5376 u22 22) u100 100),Z1174,Z1174⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6526 u118 118),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3195,(R Z7220 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z455,(R (R Z4779 u8 8) u20 20),Z455,Z455⟩,⟨Z1481,(R Z5788 u100 100),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6700,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3454,(R Z7471 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z706,(R (R Z4945 u22 22) u76 76),Z706,Z706⟩,⟨Z1824,(R Z6075 u104 104),Z1824,Z1824⟩,⟨(R u113 Z2636 113),(R Z6856 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3756,(R (R Z7683 u28 28) u118 118),Z3756,Z3756⟩⟩,⟨⟨(R Z912 u90 90),Z5174,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u56 (R u38 Z2044 38) 56),Z6230,(R u56 (R u38 Z2044 38) 56),(R u56 (R u38 Z2044 38) 56)⟩,⟨Z3003,Z7050,Z3003,Z3003⟩,⟨(R (R Z4084 u76 76) u100 100),Z7795,(R (R Z4084 u76 76) u100 100),(R (R Z4084 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4188,Z7839,(R u65 Z30 65)⟩,⟨Z969,(R (R (R Z5212 u20 20) u23 23) u100 100),Z969,Z969⟩,⟨Z2131,(R Z6302 u28 28),Z2131,Z2131⟩,⟨(R u127 Z3057 127),(R Z7115 u28 28),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z4656,(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R u26 Z1295 26),(R Z5411 u22 22),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2345,(R Z6560 u98 98),Z2345,Z2345⟩,⟨(R Z3229 u118 118),Z7247,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4809 u8 8) u23 23),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1516 32),Z5875,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2525 113),Z6751,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3579,Z7601,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z731 15),(R Z5043 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1925 38),(R Z6123 u28 28),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2744 113),Z6909,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3842,(R Z7712 u104 104),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4298 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z5302 u20 20),Z1023,Z1023⟩,⟨(R Z2159 u44 44),Z6438,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u108 Z3107 108),(R Z7138 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z331 79),Z4732,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5488 u23 23),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u38 Z2363 38),Z6598,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3257 127),(R Z7272 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4884 u8 8),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5986,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2542 49),Z6815,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3642,(R (R Z7636 u28 28) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5078 u22 22) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1942 38),Z6156,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u56 (R u24 Z2872 24) 56),(R Z6990 u118 118),(R u56 (R u24 Z2872 24) 56),(R u56 (R u24 Z2872 24) 56)⟩,⟨Z3877,(R Z7740 u98 98),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4362 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1108,(R Z5344 u22 22),Z1108,Z1108⟩,⟨(R u108 Z2217 108),(R Z6482 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3152 127),Z7162,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z406,(R (R Z4752 u8 8) u22 22),Z406,Z406⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5768 u100 100),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2395 u102 102),(R (R Z6648 u104 104) u118 118),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3352,Z7349,Z3352,Z3352⟩⟩,⟨⟨Z690,(R (R Z4925 u20 20) u76 76),Z690,Z690⟩,⟨Z1791,Z6042,Z1791,Z1791⟩,⟨(R u49 Z2596 49),(R Z6840 u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3710,(R (R Z7658 u28 28) u118 118),Z3710,Z3710⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5131,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2025 u104 104),(R Z6194 u98 98),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2958 113),(R (R Z7020 u104 104) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R Z4018 u8 8),(R Z7765 u98 98),(R Z4018 u8 8),(R Z4018 u8 8)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4508,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1180 u88 88),(R (R Z5381 u22 22) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6532,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R Z3199 u64 64),Z7226,(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨Z472,(R (R (R Z4784 u8 8) u22 22) u23 23),Z472,Z472⟩,⟨Z1492,Z5823,Z1492,Z1492⟩,⟨(R (R Z2475 u44 44) u64 64),Z6706,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3467,(R (R Z7571 u28 28) u104 104),Z3467,Z3467⟩⟩,⟨⟨Z711,(R (R Z4950 u22 22) u76 76),Z711,Z711⟩,⟨Z1831,Z6090,Z1831,Z1831⟩,⟨(R Z2671 u20 20),(R (R Z6867 u104 104) u118 118),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3761,(R (R Z7687 u28 28) u118 118),Z3761,Z3761⟩⟩,⟨⟨Z917,Z5183,Z917,Z917⟩,⟨Z2104,Z6244,Z2104,Z2104⟩,⟨(R Z3013 u90 90),(R Z7061 u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨(R Z4100 u76 76),(R (R Z7801 u104 104) u118 118),(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33838 ok33838)
