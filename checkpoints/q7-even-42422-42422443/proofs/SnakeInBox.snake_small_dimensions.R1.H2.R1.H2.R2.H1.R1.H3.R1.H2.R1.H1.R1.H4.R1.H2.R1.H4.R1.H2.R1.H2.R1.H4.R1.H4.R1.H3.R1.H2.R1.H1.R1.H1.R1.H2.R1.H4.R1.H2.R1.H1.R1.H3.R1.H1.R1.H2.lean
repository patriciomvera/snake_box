import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s33993 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963859940119330832) (lf 115454224236580) (lf 57349)) (node (lf 101166412513416) (lf 131948912312344) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092909203) (lf 860288693024784392) (lf 133605092909203) (lf 133605092909203)) (node (lf 113643749955258445950943288) (lf 7785480287) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731907717) (lf 1116988376039227438) (lf 846767997195878438) (lf 9731907717)) (node (lf 4094058533) (lf 954858789789138990) (lf 4094058533) (lf 4094058533)) (node (lf 104576584825608357357895706) (lf 801722103908155412) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958111) (lf 7305757404690416893960) (lf 1958111) (lf 1958111))) (node (node (lf 10403094675) (lf 954855489643642896) (lf 990902974870536240) (lf 10403094675)) (node (lf 138001394393267) (lf 927837187193028654) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925315) (lf 1004403883113906214) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 8707709956493916209164) (lf 3162407) (lf 3162407))) (node (node (lf 85837127663780156267462668) (lf 105564391079960) (lf 990893080071340088) (lf 85837127663780156267462668)) (node (lf 12027664488512300269574) (lf 8855392024062220468288) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449731119) (lf 891820484734795844) (lf 7449731119) (lf 7449731119)) (node (lf 3342675) (lf 801722104512135188) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1335431) (lf 116561319460888) (lf 882806686598234148) (lf 1335431)) (node (lf 15906201741) (lf 136350717116444) (lf 15906201741) (lf 15906201741)) (node (lf 46734814781461) (lf 122604674154504) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599003) (lf 630578722407284744) (lf 16980599003) (lf 16980599003))) (node (node (lf 13624369291) (lf 1080969474624847936) (lf 801734199945347114) (lf 13624369291)) (node (lf 11363716799950966112292) (lf 1116994973444538426) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 53332555816989) (lf 990873288258060308) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050817) (lf 74774576168968) (lf 17249050817) (lf 17249050817))) (node (node (lf 10000416900) (lf 7084369458605781860368) (lf 828760194950823986) (lf 10000416900)) (node (lf 8389107771) (lf 1116988373153349678) (lf 8389107771) (lf 8389107771)) (node (lf 15906676933) (lf 1004413778987139114) (lf 15906676933) (lf 15906676933)) (node (lf 3309873) (lf 8707854071681992327180) (lf 3309873) (lf 3309873))) (node (node (lf 1269903) (lf 95663954444312) (lf 8707773033276978577468) (lf 1269903)) (node (lf 5302214667) (lf 963883576398102606) (lf 5302214667) (lf 5302214667)) (node (lf 13577380161132323209264) (lf 107759924928580) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3195235) (lf 8117414150532183326740) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630814725) (lf 102265520603164) (lf 1062957271447273508) (lf 4630814725)) (node (lf 131403384971431) (lf 102261024309276) (lf 131403384971431) (lf 131403384971431)) (node (lf 120960574963908) (lf 828739303625916428) (lf 120960574963908) (lf 120960574963908)) (node (lf 139105067180221) (lf 846751500763168776) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 9731956875) (lf 136350381572192) (lf 945853783786012720) (lf 9731956875)) (node (lf 9076653869361651925158) (lf 117659019247702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553297944788) (lf 122607492284452) (lf 138553297944788) (lf 138553297944788)) (node (lf 3260681) (lf 882782497342259212) (lf 3260681) (lf 3260681))) (node (node (lf 14429905047) (lf 927820694518611984) (lf 8707755013380910923826) (lf 14429905047)) (node (lf 1581247) (lf 963870382258569270) (lf 1581247) (lf 1581247)) (node (lf 1621361843598311524) (lf 120959097602096) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3350935) (lf 1062930883167944724) (lf 3350935) (lf 3350935))) (node (node (lf 4362346513) (lf 102261024309272) (lf 945863681672626244) (lf 4362346513)) (node (lf 7315628101) (lf 9298239993616737894484) (lf 7315628101) (lf 7315628101)) (node (lf 1126035163082014898) (lf 122608835002438) (lf 1126035163082014898) (lf 1126035163082014898)) (node (lf 3457393) (lf 8707773011286746021908) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13355786375) (lf 116559508168788) (lf 7785480228) (lf 13355786375)) (node (lf 1466419) (lf 1135023662652096540) (lf 1466419) (lf 1466419)) (node (lf 6510272597) (lf 1062926485121916940) (lf 6510272597) (lf 6510272597)) (node (lf 1007727) (lf 1062924286098276360) (lf 1007727) (lf 1007727))) (node (node (lf 10035172900632860393480) (lf 1080943082922508304) (lf 1062952873400696880) (lf 10035172900632860393480)) (node (lf 136901614297257) (lf 8855256906177794457646) (lf 136901614297257) (lf 136901614297257)) (node (lf 876647) (lf 122609640030244) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 76973598965772) (lf 3375389) (lf 3375389))) (node (node (lf 12550627475) (lf 9298275985030361579536) (lf 8707709980683172020280) (lf 12550627475)) (node (lf 1153027620231119008) (lf 9298113878533520130106) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9224444023324234301610) (lf 1062954527366152242) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293511) (lf 801722100888240148) (lf 3293511) (lf 3293511))) (node (node (lf 100617059377319) (lf 1135020364117164056) (lf 990902975675990090) (lf 100617059377319)) (node (lf 1695889) (lf 1135043453861691488) (lf 1695889) (lf 1695889)) (node (lf 16712130803) (lf 1062972121699680338) (lf 16712130803) (lf 16712130803)) (node (lf 3506557) (lf 93461709930532) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 90119) (lf 1116982327450206224) (lf 7785021476) (lf 90119)) (node (lf 10994736874783047434250) (lf 1135039055815114776) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929188018558074372242) (lf 891817738707189768) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712122552) (lf 129757338304620) (lf 16712122552) (lf 16712122552))) (node (node (lf 1138699) (lf 100066497658934) (lf 8707745999584586399782) (lf 1138699)) (node (lf 7852154917) (lf 1116988376374771758) (lf 7852154917) (lf 7852154917)) (node (lf 138003542139083) (lf 882786897200971796) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067577) (lf 8707709954294892953608) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161207443) (lf 1080956279210246160) (lf 115455700910128) (lf 14161207443)) (node (lf 102816351084699) (lf 954858784957300782) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 1004418176765280294) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 882782499758440460) (lf 3326247) (lf 3326247))) (node (node (lf 221207) (lf 119858042454040) (lf 101162855235640) (lf 221207)) (node (lf 15503843527) (lf 8855401031261475225664) (lf 15503843527) (lf 15503843527)) (node (lf 16175194287) (lf 1004413780731969604) (lf 16175194287) (lf 16175194287)) (node (lf 3359067) (lf 7231952420594004721684) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597587) (lf 10939531288) (lf 101162049536036) (lf 1597587)) (node (lf 15839084684) (lf 954858784151683100) (lf 15839084684) (lf 15839084684)) (node (lf 6241820693) (lf 105012488208392) (lf 6241820693) (lf 6241820693)) (node (lf 16846250203) (lf 6567707497755597504520) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944059559947) (lf 113260637192270) (lf 846770196219133994) (lf 15944059559947)) (node (lf 93694038668630720082395158) (lf 963875884648546368) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605853) (lf 122605479460884) (lf 68725718605853) (lf 68725718605853)) (node (lf 1157563659344281792) (lf 6567707499954620760076) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 116558232961156) (lf 9150404794865009737744) (lf 8117414167024857743410) (lf 116558232961156)) (node (lf 68723839311901) (lf 9298276001523035996206) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274567) (lf 93466273767466) (lf 7047274567) (lf 7047274567)) (node (lf 3424565) (lf 1062926485658894348) (lf 3424565) (lf 3424565))) (node (node (lf 1564823) (lf 837769590141796376) (lf 990895279899902012) (lf 1564823)) (node (lf 129207314768011) (lf 1117005965339394126) (lf 129207314768011) (lf 129207314768011)) (node (lf 140753663541484) (lf 945864786217418822) (lf 140753663541484) (lf 140753663541484)) (node (lf 3178857) (lf 7305793440084505690132) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10000375941) (lf 119857706909724) (lf 108858631045156) (lf 10000375941)) (node (lf 1071961176664260774) (lf 954868679756480540) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 990909030104334484) (lf 891817738975625228) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141304224522429) (lf 990866690986508296) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11745222795) (lf 1135043456478969976) (lf 846777889042399280) (lf 11745222795)) (node (lf 1515577) (lf 119858042503258) (lf 1515577) (lf 1515577)) (node (lf 16913244372) (lf 122608163455012) (lf 16913244372) (lf 16913244372)) (node (lf 3375377) (lf 1062926485121433612) (lf 3375377) (lf 3375377))) (node (node (lf 1677893641) (lf 8855391997673941401616) (lf 8117513246216660074546) (lf 1677893641)) (node (lf 1581121) (lf 1135007169977778230) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 12818743344) (lf 7315742795) (lf 7315742795)) (node (lf 3473729) (lf 6936723450620822208532) (lf 3473729) (lf 3473729))) (node (node (lf 12886220944) (lf 927847081589604376) (lf 1062957271447568452) (lf 12886220944)) (node (lf 1495254456089477132) (lf 9298140915524447191126) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 8389599349) (lf 111063493050442) (lf 8389599349) (lf 8389599349)) (node (lf 3424627) (lf 945837293393559572) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13355901063) (lf 131952670957680) (lf 891803990382477350) (lf 13355901063)) (node (lf 102816619585683) (lf 1080983764853276700) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510272537) (lf 122604942688268) (lf 6510272537) (lf 6510272537)) (node (lf 2105595) (lf 7453286321284087955464) (lf 2105595) (lf 2105595))) (node (node (lf 9731956873) (lf 783705503086903312) (lf 945863679390810160) (lf 9731956873)) (node (lf 136352328261814) (lf 7822257252446690033710) (lf 136352328261814) (lf 136352328261814)) (node (lf 942187) (lf 12818645028) (lf 942187) (lf 942187)) (node (lf 3490077) (lf 801717706465624076) (lf 3490077) (lf 3490077))) (node (node (lf 14698373275) (lf 105557411463192) (lf 7748515317645549535288) (lf 14698373275)) (node (lf 680003) (lf 981886979791339578) (lf 680003) (lf 680003)) (node (lf 13429788193594314408036) (lf 882810542673657912) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342667) (lf 891794094777827348) (lf 3342667) (lf 3342667))) (node (node (lf 127005875314855) (lf 1080980466318344216) (lf 1062960570519355466) (lf 127005875314855)) (node (lf 50033618214931) (lf 1004379691844468744) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 120959097700444) (lf 16577880279) (lf 16577880279)) (node (lf 3408255) (lf 891806189405683748) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 77978150488493595035746308) (lf 95660598911000) (lf 891810587452260388) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 102265856147484) (lf 15772016811) (lf 15772016811)) (node (lf 6241820755) (lf 945860934235734024) (lf 6241820755) (lf 6241820755)) (node (lf 8389615731) (lf 6567671468958578475016) (lf 8389615731) (lf 8389615731))) (node (node (lf 2885902347) (lf 102265520914490) (lf 846770192460939306) (lf 2885902347)) (node (lf 7852236857) (lf 100066833203254) (lf 7852236857) (lf 7852236857)) (node (lf 9224371956933029675210) (lf 1004411578487455764) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034801) (lf 882780301540491272) (lf 8658034801) (lf 8658034801))) (node (node (lf 7748434236364146507923) (lf 6862972500923845558288) (lf 1062970465587003440) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 963865984212058158) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258181) (lf 122606687518758) (lf 7047258181) (lf 7047258181)) (node (lf 3309867) (lf 891789699013197836) (lf 3309867) (lf 3309867))) (node (node (lf 778263) (lf 138549740404760) (lf 7748515319844572790844) (lf 778263)) (node (lf 1630405) (lf 9150566950839874437184) (lf 1630405) (lf 1630405)) (node (lf 16040911023) (lf 1004423676336767044) (lf 16040911023) (lf 16040911023)) (node (lf 3375457) (lf 8117396136133673811988) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409359877) (lf 136350381572120) (lf 909830483788398628) (lf 1409359877)) (node (lf 26941189349415) (lf 1135002771930857500) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045637) (lf 1004384090159480844) (lf 64327672045637) (lf 64327672045637)) (node (lf 2072701) (lf 7453151213295266594824) (lf 2072701) (lf 2072701))) (node (node (lf 9887580933094851559428) (lf 1080980469741125716) (lf 909820591002435626) (lf 9887580933094851559428)) (node (lf 101717107957927) (lf 1116998271979421760) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389402717) (lf 122605479559188) (lf 8389402717) (lf 8389402717)) (node (lf 3219847) (lf 7453151215494289850380) (lf 3219847) (lf 3219847))) (node (node (lf 5838675991) (lf 9150422809263519252496) (lf 8117450195821876772914) (lf 5838675991)) (node (lf 16980091067) (lf 864791190456238134) (lf 16980091067) (lf 16980091067)) (node (lf 16040911047) (lf 107764957872176) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 801722100888141844) (lf 3424567) (lf 3424567))) (node (node (lf 1318945) (lf 1080963973643681816) (lf 8117459212916736180292) (lf 1318945)) (node (lf 1053962173196812426) (lf 963886874932985940) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255332435) (lf 1004423676470984774) (lf 8255332435) (lf 8255332435)) (node (lf 3309929) (lf 882786897804951572) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1105927) (lf 136350381572124) (lf 111057654333476) (lf 1105927)) (node (lf 35737416622097) (lf 1135012667535654940) (lf 35737416622097) (lf 35737416622097)) (node (lf 5839052823) (lf 1004413776973873164) (lf 5839052823) (lf 5839052823)) (node (lf 1153060609606779068) (lf 765686706665242632) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 13892968591) (lf 819734300642705424) (lf 945857082320945200) (lf 13892968591)) (node (lf 35737953558553) (lf 136350717116512) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 108864469516324) (lf 778319) (lf 778319)) (node (lf 3522833) (lf 846753699786522636) (lf 3522833) (lf 3522833))) (node (node (lf 84626873552489231146975240) (lf 9150548910053085855760) (lf 990889782341763122) (lf 84626873552489231146975240)) (node (lf 96718788228421268288176160) (lf 864793389479493690) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16846266603) (lf 882810542271004722) (lf 16846266603) (lf 16846266603)) (node (lf 3178821) (lf 765693303735009300) (lf 3178821) (lf 3178821))) (node (node (lf 417827) (lf 105559559241752) (lf 909835984165224518) (lf 417827)) (node (lf 13893198023) (lf 9150666042126304673878) (lf 13893198023) (lf 13893198023)) (node (lf 7852564565) (lf 1062972121162809418) (lf 7852564565) (lf 7852564565)) (node (lf 3375481) (lf 1062930883168501780) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13745036271623) (lf 837765199141748782) (lf 91267250126886) (lf 13745036271623)) (node (lf 1089973376620322978) (lf 136347495694364) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8120868889) (lf 860278798225293332) (lf 8120868889) (lf 8120868889)) (node (lf 2105535) (lf 8707664918298619166728) (lf 2105535) (lf 2105535))) (node (node (lf 720655664502898824) (lf 79171279880208) (lf 107759924707376) (lf 720655664502898824)) (node (lf 1531963) (lf 9150422825756193669166) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 129757338239012) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 7231952416195958210572) (lf 3440927) (lf 3440927))) (node (node (lf 33537050976269) (lf 119852807454744) (lf 882806689819557944) (lf 33537050976269)) (node (lf 1728707) (lf 1135009369001033786) (lf 1728707) (lf 1728707)) (node (lf 16980517101) (lf 105015709335608) (lf 16980517101) (lf 16980517101)) (node (lf 3440975) (lf 1062930883168043028) (lf 3440975) (lf 3440975))) (node (node (lf 8486322024707362447522) (lf 117654187327512) (lf 1062964968565866578) (lf 8486322024707362447522)) (node (lf 102158438002440724053245970) (lf 105012487553032) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 1062972122370768988) (lf 16577650871) (lf 16577650871)) (node (lf 89619861536784) (lf 1062942977795899428) (lf 89619861536784) (lf 89619861536784))))) (node (node (node (node (lf 1335429) (lf 102265520603160) (lf 97863514603556) (lf 1335429)) (node (lf 129204361715851) (lf 117659019165724) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132995625029) (lf 990866691188293640) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255332411) (lf 7453115184498247565320) (lf 8255332411) (lf 8255332411))) (node (node (lf 11476770955) (lf 927847087293972544) (lf 1062942977795948586) (lf 11476770955)) (node (lf 4093943829) (lf 864793394311331898) (lf 4093943829) (lf 4093943829)) (node (lf 9224371956382669815962) (lf 945860935041040404) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969217) (lf 909801899304763400) (lf 8657969217) (lf 8657969217))) (node (node (lf 5704458261) (lf 783705506442493968) (lf 129750157590576) (lf 5704458261)) (node (lf 4362575931) (lf 8855419035764380090414) (lf 4362575931) (lf 4362575931)) (node (lf 7315693605) (lf 882810541734133802) (lf 7315693605) (lf 7315693605)) (node (lf 3506479) (lf 8707773006888699510796) (lf 3506479) (lf 3506479))) (node (node (lf 1319055) (lf 927837185984806936) (lf 882808888842813500) (lf 1319055)) (node (lf 13289160840) (lf 9150666030031676768320) (lf 13289160840) (lf 13289160840)) (node (lf 62129856946281) (lf 1062957277017636932) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490145) (lf 7231970434992514236436) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483134469) (lf 11275624476) (lf 103361878130724) (lf 2483134469)) (node (lf 91277957943850287122169870) (lf 1116992771199516700) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330785989) (lf 1004393985764278284) (lf 121510330785989) (lf 121510330785989)) (node (lf 114852675792889672658288700) (lf 666607519426314248) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1171471) (lf 1117010366271782998) (lf 846774590507466800) (lf 1171471)) (node (lf 135802102669479) (lf 116559507619924) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820701) (lf 122606955348004) (lf 6241820701) (lf 6241820701)) (node (lf 3326211) (lf 76969035464716) (lf 3326211) (lf 3326211))) (node (node (lf 12282159251) (lf 864770299735310352) (lf 7453376416366379712562) (lf 12282159251)) (node (lf 532543) (lf 8855364996966898057270) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 111063492804656) (lf 15503777959) (lf 15503777959)) (node (lf 3391803) (lf 891794094777729044) (lf 3391803) (lf 3391803))) (node (node (lf 6509830173) (lf 927843783054671896) (lf 909834884653596740) (lf 6509830173)) (node (lf 5033730061) (lf 1080980466318442580) (lf 5033730061) (lf 5033730061)) (node (lf 16577880243) (lf 1062958370959122502) (lf 16577880243) (lf 16577880243)) (node (lf 3244397) (lf 891794097059708948) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4765048839) (lf 102265857007674) (lf 120953259130916) (lf 4765048839)) (node (lf 1369129474381430800) (lf 981901273039798300) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 999917328870719638) (lf 105012756545548) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1056891) (lf 891787497708060680) (lf 1056891) (lf 1056891))) (node (node (lf 26939175854093) (lf 954842291477086224) (lf 101162854842416) (lf 26939175854093)) (node (lf 8120639513) (lf 1135043456814514296) (lf 8120639513) (lf 8120639513)) (node (lf 8657838173) (lf 111057050353700) (lf 8657838173) (lf 8657838173)) (node (lf 3326229) (lf 945832893065068556) (lf 3326229) (lf 3326229))) (node (node (lf 3959660571) (lf 1116971880478933008) (lf 7231970454783723536440) (lf 3959660571)) (node (lf 869299194305118368) (lf 927843784262795322) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040943787) (lf 909832140035276850) (lf 16040943787) (lf 16040943787)) (node (lf 3342661) (lf 7305676346494193844244) (lf 3342661) (lf 3342661))) (node (node (lf 1315106069256880132) (lf 963883575726948376) (lf 1062958370959196230) (lf 1315106069256880132)) (node (lf 13893165199) (lf 1135026961187078234) (lf 13893165199) (lf 13893165199)) (node (lf 8121147447) (lf 1004423677276291154) (lf 8121147447) (lf 8121147447)) (node (lf 3219847) (lf 801731996492808228) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188963496839159814) (lf 95663954444323) (lf 801732000922091558) (lf 1188963496839159814)) (node (lf 4094107699) (lf 1135043453861691420) (lf 4094107699) (lf 4094107699)) (node (lf 1549304248285167640) (lf 105013292957716) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2056383) (lf 828737105206640648) (lf 2056383) (lf 2056383))) (node (node (lf 5570207763) (lf 783718703803252752) (lf 108858631045168) (lf 5570207763)) (node (lf 94905178124558541550665754) (lf 864786792409727022) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 1004396186532397094) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 828739305035202572) (lf 3227941) (lf 3227941))) (node (node (lf 85835946946058649289785356) (lf 138546786828312) (lf 909828286778523704) (lf 85835946946058649289785356)) (node (lf 14295801989) (lf 9150512907644345892928) (lf 14295801989) (lf 14295801989)) (node (lf 7584211051) (lf 882810542942093372) (lf 7584211051) (lf 7584211051)) (node (lf 3162451) (lf 7231925398996240449556) (lf 3162451) (lf 3162451))) (node (node (lf 101716168335497) (lf 119853210615832) (lf 129750157590632) (lf 101716168335497)) (node (lf 118211795902611) (lf 1004396184519131144) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528306077753) (lf 129755190755432) (lf 66528306077753) (lf 66528306077753)) (node (lf 837759150552727568) (lf 103358119936036) (lf 837759150552727568) (lf 837759150552727568)))))) (node (node (node (node (node (lf 90117) (lf 981874338628845584) (lf 120952453464100) (lf 90117)) (node (lf 12349415560) (lf 136347495694360) (lf 12349415560) (lf 12349415560)) (node (lf 133605361344659) (lf 882810539452432392) (lf 133605361344659) (lf 133605361344659)) (node (lf 17181909238) (lf 14966227048) (lf 17181909238) (lf 17181909238))) (node (node (lf 11342520453) (lf 1116999921649516590) (lf 7305793449980110340134) (lf 11342520453)) (node (lf 4094058517) (lf 963865989043896366) (lf 4094058517) (lf 4094058517)) (node (lf 121510733439179) (lf 1004400583371014164) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958079) (lf 7453331357280361742344) (lf 1958079) (lf 1958079))) (node (node (lf 12013707411) (lf 963862688898400272) (lf 111057654333488) (lf 12013707411)) (node (lf 103916399583387) (lf 9150512897748741242926) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925283) (lf 1004410480183771174) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 846753703544717324) (lf 3211559) (lf 3211559))) (node (node (lf 85837127663781805736230924) (lf 113260972589080) (lf 8707854095871248138296) (lf 85837127663781805736230924)) (node (lf 12027736546106338197510) (lf 9150539929242110165056) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194347) (lf 1004411581708681284) (lf 16175194347) (lf 16175194347)) (node (lf 3178841) (lf 8707664924895688933396) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1204363) (lf 117653515821080) (lf 891813885987192868) (lf 1204363)) (node (lf 15906349197) (lf 138549740404764) (lf 15906349197) (lf 15906349197)) (node (lf 64327135158293) (lf 1062954524547579912) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980598971) (lf 666607514057605128) (lf 16980598971) (lf 16980598971))) (node (node (lf 13624500363) (lf 1116998271643877440) (lf 828755797709619242) (lf 13624500363)) (node (lf 11363716799950966112276) (lf 1135009371954053178) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 6241869909) (lf 1004423673115541524) (lf 6241869909) (lf 6241869909)) (node (lf 17249018097) (lf 1062924286635638792) (lf 17249018097) (lf 17249018097))) (node (node (lf 116558232961156) (lf 7822239221555506102288) (lf 828760195756130354) (lf 116558232961156)) (node (lf 68723570860061) (lf 1135002771931267118) (lf 68723570860061) (lf 68723570860061)) (node (lf 15839568068) (lf 945860936517435434) (lf 15839568068) (lf 15839568068)) (node (lf 3162419) (lf 990868891620835340) (lf 3162419) (lf 3162419))) (node (node (lf 1564827) (lf 1080959575597105176) (lf 909830486607085628) (lf 1564827)) (node (lf 50033081278475) (lf 9150548944137946316878) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577380161132188991536) (lf 122608700784708) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3228003) (lf 846758100785922068) (lf 3228003) (lf 3228003)))) (node (node (node (lf 9463472261) (lf 105564055535644) (lf 107759924707364) (lf 9463472261)) (node (lf 131403384971407) (lf 1080966172666970140) (lf 131403384971407) (lf 131403384971407)) (node (lf 990909030104334484) (lf 882810539720867852) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139105067049149) (lf 882780298319003656) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 9731956871) (lf 138549404860512) (lf 990889780730806320) (lf 9731956871)) (node (lf 9076653869361651925142) (lf 1080981569588297814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832845012) (lf 105015708942372) (lf 14832845012) (lf 14832845012)) (node (lf 3293449) (lf 909804095509135372) (lf 3293449) (lf 3293449))) (node (node (lf 963870385950048390) (lf 9150512881256066826256) (lf 891810590539431986) (lf 963870385950048390)) (node (lf 1564859) (lf 981884780768084022) (lf 1564859) (lf 1564859)) (node (lf 1621361844068098150) (lf 12818645040) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3375425) (lf 81371645378580) (lf 3375425) (lf 3375425))) (node (node (lf 6509830161) (lf 1080966172666970136) (lf 990899677141106756) (lf 6509830161)) (node (lf 6241689613) (lf 9298276022413756923988) (lf 6241689613) (lf 6241689613)) (node (lf 8389566579) (lf 945866985240674378) (lf 8389566579) (lf 8389566579)) (node (lf 3482023) (lf 909808496374530068) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 117659019796566) (lf 129750157590564) (lf 11208351879)) (node (lf 3959873587) (lf 117654187327516) (lf 3959873587) (lf 3959873587)) (node (lf 8120885333) (lf 1062972117002059788) (lf 8120885333) (lf 8120885333)) (node (lf 1007711) (lf 74774575710216) (lf 1007711) (lf 1007711))) (node (node (lf 10035244966473436872716) (lf 1116971880478343184) (lf 103361878130736) (lf 10035244966473436872716)) (node (lf 136902151184553) (lf 9150404811357684154414) (lf 136902151184553) (lf 136902151184553)) (node (lf 942183) (lf 120959097602084) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 6936777489418304241676) (lf 3391773) (lf 3391773))) (node (node (lf 14698111123) (lf 11274518552) (lf 846777892800528440) (lf 14698111123)) (node (lf 565315) (lf 963872581281824826) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 105015306780722) (lf 1941613) (lf 1941613)) (node (lf 3342663) (lf 828743699055116308) (lf 3342663) (lf 3342663))) (node (node (lf 96218610196615) (lf 963886874261880856) (lf 8707854105766852788298) (lf 96218610196615)) (node (lf 1974417) (lf 9298276037806919712880) (lf 1974417) (lf 1974417)) (node (lf 16712130791) (lf 115461539659858) (lf 16712130791) (lf 16712130791)) (node (lf 3539325) (lf 801734195516096548) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 155655) (lf 1134996725959720976) (lf 828760191729549348) (lf 155655)) (node (lf 10994736881380117200906) (lf 1135043453861691416) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206032956583854226) (lf 1004411577682149384) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140754200477880) (lf 5460866824533992112136) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 2885787659) (lf 1080963977066709046) (lf 882796794214907942) (lf 2885787659)) (node (lf 7852154901) (lf 1135002774884286510) (lf 7852154901) (lf 7852154901)) (node (lf 138003542139035) (lf 1004410478975811604) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658067569) (lf 7453367386077380771848) (lf 8658067569) (lf 8658067569))) (node (node (lf 12013756563) (lf 1116985076229275664) (lf 1062964968028782640) (lf 12013756563)) (node (lf 138001260109995) (lf 8855392014166615818286) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 1004423674323501094) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 8707745985290935238668) (lf 3162411) (lf 3162411))) (node (node (lf 221199) (lf 11275075608) (lf 1062950674914705464) (lf 221199)) (node (lf 15503909063) (lf 9150548936441364922432) (lf 15503909063) (lf 15503909063)) (node (lf 16040943823) (lf 945863680263340100) (lf 16040943823) (lf 16040943823)) (node (lf 3391835) (lf 7305739396888977145876) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 131948911812632) (lf 1062950674377408548) (lf 7158066364012550996100)) (node (lf 129754989936780) (lf 95663954444316) (lf 129754989936780) (lf 129754989936780)) (node (lf 7852433477) (lf 74774576095240) (lf 7852433477) (lf 7852433477)) (node (lf 16846250171) (lf 6789068426640514777096) (lf 16846250171) (lf 16846250171))) (node (node (lf 1140957195) (lf 1135020366734786638) (lf 7305793452179133595690) (lf 1140957195)) (node (lf 93696104730989123407855654) (lf 981890283158061120) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321749) (lf 1062930883168428052) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 6789068428839538032652) (lf 3162371) (lf 3162371))) (node (node (lf 14228299908) (lf 7084387473004291375120) (lf 846774594265645106) (lf 14228299908)) (node (lf 8389107741) (lf 837769592691966006) (lf 8389107741) (lf 8389107741)) (node (lf 7047274535) (lf 105015306240048) (lf 7047274535) (lf 7047274535)) (node (lf 3506485) (lf 747678904554389524) (lf 3506485) (lf 3506485))) (node (node (lf 1564815) (lf 864791188308672536) (lf 1062952873401057340) (lf 1564815)) (node (lf 1053962173398212802) (lf 1135020364117311566) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990771) (lf 945864779774967878) (lf 1990771) (lf 1990771)) (node (lf 3211625) (lf 7453367392674450538516) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13221601413) (lf 10939531292) (lf 1062958370958917668) (lf 13221601413)) (node (lf 1071961176664260750) (lf 105559559241756) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120960574849172) (lf 891789698409218060) (lf 120960574849172) (lf 120960574849172)) (node (lf 139104127525053) (lf 74773770305544) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 13892706443) (lf 79166716444688) (lf 882806686598234160) (lf 13892706443)) (node (lf 4362543159) (lf 1080983768611553370) (lf 4362543159) (lf 4362543159)) (node (lf 794719) (lf 107764957872164) (lf 794719) (lf 794719)) (node (lf 3408145) (lf 76973598867468) (lf 3408145) (lf 3408145))) (node (node (lf 3825410069) (lf 9150539902853831098384) (lf 945853785262669874) (lf 3825410069)) (node (lf 96716463925156082222497824) (lf 9150666024534118629430) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7315742763) (lf 14966226992) (lf 7315742763) (lf 7315742763)) (node (lf 3506497) (lf 7231871355800711905300) (lf 3506497) (lf 3506497))) (node (node (lf 303139) (lf 954868679756480536) (lf 107759925002308) (lf 303139)) (node (lf 1695823) (lf 1080981565830070358) (lf 1695823) (lf 1695823)) (node (lf 8121131093) (lf 111057654505546) (lf 8121131093) (lf 8121131093)) (node (lf 3178869) (lf 990873288862040084) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13356032135) (lf 136350717468792) (lf 909818389160394790) (lf 13356032135)) (node (lf 133603213631667) (lf 1117012562409111580) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120885273) (lf 105013292859412) (lf 8120885273) (lf 8120885273)) (node (lf 2105591) (lf 7748434226463977652232) (lf 2105591) (lf 2105591))) (node (node (lf 9731940489) (lf 819734300642738192) (lf 990899676335603760) (lf 9731940489)) (node (lf 136351858475176) (lf 7896044228741662457902) (lf 136351858475176) (lf 136351858475176)) (node (lf 942115) (lf 6980100132) (lf 942115) (lf 942115)) (node (lf 3522845) (lf 8707664920497642422284) (lf 3522845) (lf 3522845))) (node (node (lf 981886983751221386) (lf 113254932381720) (lf 8117450199120411656248) (lf 981886983751221386)) (node (lf 1614019) (lf 9150566947541339553850) (lf 1614019) (lf 1614019)) (node (lf 16175177963) (lf 882806688410271800) (lf 16175177963) (lf 16175177963)) (node (lf 3539277) (lf 909808493555744788) (lf 3539277) (lf 3539277))) (node (node (lf 100617059360903) (lf 1117009263874179096) (lf 990907374527807570) (lf 100617059360903)) (node (lf 63227757748243) (lf 860268901815189512) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880247) (lf 120953259155548) (lf 16577880247) (lf 16577880247)) (node (lf 3441023) (lf 909820588183601188) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1106053) (lf 95668450738200) (lf 909824986230177828) (lf 1106053)) (node (lf 12550758539) (lf 105564391079964) (lf 12550758539) (lf 12550758539)) (node (lf 5704933445) (lf 945830694914506760) (lf 5704933445) (lf 5704933445)) (node (lf 8389615723) (lf 6789032397843495747592) (lf 8389615723) (lf 8389615723))) (node (node (lf 5033517067) (lf 1080966176089964602) (lf 882798990016774186) (lf 5033517067)) (node (lf 3825508373) (lf 1080963977402253366) (lf 3825508373) (lf 3825508373)) (node (lf 8191345281055680184474) (lf 909832138022010900) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034785) (lf 891787500795248648) (lf 8658034785) (lf 8658034785))) (node (node (lf 1220629) (lf 7084333429808762830864) (lf 120954064437296) (lf 1220629)) (node (lf 9224227824150619963546) (lf 8855401021365870575662) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258149) (lf 122606955397162) (lf 7047258149) (lf 7047258149)) (node (lf 3326251) (lf 891789699818504204) (lf 3326251) (lf 3326251))) (node (node (lf 86441664369572614215221262) (lf 819750793317302296) (lf 8117450201319434911804) (lf 86441664369572614215221262)) (node (lf 13356277897) (lf 1080969471202164800) (lf 13356277897) (lf 13356277897)) (node (lf 16040714415) (lf 107764958167108) (lf 16040714415) (lf 16040714415)) (node (lf 3408225) (lf 828743702276407316) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483101701) (lf 136347495456792) (lf 990895278289027108) (lf 2483101701)) (node (lf 26941189349391) (lf 954863182198259740) (lf 26941189349391) (lf 26941189349391)) (node (lf 51132995510293) (lf 105012755988492) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727732084845) (lf 8117233999950018412552) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 9731940491) (lf 1117009268907638868) (lf 1062942977796407338) (lf 9731940491)) (node (lf 101717107957911) (lf 1135012670488936512) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321693) (lf 105014500835364) (lf 6510321693) (lf 6510321693)) (node (lf 3285391) (lf 666609717644263436) (lf 3285391) (lf 3285391))) (node (node (lf 3691175955) (lf 9297996761853464100880) (lf 882803390479368242) (lf 3691175955)) (node (lf 16980123837) (lf 8855301946572114755638) (lf 16980123837) (lf 16980123837)) (node (lf 16040911015) (lf 122608700391472) (lf 16040911015) (lf 16040911015)) (node (lf 3506487) (lf 828743699055018004) (lf 3506487) (lf 3506487))) (node (node (lf 2214830105) (lf 1116992771199516696) (lf 8117477227315245695044) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 8855401042256591503444) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 108864469794886) (lf 7718199347) (lf 7718199347)) (node (lf 3342697) (lf 8707745989688981749780) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1543577607) (lf 138549404860444) (lf 1062960569982205988) (lf 1543577607)) (node (lf 62126769446959) (lf 113256140750876) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804116164807) (lf 945860934504169484) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513899808129212) (lf 828737101985349640) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7600842263877932630150) (lf 837748699420622864) (lf 990893079265738800) (lf 7600842263877932630150)) (node (lf 66524279136281) (lf 138549740404832) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 108858027065380) (lf 1827035) (lf 1827035)) (node (lf 3391763) (lf 882782497342357516) (lf 3391763) (lf 3391763))) (node (node (lf 1269787) (lf 981863890047156240) (lf 1062947375842918450) (lf 1269787)) (node (lf 96718788228421268019740704) (lf 8855301948771138011194) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15906726091) (lf 1004410480989077554) (lf 15906726091) (lf 15906726091)) (node (lf 3195205) (lf 6567806583544469602324) (lf 3195205) (lf 3195205))) (node (node (lf 1368227) (lf 1080969471201902616) (lf 990900776652734534) (lf 1368227)) (node (lf 16040714443) (lf 9298276023513268551766) (lf 16040714443) (lf 16040714443)) (node (lf 112434676557187077582389332) (lf 111063493148746) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3424633) (lf 81371645935636) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9739988966106397196292) (lf 864786796906020910) (lf 6789203551122010554406) (lf 9739988966106397196292)) (node (lf 1089971177395601554) (lf 138546787385372) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120967193) (lf 1004393986301149204) (lf 8120967193) (lf 8120967193)) (node (lf 2056439) (lf 801715508247674888) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 1080943082922541072) (lf 909835981346619440) (lf 1204243)) (node (lf 67623924949035) (lf 9297996778346138517550) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 12818743332) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 7453313345080875483148) (lf 3490079) (lf 3490079))) (node (node (lf 51129237020685) (lf 6442680344) (lf 8707755016679445807160) (lf 51129237020685)) (node (lf 1613893) (lf 9150666026733141884986) (lf 1613893) (lf 1613893)) (node (lf 16980484325) (lf 122607895380024) (lf 16980484325) (lf 16980484325)) (node (lf 3457359) (lf 81371645476884) (lf 3457359) (lf 3457359))) (node (node (lf 8486285992611741450374) (lf 1080981565829988376) (lf 1062970465587101788) (lf 8486285992611741450374)) (node (lf 102158438020455122562727954) (lf 122604673597448) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9150697582724241866934) (lf 120959097798748) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 89619861569552) (lf 93466273333284) (lf 89619861569552) (lf 89619861569552))))) (node (node (node (node (lf 1597573) (lf 102259078152216) (lf 1062947375842476068) (lf 1597573)) (node (lf 8633913991695749628042) (lf 119858042454044) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 1004423672310235144) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255135803) (lf 8117197971152999383048) (lf 8255135803) (lf 8255135803))) (node (node (lf 13624254603) (lf 963875884313002048) (lf 6789203553321033809962) (lf 13624254603)) (node (lf 7852236837) (lf 954865386858905658) (lf 7852236837) (lf 7852236837)) (node (lf 1810525) (lf 945837291984273428) (lf 1810525) (lf 1810525)) (node (lf 8657838145) (lf 945830696323792904) (lf 8657838145) (lf 8657838145))) (node (node (lf 1946329093) (lf 8855220860888101011472) (lf 6936804531906789441586) (lf 1946329093)) (node (lf 35738222026781) (lf 9150566940944269787182) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564549) (lf 1004410480452206634) (lf 7852564549) (lf 7852564549)) (node (lf 3178801) (lf 909804098328018956) (lf 3178801) (lf 3178801))) (node (node (lf 1564833) (lf 954858784151683096) (lf 8117459208518689669180) (lf 1564833)) (node (lf 1663051) (lf 9298239982621621616704) (lf 1663051) (lf 1663051)) (node (lf 62129722695729) (lf 1062957271447494724) (lf 62129722695729) (lf 62129722695729)) (node (lf 3514795) (lf 7305757411287486660628) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 11274838044) (lf 909834881834975268) (lf 4630618117)) (node (lf 91277957943850287122137102) (lf 1135007169977434140) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330785941) (lf 105012756086796) (lf 121510330785941) (lf 121510330785941)) (node (lf 114852675792889672121417788) (lf 74770012209160) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3154255887) (lf 119857706958938) (lf 882803388063301680) (lf 3154255887)) (node (lf 100617327796375) (lf 1080980470076670036) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556701) (lf 12818186276) (lf 68725718556701) (lf 68725718556701)) (node (lf 3350935) (lf 801717702841630732) (lf 3350935) (lf 3350935))) (node (node (lf 14429642899) (lf 8855301925681393827856) (lf 7748524321546269409330) (lf 14429642899)) (node (lf 516155) (lf 954863183003811894) (lf 516155) (lf 516155)) (node (lf 1108016365720617126) (lf 122609103093808) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440955) (lf 909808493555646484) (lf 3440955) (lf 3440955))) (node (node (lf 2214797329) (lf 954865381221548056) (lf 8117513256112264724548) (lf 2214797329)) (node (lf 7315628107) (lf 1117009263874277460) (lf 7315628107) (lf 7315628107)) (node (lf 16846315731) (lf 1062972120894373958) (lf 16846315731) (lf 16846315731)) (node (lf 3342701) (lf 891794097865015316) (lf 3342701) (lf 3342701)))) (node (node (node (lf 9597689991) (lf 105564391079971) (lf 1062970465587003428) (lf 9597689991)) (node (lf 1369155863667154990) (lf 116554675683356) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1108007568553951382) (lf 76972794044428) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056887) (lf 909801896485978120) (lf 1056887) (lf 1056887))) (node (node (lf 26939175854089) (lf 963849490866044944) (lf 882808885621522480) (lf 26939175854089)) (node (lf 66524816023577) (lf 7084369475098456277038) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450695200) (lf 122609103093796) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375385) (lf 990868890009862156) (lf 3375385) (lf 3375385))) (node (node (lf 6107144219) (lf 1134986279256850448) (lf 7453331383668640809016) (lf 6107144219)) (node (lf 1153027620231151800) (lf 954865382027067450) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846250187) (lf 945860937054306354) (lf 16846250187) (lf 16846250187)) (node (lf 3162439) (lf 765693307493105684) (lf 3162439) (lf 3162439))) (node (node (lf 1368103) (lf 113256140750872) (lf 108859436630086) (lf 1368103)) (node (lf 16040714383) (lf 9298276025712291807322) (lf 16040714383) (lf 16040714383)) (node (lf 7986896951) (lf 115461539561554) (lf 7986896951) (lf 7986896951)) (node (lf 3375485) (lf 828753594659684388) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1188963496839159812) (lf 95668451147822) (lf 7231952430489609371686) (lf 1188963496839159812)) (node (lf 3825623077) (lf 819750800967778350) (lf 3825623077) (lf 3825623077)) (node (lf 1794139) (lf 122605479002132) (lf 1794139) (lf 1794139)) (node (lf 2023663) (lf 8707691939896383438856) (lf 2023663) (lf 2023663))) (node (node (lf 5570453523) (lf 819747500822282256) (lf 1062958370958917680) (lf 5570453523)) (node (lf 94905178124558541550600218) (lf 8855301942174068244526) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 122606686961702) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 7231970430594467725324) (lf 3260709) (lf 3260709))) (node (node (lf 85837127537679366701088780) (lf 95668786282520) (lf 8707773031077955321912) (lf 85837127537679366701088780)) (node (lf 1026937276495052932) (lf 9298086860234290741312) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584211047) (lf 105015977869372) (lf 7584211047) (lf 7584211047)) (node (lf 3195219) (lf 7305712375291212873748) (lf 3195219) (lf 3195219))) (node (node (lf 101166412513416) (lf 1080983764853276696) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605361361107) (lf 122604673695752) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121131065) (lf 129749620686943) (lf 8121131065) (lf 8121131065)) (node (lf 864780748316999696) (lf 107756703318052) (lf 864780748316999696) (lf 864780748316999696)))))) (node (node (node (node (node (lf 155653) (lf 89619862126608) (lf 6979715108) (lf 155653)) (node (lf 1400875) (lf 138546787385368) (lf 1400875) (lf 1400875)) (node (lf 8929206034056162730178) (lf 882780300131205128) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140754200477880) (lf 129755190820972) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 11342585993) (lf 1135002774548742190) (lf 7453367402570055188518) (lf 11342585993)) (node (lf 7852236851) (lf 95668786692142) (lf 7852236851) (lf 7852236851)) (node (lf 138003542139091) (lf 1004406080929234964) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445859000902036996286) (lf 8117414143935113560072) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161191059) (lf 981877087407915024) (lf 1062960569982206000) (lf 14161191059)) (node (lf 138001394393259) (lf 7896161322331974303790) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990851) (lf 1004411579695415334) (lf 1990851) (lf 1990851)) (node (lf 3227943) (lf 7453367388276404027404) (lf 3227943) (lf 3227943))) (node (node (lf 270363) (lf 116559507521560) (lf 990893080876646456) (lf 270363)) (node (lf 12027736550504384708614) (lf 9298113881832055013440) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194343) (lf 909834889686761540) (lf 16175194343) (lf 16175194343)) (node (lf 3277145) (lf 801722105317441556) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335435) (lf 117658683621400) (lf 909828284765110308) (lf 1335435)) (node (lf 12617859212) (lf 819750793317302300) (lf 12617859212) (lf 12617859212)) (node (lf 6241820741) (lf 1062924286098661384) (lf 6241820741) (lf 6241820741)) (node (lf 16846315739) (lf 6272559592575707807752) (lf 16846315739) (lf 16846315739))) (node (node (lf 7453250302387237781643) (lf 1116999922857476160) (lf 7231970447087142141994) (lf 7453250302387237781643)) (node (lf 1499191) (lf 927847087629516864) (lf 1499191) (lf 1499191)) (node (lf 8389369947) (lf 105013293416468) (lf 8389369947) (lf 8389369947)) (node (lf 17249018049) (lf 666609713080860684) (lf 17249018049) (lf 17249018049))) (node (node (lf 14228299922) (lf 819734303461523472) (lf 7231970451485188653106) (lf 14228299922)) (node (lf 4362575901) (lf 9150666020136072118318) (lf 4362575901) (lf 4362575901)) (node (lf 1892455) (lf 1004418177033715754) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 1062926485121990668) (lf 3375413) (lf 3375413))) (node (node (lf 1826971) (lf 1116988373152940056) (lf 990895279094595644) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 981897974907617358) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194349) (lf 909835982755938374) (lf 16175194349) (lf 16175194349)) (node (lf 3309923) (lf 8707709960891962720276) (lf 3309923) (lf 3309923)))) (node (node (node (lf 10000343173) (lf 113260637044764) (lf 909835981346619428) (lf 10000343173)) (node (lf 131403384938639) (lf 1116994970222805020) (lf 131403384938639) (lf 131403384938639)) (node (lf 120960574963860) (lf 882782499154460684) (lf 120960574963860) (lf 120960574963860)) (node (lf 141304224653533) (lf 891787497707962376) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11745239183) (lf 1117024659922944112) (lf 97863514603568) (lf 11745239183)) (node (lf 9076653869361651826838) (lf 1117010366607327318) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16913244378) (lf 101161445556260) (lf 16913244378) (lf 16913244378)) (node (lf 3326217) (lf 990868890009763852) (lf 3326217) (lf 3326217))) (node (node (lf 1677910025) (lf 7896161305839299887120) (lf 909824988243640370) (lf 1677910025)) (node (lf 1564855) (lf 1080963973644025910) (lf 1564855) (lf 1564855)) (node (lf 1621361844068098148) (lf 14966128688) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3408193) (lf 747678905225494548) (lf 3408193) (lf 3408193))) (node (node (lf 6510092321) (lf 1116994970222805016) (lf 8707854102468317904964) (lf 6510092321)) (node (lf 7315431437) (lf 981902372954128470) (lf 7315431437) (lf 7315431437)) (node (lf 7852679253) (lf 1004418179181199434) (lf 7852679253) (lf 7852679253)) (node (lf 3506545) (lf 8117513229723985657876) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13355835527) (lf 119858043052122) (lf 7231889380094826070054) (lf 13355835527)) (node (lf 63225878470707) (lf 1117010363385823260) (lf 63225878470707) (lf 63225878470707)) (node (lf 5839167513) (lf 105012756643852) (lf 5839167513) (lf 5839167513)) (node (lf 974943) (lf 7231925392399170682888) (lf 974943) (lf 974943))) (node (node (lf 10035244966473436872712) (lf 1134986279256260624) (lf 891820483057057840) (lf 10035244966473436872712)) (node (lf 105565532897448) (lf 9297978763947629002798) (lf 105565532897448) (lf 105565532897448)) (node (lf 843843) (lf 120952655151140) (lf 843843) (lf 843843)) (node (lf 3440925) (lf 7231925394598193938444) (lf 3440925) (lf 3440925))) (node (node (lf 12550627467) (lf 95660598853656) (lf 7305793459875714990136) (lf 12550627467)) (node (lf 581699) (lf 9150548933142830039098) (lf 581699) (lf 581699)) (node (lf 68727060930667) (lf 122607492825138) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195211) (lf 846758097833033748) (lf 3195211) (lf 3195211))) (node (node (lf 127005338443943) (lf 981901273039798296) (lf 1062960569982451786) (lf 127005338443943)) (node (lf 16107815056) (lf 860264503768612872) (lf 16107815056) (lf 16107815056)) (node (lf 16712130775) (lf 115456506323026) (lf 16712130775) (lf 16712130775)) (node (lf 3359103) (lf 828755793682972708) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 286727) (lf 10938974232) (lf 846774590507466788) (lf 286727)) (node (lf 12550791339) (lf 95668786282524) (lf 12550791339) (lf 12550791339)) (node (lf 8929206034056095482002) (lf 909801897895477256) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17181909176) (lf 630578717038575624) (lf 17181909176) (lf 17181909176))) (node (node (lf 5033271307) (lf 1116992774085738550) (lf 990883185271996454) (lf 5033271307)) (node (lf 4094107685) (lf 837769597523804214) (lf 4094107685) (lf 4094107685)) (node (lf 120410684874907) (lf 891817739512496148) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067553) (lf 8117450172732132589576) (lf 8658067553) (lf 8658067553))) (node (node (lf 14161240211) (lf 1134999474738790416) (lf 115456506216496) (lf 14161240211)) (node (lf 7010609527555859234970) (lf 9150539919346505515054) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315726437) (lf 1062972118746890278) (lf 7315726437) (lf 7315726437)) (node (lf 3195179) (lf 882782500563746828) (lf 3195179) (lf 3195179))) (node (node (lf 778267) (lf 131952670539800) (lf 7305793462074738245692) (lf 778267)) (node (lf 14430036103) (lf 981890278326222912) (lf 14430036103) (lf 14430036103)) (node (lf 16040943791) (lf 1004418178778546244) (lf 16040943791) (lf 16040943791)) (node (lf 3490139) (lf 7453313349478921994260) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1089541) (lf 131952334995480) (lf 101162854842404) (lf 1089541)) (node (lf 15839232140) (lf 1080959575597105180) (lf 15839232140) (lf 15839232140)) (node (lf 5704818709) (lf 122604674252808) (lf 5704818709) (lf 5704818709)) (node (lf 16846119099) (lf 6936642379230459625480) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946263563) (lf 963886881576763476) (lf 7453367404769078444074) (lf 1946263563)) (node (lf 93696104730989123407855638) (lf 105564391342144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057749) (lf 1062972117538930708) (lf 68725987057749) (lf 68725987057749)) (node (lf 3187075) (lf 6936642381429482881036) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 837748701971038224) (lf 7305793456577180106802) (lf 1237015)) (node (lf 12953559227) (lf 9150422830154240180278) (lf 12953559227) (lf 12953559227)) (node (lf 7986798663) (lf 105015708942384) (lf 7986798663) (lf 7986798663)) (node (lf 3359031) (lf 765693303332306964) (lf 3359031) (lf 3359031))) (node (node (lf 1826959) (lf 954863182198259736) (lf 103361878491196) (lf 1826959)) (node (lf 981897982089117834) (lf 9150666037728258162766) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679251) (lf 1004418178912763974) (lf 7852679251) (lf 7852679251)) (node (lf 3228009) (lf 7748515297854340235284) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13221666949) (lf 13087014940) (lf 108859436351524) (lf 13221666949)) (node (lf 1071961176664227982) (lf 1080969471201902620) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 1004411577950584844) (lf 1761367) (lf 1761367)) (node (lf 1153060609606910172) (lf 1062924286098178056) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 11745222791) (lf 92368640606224) (lf 891813885987192880) (lf 11745222791)) (node (lf 3825655833) (lf 1117012565630582874) (lf 3825655833) (lf 3825655833)) (node (lf 778331) (lf 107758515421220) (lf 778331) (lf 778331)) (node (lf 3457297) (lf 801717702841729036) (lf 3457297) (lf 3457297))) (node (node (lf 2214797321) (lf 963849491537641488) (lf 945853786067976242) (lf 2214797321)) (node (lf 96718788228421268288241712) (lf 9298276005921082507318) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7181262891) (lf 860288695843356722) (lf 7181262891) (lf 7181262891)) (node (lf 3522881) (lf 747678908983590932) (lf 3522881) (lf 3522881))) (node (node (lf 319523) (lf 963875879145439256) (lf 1062957271984472132) (lf 319523)) (node (lf 12322920488879339945998) (lf 1117010363385905238) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389566565) (lf 122609103339594) (lf 8389566565) (lf 8389566565)) (node (lf 3277173) (lf 8707854076080038838292) (lf 3277173) (lf 3277173)))) (node (node (node (lf 7305658333200028598407) (lf 138549740724348) (lf 990883183661023270) (lf 7305658333200028598407)) (node (lf 133603213598867) (lf 1135026961187029020) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120967253) (lf 81370236092436) (lf 8120967253) (lf 8120967253)) (node (lf 2105583) (lf 8117369107938839773192) (lf 2105583) (lf 2105583))) (node (node (lf 10805715085) (lf 864770297587531792) (lf 107759119401008) (lf 10805715085)) (node (lf 1116998273120780456) (lf 837765194645454894) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 106994141370981130044981282) (lf 129755190755364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 801717707270930444) (lf 3359007) (lf 3359007))) (node (node (lf 15944730714125) (lf 116553869918232) (lf 882806689014251576) (lf 15944730714125)) (node (lf 1630403) (lf 1080966172667281466) (lf 1630403) (lf 1630403)) (node (lf 16980484331) (lf 891817741928415288) (lf 16980484331) (lf 16980484331)) (node (lf 3359055) (lf 990873288056373268) (lf 3359055) (lf 3359055))) (node (node (lf 127005875364007) (lf 1135023662652096536) (lf 1062964968028962898) (lf 127005875364007)) (node (lf 102158438020456222141603906) (lf 666607518017028104) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 122610311299164) (lf 16577781975) (lf 16577781975)) (node (lf 3539327) (lf 945849385739436068) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138821) (lf 100059182293016) (lf 945853783786012708) (lf 1138821)) (node (lf 15772115115) (lf 113260972589084) (lf 15772115115) (lf 15772115115)) (node (lf 7852433491) (lf 1004418174752014344) (lf 7852433491) (lf 7852433491)) (node (lf 8389615707) (lf 6936606350433440595976) (lf 8389615707) (lf 8389615707))) (node (node (lf 9597722763) (lf 1080966172667043898) (lf 891806189405732906) (lf 9597722763)) (node (lf 7852204069) (lf 1116992774421282870) (lf 7852204069) (lf 7852204069)) (node (lf 9224371956933029675162) (lf 909808494965243924) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034753) (lf 909801898499457032) (lf 8658034753) (lf 8658034753))) (node (node (lf 1946329107) (lf 7822203192758487072784) (lf 129749620686896) (lf 1946329107)) (node (lf 9224227823600260169882) (lf 9150548926545760272430) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 860285396771553322) (lf 7852630117) (lf 7852630117)) (node (lf 3359023) (lf 8117477196528920117260) (lf 3359023) (lf 3359023))) (node (node (lf 1319067) (lf 837765192095219736) (lf 882808888037507132) (lf 1319067)) (node (lf 1630345) (lf 1116998268757999680) (lf 1630345) (lf 1630345)) (node (lf 8855513644349823500462) (lf 107759119622212) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3440993) (lf 8707691946493453205524) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630585349) (lf 138549404860440) (lf 103361072824356) (lf 4630585349)) (node (lf 26941189316623) (lf 100062001020956) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327672045589) (lf 76972189581324) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329366109) (lf 666607518621007880) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9731940485) (lf 117658683703382) (lf 1062942978333311018) (lf 9731940485)) (node (lf 135802102669491) (lf 113260972736590) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057693) (lf 122606686879780) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293443) (lf 8707529812508821061644) (lf 3293443) (lf 3293443))) (node (node (lf 5838659603) (lf 7822284257551779889168) (lf 8707746006181656166450) (lf 5838659603)) (node (lf 138551351550138) (lf 9150449851752004452406) (lf 138551351550138) (lf 138551351550138)) (node (lf 16577781959) (lf 108864469516336) (lf 16577781959) (lf 16577781959)) (node (lf 3522871) (lf 846758097832935444) (lf 3522871) (lf 3522871))) (node (node (lf 2214830097) (lf 1135007169977434136) (lf 909834883848290372) (lf 2214830097)) (node (lf 6241738821) (lf 9150548947436481200212) (lf 6241738821) (lf 6241738821)) (node (lf 111830139851395719213236274) (lf 108858631249990) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3178861) (lf 882786898610257940) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2617319431) (lf 95668787241006) (lf 111058459639844) (lf 2617319431)) (node (lf 62125695688721) (lf 1080977167783411740) (lf 62125695688721) (lf 62125695688721)) (node (lf 118211661586583) (lf 1004418175020449804) (lf 118211661586583) (lf 118211661586583)) (node (lf 1139548160517701820) (lf 846751500763267080) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1187857) (lf 864770297587499024) (lf 101162049536048) (lf 1187857)) (node (lf 4362543129) (lf 1117024660258488432) (lf 4362543129) (lf 4362543129)) (node (lf 1827031) (lf 122608834625572) (lf 1827031) (lf 1827031)) (node (lf 3277077) (lf 891789696731316236) (lf 3277077) (lf 3277077))) (node (node (lf 1946378259) (lf 9150566924451595370512) (lf 97864320352306) (lf 1946378259)) (node (lf 106115557171361) (lf 9150449853951027707962) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906726059) (lf 891817741525762098) (lf 15906726059) (lf 15906726059)) (node (lf 3260741) (lf 6936741465019331723284) (lf 3260741) (lf 3260741))) (node (node (lf 1400995) (lf 1116998268757737496) (lf 8707854103567829532742) (lf 1400995)) (node (lf 13893197967) (lf 1080983764853325914) (lf 13893197967) (lf 13893197967)) (node (lf 2023543) (lf 111058459811914) (lf 2023543) (lf 2023543)) (node (lf 3449251) (lf 1062930883705405460) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188959098322862084) (lf 963865988708352046) (lf 6936777503711955402790) (lf 1188959098322862084)) (node (lf 1089973376418857106) (lf 1117024657037197340) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1549304248956272724) (lf 860280997248581652) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2056431) (lf 7231952413996934955016) (lf 2056431) (lf 2056431))) (node (node (lf 1543675923) (lf 1116971880478375952) (lf 945864778902454320) (lf 1543675923)) (node (lf 94902964506261946789871642) (lf 7822284274044454305838) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876131) (lf 7785406500) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 8117396131735627300876) (lf 3178789) (lf 3178789))) (node (node (lf 51131384569877) (lf 131948911755288) (lf 891813889074315320) (lf 51131384569877)) (node (lf 11953940565910645915652) (lf 9298276008120105762874) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135039063399416036) (lf 1062954527768805432) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3490127) (lf 6789203541226405904404) (lf 3490127) (lf 3490127))) (node (node (lf 8486322021408760414342) (lf 1117010363385823256) (lf 120954064535644) (lf 8486322021408760414342)) (node (lf 120410953392339) (lf 1004393985495842824) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 120954064461916) (lf 2039929) (lf 2039929)) (node (lf 92369916657680) (lf 97859890708516) (lf 92369916657680) (lf 92369916657680))))) (node (node (node (node (lf 1138823) (lf 105557411520536) (lf 97864319909924) (lf 1138823)) (node (lf 12684976269) (lf 11275075612) (lf 12684976269) (lf 12684976269)) (node (lf 51132995624981) (lf 105012488110088) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599027) (lf 630578721601978376) (lf 16980599027) (lf 16980599027))) (node (node (lf 11476787339) (lf 981890282822516800) (lf 6936777505910978658346) (lf 11476787339)) (node (lf 7852236821) (lf 102265856458810) (lf 7852236821) (lf 7852236821)) (node (lf 6510321755) (lf 1004418175557320724) (lf 6510321755) (lf 6510321755)) (node (lf 17249050873) (lf 990866692597579784) (lf 17249050873) (lf 17249050873))) (node (node (lf 5704491029) (lf 9150368766067990708240) (lf 7231952437086679138354) (lf 5704491029)) (node (lf 68723839311931) (lf 9298140893534214635566) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564517) (lf 891817740988891178) (lf 7852564517) (lf 7852564517)) (node (lf 3211569) (lf 945832895347048460) (lf 3211569) (lf 3211569))) (node (node (lf 1826977) (lf 963865983540641816) (lf 891816088097570876) (lf 1826977)) (node (lf 6107553867) (lf 9298276011418640646208) (lf 6107553867) (lf 6107553867)) (node (lf 13577312605488510992432) (lf 1062972120760156228) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3539297) (lf 7453331363877431509012) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483200005) (lf 95668450738204) (lf 990899676335603748) (lf 2483200005)) (node (lf 91277957943849737030778894) (lf 864793387331960860) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 117112149942421) (lf 860285394758287372) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792886373586534460) (lf 801715503818375176) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5301739535) (lf 1080983768276009050) (lf 891810587452260400) (lf 5301739535)) (node (lf 135801968418983) (lf 1117009267095699540) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369885) (lf 14965669924) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 828739301008506892) (lf 3178761) (lf 3178761))) (node (node (lf 12282159239) (lf 9150449830861283524624) (lf 8117459203021131530290) (lf 12282159239)) (node (lf 516151) (lf 8855392018564662329398) (lf 516151) (lf 516151)) (node (lf 13282196226605860044900) (lf 115461539381296) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506491) (lf 990873288056274964) (lf 3506491) (lf 3506491))) (node (node (lf 4362346521) (lf 963872580610506776) (lf 945863680867319876) (lf 4362346521)) (node (lf 6241738765) (lf 1135023662652194900) (lf 6241738765) (lf 6241738765)) (node (lf 16846315699) (lf 108864469893190) (lf 16846315699) (lf 16846315699)) (node (lf 3285391) (lf 8117477200926966628372) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 105564391891008) (lf 120954064437284) (lf 10134560903)) (node (lf 1369155862660497424) (lf 1080980466318344220) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1108007568553853078) (lf 122604942589964) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1056879) (lf 945830694041813000) (lf 1056879) (lf 1056879))) (node (node (lf 18143082815497) (lf 981863889643962384) (lf 909830483788398640) (lf 18143082815497)) (node (lf 106115288719529) (lf 7822239238048180518958) (lf 106115288719529) (lf 106115288719529)) (node (lf 843877) (lf 115461539381284) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 76972793659404) (lf 3424537) (lf 3424537))) (node (node (lf 3959644179) (lf 9150666003643397701648) (lf 8117414170323392626744) (lf 3959644179)) (node (lf 9445602264933595545760) (lf 8855392020763685584954) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846250155) (lf 1004418177570586674) (lf 16846250155) (lf 16846250155)) (node (lf 3211591) (lf 8707628896098669903892) (lf 3211591) (lf 3211591))) (node (node (lf 10847144907794593103878) (lf 1080977167783411736) (lf 1062958371496099910) (lf 10847144907794593103878)) (node (lf 8781650092016033906830) (lf 1117024657037197408) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986798647) (lf 115455701016658) (lf 7986798647) (lf 7986798647)) (node (lf 3391869) (lf 846767993437601828) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9731907719) (lf 95663954616366) (lf 828753598686363686) (lf 9731907719)) (node (lf 3825623061) (lf 837765199477293102) (lf 3825623061) (lf 3825623061)) (node (lf 51133398278219) (lf 801722101760671764) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023647) (lf 828737106011947016) (lf 2023647) (lf 2023647))) (node (node (lf 82814444134824463330082835) (lf 837761899331797008) (lf 108859436351536) (lf 82814444134824463330082835)) (node (lf 103916399648939) (lf 9150449847353957941294) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892515) (lf 860285396503117862) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 7453331359479384997900) (lf 3309861) (lf 3309861))) (node (node (lf 85837127663781805736280084) (lf 100066832859160) (lf 909828287583830072) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 7896161332227578953792) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 122608163913788) (lf 7584211023) (lf 7584211023)) (node (lf 3277139) (lf 7748434233061047418900) (lf 3277139) (lf 3277139))) (node (node (lf 12349415590) (lf 1117012562409111576) (lf 12349415590) (lf 12349415590)) (node (lf 120410819158163) (lf 860285394489851912) (lf 120410819158163) (lf 120410819158163)) (node (lf 8658034793) (lf 129757338239080) (lf 8658034793) (lf 8658034793)) (node (lf 927831143100301328) (lf 108856349163556) (lf 927831143100301328) (lf 927831143100301328)))))) (node (node (node (node (node (lf 286725) (lf 1080953530431176720) (lf 129749620228132) (lf 286725)) (node (lf 10994520702000933650442) (lf 1117024657037197336) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8043744303020015894674) (lf 1004410478170505224) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140754200477880) (lf 129750157590623) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 756683911430455428) (lf 864791194952532022) (lf 882796793409601574) (lf 756683911430455428)) (node (lf 3422855189) (lf 1080959579355742254) (lf 3422855189) (lf 3422855189)) (node (lf 121510733439131) (lf 882810540257738772) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105473) (lf 846751503716155400) (lf 2105473) (lf 2105473))) (node (node (lf 12013723795) (lf 92368641196048) (lf 111058459639856) (lf 12013723795)) (node (lf 138001394393243) (lf 8043735274921919152174) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990819) (lf 1004413778718703654) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 8117450174931155845132) (lf 3309863) (lf 3309863))) (node (node (lf 270359) (lf 117659019165720) (lf 1062950674377801784) (lf 270359)) (node (lf 14430101703) (lf 963875879816708160) (lf 14430101703) (lf 14430101703)) (node (lf 16175194319) (lf 909834883244310596) (lf 16175194319) (lf 16175194319)) (node (lf 3293529) (lf 6936804515414115024916) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1335443) (lf 117660831105048) (lf 990893079265738788) (lf 1335443)) (node (lf 15839232170) (lf 864786790262095900) (lf 15839232170) (lf 15839232170)) (node (lf 7852499029) (lf 1062972116733624328) (lf 7852499029) (lf 7852499029)) (node (lf 16846315707) (lf 666607514862911496) (lf 16846315707) (lf 16846315707))) (node (node (lf 1155085) (lf 1135012670153392192) (lf 8117414162626811232298) (lf 1155085)) (node (lf 65424633159703) (lf 954868685393788992) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869853) (lf 81370840555540) (lf 6241869853) (lf 6241869853)) (node (lf 17248952513) (lf 666609713886167052) (lf 17248952513) (lf 17248952513))) (node (node (lf 116558232961156) (lf 8855256889685120040976) (lf 7453331380370105925682) (lf 116558232961156)) (node (lf 8389140541) (lf 9298239972726016966702) (lf 8389140541) (lf 8389140541)) (node (lf 7449944167) (lf 105014769909802) (lf 7449944167) (lf 7449944167)) (node (lf 3391797) (lf 76973599424524) (lf 3391797) (lf 3391797))) (node (node (lf 1237135) (lf 1135002771930857496) (lf 8707854098070271393852) (lf 1237135)) (node (lf 129207314800843) (lf 1080977167783559246) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952557) (lf 1004413780866187334) (lf 17248952557) (lf 17248952557)) (node (lf 3342691) (lf 846758101591228436) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13221568645) (lf 117658683621404) (lf 990900775847247908) (lf 13221568645)) (node (lf 855780147877691534) (lf 1135009369000722460) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 117112082825364) (lf 1004410478438940684) (lf 117112082825364) (lf 117112082825364)) (node (lf 141304224653501) (lf 909801896485879816) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 13892722831) (lf 1135039058432458864) (lf 97864319909936) (lf 13892722831)) (node (lf 9076653868811560468630) (lf 1135024765116842070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553297944788) (lf 105015977410596) (lf 138553297944788) (lf 138553297944788)) (node (lf 3293453) (lf 76972793561100) (lf 3293453) (lf 3293453))) (node (node (lf 3825410071) (lf 954842292282884112) (lf 909824989048946738) (lf 3825410071)) (node (lf 1564847) (lf 1116992771199860790) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 129755190755376) (lf 1925227) (lf 1925227)) (node (lf 3440961) (lf 6789149498030877360148) (lf 3440961) (lf 3440961))) (node (node (lf 12953329809) (lf 1135009369000722456) (lf 990899677946413124) (lf 12953329809)) (node (lf 7315628045) (lf 9150566962934502342742) (lf 7315628045) (lf 7315628045)) (node (lf 68727597867093) (lf 1004423676739420234) (lf 68727597867093) (lf 68727597867093)) (node (lf 3539313) (lf 945837292588253204) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11208417415) (lf 11275624544) (lf 882796790993518630) (lf 11208417415)) (node (lf 92487031319406406267060242) (lf 119853210615836) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8120967255) (lf 76973599350796) (lf 8120967255) (lf 8120967255)) (node (lf 115457138689183988937637950) (lf 7305712368694143107080) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9731956877) (lf 92368640638992) (lf 909834881834975280) (lf 9731956877)) (node (lf 1116998273120780456) (lf 7084387489496965791790) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 843811) (lf 122610311200804) (lf 843811) (lf 843811)) (node (lf 3473693) (lf 8117369110137863028748) (lf 3473693) (lf 3473693))) (node (node (lf 14698111115) (lf 102258473926680) (lf 7453367412465659838520) (lf 14698111115)) (node (lf 614467) (lf 9298122885732774887482) (lf 614467) (lf 614467)) (node (lf 8389533805) (lf 860290895269298232) (lf 8389533805) (lf 8389533805)) (node (lf 3293515) (lf 882786895388868628) (lf 3293515) (lf 3293515))) (node (node (lf 100616656707719) (lf 116554675683352) (lf 111058459885642) (lf 100616656707719)) (node (lf 1728595) (lf 630578720997998600) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 122609640308818) (lf 16712130743) (lf 16712130743)) (node (lf 3383707) (lf 846770192460890148) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286739) (lf 11275624472) (lf 882803388063301668) (lf 286739)) (node (lf 11745452171) (lf 100066832859164) (lf 11745452171) (lf 11745452171)) (node (lf 1744981) (lf 1004413776705437704) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 630578717843881992) (lf 2056315) (lf 2056315))) (node (node (lf 2885804043) (lf 864793393975787578) (lf 1062940778773151782) (lf 2885804043)) (node (lf 4094107669) (lf 864791195288076342) (lf 4094107669) (lf 4094107669)) (node (lf 138003407790235) (lf 891794096455729172) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658067521) (lf 8707745983091911983112) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161436819) (lf 6715398548333900709904) (lf 120953259130928) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 9298113871936450363438) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852597349) (lf 105014501474342) (lf 7852597349) (lf 7852597349)) (node (lf 3244331) (lf 8117459182130410602508) (lf 3244331) (lf 3244331))) (node (node (lf 188431) (lf 136350717116440) (lf 7453367414664683094076) (lf 188431)) (node (lf 8486466157489704943750) (lf 8855419045659984740416) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 990899676537126980) (lf 16040911055) (lf 16040911055)) (node (lf 3318163) (lf 7748461254658811691028) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 131948912074776) (lf 882808885621522468) (lf 872488965)) (node (lf 1433647) (lf 1116988373152940060) (lf 1433647) (lf 1433647)) (node (lf 7852433429) (lf 860268902083624972) (lf 7852433429) (lf 7852433429)) (node (lf 9298289549712696230074) (lf 7231790284410349322248) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1946296333) (lf 116561319559252) (lf 8707746001783609655338) (lf 1946296333)) (node (lf 93696104730989123407757334) (lf 1080969474960392256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555767837) (lf 105013293514772) (lf 53332555767837) (lf 53332555767837)) (node (lf 3195139) (lf 7231790286609372577804) (lf 3195139) (lf 3195139))) (node (node (lf 3691192343) (lf 8855274904083629555728) (lf 7453367409167124955186) (lf 3691192343)) (node (lf 139101174472891) (lf 7822284278442500816950) (lf 139101174472891) (lf 139101174472891)) (node (lf 6912794663) (lf 107756703440944) (lf 6912794663) (lf 6912794663)) (node (lf 3408183) (lf 81367081975828) (lf 3408183) (lf 3408183))) (node (node (lf 8191210140627507527822) (lf 100062001020952) (lf 1062952873937961020) (lf 8191210140627507527822)) (node (lf 1053955576127045770) (lf 9298276019115222040654) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679219) (lf 990900776048754758) (lf 7852679219) (lf 7852679219)) (node (lf 3260777) (lf 8117450179329202356244) (lf 3260777) (lf 3260777)))) (node (node (node (lf 882786900221427845) (lf 131952334995484) (lf 990902974870536228) (lf 882786900221427845)) (node (lf 8781505959233624260750) (lf 1116998268757737500) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151175) (lf 909832137485139980) (lf 5839151175) (lf 5839151175)) (node (lf 1153060609606910140) (lf 74774575611912) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 13892706439) (lf 783705503086870544) (lf 909828284765110320) (lf 13892706439)) (node (lf 8120639543) (lf 131952670539872) (lf 8120639543) (lf 8120639543)) (node (lf 778327) (lf 122608700391460) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 828739301008605196) (lf 3490065) (lf 3490065))) (node (node (lf 3825410057) (lf 8855401004873196158992) (lf 990889781536456754) (lf 3825410057)) (node (lf 96718788228421268288241696) (lf 7822284280641524072506) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040960235) (lf 1004406082942500914) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 747678909788897300) (lf 3547567) (lf 3547567))) (node (node (lf 352291) (lf 981890277923356696) (lf 8117477228414757322822) (lf 352291)) (node (lf 12322920488879339913230) (lf 1135024762163822678) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8389566549) (lf 1062960575552520266) (lf 8389566549) (lf 8389566549)) (node (lf 3252619) (lf 990873289667346452) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 819750800632234030) (lf 1062940778772693030) (lf 1122313)) (node (lf 837769598262853778) (lf 131948912312348) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510256153) (lf 122605478903828) (lf 6510256153) (lf 6510256153)) (node (lf 2105567) (lf 801715507442368520) (lf 2105567) (lf 2105567))) (node (node (lf 10805715081) (lf 954842291477118992) (lf 1062957271447273520) (lf 10805715081)) (node (lf 136352328261800) (lf 8855274920576303972398) (lf 136352328261800) (lf 136352328261800)) (node (lf 1892581) (lf 129749620613156) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 6936804511016068513804) (lf 3408159) (lf 3408159))) (node (node (lf 18143888187405) (lf 117653515763736) (lf 8707746009480191049784) (lf 18143888187405)) (node (lf 1663171) (lf 1116994970223116346) (lf 1663171) (lf 1663171)) (node (lf 16175177957) (lf 1004411580903374904) (lf 16175177957) (lf 16175177957)) (node (lf 3408207) (lf 81370840170516) (lf 3408207) (lf 3408207))) (node (node (lf 6715398561535624495238) (lf 981902372551442456) (lf 115456506396754) (lf 6715398561535624495238)) (node (lf 102157552558725185994768402) (lf 1004384089891045384) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781943) (lf 1062970465587003455) (lf 16577781943) (lf 16577781943)) (node (lf 105564055560256) (lf 990885382684229668) (lf 105564055560256) (lf 105564055560256))))) (node (node (node (node (lf 1204357) (lf 100060054863896) (lf 990889780730806308) (lf 1204357)) (node (lf 15771984011) (lf 116559507521564) (lf 15771984011) (lf 15771984011)) (node (lf 5704933397) (lf 990896930509520904) (lf 5704933397) (lf 5704933397)) (node (lf 8389615675) (lf 7231754255613330292744) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403029131) (lf 1116994973108994106) (lf 93465468076074) (lf 10403029131)) (node (lf 7852204053) (lf 1135007172930797622) (lf 7852204053) (lf 7852204053)) (node (lf 9224371956933029609626) (lf 1004413777510744084) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969249) (lf 8707773004689676255240) (lf 8657969249) (lf 8657969249))) (node (node (lf 1946361877) (lf 7895990169053459496976) (lf 7785480240) (lf 1946361877)) (node (lf 1548349) (lf 981880382721572910) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 860288695306485802) (lf 7315693637) (lf 7315693637)) (node (lf 3440943) (lf 909804097522712588) (lf 3440943) (lf 3440943))) (node (node (lf 1319063) (lf 864786790262095896) (lf 8707746011679214305340) (lf 1319063)) (node (lf 1613961) (lf 1135012667535917120) (lf 1613961) (lf 1613961)) (node (lf 1974385) (lf 122608700686404) (lf 1974385) (lf 1974385)) (node (lf 3473761) (lf 828743703081713684) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1409392645) (lf 11274575900) (lf 1062952873400696868) (lf 1409392645)) (node (lf 61026049810471) (lf 1080963973643681820) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135043605) (lf 122604942032908) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672658419772) (lf 8707529810309797806088) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 79174300680324) (lf 1080981569252753494) (lf 828760191729549360) (lf 79174300680324)) (node (lf 101717107859607) (lf 963886879764824148) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369941) (lf 105014769303588) (lf 8389369941) (lf 8389369941)) (node (lf 3318163) (lf 666609718449569804) (lf 3318163) (lf 3318163))) (node (node (lf 5838921751) (lf 7896071233846752313360) (lf 882803391284674610) (lf 5838921751)) (node (lf 1564735) (lf 927841585239539766) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 122608834625584) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 882786895388770324) (lf 3359035) (lf 3359035))) (node (node (lf 4362346525) (lf 864793387331960856) (lf 8707773037675025088580) (lf 4362346525)) (node (lf 7315480645) (lf 981901273442500692) (lf 7315480645) (lf 7315480645)) (node (lf 16577880275) (lf 122608834904134) (lf 16577880275) (lf 16577880275)) (node (lf 3195245) (lf 8117459186528457113620) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4764803079) (lf 100066833752118) (lf 115455700910116) (lf 4764803079)) (node (lf 62126769446929) (lf 1117005965339246620) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108007568553951430) (lf 1004423672578670604) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153060608667254972) (lf 882780298319101960) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 9346855575561) (lf 927820693310210064) (lf 1062950674377408560) (lf 9346855575561)) (node (lf 8120705081) (lf 1135039058768003184) (lf 8120705081) (lf 8120705081)) (node (lf 1827023) (lf 111063492804644) (lf 1827023) (lf 1827023)) (node (lf 3293461) (lf 909804095509233676) (lf 3293461) (lf 3293461))) (node (node (lf 1946378251) (lf 1080943082923098128) (lf 1062947376379822130) (lf 1946378251)) (node (lf 141300197728441) (lf 9298023806540972556346) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943819) (lf 1004411580500721714) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 7231889370199221420052) (lf 3293509) (lf 3293509))) (node (node (lf 1466531) (lf 1135012667535654936) (lf 990900777458040902) (lf 1466531)) (node (lf 16040714439) (lf 1117012562409160794) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 122609103437898) (lf 8121147479) (lf 8121147479)) (node (lf 3187075) (lf 91262686642212) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188963496369373188) (lf 981880387217866798) (lf 7231925408891845099558) (lf 1188963496369373188)) (node (lf 8929061901273685835922) (lf 1135039055815114780) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549291054145634328) (lf 1004396185324437524) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2056415) (lf 7453313342881852227592) (lf 2056415) (lf 2056415))) (node (node (lf 3422724115) (lf 1134986279256293392) (lf 990900775847247920) (lf 3422724115)) (node (lf 94905178124558541550665770) (lf 7896071250339426730030) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925351) (lf 14966226980) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 8707691942095406694412) (lf 3195173) (lf 3195173))) (node (node (lf 51131384569869) (lf 136347495137304) (lf 8117477220718175928376) (lf 51131384569869)) (node (lf 15369674949) (lf 927847082797678656) (lf 15369674949) (lf 15369674949)) (node (lf 1957999) (lf 105015709433912) (lf 1957999) (lf 1957999)) (node (lf 3539279) (lf 6936777493816350752788) (lf 3539279) (lf 3539279))) (node (node (lf 8486322024707295297670) (lf 1135024762163740696) (lf 1062970466124005468) (lf 8486322024707295297670)) (node (lf 133605092925651) (lf 860280996443275272) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121131113) (lf 122610311397468) (lf 8121131113) (lf 8121131113)) (node (lf 783715955024183312) (lf 101158828245028) (lf 783715955024183312) (lf 783715955024183312))))) (node (node (node (node (lf 1204359) (lf 105564055535640) (lf 846777889042399268) (lf 1204359)) (node (lf 15906349227) (lf 131952670539804) (lf 15906349227) (lf 15906349227)) (node (lf 64327135158341) (lf 74773770788872) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599019) (lf 8707493781512778776584) (lf 16980599019) (lf 16980599019))) (node (node (lf 13624270987) (lf 105564055797824) (lf 7231925411090868355114) (lf 13624270987)) (node (lf 7852040213) (lf 1080966176425508922) (lf 7852040213) (lf 7852040213)) (node (lf 68725987057755) (lf 990896931314827284) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050865) (lf 1062924286098735112) (lf 17249050865) (lf 17249050865))) (node (node (lf 83418980732527781374738436) (lf 9297942718657935556624) (lf 8117396152626348228658) (lf 83418980732527781374738436)) (node (lf 4094124061) (lf 1080959575597514798) (lf 4094124061) (lf 4094124061)) (node (lf 6778560549) (lf 1004411579963850794) (lf 6778560549) (lf 6778560549)) (node (lf 3244337) (lf 990868890815528972) (lf 3244337) (lf 3244337))) (node (node (lf 1269911) (lf 981880382318559256) (lf 8117477222917199183932) (lf 1269911)) (node (lf 7181295691) (lf 954876377143345230) (lf 7181295691) (lf 7181295691)) (node (lf 13577380161132323242032) (lf 107764958265412) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3162467) (lf 7748479269057321205780) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630683653) (lf 100066497314844) (lf 107759119400996) (lf 4630683653)) (node (lf 96218744414351) (lf 954865381221548060) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510330671253) (lf 860288693293219852) (lf 121510330671253) (lf 121510330671253)) (node (lf 139105067180253) (lf 828737101985251336) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5301985295) (lf 131952334995552) (lf 909824986230177840) (lf 5301985295)) (node (lf 7010591510958326464662) (lf 1135023665605214292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766869) (lf 105015306240036) (lf 139103053766869) (lf 139103053766869)) (node (lf 3211529) (lf 846753699786424332) (lf 3211529) (lf 3211529))) (node (node (lf 14429642887) (lf 9298023783451228373008) (lf 891810589734125618) (lf 14429642887)) (node (lf 516143) (lf 9150539923744552026166) (lf 516143) (lf 516143)) (node (lf 1621357445551800420) (lf 122609640030256) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3522875) (lf 81370840072212) (lf 3522875) (lf 3522875))) (node (node (lf 6509830169) (lf 981886979388424216) (lf 8707809066472044118084) (lf 6509830169)) (node (lf 7315480589) (lf 9150666041026793046100) (lf 7315480589) (lf 7315480589)) (node (lf 16309182643) (lf 108859436556358) (lf 16309182643) (lf 16309182643)) (node (lf 3375473) (lf 909808495569223700) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11208302727) (lf 105564391104576) (lf 129749620686884) (lf 11208302727)) (node (lf 1369155863667154960) (lf 1117009263874179100) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 9076798001593970114710) (lf 1062954524816015372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007735) (lf 990866690986606600) (lf 1007735) (lf 1007735))) (node (node (lf 26939175837705) (lf 79171279847440) (lf 103361072824368) (lf 26939175837705)) (node (lf 136902151184567) (lf 819750796135940142) (lf 136902151184567) (lf 136902151184567)) (node (lf 876645) (lf 115455096930340) (lf 876645) (lf 876645)) (node (lf 3473689) (lf 1062926485121531916) (lf 3473689) (lf 3473689))) (node (node (lf 6107389979) (lf 9298239956233342550032) (lf 846777891995222072) (lf 6107389979)) (node (lf 1153027620231151776) (lf 9150539925943575281722) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15772246187) (lf 105015306682418) (lf 15772246187) (lf 15772246187)) (node (lf 3260743) (lf 765693308298412052) (lf 3260743) (lf 3260743))) (node (node (lf 10847144912192639614982) (lf 1117005965339246616) (lf 945866980207509578) (lf 10847144912192639614982)) (node (lf 1974479) (lf 1135039055815114848) (lf 1974479) (lf 1974479)) (node (lf 7986667575) (lf 122609640210514) (lf 7986667575) (lf 7986667575)) (node (lf 3416479) (lf 91267250044964) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11342520455) (lf 1080959579020197934) (lf 7231970444888118886438) (lf 11342520455)) (node (lf 7852204083) (lf 864786797241565230) (lf 7852204083) (lf 7852204083)) (node (lf 104576584825608357357961242) (lf 860285395295158292) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023615) (lf 7231970428395444469768) (lf 2023615) (lf 2023615))) (node (node (lf 10134659219) (lf 864783497096069136) (lf 945866977925742640) (lf 10134659219)) (node (lf 103916399648923) (lf 9298023799943902789678) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990891) (lf 1004400584578973734) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 846753702739410956) (lf 3326245) (lf 3326245))) (node (node (lf 85837127663781805736280076) (lf 102265856147480) (lf 945857084602859576) (lf 85837127663781805736280076)) (node (lf 12027736550504854511682) (lf 954868680561950784) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584210991) (lf 891820491177246788) (lf 7584210991) (lf 7584210991)) (node (lf 3293523) (lf 8117369114535909539860) (lf 3293523) (lf 3293523))) (node (node (lf 11342758024) (lf 1135026961187029016) (lf 11342758024) (lf 11342758024)) (node (lf 133605361377491) (lf 1004400582565707784) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121032761) (lf 12818743400) (lf 8121032761) (lf 8121032761)) (node (lf 954852740864573456) (lf 111055640854564) (lf 954852740864573456) (lf 954852740864573456)))))))
set_option maxRecDepth 524288 in
private def p33993 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0c18a430f86860c3a186c343061907d60e981f483e3074c0f841f783a607da137c1d704dd09ce0eb8272881b0dc4206440786e2101a0f7c1d303dd117e26a845e88bb135422e445b89aa116a15fc345057d0b0e1a282c2a437032490d427783ae09da138c1d704e109d60eb82748437075410d438f86da0e3a1d7c36f075d0ec61b783b088170dc4205445789aa115a22cc4d508b10d6e1a0835a86bb0d041ae435986820d6224cc4d30931125626984948927134c249449789a6125a979c36d25e5492626a9248a4bb075c92e524d868a4932983c04525820482982c1491e791b763ea86dca607062c0bc424b83de07d4299824aa6031e8c1cc52ff820a04a297ec247019a031404346ef8dde064a398c7d50e614bee2c485a8a5f3018c97881f2a5ef14841bd52f580be01ac1cc52f380d614e41c752f1819a0324015437586c60dd2905c16524154bbe20a842f08563eb2204c37108114bb60db831b25d705640be52e9884646ea8dec437084646f2973c167018206ba972c1b90f3a05f4375c74f0dd54b8e311830ea5c311c4236846313e14b7e2c285830a114b763ca87d38faa1f4a96dc05f008a021a78dc3b7078a3c6a96ccfb5082e470296bcfcf238e10848f552d58cd619cc32644098b7e1022969c37106d6111a968c69f0ae2193a967c4d50bda0e2c22e52cd89aa1e8c95f85ed08b944368788f7308424432204c10f08114b2e1cc83d1071d4b2605788e286230d0c18852c78a96022c27682090f4e1c4e3a08712a58b041420552c3a57a4afa960c01f010d4afe02f81f4a57b14dc2998684a577083418752b984aa2bf295bc62306214ad61b88408a56714a402b8541256301dc3adc7b10d871e3c36147158eb61c52957c0bb04750c4e1a18312a55b0d0c3118312a5571a242e48638849b0d1c12652a98a221502953c2491e4316442c6850888f3113c23c4f15839e022c1054f0787320f5c1c74f059e0a3c5478383b71e413c567828f15076a3c2a78cc51106e93c561dd8f059e323c541e08f04a54b19cc334860aa5470ef41dc91c4a543073c049820a8eaf1e3c3ab46d78f1e1b5a36cc7410db14a7e27b84f90c5d488627884f30c5d1e8e29c92208e1f04740be47058d42194a366c1c30d2e132c2bf833f01760bc43c887970fce1f0c37687150fca1b343e082390476038c072859f0b4208142958055011600bc2a5850d04161c44387878f0f9e1ad43d18705002213b40ef81330bb6064c33381530c1e0c4a11cc57f067e095405d8238a53b1a841af529b8d1e0d3a94cc4cb0d2e136a94bc1c706bd4a5630e869d0d094a4e1b684d709aa0e3a948c09304111c8e3eb8722a51f05247b3528d82923eca945d0410a2a410a944c10f08190ab619e82aca50f1afc3a9528586da0194068838ea5070ac4910528181360eb293fc7e70e2949f626584db02f649ee3c9861f8fbe1b8a30ec61f0c3a142293cc5570b2907ce0e981f2a4ef026c1d7522183a648821b0c3410d4a0b7c1b052758ab60ebc1d580250c4a1422939c34106c149c60c580e2a4df056c240526d81360ec2935c62507f61252932c4cb038a499426d92698e961e663cd8798a4cf0ccc3275265838a0d4a931c61b02be0be2930c3430c56160c342525f89a60d0c3168684a4bb16fc0878272a4b7031492cc1c701e1495e2978059070949560ec925380ea1bdc35fc7d90d7d494607580b6a49f040c306c04902411826306866b0c111ee63e787b8a49b17c40a082c2a4971414279837aa49317c40a0845a8dab1ef436a52478332065c126867b058949162c4824c8257188424a41258256005c092524186de4902921d23b024149062af80a3075d48ee08080ff035d1c0691d8700a47f0d1c125465789ae164c1ee46558caa19a432b4f5980d200aa384c3911eb11aee35d87088ec31e3c3b0475b8fce1efa356c6ad0eb548f63ad923b8fae1ea23b2c54b0a923faa385c7d70e151ade3b085410d6e1ec2003c75d0ec9000e00380030a96082291cc3bb21d51df62a5854921591ace359877c8f5714a41c146b18d621eaa91bc54109c6174a3aec6b10eb942561c89094a46b0e4476a52338bee3b82381c7d90e05091e1a382468ecf1adc3b352318e061f64386522f8fae1c02916c52b0a8148ae3cb92298f861b32913c13b027e00aa912c13d027200aa1afc34106bd488e05d825101c9488603581f4a43f1cdc3f387da86a30ce41a8521d820609ca90dc6710cda083c1254b35966a0b5c1658a94966b2ac41678a8e9357486459a82d9059e26aa59ad219166a0b344ea521985ae0b2c16a89b2a42f11bc236846113e9485690a916b077245da90ac3bd0786459a909d21322f60f148b35213877e0ee48b75211878a463a907d1850536409a903c2b105d107660e581d884d7074c27c826b03ed09e613c920f240d3b8e7718ebf05123c0a907d20f207209ec895520b8ce219a4109831284f3482c1488279051a4072904d20905220a34804520f84fe0a54806520d9ff20a2485c5207a40e482e90582850536402a905d02d0502448a488c25304ae2442904cff705364362903d01f22360a248b1520580c6019c0d7520384a6095c48e52018cde19a40b48494a3ff012c1bd51fd809204a2705d1fd1c1600bc0198ea49c1747f471180391c1547f60188037007a38328fdc1c5069d) (ReplayFast.packedGroup 6 0x2ec58152f98d1a4be29f2c24d03c607ac17553e3a5e209329f0c0d104994f7e2ef82aca7bb007c09053db8b9e04747e753d982c606ba9ebc2dd24e619ac33693caa7ab1bac0bf53d38dd21cf23f1c1590c2e1f8c0bf46e3896a1b8a9e8c20f247d4f3e19d87370d720be4096826105854f3635884eca6eb078412482470cf64dd29e5c1e1049a4dd60d382c4a40305a49ba9200a7930fd4924537b865a4dea9e3c20d26270344989535d822a4d729e2c6b10ea54f0e02592f6a72f0d0c9cb53c18c3e05fa991c1c526454efe0818126a75b084c9d653bd8f161e4a9ddc351277305fc9dbc6e90e954ed605e80e2a7674da41ba537d8966136a9bdd37d041a0d7c0ca819926f54ec633a9346a75f07ac9d6c26900554eae3539296a75308149bcc15926f14e9e0ed8200a6f30c8c9bc529d838e4a7215dc2bb04e54e9633586730ca54e8e76d8ed3076a3b5a9d0c69f0ae216a29cfc3b921dd4e762f48684a7370e749ccc58107994e5e31383110b7316e434253958d4e0d7a9c9c54127231ac437b538fa71e0f0c1de90e6a71f43ac1dc9100a71b18ac189538b8ace4b0e05d857f25854e26194868f06a14d560da938106464d529c3c69f0ae24bea9c2d25d09314e0e1bb8522a70312d49bfc68d09b54df610686690cda0c4c0d093468d9b0954366537ba68e19d418953798c2e0bea9bbc49926eb497418853738d1e4dc61a8936f8c764db63de87448f6f1ac43db536b83b607fa9b4c6ff0eb14d9e93f86c8a6cb186c1ce8480a6c748941625361817e0f3a9afc62d09314d760aa817ca6b715bc2845359816a02cc01553578932125c1fa84c8a6a34d44124535582b212d40dc87930c3e02bc0bf535384ae4c8a9a8c1e113554c862be9320a69f094405d934aa69b012405b534b86a24cac07153438afe094c9a15349818a4d1e106923ea68b497418a5343a6624d063e3859e8e83159c34584bd02b618541ce863b0e82120299fc61f0ddd1f8e31d86eb8dd61f8a99ec15f0c360bea99dc15f09014ce602f81f2a5f34be426d5271a4e205fa99bc3f509214cd60ad84a90c2a12023a0c7410fc14c960dc9324a66705a431684968b4719ec22e459d8b4619742ce5331836e4cbe34c8350a65b18ec330859ea6571b3c3a55329818a48fa993c69b06a14c96984927b02fd4c8e34d835124d349a426d5321817a0f3298fc17f24f6136a98ec621092d1f1e3a687c6a63702bc0c1531989b64c5e3cc87c4a62b162491f53138b2648fa11dc58104754436977910ca62348a4373530f8d661d52986c61508fd4be631d92e78f7a1e4a96cd30924560392389c7130de14b3686b90cb078a3b3a965c05b00ba06ba963c6b50dd94b0e071859f0da21f1a95dc01d010d4abe1c3845ca54f032412352a38b12092294dc73f0f394a4608785bf04e949f6009801f025149d63de863ca4df18e428a863a8d9b0d0c366436f86de4b2a932c1cf258d48de28792368497074c1255247868e4a9a911c1d3258547ee0dc927c9e3300cc92a47ed83a64be23f5c1d325991fa697792d886730ce493247e789a64b9a3f2c3bf25451f7e01a8f188fbb0cfc95747d9868e4aea3ebc33925351f562a692908f9f133493747cd8336491a3d5c3650f551f261b792748f87178c301479b8d3a19423c7c51303b10d4e19c83528417073c1054209839e08221d2c36707491e360e0922289b7132c26d437f86ca0dfa1c2c36507090abe19e82ae83bf07340ef41dd839a077211dc33f04750aae19e82aa85530cf415442f786760bda11ec33f0479081e0e7820684cf0744133474f867247ea1a7c339069d0d3619c834c86970ce41a543f186d20fc21c0c36507010e0e1b2838287db0da41f643ef86d20fba240c4cd09010f3626883cc8e9b1d3c3a6473f8e9e1cfa39ac74f0e691b463a786d083271e6c0c946e98f361ba23bac79b0ee91d063cd878c8d9f1e6c36740118e82004237fc7410dfd1b163a086c48d6b1e3c35a47878f1e1e1a363c78f0d8d1dfe3c7877e8f831f0c3e047738f861dca2dac7d50b691ca63ea872881fb1f7c07e47bd8fbe1f723c5c7df0f151ce63ef87388e4f1f7c393479f8fce1e7a35cc7e70d711e263f387888edb1f9c3b647378fce1cda396c7e70e591e9e3de87cc8f0b1ef43c2471f8f9e1c7a38ec7d90e391bce3eb86f28d571f5c35547798fae1de2333c7ed0ccd1e963f486668f431fac333479f8fca199a2dac7c90b6913b63d084ec8de71e7c27646f18f4e13b2376c7a509d9064e37981928da71bc40c946b98dda064a07ec6d301f9004635c80108d6b1ad400846af8d5e0042355c6ab00211b8e0dc84cb09b61e4c3ef86e302b205f43ee86170c721e443f3873705160be2985c04d087e0dea17ac33b05e90be619d82f885f70cec17d447f899a11fa1e7c4d1079d0fce1b483f2a5ef0dac97b52e386864b8a095c4d302554afe0e992bea3ff0dac8ff52b786864ada962c37125894a0e29c9282a613070c94c52a18a9a4a82940c36f25014a262df9288a4db0dbc93652638676498a93bc36f24ed495e1b29256a497012c925526b89a649aa922c347248909261a38248849f0d1c12743dd89ae0f72248c4d309210dee1b5837a87670dbc1d943ad86de0eb21d5c36f075548760eb921c85830d1416042c5868a0b12163c345058d10161b88404862b)) (q (ReplayFast.packedGroup 6 0x14a428785f70a821ea435687ab070a0f2c22794811b860e7440bc9fd102b11a45eb48118ce2068c33c84950cfe180c0d4845d10211ad602b80770d7a1ab429480ad070a113c6f1404798e2011c1cb802d087a4c2c338867f0c06068c33c8495290e06a422e86b51023302460e8c29182e30442fb86d5889e1b065e6849d178d1ade4fa8bcd17162f1c0a7869b093a0ce235ac0a7290e06ac0cd80f10d6a037c69a8d431a7a352402b8529089e143c2fb86b707091ad6338867f0c06521c0d4845d068a0d040b784e785d2520a19bc46b08e625320b7c95111c611a44ac404798e200b46389487008e3294646839717d600bc02b8c6b18f2144c06f9254815b143c2fb92b2808f0e5c33f8c71290e06a422e804718123074056814b1802521c6048529006e0d141a08bf10a26076437b86b102db51bc2a040ad983a19c433f80ad02e6305c21c8c290c0630442fb844f13e902b660e86710cfe30a430186b4808f06a401b867f18e2521c22e840f06860d1402381491036015c03b86bd0d821b5440b80ad01e609bc65f40ad8d5a0d9401b8337068a0d1c1a0811f02de05b405686ab09ce20444118815103a0e0c05f84cf0596177a40bc03700ee1b0436a80f7102e02b408f481ba90e334240bc0f703a20d0c1a280770d7a1aac40b826310351ad62fb8976808f521c1a28347008e07dc028801f0d6a05242898037189301dc61ec6bf128b1bdc0ec46b586860d14143826f1abd011e29280471b66052402b803700ee1af43568385089e376ca3a82871abd011e27c80370a26011c35a86fd03b11ad602b80370d8602ae0a48076808f0d0c1a2828704e23552016d48703520d0c1a2867f068e0dec0098015002e00b40268047009607dc27b84f90a4a086c61e83af07620f8423d845d256a02ac6178c5318922f940a4844f082e278a055c67f0352117495a8343068a09dc6498365015632945f58c6b18ea31fc64c851300ae072c04580fb0d6a0762055c36506860d1413b80ab011635645fe828717e102ae1b292b517ee348c6ac844f082e02ac4a24c939b6632346688d551b52144c07b85b3082e07641f9877f0df930f61a1834504ee06a433f8c3d19260d9c046948b291235646d98d1d19a2355428981cf0a9a076422e86f5256a1bcc2d98da8a9130d9c1a1834504ee06a433f8bf117ee30745fe81cb0a9a144c22e81d9256a1bd4a448c10a9170d9c1a1834504ee06a433f8ca518d631d463f85130396153422e81d9256a1bd464c94898b661bca6acc05706860d1413b8d59196e32fc0e780f70d56052435e80769ab3015c1a1834504ee072c6ac86ad0d560e1407c80f71ab7113495a8d5a9ab31bd40ec82870a26357a649cc9319ae0a1c6ac4c3d985e30f41438c328d6b1ad437e5487868a0d1ca42c53900d607daa41d4830bfe17ec6ff54839ae217dc6bb5481868a0d1c1d583ad09ee00740fb547f8aa649b2a3ec01d016d51ee1e89240a8f314a41bf5477890649b2a3ac343068a043c2df8276a8e7154c2ba4cb38f7215a2638cc7119653c5601181269a1f152c78a4cfd8a1a166c2a24c7198e233f41448d0ea8e30d141a082e8a8df17d4174546d8a52015c1c2546b8a524aa2a34c5b301f60fc2638c343068a4fbc638829f1a1d519e1a2834105c95196338867f0c05518e1a2834700be07ba9fec57f27f9518619387d6a8bf0cec30b879ea6971a640e0825726954da69b481d8a8bb07540e98248a8b7100422f45bd8d4616a22dcc5bd0b71516630b863aa7a300ac97893d0a8af02bc0da817ea8ab48fc126821103ca14229ccc0bf27314fae335867b0b512d5e1958b56a703127c30a868d03724e0419593ea9eb306bc0848f58a8a705a43168494a8a30304061802aa89f4cac1a94157815a055c0bf544d82b2185c17c544b86624ab2a24c5ef058d4ed60e193b4a88f071ca1cc2e32871511625a817ea8871cc439d5441897a1f8aa1fc6ff0de150f628f8374a8774b9c31e54398d4a49ca3f1c3230fc550de239846917a550d6913845ca7a706e49e9543385a604bca18c5d9055d50bea1791870bf647e2a17c5f70bfe462a5d8c46b08e22ec2a16c14108bd50ae24f8978a3c7185497c51b39e0a1f948d983c523c504260868109035d50a61fe84c4a84f119c4b74a6d896212cc24e8a6ca84b0fd422b5423896212cc4bc542187ea111aa0fc4b1096612ac530541d837a0c9c347941b85aa0d3aa0cc68f0c2a12949b842bb84d60aea9efc39303fd04de09b93dea82f4fbc13c54158e721d12993c1c5264d4cee30d933aa827070411c869924fe1d0c1a953d382b2186c25082fb27a605fa9c5c1b50d1602bc9c55271836a1b3c3749270a81f02bca075411817a503e0da9381281b48ac07145df826e177c0c987330559502606681eb0499480633492008da70fd422d40d982b20cec0da940902f2036406f86d328171b740a854098dca1b8436e86b901b605429f9d3f302c609baa03c05503bd4f862c993e0a7e749749f98270a80b05f40c48150a807045c0d9817ca80306e49c053ff8c2a18ea9fec2550b3d4fee12a8a2ea7f34f4c0be53f7896212f453853f58ace4be29f9c5bd09291dce3b98796a4c7098c93153f184c60be29f4c13727d14fbe081826ea7db050422e53eba5ce18e29f4c4cf0676177c13182ad27cf1cd43334b03817a) (q (ReplayFast.packedGroup 6 0xac40fa4d5b8c46193a6aac52b280d3546294854099e70ac41394ced8be250b266ec0390066385a66bc51f00820762663c4832589321e020943c98ff1dfc3768c8718fd317e1db8c5e997f06dc9dd4c7f98fe0a7c6b14c8785120a1c6574c6b8dda30ce1408d508eff1bb43bf8cc30ce20d1433f8341182f180c174477f982e32fa35dc6bb0eb11bb66438d55186651d466e8ccb06860d141a3826f27de09c4079802318d616ac27f821b196e331c1118ced0a961dfc1b1802d039a1bb42958ce88eff10843bf83f308f60edc9368cd6998f33cc635829d198d356691781dc9aab321c6aa851b199535566798c87990e147c28e8d9e9a9b005c01180b69a870dd498783f09a83107c1ba4c879932321c652829f1bfd349e011826e99330d0c1a293ee990f0d0c1a293ef190e51d46938c99082601041ba87591a7b1bfc3c74d3989fe09c2693cc87008200b4295947506860d141a3829f04de09c407980230b5613fc10d8c651a4e378c210878f06c600b40e686f50ef21bcc1f9854b0a9a11ec702947f1ba5321e1a1834527de367c14f8c8697cb2f9401a802f18852f96601803b17c934d6294853e9a47095412b89969a3b0d0c1a38c92985f022c0468d19185e361268ac2230ca1338e02093b303b1327e01a8375250e01d2649c22d044a155410d4c8d8ec21bb2389c54d0e264a82638c5f52551139e3618c52805b00b42738c710a2614446654c719b26147c67444e7805a139c6384c7989ee15d238ac25527fa1c543ee4c5984ae095457a47ab8aa649da273c7ab09cd314e02b80769853037c03a47ab98121eac5f8cc531b3d1eae604834506821eac65f8c17198630a45f8803519e616bc1428cc718b218c43258ce308620dd43aa87a728de174a62cc34306820cd2611c44f0709305e13f8cf28f57305c611828104f61eaa614c1f928c51eae020948706860d046de8dff1af635dc294946703f230a402b87ab06ea0cd432584251be5308e6048d62982f01046049487051235546af81d90dfa1bdc3ab86b106ea172ca3544e789ce30246298c1719d230761448d5e982f3024a438c1719a233b465f85af183a308c5f84c179812521c14480411aaa305c6b04c5399960a246a84c238a5207441b183b719ae30bc65b854b18a61bb260ec6830ce219fc1a3834128c607e42d48cbb198618142cd85f9164a2e64042825112b9139e2738dff290e36f46cf8c09197e35840208c1783b214a437b86b10a7e166c6954c0986860d141a38bfd84e209bc27c801f03ed139e2738d9317fa302460e4c118132086a604d4871b66015c67480411bf20d141a38d4303b21bd437e86ad0d8601d406a80df076e31646e4809b181207dc00980b6981313dc292927707960e0a5fecdf9078a0edc62c8dc90de3010c04d925089cf139c67986f11806518c0fc827b1ad11bc63788c2328c607e413d8d7497ef17fca3546f1876e2ff461786f10a962fdca3181f904f6345a378c3b717fa1bc42d585b318212ff60208c0917f930460208345068e323460881d90dfa1d5c1ba83c1078a103c60b8c7917c932360208c09068a0d1c02f81f709ee076437b86b10a7e166c69e83c1078a3504a3b8c3a8de301041b18c0903a21bc437f81d89813521c1a283470a4a14a40fb805f1811139ea4384e698f3120c04d840b0762007c63ac4f703ed314e01a852900ae1d843618757070a01dc2328374808f14a402b8033008d30be1a183471803157c051821a97fb076437b8d390d622fae2cd853e89cf367c6de8cf30082139a3d5c34506821d643a986c50d6201dc2a082d90bea0ba46bb44e78a52015c023c1d90dea1bf437b86ad0d861ac41c2807708d61502016cc71290e0d0c1a28347005a13bc28584f109e614840fb8051003a007c02f821b04ee2fac1bb80471b7a37fc6b18cf31c0a349c1b2852903a200cc2a581d90dea1ab437983850b66113495a8de2808f0d0c1a28277068e086c0238d55197e357c68a8d6106ca14a40e580330a96076437a86ad0de60e142d68d5a808f0d0c1a282770ce219fc0e885af0c062ff427385f706860d1c10d8529008e150465b87ab0f512ff61448ce88f5714a41b286ad0de61eac2a6854b07960ebc6e74beb9852308c6048c1d17e22fdc5fe854b06ca14a42fb81cb0b5e25469e685408d831e3c35ad3910a7d151e2a586f2808f0d141a080332566053c144804689cf33446aa82891b79011e1748d4c805b31c40168397008e103c27386c10a8e2fac60e86b51851208e2398bc48d6b14a428785f70a821ea43bc828b17fa51d4608844f01f216b41f8454786ca00b4273840f0cf2068c02b94650d6a32946178caf0a52143c2fb85410f521ab43d583850796113c64c9475087231fc64f81d10b5e1adc37984970a8e49da35ac34506821ad41748345068226ac6b846b58062052405686b528ea358c1438cf2903b0e141f8881b8d661d7a408c9fd093a280a360cc71290e32346de829f19a1139e0168397290e4c2c21e881109ce36f4a438cd106860d1414493ef1aa91ade28785410f5e1e9c2e984b1094a2f5a273c671034619e424a867f0c06521c0d4845d0d6e37a46ed844f0d8219c433f8603068a0d0427346b780ae19c433f8603290e06a422e8345068214a440d8de3089e0e1435687a909ce0d1c1a08543162a2e2c12986b69037) (ReplayFast.packedGroup 6 0x311a40ec0eb25b51b5615882708d6f00146188c7b195a067435b8c8b18de010465892f709a651fc64b85130daa0dd41da840f194636cc14d8c848dab134ca3f8c9706ce144c0e586d518ed1ade0028c3118f632b465892f709a651fc64b819d0daa19bc33e93c3081e180c1c885f719221adc40e8ca298ef1d44379854d044231da63dc0051862134c26b939318de072c9e28cb125ee067436a851306ce13b43588c7a8767134c26b809b07654f162a4854b192e36dc63b4c7b8daa2fac63d5393a502325a97bc4d509a616b42d78c9d2856320a6bac5f70ba51f2e3e58d749c07501ca498c468a8f073c286854697b709cc18a4565893a2f6a29ec5650a7937f69e292a89bbf18d42e94dd78b962f026e2c5f70d6d370626a84d70a5614a46854d83804604826a0c0551e31205615187290e75001600293ef000a36dc0538228800b067400288151b06144c01c8d411bda523c37e8757081e10fc1ba8d89077e36726a0cddf007206742898ded0dfa1d5c6e08407077237146a08dd69bbf067420794930072144c6ef83750eb21bfc6f64df1820604826f6c0390f1d377e01c8513102e368c2fb939303b1370620394931b1a0674337867d0c06368c2fb84151047208c4f54d839b0637046784dc78c9613126e0c005102a365c1dc8cda9b2f524c6674d83877e336a610cc210ea53446295805503b9343626a84d700ae0154685cdbb25e63432203c43b080d31ce2a686f298bb14ac2948bb1996a4bcc66a4815800a325c5d88815033a19bc33e8cb1291e180c2fb881d887220742278c9c976332445d8839119152ec61dc8c96902b0ee46454005800a317236ac4d509ae14ac2948c7325e63242002c005102a0ef40ce8dd7176217dc36a4bb18cde19f430146d5a922371426a84d307221b546d3481789aa135c29585291a064bcc6c14815800a0674337867d0c0620546c48da30bee1354269881708fa36341b892891aa60a24667481789aa134c40b8bc697474bcc1cc4815878600121f4c4d509ae34449798dc0811b1354269946e800b06746e38df7011a365c0028bb1033a37dc287866f0cfa52446ec86030bee35141b384d509a6135c40e844f1b624bcc1c98d0b1836073402a85410f521ec435586c307d2205403b481d89aa134c26b8bc7073a2e8a002c40f1a8a0004002803b005e364460d9491072637646d885ad089e20726cbcdc71b2e2ec46e6c04d25ed365e1df8df09a8b135426b852b0a5232a668592f31b61317665183bd192d3086358853c97630ee46c849ef820609d21bfc6ad0ef20fc41f784e3073a0dfa411c82309aa2ed42348bba904713542d0c4731761067626988231b2e16846e683b51bda130c0ce89ef1842525c4118d9713de308401a840f0b4237341dc8c5d076a37b4701851b033a134c21d8ddf098a16b431883750eaa1e9c2e9846b08e635124f7c8231b2e16846e683b918ba0ed46f6948b1bfa134c26b80eb13de0f92411c4d309ae32a462e92811b9a208c6fe83bb1bda523ca4c83971841208e26b84d3195231749408dcd27860e5c6108823293237b2654c19d293637341df83bd1bfa37b4a498ca9072e0524610549ba91a4fbc6fe83c7072e37b4a4c8c2090470674411814908fa32a4a488ddea933067421f9497829232a2411c19d0cde135433e84d30c06208c40a8bc690471354269846b104552560309292a92714849855491887a101a98bc4d509a6135c1d683ab00464a1e27f840c9b6f134c26b80a30abe0eca0ced317033a4a1c6fe94912916365c21c8ddf089e0e446db5491a62e523e26984c2a91b134c26b83ad07560054278837aa91716841db8dcca50f4fbc6e6819d0cde19f426b8603250e0e744ed846713bd4a1e26989f9033a19bc33e8603250d4db69b68636a62f37b498b84d30c09522626a84d328554c5e98b8ded0cee19bc326822327de31741de8dcca62f19dc3378650a50f119c4fe4d73940a17245014605a50e18144fc84b513fd181625084a9140906760ce8d730cde135433e8e030c0a17ec4fa4d4589aa134c5e284d7291a2e820d6c1ad09b527be2b884c48b43134c26b928127de31741e28dfc835b4c5c2d0419d89aa261c340866f033a16a426b84d513b2134c4f793ef291506766a284d513e21a040d6866f033a27cc34b948f18ba522461081f9049a267412989cd06be0cb418b8333137a25bc37189f6a91f135c26a89d909a627bca46d28129170e746e65489814e06b426a819d00de03c406f88daa87b00bc06f8c3d987a01eaa03cc5d0a2250f4a44940706ea1d6437f81d9186d52262078413080e3152a40c4d509a616ac2d68c5528df0414206543d986231a414f8c36a85b0ac4172440789aa134c0828406a8570dc49444c39989a4bcc61c5407808230da9f7c4d309ae4f362a983aa9b67134c6d953bb8c5a05a418953a386520c8c4db53718d1e18549b8538fa71e4e8a9d9cea71ed60ee47b352c583a607f2943c971285625ca702c6a30c1537e628885ff0a8137ce158826b04e5378e19b816e9bb701640ee4dd38f4a372639c82f89b87370c144828b1c45370e714829f1c7936f617e82b104dd36ce32584c09b5317dc23a4d9f8c4212426c9c6f503b135ee27c81f49aef154c1d74d758ba6159c29e4d7189ee07ca6b4c55f076113a627485689ac314a402b83829abf)))) (q (q (ReplayFast.packedGroup 6 0x533608594cc928b1c744a254fd836e0ca43eb54fb8f161d12a7cd153050e3f42a7bc15b27aa4ffa6e1cdc31c720a1c73954f3a9e638d2a78c7d3030306040c281828fa7172434586e50dd21f4c3f092ab0c7a197ca7854f5807a076296ec5c928024b7430054f3850e39baa02c1b5096a500493d87950f26037c36e861f28093bae1448eeaa4f712d4a00927b030553c62cd8600a9df1a3437154eda5e64a1412354eb97ba281c5e8c46917a153a6a7482d9059e2342a74c929059a238aa73d4e705b20b3c4d854e796960b3450354e585163cb2826d04d1e720a2c80854e3a5220b1a820d0411d920ee482954e1931a2aec2378acea9bf0fe401554dda99e281c5df846f17b9536e4ea8b9508de2e0aa6cc1690629535e2398ad4a95352a48299041076a416aa6ac06b03e5534e2cd8f408e4f1c9c39754bb819252ea380c52b1a221c0429f54d19b86393aa67d4cf140211b44f454cf88e611c45dc4dd78b92375aa66c2ff04e94fa630b93e8a99711cc49c54c99f6236b47e954c78cda19ec30554c5872a1172a61c05f00ba0b1aa60d2f503e9151e2a387a89e573f7c7958fd985163f62918c6c30e21077691881dca97f0edc7234c178cda19ec60b4e438062390aa5ec74d069d52ee04c8246a54f0f4c92092a6a9731c2c3ea54b7834e03c2a5ac75b00e952ce0e39272a963164c1f254af82121032a56c66d0cf6180aa55c3d3248152a6a54903d077640eaa54c3b70782413aa53c0c5048d5296a5282d705aa281aa52cb9905b2274aa51c2410b293bf677e83b71df55286a50903b077e3b02a50c3c5076e3b0a780c3b91e01527e0ca81a101e152768e691e907723ca2953c595254e0eba642c03500aa34446428074a9370f4c93b5499a4ba116aa4bc2550a7d525627984ef0562357c00f82768e270d9c38953d1a8ba4f42a2acf2128a9177e26785dea7cb03349f253af83ae4eba961c255258514162f4850497d714345f551e3893e478a38ac57f0e290aee03382baa88b06e4a2253438d324d0a9a7c1c1269d4f6e25d93da8dc70c843715223a8c6488aa47c42b278933e69708cf8992f070c64b4c5d89423172a09c03903b137e62958df8a737095ca095365817e4e6a0afc15f26c94d4e0e19352a9171a9c9394db3827a36caa40c0330f1d33760208cdca8b717a4a2d544d864651329c4c1b727111f560e787d48e9f1a6c3a7547f817a07043eb932b01c151be00c801b25bd501e04593ed8a9608229ecc42d06e94f1628d8374a727120c1d845058a0e1414913802b071a11729b4c5f127d94bde2ec82aca51308349dd52178132025491f519f89b61dcc1e74e038d2e159ca1d94009bbf008c00b80ed016d371614982971c9d370633d86750b824b7a032c065035d36ce0f382c49b5b10c421b8fca9adf14ac0ee4d459a8a0a241438fba9a8b3dec14f91429a87350c8aa829f1f01350e14482871fa534f62dc82749a17135c06381ae904f074c1b685390c39209641288270a1134260db81c1037a232a45cc8b908d22302683c1c5037a280a682cd0507820edc8cf4d05a3260eec8c74d0392ee046452f4d019a02047408b89ca9a0325a408c8a4899ff06ec0df895899f72c8405d895899f3485c501921708ca2f3265ac263054532b6199929c8b17162c2844c9784aa02eca06930886731a6c19c4c91817a15f41e74c8b8cda19d43264c7b8d3a180a639c4d327b131760ad8bf4987306e40be4bf5837205fa1cfc6ad0de60e7c6b04bb1853e0a2c66048238082350a40ec44f28d10fa61f48cc10532353a1f4c287050633221d9c20d28950d8e3b086fc80c3018426a84d7176101861f4836300c22fd4272881d07660a2414f8c7b19592076019851317d6149669e87b28767135426b8d0a86c7135426b8d3725e633ea030c52509fa13ec27b84e50cde135433e84d707d2143c62e881d25e60e4c03086031a0617dc21588230766044c1b18cb5051232b21d9c3e909aa134c35b844725120a2c656436386c6001435b8c39196a011408183b3039601040158d0706ea02643a88c7319f1317626a84d30b5a16bc64b92891959207666a8d0507d2149427c8c5d103a1ada62eccd5053e0fa240ec289052a32b4648881785624872292d49519aa14946568c8b19220a541f447df808602649284525a92a1494648827b19a91496a4a8cd5050e34140fc80050d6e207461c44e58a5614a462e84e5102e32b2272c5250a5614a42728bf50fbe322ea4a8d00902f0a241f447df992234241f444e58a5214ac27283e9053e3172272c5290a56322c1f48c5d0066370435b8cff09ba138c27285f71ade1f7c40b81d90df61e9c6ef8d45087e523a6b7c4dd26d132b626a84d71959342614a8c5c9a0334140fc805f1abd33fe294852b07d214a42958415084e10bc64b8d45080e1ada656cd5725e633fa64bc4d509ae34249798dac97eb135426b8c0b25e62fd2648c4d509ae35bc9798d00991731ec0ce852b0a5231741f48c8b051233fa645c19d09aa135c97985290512355a61cc4d509ae30e263dc005033a135426b8c7b0a5614a461c924f0d6d31ee35b8103000a31ec3068c68990b48bc35e4c7b8d6e040ca44860d0d6e00140ce866f0cfa134c62a8c7b2902106c3018dc498bb135426b8c5c98f71adc0028e0318ad31de3628762978f113c5e34c31a80e) (ReplayFast.packedGroup 6 0x2c44590960f88d22c52588c47308d62c42b06cd4d28fa02dc0a195b6ac17041422056098032009405b547d802651f2b03cbdd17c612d453a560592b2258425a88f4aac7254c5ea8255162d551633a867b2a8935ce4b989af13b635cc50289c10bb213443449562ab3b098cab04b43946a2d24ace8b428553045c30b82a8aa1b1a0c34081072a1913ee04284faab3b06ccace5603a2c2166c8af56018d320d3aafac2c303f20b1a2b2c5652b1957c633d82c32b5a07f2aefc8c51146094c44055c5a4920ba2aafc695069d13ee27d85a52abd56e65258b5106462e5aac6d3f717c115969fb8564aabf13ec2a783e12b8a1652a75c25316111c86a7595cd2b1a280227dc3e307c21e2c33680d509f62f441a49297038e557c656832d04e207fc97995ad0026014400f80c3024203c405395f504be56e438d87210d5a1b0c6a18d451b8651b42358078aac712f4ab155cd88e611ac5e555b997ba281cadc8dc2937b119c4fb89bd0dc625baadcc14d2b5711a4532927b17a513ee1f095c309f61e2c34186750d0219b433d81ff03a64af42848559045202d40599435244e57c25e8d5cd17a256e4ac695d897a35734ad58bd12bbd5736ae695b92bb2119c4e68253133956e6239846b2b715736ad595df08d25732affc531071d57f61dc8fb2abf7094c59155f9a45e3552afbc56723c50ff61fe8498abeb350c6e1859b24a6548e831901b9e820a2c80d4d03aa46340aaf9c2891f050ff624b83fd099157c603581d30a620db434186810cf60f842ca92f30ab2116c11480e701da04249ac55ef8462376aaf6c52917d557ae02b8f1894d312cc24e8a68abd307140dc81bf12d1579e2ac821aab83570452555e5804609d2a5bc197296d01b6061813d00d9577eaef8a06ab8713bcae155e3ab5a07faaf0c2832245446e8b18f870516446aaefc9d504a626924dac9b5138e498c4ff5523aa4604744f555dd8b9617244f655db8cea19b432755d99402274412989a0abaf2e5c52589d12b3a2e32a1ad55d2869291e18c8325064e291aaeac31916e20cac52055d3822e5582ae8c9d10366292aae7c1d50451573658a8253171556e6adc8b109e0f3c1c2988398ab970c94ac195c9a76e060aae3c311043556161989584ab8b14cc0ff55c1ab8229baae1c4f10b2957061298a2a96d7056c0ac8b6aab7f06dc1929583276e05e2280c1b7064a4ee4ac144fb89f61402adec325064e28c2ad6c6830cea1a0433695acab77155c1d755ab97ba2e541298b20aae356acab855b99796094c5c355b78d061a04adac097012a06baad9c013002a034aad8c10b05fe09baad7c263026d56b695e81f6ab5714cc10049e388ce278a412c467104956a608e8972ab4f155c93b55a583b608f2ad1c105024156869eb8446a9bf0dc4a6f559f88e6292aac9c4732b25567608b957cab3707540eb889d29b2223aaccc6750cda0cbc3275597a43e5162abec6150952056cabe53e7825e4f9aacac4731611564e2388b7e80bb01740a15591850e454aac7c46b1581563623389f2ab1749dc24c5589896647eaac3c2c903f5561625f816aab0706dc192834eab030ffc2e046b982b61ae2154c12f196a098c15487248f1713e427f85948c3713440af861b0f1555fe24c9241062955f60be86eb8dd64aaaabdc17d02f20ef49cc5579897a4bb2ab6d56d058d55de18f80d8aaeb0fdc22d5573832a0d7aab8c1f7040155be0cf812a8a0314042ca470f82b20c7c387556d833e0c52ab5c15b2a824ffaab4c0850401559e0e981d7058155969489248aac7517c30b83230fb618e23c5c78b0f495586a26832302b24fe2929c03324a65202aafc2dd2965163e1c395508b17163c2c54f01a3423c048cb555d86e20db422b555ba5ee0984188555982820b1c92493d783ae0dc42df85088f9b0b749eb81e10f99555e1c78398aaab07540e994a6aaa73cdc79d83b71e8155461fb8456aa9f1424aa6c3f72491552e00981f6aa93034c0d75513838a0c94a8955478b96172455f552188ba548422b55458932067c22f55438232285aaa0c6eb02f954fe1cd8498aa7b1cc4156553b8d3606f42589269283954e656f826315d949ee08b927a85531cb439b82a904620bdaa9bc1bb022e02bc93d553582820b1a93dc32b24f554ce23988cca8771a4c2e484b528020caca1d5531822e046452e552f88d6240a9f3d3e725ed54b603781fea5cb4b9426d552b83c207f2a6bd4d7159d54a60df81bb120d53462398bb8a09b1a4c56a4a5f94e211bc52f4d439a864134a939060958b11a45624c7780ae51b463b80749b87370ca68552785160a7c80c55259c960a247375523822e340aa8cd5191559548609d840aaa3f1db41e7951d86fa4da2a8dc19f058d1afe09792f68d5f1afc3575519956211cc4c05517892e12440b192b4aa2712cca8955158d36544e934874ea09b350c79f4d459a8a4132a88c1ff03c2543e1748202976711a45d954b5a96a34d261ec0331879543608581aea4eb49d43a2550ba48254269098ef71de20edc7794e9f83c20ba2319c6330f3d39de74f8e95077e3872709c3b71c2649dc73b550782d205842055505a9720762a81c0332902015c929550182820b126accd590de932ce65986f880071ed43dd870b0dfe000c0ec54b9a9721bd2915d22b01c1376e2978ddaa9ff479479283b92391)) (q (ReplayFast.packedGroup 6 0x1a5408b94cf2b7e054cac58141066d566610182b703fd562e34186812b6e5522ab8c4fb028e2562a89c2e92ae12666a0e8117097a57224abd17d22e20edc8c542af828e13ec33682af12ae2664199835f032e562cb0b867b2b32544cae655998cf60954a898b10ab1719b4199835f032e19ec589951388ba0e1c1f254cf85d22b829bed2cf255e165262ccc5926fa2e024afc1bd036623b24abc95709f6051cb0b4957828e13ec157895705b2029c0dd86750cf6257c53794cf17be573408b832b2afa2f543699425033e14c41c3927926ad257e12a8a2b1646045c4af54f1924e0944593537d84a22c2a4abc4fb028e255c1574c1183662e4608b959c92af029cb0b895711e2256c08b82d912bf12f44af4937926e24d24ccc4fb028e253a4afc32b29e124de4a4825312291c6e2a78574855f2e644ac41478cda2e440a386930cf61c6c5c889370b060abc2b88333044e566460842af97220b7415781c3126e161c2c281470d26029c27d847328fa508c0fb84db03fe1e5c037922913310abe3368b91028e1a4c33d82af0e370d6c939832d0666065c1018ae105864a441ca8ced08e626f2157cb9105ba0b241a489370b2e097c38d86ad0b0e051c34984fb0aee19ec23988d7119e232c46880bf03721764233895f0966136c8cf879506fa495c398845d025a0aba5c8c14708ce11cc27d81c9126e161c5c8951303861a4c053820315c201bc02180b7133256dc91481410f2e4df44b7552d95fe0c845735513828e119c23982c91722070c49b85870d2615dc174949912d2265c4e489cd096602eca8e919ea9330944a898964a8af19d496849998386038423980bd017626625c8cb91126e161c0a3869309f615dc239846711aa235c46788db038a02fca2b837d233e12cc4655457a6d22b825c8c2c9028e1a4c27d847311aa544c465495f88e6236a49fc95f127d24de0a380a709f619b433d893717220d6c9398317065a0ccc0cb8ae105864a44b1a962c972324dca2b82dd2932051c34984fb08ce54b44d180bb12ea070c053947d2b5a12cc5c8552d84aa4dde4ce866d12ca19ec25993772612269c3c883330eda0d7c0cb845d255e0df46488998a93311cc0a35457926e13ec0a38473119e2384589866d119606e434985770cf612cc26d87910eda4ddc472833306be065c22e92af06fa4d8446b53778ace50ea49bc14709f624da934c4b328ad480e2b9850895c3080c0fe805f2b592b6e56d825715c127f649e89612c0a071434d926928c1051e05384fb0cda051c4719619134a4ae42c389df02de282c2b8833306b60b74a3e86b9ab5a07fc3ef822682df19b44bb86750d1a0cac3719401138a1e443c9832d0eda187c1ad835f2732317416e819507364ddc4fe4147837e029c33681470d722f740b782c906b649cc1968197040607f402f92032b592f762b88b8882df05bc35c8147037e029c336867b17ba0b746d9835b24e60cb40cb9203abe24a4492495aa97bb161c58181bf014e13eca3e95ad110629e434693f7172354b49154883837e132c33a866d0cf6045c93d8b4d025e55dc5ba95ab065a0d7c0ca819729320c4235cc14702de029c35c866d06660d7c0cb867b08d21edc96792af0b2a153c5c447b78e42095458a46b9837e58c45f1927b14e9051e0b781bf0996029c27d858f0b0e2c0c4ae87b713560b5457e833f08de053c0a38469170603845c593c90d921ae45c847b789f6163c2c180a702de562c2b8949b0c62220c4ae8117240635343068f951f263e342a4850d0a8a1edc2b4488382de257427d858f11062f7405382c905d2562c2b8846908de58e45c18b8b26d255341c8852325bd58e634d9512ab1725740df927b2c6d25765278251145d05be05384fb11ea05bc4ae88f5037e19d4336927b12c215c4933495d89f6257434b88f502de045c053866d0cf611bc4a5958b06660d7c0cb84b3162647ec369815b12a9562e47a81bf24f625820b7c117014e13ec33a858f166624f42c185870d3656fc0a9815b08de25544a5816f07ea562a915d22b09b558de594825117394c4698880e0ac6b11cc349963312ea270c5048159096a185c3759444ac6709544b289950dc6269ab18c255145e49ec594562f84aa2b8ab16d249162558ae16c8d22ac53353430648e984a623a2b13c38726d158962358916ac47043c2054b33966624f416c88d496670b5416b88e295b72b6c599562184aa289a493cb9b04aa2bfa487c921121e249a56dc25515b5586e346919e8e0b0ccc3825613864e0c9447b48a584a20704aaf89650652269a441c8a504a2220a5eec8a304a22202403c80704a61fea570c25115c1243e129890e97332c8412a8bdc971319d4336926692bf247c129895e855317241544b139bc605bcb0b846711b52bde2c7894f126f11cc691491795ee24dc48b494f9626253a57bcaf704aa09445c44b139732095cb0d4af795ee095c589494fac26255a49bc93704a6253ab0fc9d104a22682b0ecb2104a22e5295cc9d504a226925cccb9304a22c7a2c7c58f24062e641288b24a407480c95c458f8b1e25724d8c9b104aa264ab0cca07134a09544714d23ac32348c46a8253119d586e12a8af8ac33274c47082511345585e4d08a0104aa237ab0ad61504a256f2b0ac32511e1584e48c82531271163e901893c8b1719ec2c7858aac23) (q (ReplayFast.packedGroup 6 0x19ec26c82c9059a0d6c9398b4d065a065c161929108d249245e944d994f21edc234846f09b22f4c5e180af11060b749e484c51de91ede53c8587175e06fc2bb80af0966220c8cf951d2b551ca623987288ee34a4467647298cca13ec47a891d12c258142c38943017e1a340df85770cf611bc4a58de32802467c3c8837d0eda50949b289548d9319942c384fb0cea1ca440a961f09f619942c386750e522054b0e87b70d9206ec16c8a4b022e11ac5c3832b2bae2ddc19b867b2b2650941fa93c90da601a4452812d2a261dc4037940a8d9306ec19b82512c2a1b24a0e8a2b16021d2c23881170eea2c24abe8b1707ea22962bb83cf079a0df41cd9544902b19d427d86650b0e1ca42bb88150d2626c457088a5139225a405e85c90dc650049c089b70f22273c3b68169079a0e6c49449fd80b2077a494c46726ae2732452c2d704a222944948964936315dc27d86650b0e19d43948473102b57a495c895d2c6e2c0c08b832b0d1a12d440a8b79233e50141be89ab08d24da45c548158656045c16a94048e532ccc40a893912b2237c4ad88f11a12584caaf85c908d6045c23887470e962534abe89470e521ba44a982a307ea0984abc892d02d255fa40acb332bd2205446a88cb11ca5184494c74b0f32500240ac47313f91ede5cb82511645199627d86750cda19ec3328b1305ba0d6c9398317065a0ccc0d88195032e0b0c13092912c5a1edcb0c96170d2658cc4ba89c30dc628223dbc7b7102a372412a847314dd20569fd8a748f6f1edc40a811708e62db45ef95612afa126c24a9562902b095416c811708e62c8c57685c9102a51323dbcb99022e1edc5b98cfb17c51ede12a869715e21b8c594472f88e624b2393c7372751199627d85770f6e0c5c589832d066624a4332872713620cf42ec82cf0e5e25d44e18a0904c6185c3448cfe8e5f1a44b1996168e4f1c9c397847316891cbe12a847315bd1c9e2bb833d05a61764393915b14ee290c34482630c2e1afc39787310e721e840c682f8a2b7198c2398b6c8cc7045c09782d30cc51c9e12a87271b9311cc515472784aa372423981170b920b4c5769539196a1c9c35f4dc9825e0b4c57981170cc7098c0ac95770d7e198c6b9cdc90e5d1996b0c86652c5e2d2a332c1bb0cca095453a8b7317c6045c1318cfbac0e5582332c12f059a2bc45178b2904c6045ca2695770e761994a9e49298aee53a44948cfb11c2234446588d311ca1a4419e85d904c6185c67fd44d0e761ce439887a503224bda67dc92919f611cc4924cfb925253a423982a992b624b447882a9123124a6b0c892911ea24c44b081b3022e098cb029560962713ec57b4adbab2e4de23dbc14709f619b411694cf06be065c3db8adb1626585c2a7867b19f609549be872099f7153c33d937d16212c4e56d8147045a533c336835f032e1edc349866d06be06c40a38225040a15dc2398b13134625d405d80af096648ac26d806f0f2207fc93f95a496270954233937695b7051c11694cf0cda0d7c0cb854f09f62b6a3dbc54f09f619ecb0c8b13173211a467f8cfb0f6d33fe5cc8469255e1eda589c54f15b719ec5898adb19f74b3c2ca4adba55e2c4a487cadb121d2cc618f832114a12b864d3825113ad26668ac9161076e456a364c25116211ae636c87b2866f02f405d8b00855f2cc41288ade830758744ac414783060cdc1578587028e029c27d866d0cf6237c4d089db12e606d405d84d10d720b741ad8203062e0cb4199806f138228140ac861701c24f3c36446b98306051c501866d066e0abc2c384fb0cea15dca3e86b92b5a35cc196835f032a0c4c04c81ff0dbf010c05b4183855e160c2c3927709f651f419b8147014e19d435c8cfb030623c45158a53037602ec67f806f0086038405b86c9012e1db49b28a6726ae1b6e2358a6283070cdc67d84fb055e3534306814705b2045c4cc818305ba3e4c2fb8f968307010c03785870b0649dc35c81170cea029c0c181b30b4a1ae42c1858724ee02dc04b809905b2029c33a8ae1044e0c5c19683552c1a56dc9ab812d168605442ec86db0dbe1cb491482ad2866038411a953893330cdc10182dd09f62662ac6c32b2af9515e0cb835e99ff562caf141838366256c08b86890b920cac25e957d08d6060c4a9894d0dd24d5c3f081690c72185c4964cfb89f60abc35c814714e233fc08b8cfa8d7351f4336857106660d6c16e86b899f713ec0a38a7119f625640538be12b1a0cac0c186e72452038403794572b170b74101545789f6051c67d80a712b256345388be10656060c373922901c201bc4ccd47d2bc50cde0a395c913a2572419b81472c3a533c4cc839526d211ac5c34999ab92051c15789991496045c19b961d05b2161c5bb80bd09a213eca6781c9037651f405395992b16054ca2b8317066205e45a886e72aee48a40a280e0ab930cdc0a3825113420cdc12881c1055e160c2c39277028e029c33a961d14561a5416b81172ae256fc24d84a702a6125c58b5571822e572a4ccc147133227444cc8147149626640a39571097a2e5aab8c147055e161c19b961d133206ec2c19277014e19d45cb832b022e575c0c1846b0dd22e1c3f09357255605a430b8b509333051c19b84fb014e07041289615134228ac4cc8b22866f13ec1578b330b0e051c053947d2ae224e446f88f10392) (ReplayFast.packedGroup 6 0x22944e849278d32167a452c46d1395220e5da846913d521363e3932e8b43168497089e313cd1f961b6836b07311edeaf481bd036e25ca3d2c10f088d1cf60ac873c8edf029c112473daa8218ea39cd40125364de239ac6d309890ff60b183fc8e5f1cbc18e832914891cbe53c831b16e91cae262844a8e53570c38d43fb87f6132226cc32709b2560a371c4b109b51b262ab83d3075519966b992f68c270cec2ec82cf04c6199c39a873f0c234bdc27dc18905f10cdea788257124d0aa625f864c8547070c30941479e0a46cc3f283c7078646da0a2d2e725550036332800d17ba003433284fb028a051c95c82a9036a0cdc1518159063e18444e886930c2702bc259931e8c230b5c12886952932268219bc675055f0cc496841479666237c465963911a9051633284fb0b0e19ec3088147028a0abcacf82511b910abe16c81bb0aee045c309847316a20cdc5bb8159063e198c26880af01b20abc0bc81310dc2547c5c34613822e0b64128869508e62bb40c1c159015e56fa0a2c1bb0306257458184cb022e02bc2598145059226ac16a8b5502b20c7c8fd8bf50cb24f3c3704145896602bc08b84cb037658e45aa8159063e55dc5fa814526211846332858709f62ccc4af8611028e184ca6581170d2a0c94ac184730e9624644a0892d0dd21dd40ac957a8c2711cc4784147801a19942b88147066208b2308c18311ea58e449e44d9897a49d2154c96904a22592151c9b704a226520b7c1d504490036332858709f619b4364800d02de280c46f897313b628144d08337036a134419f82a9065a0d6c16482a2855328144b9832b0cea19b42bb867b1382056430b82a9135e0b7493993cf032a065c3ed82c325564a4424d84950c090aa630b86890bb2098c3d2873928990a8e19f84d106561a2433a866d0aee0d6c1af82dd032a065c4d785d9054627c4154925d062227040ac861704c6374a154c67b08b50a8e4d786750aee0a8c18893e913810a8e4d786750aee098492e81370bbe1ccc0ad877513f254fc1e6416f828e1994364800d0552161c19b84d90c2219b433d816f14560cfc1518a3505ba0d6c939832d032e0b0c948846b2492298a151c66d05b2161c52984d10d1216142c185770cf61764238846b14b6298c151819706be0cb4520861704c64f9a151c84b109a55d436985090756299c262856f06ee12948d9416f828e1994364800d0552161c19b84d90c220b6433286c9001a0aa426c81470b0e0cdc308866d0aee19ec0b781170b920cac235861305ba0d6c939832d032e0b0c130929105461cac39287750e6e0f3ca26837d19da2d8a309c6650d92003415484d9028e161c19b861102de045c235832b09a219ec309832d0dc62d0c5a08b2b2aee04b422d83f508e22cea371c1bb022e0cacabe846b0cea19ec23886630dc62d6c5b18b69033e0fd424a88a509361dbc30f931a8c271994364800d055213640a38587066e18440b781170b9211ac195866d0cea19ec1af8195032e184c18886e316862d0436981251f4d1b8e0dd8117065655f423584710cc62d6c5b186d316d1184e2bb867b04c24974151872b0e4a1dd439683cf0d7e0df422f8b4082df06ec3368675022e0cac235957d17422e943098b3705ba0d6c939924d065a0654130929102de2d62309c1bb022e0cacabe8ba508d62e84336867b08e2198c5cf8b590da60cb4a2b4611837629c430881170cea19b433d82c9059a0d6c9398b47065a06540cb8b6f058609849489561093612a424a8bd68c23161c5d484d10cda0cac08b81bb0cf6184416e835b24e60cb40cb8b6f0586056430b957704c24a4417c81312ac21cf45e684a90eea22945eb46118b0e2ea42688117168e04bcabb8b6f065a169411644d98b0e2f845398bab05b2134426c811705b219d4336867b169204bcabb8b71065a0d7c0ca819706224974235845b179d13665d584d114e619b408b867b05ba0d6c939832d032e2dc41619577252204c49248bce8553003436486650b0e13ec33a895912b623c416c8117065606ccabe846b12a6253426c892505520cb40b493bb24824d5a26cc1b3022e19b433a82dd06b649cc926832d032a0984948872f02df558424d8494801b1b24332814709b21ca43db816f0d1a070c2c38597001a25ac4b280bd0b0e25ac2bb867b08ce11b44b7896d2846136c8cf879106fa1db4a12936512e1003634681c30cda19d42bb867b096a50043c8876d0b9250ec37193810ac6220c05e919f079a0e6c00682c9059e0d6c939832d032a065c4df89a905864a4424c400d86ca12d419594010f261ef495586130c22197ca1d868d08ce4b74294850d1a6a1ea435686f3001a0e12441c9b9102b0cb4116416f8cca161c27d8977134a277c964816e8f6f1ca40e186651416269c05d86930b0e27842bb867b08ce11b44fb89ed2846467c26d837d0f2250943b6936513fd1ca6332858709f6232c46788e311ca235c2e48693017e19b433a857728021b8c9c0879111a623743b6832d02d20f341ad831107360b749c244d988e61ca436486650b0e2c0c26c87b7145e161c52b868d037e15dc33d846914be29949fb84db233e1e441be876d284a4d9453547b7822e0cac25a868d037e19b433d86e3280250143c982c90c3e0d6c939846908de05f4196819716ca2d7c3698b6a89b3161c581866d028e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae601682311a31184e02281268c03180467341cd839a298a308c0df236518060ce86130c22364426b839707ca306c06a860124a5184e3098597033a18446c884e50a7e1ea43d986ad0dfe0764a408001007a306c6518393292236c46118dd88c231ae42cb86111836147c0ce84e50e4b1ad4a4046b98c22306c300851f0082135c92a83e48c23147c0208611033a13940ec86f70d6214fc2cb863789ae03ac1f246138a260672308cc57000a0a7c6fb460189aa135c02a80571951149e227946c89f71484a3944e1809602da26fc08b05430a8426f84dd03bb077410442a183b2061437a84e103231c2c104418d8a2652049c88d50830b35640ec4133859e098c2ec86170d12172430887250fa21f6c65a82a10c0218dc28681330e760be40c686130b32149c01e86c08267172430b868904c60b3c30887db0c6e158c31c85d90fa218042868725196a0a8401e84fb030a1f5c39882ab0d7e4bdc29581910266184c2bb85990d7227443968a008d7310a425a811f0d7214fa396c6a70b51061616782630309184639687370c2154760cb92729c43179422b4591868e16443424e0d9c2238841448e0ca9ab059ca6a54578086515aa8ac5e50d4a182a9ead3d50c71544e0e38358aa030664a4554f182d218b418854e585aa55c2a71c42f194d536e026837aa9ab058c0154ca1884e3282a67c42b084e10546c784831b15360e00a8d8287530fd46b9942508b219cc2f6819f244e14241d48498a6df4dbc1a754cba76e0d3a9afc16926bd18a631286290a1152d640d8380975702841d845c78b8e2eaaa47c04b291d502e14f8ccc9743134426784cb174136a6a02940b1b51513ea27945aa94710bc5f64ca1885e3282a4dc4d1099a024c2a683a4a9331a8c98d548f813602da6d4c4cf099636a2a3cc43b198d516e26684cf0b5a0fb2a2bc09b00554c3e98783eca89f1de43c1540b8f0a1d7a23bc14908ed501626884cf28f14fee3c2847682bb015c1c040918e160244105815d0d554fe6350835aa7ef007c0f3826ea7d300cc05b925581aa49529f3c6f529014f663b193cf8dfe52029d4c1c52a294e161a285e70d094d6e2b5935a9ad3028c6b45205a40a07da7bcd385053e0a247bc4ee79d8a0a24773538b8bda11729c2cf370516403a9bec5b904e14dde0ac93f926f14d867e68fb3076a3f02066c0cd03e94d068889101077e3b6a2dbc5bb0b6e1a1222fc5e90d0a16ec22f532b9aee490490fc0c9247d25164a2825a8e9f1a2430b9379243e18e217bc2cb04c61d3ca0a82f6847702fc11d531f8bc6178428452038ada480a072c1c101c94a6e2f8929aa637179430140e5a89e039298cc25706a54b9e35294b29fc71a743264ebb9d4a0a2c75d4c59a9ca3f8a201c5e508b901ee201849880f301ec0008078950f4b9c543890904a22aba49bcc59126d4bbe29a8684a5bb551c96e52e7a5ce095c12988f8a5cf29fc12a88fea5c3517401592f100be093296ecabd0b9e2b62968cab11216095c56a424f83a6093a963c1c116014ae60e08350884310848e54b7383820384995834e8ccb2dcc8759113086e3db20c3c55b075506160c381850cc913ee3a387430e621cdc27d82aca5575594926529b82824da49248bdd29c549d6053822aa46319a43398602a3e319cc63d51bf8cea19a42d4434d8d324d041a651b380ae166c28694b4a2c3283450f82531425456e2908574a063284c559832315313f16aea95b897371a5c3468b9a9f1f2f545ef84a914dd3d668768edd0772440a783ca8904a62ac2782c03127b10aee08382ba9ba709549c54b138ab22c4a4e7c51f139d37262f495748d7f0b4c35f4d738bd2554267fc58126c133ee01a948e990b1464a094c398be254025eec53929a92f5e2ab949a977704eca2d48b986da3d623f2c7e51e0d220e2fd85ff222d20c64418bba904b209445c8830904b2094414846b116920962398824935326a4215842d1ee52f4e075822c9787155c1d54bb795a22b04235898a8fd31fa4977842d08263f225b2cb6517712ed688990c305163db25d9c05f13712ebe0cf84949733129c2598bb696eb0284246816a884347bc2108fd295c32b8475f4b7396e63dcc2188f6696e710d421990f096d7031407845338a6607c25b2cb6513d22da623089f296cb11bc5d94b41825e04c45a0492992522e522cfc6972632167a4afc95f15592d7e4c6898104a625ea5a1cac5131e119c4c34ac588e62b123e3c7c706a52b0e4c6846915852cee2328ac092d725ac5574b138a66528a581c53107ae1652580c7c7265d249e0e281b914251f1e3e3892695c340bc1dc903094c701649634a5f83aa089a52bc2311909294e82a87d51fe527fe5408aa704a62aea4f1d23100e9146e28d906090c7203c431846910cd27867c48f97083e3e3a4edc51d2231273e28b851120bd26fe28985190a3e47224dcc53303e526de1db8ffe8847108c21b842122fd108e8b8842322d126c62d685af1cd526a6878842f1ecd25c6024896f88764bfa4b5ca9f0636287a4afcacf04a62a124a6c31b129925765568a1d06362a720d6c697035925564aa91cd082a46fa4aac413085647c24a9c5bf2c45250e01e8e2e8f6f1edc4a1494d82b232fa452d4db2b2622924a1d5e92ba125067e2841f1f5d24f60ad84a118710d4e34c835292532e1c23589d0914b) (ReplayFast.packedGroup 6 0x356408983911b0b350c36bc03702921b5c808901500ae113ca3680f90ec635fe36c86c5023e02bc03943cb9afe0f2c6ac83bf256a34c42268d849aff0f2c6ac83c71b32452495a844d1afd36666bf844f1af30e4489e44e7a56a11342738d311af2405a273c4e7202536461e58d59006e0efc1e38149082e0fcc95a844d1afe34c46c2d01307224514273c4e7227135fe80b8391229e35e689e84e7a7b251b21f9d0150722452c89d948109ce1bf21e5cd59077e0f1c27f84f306f600541f9842f082e0e448a383b10796453c241914a879713fc1d783b1079635e424191509af3405489d93d91ac10fce279837b002a13fc2d58d59077e0f1c6bc8391229e451489f9393075e0ec402b914b079611ec07c844f296a0fca6bccd59029213cc1bd801509fe16ac1df83c70dae405c80983b1072211ec8088d79272640526bcc0f907e6206c29346d78a1a00dca4086fd187a1b5c36180af00ee002c08f4d5982260e5c6e14d318906102a68cc28905360a7c7bb4d079a0e0a1c14c912a9a0f3e9c1408f8499cf078412647e3836a02bc961463d8656172431e4727897a1f8c65a85630dc21c9c1134cbf86364cc2168c2d104a61f1a65ac159064605fa598c4a929ed1dc63b8924c88ff06e42509299277a11fa51ec90d04ae2aca31cca47166228f22edc2311a210bd6318833485570ccc1af417d8c720bd431c85db02fa4a744ea9349138a031491f824d131e081415546398c72281c471825713aa4dec4bb89c52592056418f8a0309664c9217ac17d195a176c062824d0c72281c4c781e113660c5c91f820513aa1a649a489c5135625dc131958302b2505417a4c8b89aa4e7231cd38702fb176c5058a0302fa27544c78977096a0ca46839351275105f664589770f221cdc2ed817d11c6031491f820514164de49bd89c482fb282c501868d03864dec4e2861719161e443c987370c3e1ef44bb84b506460564a26817d051618e2645ca0312ee500450542778b7209da2edc5db140520ce20781250cc91c3e25c870e8bbb13cc2ba45db8bba282c2ed84b11065176e2ee8a0b0bb60c5c64589d5065a2714a7789769067176c2c48a070d2e15dc419859f09b6158c3cb879d24521d3465f8cb513a932fe2ee8a0b0bb64e244bb4cb58bba282c2ed859313be19b494b897711c6341c93a93b4906706e44bb45dd92ee06e42ed8589140e1a5c25984db0f3a1d342ee89d5064a4cba2eec589140e06e425985db0aee167c2b18b888bb7176c5058cbf19cd176e2c48a0712ee176c471825713aa4dec2ee45db8bb6263a2eed4ef1389176e2c48a070b26277c4bb8d07294e50043ce874d0f261ef430f879103721a5c2688577045e20cc0f089b30bb627149bd8cb513a9176e39b84b50c2e05649bc832328be516493794450bb617749324d07840a083439c89c499cf280c4bb8589140e1a5c0dc84db0f221e7439b874d19ce238c12b89d526f627140ac831f25924c92673c589140e19ec65689d5064a58044d5898f059207849ba82c1040a083413089c51997056417a4c8b9406162450385771a0e4c8c58085630b12281c2b38c8b141532fe25989769917126c64542ab9406076c0f082ab1365197e2c482f78d3e16a2155c2630632341c34d921905ee0d3c32f87470e620aaa65ac34913565182654c44b2726111a62bc1e105dd30ce347815b095232fa4f6c2ef0589120626d93bd090126ee1db9238826726144f3813313d61a9417189bb06b50be632f82f8937725b4199832d13da53bc4dd49e58176038a4d6c0af01c50626353835a8267261462b82dd135a062418b8333065a27b409989ba831317d44b689e70d2632a44dd937b03120cac4f686a1186623644cd80bb13ce25b40da80af0966325c26d89e90f2e15c49148cb501c5062665489bb13ce1a4c62b82dd135a0b244b68c3311b206d415184b30312054c0ad84db13ca1e5431687312ab532d600685a89953279c3498c3311b225b40ac8ca3863e0a8a62bcc6b13da30cc46c896d2bba0cac62b89bb26f60cb44cd835b21c61a9c12a89e898d70ccc9fc4c5792da53bc4f34c3392da071c61989eb195a27b462b8c6b06b2522c18b89e713d217247014c6b930a32b44f68c3313d625b416e89ad065604cc4dd832d18d64eac4f44c9f85164022635c9e713d625b46358791280131ae19689e709964dec4cd857f038e0d7c4d685d90d1618c419e879f0c2a2794264920098af12f44b64c4380aa144464f4c33a88e2612617c3210265278616f85e70c15108e21189e09853154c1d84c2394c6573a60dcf79226e0a1c7da4c038a3e144c8b64bf18a3a144c8e5451b8a22146a5f2c41308563c72531c50309ea15d2127c1d5049d1f6e92487a28fa34da45ee8c388e071a8c170860a8d734b7c2d442a185421bb45f842a18fb634641508d991a621ae4a0387110d86029c016870318062f9402a8c288e071f6c68c82a11b3234c435c94070e1a1c0c0168ddb0fa11f6e1508d9906860d1c6008d850fb60efc62147db814e08743768d791866332a150cccb05420d0c1a387db1a32155410d802318660d0c1a2826e8fb7332c18b8205044a029c63542a19a6200b46bc821f1a321ae41508c0300aa088c6218be509be332a150cd311af2087c01682231886332c6178039054201643e8c3951afd0a8668c802d0542)) (q (ReplayFast.packedGroup 6 0x465e33a8650855f188c1575101a42a3bd278dd11113764402682c6730ca1186ea4e8f1b23720efc786433b86761a4430d46af9a0a46848cb83b5234d01de35780768c3715f430d553da47a354249ec11712793d7e35094b29ea73cb47a982891ebd4bae19192ea8e7754f439d42ab8d420aaa8bfd0cb219e0edc86b4df79bee10ac209917e81cb1a3c072554185c607f29dbc22d04520cb410d51a38772468a969c32928064edca0e48afa6be1312456c6a506bd20862bf859e86e315fc129859e86d702bc0bd4029815e325a00dc01b25a6208445688ae8037103c014836b00360dc409187e8aa7f179c1605311830206d49885539854a077aa9ac6a5252d137e01c84deaa671a941ad47038bce1c0a4fec52f13f94b4e00d802902424b4a387c61f0e1d4cfe68c8d069e4704bc19e933f28053b9e7738f22aa5f1a9c97d551f8d420cbcab992b691673c8c74e80df222522b623984692a3e22cc2f288acaa3f11a4aae88ac8caf034432b54f78ace167aa50c6a705dd4106a509040a9af410c8b882931f6952d600b801502d5518648391af84ae2ab281bcfa5206e0a7c8d75459a8b20a6c6835459a8b23d0c1428f30a8b30a0c14e901ca88b191431f86848e6b1cd42644adb86462b6aa14c1c706c150561e88d76a80f16dc20553fb950a09445565325a64a2b3a9f3c3d92b654ef65088a23185e283a9dac1b909424b92783cf0715a9296624e84b3095629629ced3570989373e1e283b91b9d4e4625a81b925f12a965698a9d143a098c0d984bd2ba51dce53f877315494dd62ae8305043518be242862e9ef329fc67f8aa48ee71dcc67f45d39ef2174a42ac86910aa094c42e519f837e467a51eca3d15ad2a3e16a82cd151d4d4606294ad04994c96483825515092b0e5618acea5ef1a9430152c98d4a4c6a961c54f0aa21a128cfc0bf0b02467a945d5b52a9149e64bf8473153949d64bd8255119949be56c8ad308e626426bccd7906bd31e62778c7899c7147c6715265871649562f89558a473535c4c65219aa5e2332900cf210a12155491f513b88da44ea8a6d531023a25d25abc31f16ad452e31f844aa293191422551458a9e1554994513f93162b442388ab8a27726142398abca27331ec177512f848208a2896c40f02493e169f095bb1f0943062168fd0843308642c69328a13f23cc1288a2ca02b1b1c808c10f24913e169208248979711bc5e54f7f919a260412b898c9efb0fe47bdc13b0eb93c7669189cf88de253a4dfc9bf139e4a2a4f0c6a513c12b8e1668ae29cdf39bc7cc842b1f4d39be216842f233139ae9f092409cd3095c5534bb7943a2884239896296872d0c5db4e65951209544854e298bca17c41754d5b8d42356a6fbd169082a45c26eccfb5084e3eba6b7c42d08563f5229ac5350bca0e3a004c2310a9635bc00482089b631d741754613820a184a6ccc5f72115364626484c51b0b120c2234d7fa85213221fec3fd0989053627f814c86db0db41c5954e9af306641264d71818e03041d74d59a79a0292687c36d071604ec22d84010a11331ea998906990340a42fb902c98fb16240064c1b845a026411349cb8266272a3edc571044d1f2e5ee87a32626493497945878b0e57fa3ddc5e50c151e0634e91f10c9d1dee062824c8ebb179422d447f82b611fa36bc1b90942136a363c5f12a69184686382871ee5174e60d90428a7b0854275c62b06290536108924681630c841319263288604da045c4eb0f76022c1e2900f2176321437e86c70d861bd4385851901160f1429e8e65005e0efc89783c701be50f403a8149029a002402b80b1225a51ec899909f0b36152c68795610ad114f61e2808b072a44b489985290a7a1ecc37f8c85201d14f6286853f0b3642ea275c6ff01160f148998ded201d0fae02b83690d5a1aac1f5946c89cf1f6c9794073882e01ca244c3d324f10fce920822887970ec406e8d70826b00bc30840fd8ab612241d840dd9ad24c4c1d640d7a7f61d7a054c09f07aa0eb2045c3cb077e0e5c04591451cd2451c80980918bee0632045c397079602a41f98f811c52022c7be852727b23cc2045c3cb00ae00bc05483c71efe320463e836507ce120c6b48f311ea6072c045854b2a064f9c9ec86ab01ba035c048946d026a03f437743f3872e0f2c1be83bf078e013400791511cda453c28a800b229210f4082837b09e6139a007c43f0249002e227852906ca17dc20a85ad0ef6003c00583850ebe1ab43ae87a70f5213b429e85d2879702a41df83c707e614341cb83911cce3dec89e9139261610fc2799143202217dca4086fb0dee1e9c35885450ace48dc20a8cc7227502a605483cb07e70e4489f43cb878e0f2c05483f307ce103c1cb83910dae399a1f9c3f3087235e21f9c391227502a61e5840f006e0fcc21c84eb0f021f2c1cb80a91cd51f2e07c877b8b5a14a428a844f0bee0fc43bd87790d621f2a3c0d14b00e60e5c73744eb87960fcc21c840f229a01cc271c3971ce50fce1e39151078e0a7c80b40a98c224302039c14901f20da401b8057089e0fcc27584e3070a1d8c36c86c50022047c054807287e7052407c803700ae113c1f88d7f0f010f2e1df83c70796005c011837b09e20fcc6ac829f228e4e4c8a84d59a02e4e4c80943f39ab20e4401b81491b0a105c1f94d85822636121e5cd910796) (q (ReplayFast.packedGroup 6 0x1b1c27ac50709ea140c27e8824917b0a1c86248b7a7562102458c1d703a60a7c7ec48a38bca38123edc4f30fb5226e21391ba9117010c9284887862e5162442c32918650aa631082a891030584aae487b8b12339a28dc51f0a35058e0e0931880f7058c03d48498bc231ea41ec69b1735204e00d822f034a4bc2403c69313791fde0dc92e48cc70c7c33147db89f256823b7c1bd29c91c4e0d9927a8007146400145df839e1c4a19ec33d0bbd199e25c8b9886e34c4ca7642f9834a0be4128825511410be640381a485e7179463d4235804e0064090416f910205bc0eb81d5046a4b8c1798843063e223a179c16f03ae075411a92e305e60c6442042f3864a05be0ea823502de0bcc1b8883f11021f6c44381a505f2222a1b8c2f303ae075411a92e3166221041b88881111d0dc60eb81d5046a4b8c0d287f711260be6129886e85e707540d2884b2a8e089c17c87f70ac6227c9a188be82df05bc0eb81d5046a4b8c0d2881306e2227c448884b0fee22fc2bf82530d3232fc3a6876f03ae074c36388b5099e075411a92e31122069419f894d0936129c45d86210f3623042eb866705e6226a41ac34b0d2a0b24a9f88c086e3204c0eb81d30d8e08d41b88a5f0ac615c441e90811026075c0e986c7106a21bc0d2822f2bbe094c23388b6906b07140d2884f0afe094c580437190260694117885d0fee21541b847f78fee08d2409c1d703a61b1c43d886282df08d40b7929d2a8d0dc6437883882df20d442e823503aa089c2b8816f014e20d41b8884910260c6c41c4849906a0dc40d2822f03aa212c4af831b212120d61b88235034a075441a889f10960c6c11390910ae2094c45f483586e2551c11a81d502de089c0538571106a210c4508159037212cc94c87930c3e0c7c0bf48358ac6029c0d281d3038a204c18d884f0afe094c3e380eb2b0d204e11a81a509ea075400c909104a6213c9e984b3117a429c25f90a911620dec21590a486e3075c0ea823525c6210444881d703aa08d4971888f0372075c0ea823525c6069411385630ae2224c25983708953204c25a84a89027212424f884a895312a445d47458c1e185430b959a8e4f4c9c95c8804854f1d0c93f874b067e02ec0e087dd054e064a26cc68f25724e243f94235846a1c9c9628027003213644298325024220d408b881289b30b2419387451136075411381a503ae074c26c920d05123f9c1188fdc89b31a3c2b184d8902706940e981d51eca3d541188f488e8b0c9c44d868f059207541138563110a0b8441f881304c61f5c42087452a921ef442484a527fd22160d281d303aa41d44284813837a203211ac7271102075c0ea88a71026228c4479549061a221444e8153110e133425288811086069401381d30032207c09081b3022e3c8c7b282351e9142060eb81d32101228e44081d703a62cc444388a321030b84a9f48a39102229c0d281d303aa228c83ac5c921c6420411890a89663098c44dc1a503ae074c0ea909d217208c483a48139102229c19588428e4f1c9c440885c8e4f204c436885902de029c3478839036e1c9a432d40d09b5204e436888110262194193884290cb0cac409c8812a92217443288390d1e06dc409488583ae074c0ea830f061a19cca8d487f88e622fa43dc1d703a60b7416082bf0cd6065c1ae487785c654ca127c0a725a506960d281d303aa529c12748738966213a127c1a5049e0f940e981d5254521c60ac82a2907b207c234889a8a0312d4991424f81a2164c12741a5834a21cc0ea883d036e140443d88850d1e0ca41128813014e21dcaa4872710e121ee43f85010fed204e0ea8227044a158c0538b308a0321ec43f9129107a0694439869b102622149d5857110e2573c0ac80a72a3a1402409c63110254b4e2b195ce9027221441e81a5066a204caa48876a2534b4c41e4d198ae25824ae74d07a35240cc144912890ff20f468c8d07275621fc43853ab83ae075419892e290ff06944398325036e21fc34c951d069e1d2c37492ed25a712cc43d4d07834a21cc442883d06524eac3a587430dd21cdc40988772a9221c419a944d2ac6044c1458d0690270694439815b09524b4c4095563834a21cc19481b702b205e4053816eaa3b069443982d510254eae0d28873283a204a701c4b51c052e4605395ce90df12cc99141a590de221443a887f034a1a5c43d487586661fde0ea87da834b0694438883d02b221bc4428cad0fee4eac151887a90df20f440981b310ea21bc0d288712ac62e42440c1d505f2582411248759026075c0e986c710ea547416f846b110154760eb81d305820afc335951ca7570694438831f10790be60ea8cad2756298c11342ad85f20ab2ab1c4b510f5069641e81a51a33045c4094d0783ae341c81c41a583ae075419692e3061a06540d081a52ac6221468c883d06563e9aab1c3410032490a68cc83d0656075c01380191026048408b8d191e6955260b49548aac346e4304955f8bce0b92aaec2690629556e04d934caab314ac2898540aaa3147c2889004aa9f21a42b3886c936326c473985b31d3546ee215841523751046213842508224702aa4c1d703aa18b418a522b837212cc057922aaa8f58240b75545864e0c945304ed79dae439c1e291049cd32aec7348900a93b0b8c63553678d464bea8dcc6a30c0546863c693670fb9) (ReplayFast.packedGroup 6 0x318c002811308891fc63f88d9d078e311a3f8c3c10786318a399c7750e651fbe2f185e10cf63f9c2de47bf89620ce23c6c49d25311d169d18967063a25a23a1d01b053e57ca393c01525751c1e34784bd0da302bc3b746cb89624ea231dc63b133611cc586463b88da11bc4d245a1a27e44ec55e846f131d16065ee93688abb10f46e6452d991a04ec22c44fd8eaa1d4c3d386b1246d0be62bf855c85eb06940eb81d305ea0be41188fdb20fa0a24839423b878e43ba05fc0bf07be08ea26cc29f1ee912a6345856727f905b6a4086f50dee48bc3588d55054a05b217cc1d703aa426c7f28289214508ee17c823b10121fc4239880485f3074c0eb823b05f212a427e888c8953136411d81d703a612a429685810d8e0ba22c0c23b09e914b617a82d705b2207a26cc23b034a0954462887f10590be617c84a982de58241998c2285f30a9411d82f913560ba417a44519d723b341448ee0847708ec17c81d7004e006422890091fea0a2c4a6445188a20484308445185120a7c0908f60849f0e4485e423b82de0ccc127823a85eb075c153d0d91fee0a2485b424f85c64b1211dc7f5034a21a44368dd31071064e0e180e28237159c3e341158d8e0e3a05fc16f062e069405f857f022a064c12a80bb0476046c963934b078e4c8a11dc1c30176095434b87770eda1b443c887bf01c6136c1e393fc8237064c05f811b049e4c8408a81a50d2e08ec3e293fd07760efc64b4029896600a2127c24f02dd08ee0d2816f0476093e4558333113108ee0e180bb04aa1b3c07186970f32136c1de93208327046c0b7880b03260ccc3fd423587ea11620c9c7fd022a069405f857f02de0c5c1299323264e0714580874b0eea0eec9cc411b822a046c3f9819329de1fe208dc0bf022a069412a857f0386157208ac115017e165cb048c22822b05bc1998115108a069408d80bb017e095408a857f02de0c5c4218699258e4d2c95c874b0eea0efc990411b8fe60456402816f02360ccc0d280bf04aa075c08a8235039a045c40f4115834a02ec12a857f02de0c5c08a411b817e046c46141cd9ee63d841448f2e8237374c0d24115a58e093c9a540bf82de0c5c0d280bf02360454448884b2a920cb49d581b51176227c461861504a208ec25493730ac6136208ac16f039a0a9c08a832d10b2074caa0889708e6206208ac1c30996069405d816f062e0cfc3f78899111e1604aa493ab113a229c0ad84a128021a343a2811523c50a9e0b78317034a094443741cd82de0c5c0d28841116e55241968853108612a41289322822b586c9c0879109024ed42a4879f0b9a045208dc0bf0fe620140c987f8822b170c45883a30236045429681cc8327552440184a102b605bc18b832d27561fec405869b27524e0414b93b4817f213c0b78317034a0cfc17a82a70fe61ff440281b902b21c1c26880bf0ff64c9c991874b093612d425084af0eea064c40588030ffe4e6467f84510c420e6c99b8800854f0bd4427802500320a9c393834910ea16840b783170ac61d0c365861f0f7a1e3442986170d1a12c431d478d82de0c5c0ac92688e87070c0d280bb01c602bc406472785e205bc19a8d19109d0a9e17a884f02de0c5c0eb81d3109606d43c6889f054e230c2b884d911121d0c41a87268e8706940da80bb0e961b3c4d644d9834a02ec0b7831705960d2c3a586cf1722038a153c84f05ea22a4425878d113e05640d2858109a205bc18b84d904761a3c3a182a728bd1e3643a8cb511850bd642781a503ae074c17a8251101a1e34433889f2a8221d44608829118630bc23588890d8e22d2406c1d703a6210c41c88752a82214c428880d185e11ac41f86c7108d1e3617a884f02de0c5c0e981590f1a21d4a77886d2a82232434982a28f1b069417a8251109e34649aa88a685eb213c01280190fe6201438382f51062202a17ac2f105ea05ba383c87529de202a11dc16f062e069444f88a90d1e4d3c95c874b0e861b3c3ba927f0f1a33fc11d802f03a6075c44486c7116a219c4fe90810e0e2304361889388d6314a439c4b12645213e42788bf02de0c5c9238893118e4944450887326454946199816e912705bc18b84b5264622841968892a48f05bc17c8333065a231c449d4ef112532d605781b5034a02ec07186cb0c3e12f465a48318ae2168605b95ce80d3168467c883080cb01a40325227815e49c2912c4b12531403681c828b201947c6067802a8f3747c43cd521f87ea1b4c25f956ea41b056c98694fb29f912060ad81b90901480e0e192d8991b115c9b485e904e50e0e6468382a4030c1c19a51bb8c42193a2aec4b129ed15160268105087a049a2a1c55d0a1113762a284dd0a8502ae01880aa8a6314c4977401b80364802894c01b240542a600d93e2829b006c0a650a78036515a314c01b0c510ea600d83a88d73006c35c50a58036535284ec01b25c1424600d931ea0eb006c9b14fe780364d6a7ecc01b2759162e00d858a9b83006c6e04f2380364f42790c01b28a13aee00d945499cf006c7904cbf80364eba64fc01b26b11fb600d87ec9867006c96f4bc38036491a5cdc01b2529187600d861c9733006c9124b318036489a015c01b0055142600d8508855b1d1c3a187310e6e0ab206ed24101ba2f0c90f4a5f9d763b2a4dec5bb090a10324a6c1211e5d209664f8ff489fb)))) (q (q (ReplayFast.packedGroup 6 0x52479940659c7e052c7114005800a0192298c0050a6119f6002937c8cdf00149454607800a4b0a300c005280d16e6002944484ef001413b4591800a164222fc00508bd16de0028d3c8b670014ada45b1800a16da2a0c00524091396002938489af00142dc44d5800a22e2084c00502111206002939688f300149654461800a4af21f8c00524450fbe0028b9a8747001493043a1800a490a105c005247507460028684835f00140d741cf82b2185c9ea419d836e0c6ca6592ec823f00142db94ae81ef274423089cc81e703cc07b8ab908d22ada07bc46f167503ce4c2898708c2262a049d0910c0d023619493a88017143c00540758a5e1bca030c6f70d6234d2008c15b2769001607980050cde135433e819d0c0601849b58b42800b074404680051aba0e84049924f039d001607980f7000a004403a86010cde135433e819d0c06149c0348c2d180e0a7c21f8bee80230df41b98398800b03dc356875100220494002840f190d00463af87850d661d8c36c844f01ee072c1b280f300ea135426b820b196230b407c8417029200c408f805700220fc41f789f113b211e41d185b10d261202105c29f0d6d001604680750c02044c092843f1aa6493c0028c4681ef074403a860119ee082c670844f082a139466780f70ebe1acc1f880f9001e31ba07bc0f317e6074407b8ce089cb03cc5f981d119c233dc67d87510d5a03de293819c81e703dc2a086b703a2023403a8601008a04940908df1081e10fc0798d65198235746a985ad0a3a208a07bc1d1011a13940228df1072a03da2a0c11309cb07441cb866f0cfa180c26a84d3888e01a2203c41319c50fa601d837483a301d430083e7080e0e82046c08d050a0a0467b408d83a2044c130808c873f237c46d846711c5074613083e903a21ada1b4c01327b907460e8828906d201d430084d31b8d0da66a5866f0cfa180c0ce868109aa38242d4859b0e41074603a8601000a101c0e88ce1186e16cc0248cf7033a1fe41b48bf30242008c445436980ea18042038ce106d213942fb85410f521ec43798757073e33ec6cb8cf087d30fa4664467791a20b2c46a4637808a37c22edc44f07d6206ca3445ab845a08a410a833489db011409043e987d235f41408d64893f0ac4175447d893e286a1f5c44f24ad0fa6144829b1a9d0e8626984d5011a50ac0498c9c841716b42d7820b19c10e7e2a4854b19b636dc65c420ba91233020e7c00518a903de6ae844f1aad024e6f3829f19c102360468cb118de0a24641408d976235941438cf680eb082c04684d7039e0ef41da839f00ea30c41f2863701aa301c0ce8d330442346c0498cce80eb0e7c10581cf077a023403a819d09ae0f941c8839701aa302c6268d370442347c0498cd480eb082c0e78075072e0674337867d185a180c2fb80f7182a5244a4486b705162ffa07bc4d509a60e8203ac39f0416073c0ce808d0cde19f426b80f70d6e15743fc860307ca035403a84d509a633dc67085f7074311f45e3407580ae00cc03a8c770d8a113c3d98de70bee354207bc20b039e00c4089819d00ae0d9c24d866f09aa19f426981490c0601a440884450bee52240558d650d7a074407b86ad0d560e846b0439f8416073c1da83bb033a023424d86770cde1fcc6ce86370722309c6dd8d0d0c9a38243fd850f0bee37846a894910f621adc36180aa8417134c26b93ef0fe20eaa0e7c08d09ae073c3fa8d891ba20f0c62883e50c6e03546078d3b04160884690420b833a024c66d41cf833a023426b83e507220e5c6d38c0f01aa540c66d408d811a135c26986b90756165c0e78d89072e303c0ce84e509ae134c1d58cdb0a261c920e7c08d0d72067428884d709a60eac272859719b60104360409380661e3ca8186f50bb60182046c09307c60232049c6810cde16a2046c3b5077a0d9c2cb819d09ca073c27c8093072e311c66782210ff2368c0e58d1b0a7e15343d486f30b5a0a7c6c6808d0d6d024e276819d09ca082c6998bfb197a0e440e585130066088469b853f1a260e7c3d480931a960fac14f83e91a7d082e0ce86810cfa082c03081db0a760e441108c07199e346c28982310e01082e27c819d09ca0d9c3fc853f0f521c2c2d58bf3185a072c1108bf90a9a024c379820b053e16bc17886b713de2ffa2d5c19d09ca1fe429f87b10d861ea43568057033a149c05586b7011a379c0488ce089db06742728c3117d20e44626805718d2143c29f87a90f621ab43618527015631541f4d4910d6d073e0ce84e5017e0ef435c8597039e30c42908397072214245f48c4d0b5630dc1cfc3670396144c29f839f0f51073e0ce84e5017e0ed41b38597039e0e5c66782210396144c68d853f0a9a1ac427685ab1fcd073e0ce81cf00c2076c0ff84d50cfa46e45a141cf817e1ae41be83990a42142411085ab06fa06742b8822307d21fec0e743e9a92252241f486b6839f13941b387fd182a33840e7854d0a2650fca4046b989ee13fc2818fe70d711ffe56985c915a11fee26a84d30ff51ff626a84d31a3e34943fdc47d089e2f242588bc48bb748bc2ed47f98a1e144c67b46b98cde1ae23fac3c10776362235cc4f10a0613fc35c47f38fe6318c1de8dd08fe70f1c1dd8c508fe313dc26984d7262e4a041d687f1003a523494987f3078e31346348c550a2a002c0ce47f38936) (ReplayFast.packedGroup 6 0x8a417e822ca16f4da45a142db955a2b4416d898aa1470cac525509b94e60c945cb5081970a0cac5244843908613225e7c46b179d41d63db89d1172e292c5c68c2d1729150e2a181d09383559c83a47fb893210e43fd49af940627044d78a04a0fb084c18a50738ae216f2835cbbd14e612dc52d5039876e45da136c16f04da0c4a80dcb430b4250d422d838d29bd351e08581ae9877351c1e28c3aa02329b49d4500d94da34da5edc02302ca2f6a805c27104f13f9622e8b429f9339d41e28e7a9f5b0efc8bb4a4194820c9418f8b509483292c18c8a40977b12e425e8bbc9f1f2a445698ad1185e2a727b0c2e306693bf60de83271d6928d65398a35185e2902758ceb112e53ad6347936e9d6328149ed89e693f328144b989f90c0a4832752c6552376130a74bcb2315be2c846178aec9d0b2b4c1958a1c9c3f131421d86290b8109b610a826d0621386624584c49b4f369c7424e09a90a07fa6f3cb3108b5158661985609bc734ec9ce844a9bc315c46e9c69f1ba352b42d44dc79b8e38641db8e1e9b8f0f141dc8e969a1f009c6874437a5ae10dc97484189b77042464f49bd937a112a6dbca472061369e8d29033031a466a6d1d3750451251e4a381d08c23044c3084d9daa1a09ba329c69f0ca50fc60e986730bd60fc26cbd09118f5363605083ac9b13019c0f94d7d860216da6b2c62103a10d469b6835088c300b42304ced8d8e2f7467645818b021b1a4f6c5eb13d9286e0cf80a51731127624e84b3143534ce2588d329abb10243f44d57862605843fe830e9aa70d145cc802b035e042c1634d4f856606ba5d5d0a51755352eaaf86029a7f32d45564d3d958e26442348ad29a77112c421c447090e131223cc479108512ae25984ab142d34de56484a7143934ce25e8a1c88bf117c9c585089a4b00fc7524d218bda14ea5ddc13b1775347e6b98509128317b44a04d1b8b122eca68ccffb21e20a2485d4d13868606ba686c109088d33de77e83bf242133c64c082d7131d33862598338937b26f42234cdb8e8a25e266acff921c60a7c7b249af985e26ba667c03f1e5d276e28c89da999306ec4784cc18bd60b0a65ec5eb058d2b8e1668b469327264c16c8ae29327264c4d245618ac2142265ccb430b422eee1fc84588a0b14146878bba996b26042348aa887f70fec2624b1193422c445904cb1953a185c5694c9d8d261a245ef48c3823204744b24627862a189c4614c8d88523f3a645c09b07b9320e31d8b0918df26842388b2098d3013c7904c638b62111a4a5d01124990e8e1a181d10746252a62bc67f0352117262ac6270629314684886028e0707f402f8702860f0c1c24594b48e0707f4702867f0e05264e1678992989b280408b8a6e988f18b4a6c4c37a12246e2618c161035e041c18a4143803a050a616c1172b19309e31d8b08982b4bd40fb4b7b95fe275c8cf8b7a8337066c0d580f0981f0fbc1744c0baa6245344f44c07a5564bca5fcc3a102420da45fc4bff94da3e3a5fdca6d145612f45914bf98046034a5f9c06703dd2fbe42881fe97d319cc18082c6979311842a04bc7a4920e3a5e2c39126d22f4245ac64311692ec607680e7035d2e6e2f581d097230d1c124923f00c627625c3d02d20160a2c7994b7da7c20f9259dc69d09c92ade2348a18950708fc16349f1817a48aa4ecc46103e926b60dc81b5120d261e92e852c92cf10cc20c4437883210dc96b494d8aa2252e3138508928f322c2f6850881ef03dc4774941871614ea477cb7d16fe11a44e540f781ee11bc2328b8691930e641ef92f2918f06fc46a48c5a65219b4a5948c38c561422460c387073122fe2cd87249177037c03c48b99dee3bcc1dd8ef4916f18a4ac048b58c920742458d5fd1f8122ae7578eb5076e3ac2453c8a7086610d48b848a7a2d610dc8c2443188623e42450ca79095a29c244fc94b08e6251a214c42d085e10a48e345eb8bde17ac284439f9bc60e7a44ed0a5092d156e2ad81d0913353444f448978aaa1422448c1090b81050e0118142911f14d4301488d8c82191c0e84889813a034a43ac8750bfe17ec8d6487f8ce21a0c2d4486990d20d7a43ad1630bee457a436c0a11aed21a633483108b7b531c2de4859885a38b2429c1db005a135c15e86070a112146a428398909f076c01681af17321502327c69d0c9d212e3ab8f04908f4c4c1f2484598ae0ba2421c143035d21068b1829f1f0d1c9667d85f70e4a1d4a136c26d0a110fbe84883ee907f0f741f244fd8bee10ac27e8cfa907307e499c483585625212418c29720711c0e35192a50e0620b623081f6905302141014823820600aa308c6111049207e40f8119023a232a40fc8d9022e23ba40dd0ff21e641ac2ed90be90330a4c14b90089023429424a480d842a1582405c10702850c0e11483030459184614f86109013514c600480596621162401c78508e920061288a828ffb135c13947fb8c52125a3fcd291266650aa3fac29905363dca3f9c1d10c9a0d0c19a47f182ca058401547258d621372380d33f201a3cd2379c52100351b6617e929080cf019c03181ae8b7f043c2df8cf28d8b143c91646c1861206ba35cd4490272103220dc0450741106635c84191f9210c47d644198832106c7da46b992823f3a35bc623065e1942342c3af075a156c24a46818482579a032c065029e)) (q (ReplayFast.packedGroup 6 0x3b6c696841a9db70b94698c3410835218e1d3839500fa11ec02280ef01d20d149b4820b10c600aa23dc39708f60e9c11483e1179513d69c984ff1a6111ee27a847b074e03bc074805f010201f41f094ad246218246bb8edb1dbf0b9497b85e501e53b6e59d8a63271e31cc0154d139ed24b8487e4ca9888e112c6548483250d31ce1a28b9918e6131227ac47b074e03a4077808100fa111c3049467021200ac0eb81cc88f70e5c1ca84f5135201a49b4847a8217042c0838d1304e113d61cb84f51daf111c92e81cc9853121c20644f5868a0e9c07780e9088e042427a4abd9a3e17dc7ac44f5810201f41ca802b26d213d21d3c5df09da0e9a2abc55707612a561668a9488f70bac4418abc874f0e5c61483a708f602fc51985231dae1a949788c509daf0bac40cc819233d30a61d3847b06820e541cb85df18521a949744c299852261c0e643a7872a4da423d89e100d23b5c1ca9369072e177c02f83e5074e28ca76bc39526d211ec4f08397185301a48e0927b276508ee6148ed3047643aa614cc2907820f0c76f4c29a2220f1476d447ba60e11ea5e5d241146511ee23d8bcb0c1211ec1728c29039a08a42af82b11f0a259a1d3cca9088e13fc1d3840c985311ec1cb8a3394663b5a5e5c39705de33c49664b059a7a0c9c69f48ef9ff2338c86d447b80be0e5c1ca930d08f64c1c30482e51aee589c1648c290ac6361497288ef16ca34243e3857f17963e14582899b08d22c225e5c2b1039911ee614847b0aa60bbc67890cb1d9e43345e595510786434c9c98df721a243641ba844f0b5a4c3a986c3970bbe4c3427693b2a61b0e5c93dd27b053e347a93ac60919e1357693a898c886753242198d5ca5e3157c1144d658d4235926c2cd8508954bbeb138068a5d352b43fe81cc8ab70cb460045578aae156a972c66509064432971c40f19c5206640c8f2f052a3dca970c29f1ff94b7e14e9008a5b701ec01545258a4a55622d1c5a3200933c667892d985aa0b6455852d796760b92969d3a925970b2430452c78d3a15b462852c59a7e34f4a9d8b5e93b313944ec52c3841a0cd2883cfd92bca324a85fcfff217e0a2488352c1820a13b295fccad0ae91e9608187a4a57b0fec22352bba17609d22d1cf6f053e445a0e6c6110399117e2d1845ea573485477852479a6649ba6d6c041248d10cea648dad086647d2952c66126e54a562649421098916e62f585b8a527315c4a34b9b868a2e6a945d16d0bee45c293dceb91ff60ee47ff52439f0a490a938d52100d128ce519939f1dbd49a6a78951f098949964249128a07715cc6cb4a33876e40ea4b6ca33149225b452e82d11451498634887e2a0770efc7694bcb808240ea5b4c3950e4e50d45a1446588ca2da4500446588ca2f2a3bdc1d10ef64dd2928cf7f081e11bca3094e09a4b00ec6925247807200f475752439ad253c4600523b8d52497a91bd20d10a9427632b83e49d6b1c9c2ef909d150d2e4e5c98eb517bd28fe51f8a61063a292286ad23d28d5220e44190d50bee436253dc25514f548b65108ad115b21ce45504e659cca2b52908c40d088142a6673824ca07700ec75c4dd1a8123c8a6aed1cb086a470a4dec1ed192520562aa82248bbb13fc2ee45df802e4b02160c5af0bbd092e5ee853906e1017e1f187270496017c16086a70e5a4bec40a95e6917b103c6ae42c180be0f7c1259241072e0e5416083f18d463742160c2ef2a1242dc59a405f87c6092c05f85a70aaa15bc628805e8507403c79b8283205d021e7b788bd2009017e125821f20760f8c1ca83970b4e16943938d1d05820fc402f92bf010e13e400b827304f10b0610f81890ade15541f180bf26d217ac0e889bd22ee135c16049bd87c602fc2f590a900be26f404350a9a5b642a281dc24b07c61c9c10f8d1d0ade15542d285a7072e0e5405f82ef05d64e549b485eb032e074476194c3058e021c96d89bd802e26f2761c2b109ae45da68fd0f1220e0ee4770424b8452092c35183e3017e15ac2b78c50984314446104d1b8a262512610cc2106e91fae3f58d1b207a0ef47604d1b876a0ee476247eb9d8640ec1e1904e8497092c1ca82290b4a0fc65a183e3017e15ac2b78d1f0b41092e1f18397072a4b6ca318d1b00be021c00b82290ad6169c2b783f103a2484412581a70fd626f2911d0251d7a0ee481052118b4e07449b489bd937a01a2854c727008a0bbc4e046f3a41a1bca00dd20d00350b460de82d087e319ac1f84ebba8ba42a20a6c4f102991f6e27f87da993b483475d4bc3a41a2f0a35bc6911939189635086b680f7189403d520daaaa02fa902c483087213c41d8802309e6102a8f1c08300fe021405f802a88c3076c230480788e6201a8e0c55319510b462bf82d0a34309448d051bba4ca4da231ec6890c791d3e191874ea34b0c8c9bb4fd983ae3f628cfcf631fee0a7c86c519b80861c9c05b51778ade0f8c05f8fe7186614ea5ded41f177a296a8afc29905363e5a6ecc0d3035d09b60cb939482c305841364c8d884a3232214c4291bb145369dd942a8ac30f8c05f8560991b10ac646513fa1e23fec14f8f6692032a9c4808251150130b60d98c2ca1470564a01509ba1360c9c851513b85360a1480b4cc18586559c5cc42bf9982074c15f50ff8932125c21c84c892cf08a485d821a883b10744b391c0a177) (q (ReplayFast.packedGroup 6 0x463489285db23212d9e195831f16cd40e62239013a4ba1c027f9d13b20ba0a048a84f778ce619ec33f89468217042c1394f75a95a2e0e3fe8700967f0ee41e291e4965f25640578a7088432bf416c8996883f10848de8fc7083e3ec2167c62909310b2e16782d705962cfa167cb2f059e2e0a5b2c0550a562d92779cef3052e09fc7bb4ef39f4e09f4895448189023fcc7794f29a0ce27f48724ef7966a34b2779c4811e513bae54882cd13150d4634783509d9336dc3574c8b812a322a453c0a3248510c64538f8908623e5a50dc1a71435387e1c5894d128d27de70f89f713a1387e16c82d5172936368098d8d07860f148c14d8d9dee0f0477a480ba55a4eec6c646c190161b0267fc285053a3dd24fbc2d71405252e4a5909d078240e24a5d16f23060ed48bd48a3836a237a23ec1c30372232a1e5c4b508f909de30483cb07c602fc10083990b4e16945a185a10ad615bc2b8894118723f9c2f483f71b92343c1d18447088206a413b8e1e879708041e547d193ee28142338a0a87971f441cc88c917ba228c97d86a719e21f441cc8bdd0f46162497a88c912963c8c97d869f1d92228c00a83990f460af40a092f50b42103c9e483cb0e6a42e25b2d2b10a7d1f469f58e0516ca2d0c77587d096cb4fac7028b4318724fac70285a107320f8c5b296292a1251ec1144b65881e165c223925d16ca43342e94455888e11547794a15942a33fc5064ce1942e2a9c6708ab8a19b338c81687251c7d42e6a548ce322de42768b583bb22cd42060e4903b8b6602da809d16f22d60f1c7784fc59f8a2332400c8011551106e20d90caa01f39f414f8e2a9ff348644854ff3842a14227e2c98104a225ea70ccab104a22a2266dcc47098932ce2c48eba96ab072470c81ae93af32cc0ec49c79f8a1d14239872e8e8b1d1466d89d70636271a397c72f16a93e1600f8ede9ebf45e42fb917c9eb30ed48824f5399c645626a7d209173a353c8714ec99d922322794d38d0a113c1e29586b49de7111c22584530e693bae61c92452a022cd276fc01d02d6019a76dc035007e38aa764c399249a1e8a401c7550bee200a5e7cbcf17c10d4e0de83528fa32d0c3e8897c952b0f841c7497d952a263c167897c952b0b6454a4eb58d4613920f8c7d103de2f740f8813f27153a5e13f8ff49083210480f4d4f852a3fe25ced20921912dc6a29925d29e12da63fe925d020611125b3c9c716e211a45b34b5596d22d541918b9c991b551484044439ea6110c143829f21412d86a298334885332342144a3f96c228fc5c28323169d351e75982871dd12d8651f832906362d8220bcd4723de105c7e94d47882a10bc7e34d319dca0a247864d0d851244d2654cf291dd63b22333c66714b531ceab68c5985660bfc0d74c2985360a0489b4baba0860a1480748878ada40ea380c8870e012da63978a4e951f1aa430349cd939a119c4ea48ab889630a42234591900a01a2243c2e50c1110762228068804b10740758024886f338c7b34435a5be3cba20ed19b0049106e6718ff6824f00ac077c1071a8d02064a0861c80fb3d94871828b2171017e1058126804b00941a0808100be03a4077841a80bf4c1c0404025804a182420e80ef01d202040229467074100962d08025083a01f402f9237010201141ca843516862eec015859112be2d7c2398f06886b107407780e90102518c20d441d80be009491b8081008a3ad433d94ad16d102061cb8080883310dc20c843508390206455848701023b7c30448ab81020e549b480f28bbf18ec74b44878102168208fc11f13150e9e547897d05962602040c3a701021822221cc591fe5047e45589628103177c04080ef068203a468685df074e020407786a528524b241a080e908f252b42258447090e047a040c5df010201f402f8025246e03a407782e5074e179c63d8443072a4da45d592c512bd2eaea568f2288870d14011810918e6110a3ddd21522024ae41da8ef28b23083c97e43a79686177c1d385911ebe1eea393c2292482051a2c8c0250bbe0e9c1f0805f246e33c43938cf1072a35cc3dd91492252452c2f6859112be2d7c23991612c722ac23ddc44708960fd42624727aa1608a22efc02500be1c9c2ef8bab19521a943dd80f2995349447344bab8b42177e2ef87270c112d967c99029050e4482458c473115725fca7789908bbf1c9c2ef8b430896111c1fa8c6b0989177e012805f19e24b445a1840f0e4e177c1ca8d7326d209cc2e98ce319011f9e45588b1077e0f147d5446588ca2d92393c7e70e4e03ca3f3c3a7072a4da42f292f705c91c9e1d394ad28ce103c2ef87270fce278435287fd263632a42e98ce314be0ee402e47e78bbe1c9c012839500be2a1c17293690fcd218e11492c304591f9e654909c881b0ccc11643a785d60e5485b405d9e7641541459012804b0e9c01184ed10320e9c012802309d900960128341074e1c9c07783970182008c43182eb0d4a180c2f085e500ba11e43f380a1081a111c5d54863874e0e5c01283410e4e0e549b4942910c6134c07787e7285607325d5c4c3271d00961d382e5003a0e5c1a2872701de030401280151a6208ec9c781cd0aa62eac6a74d3185de0b942f38c7b068a210c0d788638566073223dc4ff07550e9e23d83a701de03a44318edb1eb234c493a4f59874e03a4077847b10c6) (ReplayFast.packedGroup 6 0x45f2187c44b088e210c26a425385622ff2008c0110446094c5ff81ff0cce0b941a28a59142a18e49dd84c508960c3a50ac1ff1cde23bc543916116be035408b8a56924f249c26d87910eda3de41928a1497ff004412981db005a1774111816f07324bd452c8bff1a9a33cc3804bff83b600b41f080ed01ce327c97981091ef6571252cc60d10ab58a407f81011761094e008856d0ae6088c0b7825303fe17066cb82ee84a70e642b68573044605bc97a8bff290e209c29c9485106a44a42f585c104a603b40738dba84a7088c0b7962910aa094a333d313294e0f92251ca590946199a5ffc56d0ae6088c0b788459b2e2112508c42d19c50c6618c8a1094af3d547cc8fa31c5a295c7a44bdfabf62f7a332c0df1d95106603382b71bb10c3e6468639061e106203ec665191a01f25fdd1290c3a17025daceb919c63b4a5c9c1e103fd2dee0fb82e103e52aae11286410ada15cc17782e903fe17ac0f482b1229522060ff82e110a1218663c95568c1f076c01645e383fe0b842a042538e560732010c8a529ba094c64140118042177463c860f044a00440928335246252b42f181ff05c22184a4f9349062a07dc00f8cf290c3072471e88508bc70b242f182490fdb33844ff895f08de2d7a2f1c2e51102013c15887ed062a178c91f949f0e55183e307877383fe0bba307c2ef044a004401082e903b600b43548125062e0b2415882b903c20cd462385e3001a0744307872b0ac60e641f0837d25e64f3492483e70ee51cae78e89368bc713244d48bbd176900462f18011044a008439582e11ec234ec8c7472b8bc600440ff822500420ba41588335188e1caa2f1c0110bc60894010833506d20b840ff886118f207da430c2e1295a48fc0d09231062a177490e45e3802207fc0ed802d00420b2417492072b320ae40f08225062e158c19a8c470bc6527c18a860f098a11041f381050242218400a9369282a0df41f087738f6e1dcc5559075107a29b497c8b7a95571edc80889f92b822aac77e95fb17252aae5fd934317fd1dce262938e8bc71aa40e48fdd240206bc8d185e280230084112801115560bbc17285e7232e519c18b856305920cd463994b717d20e641f08fdd06fa1a1c225845509362b0c3b98cb592be4ea465a47738f6e1dcc69f8a8526862872639caab05de519c0e4839918e60f641f24c73844a179c6394aab85de0b94158822500424642008d467044a008416482ef05ca464c8cb919b0bce52dc1638113062e0da419a8df117d200541cc83e11fba31e4a0a8687071e1cd49e4938f12be458400896391555466e177919728ce008417285e70392466c0d382c71be2468e9f38398a3370b942f3833518e748c463942ff833e0bfc1635197a95a09228c8c33523222f741cc5193a85a0da419a919118f207ca8c8d4ad247e06848c6518f888e48c49a2518da4620c52670c4c9106633828a4d4ad221b204c91f48618bba13149084855a29215b41c483992252111c58185b09093027c6bb45e3868a0f941cc83d905cf07241d040218ada15cc11286410c8e00848c685e305ce31ec42494ad18a217945c88019004e215443092b5025244328c6c021044a191c320856d0ae644948c681ff03c2074c9038125173600340e6518da31a0892010c2250c8e192c320856d0ae6463c01085e383fe074c62882e880430b9c63d931b295a31442f18b91004221541b7938ea31f089432584410c8e19042b68573231a07fc0e981e703d22e6c89483f70fc94636320864705de4496a5684e4a0ab0d1405f85eb1fbb40641cc4e3d96d6211a6aac32b22492fc65f8829b19c6472a5f8ccdd05360a64671878f18523a447da908b0dea48742958055245e54e25abd0552085291e15286bb9d7e291c81a8fdd205e39046aa86bb07d1291e66e8bf11c7918e631c8a4716ad14ce5ee81ef0a66018c1ee477389b60ce43b9512795c22d9c5d5912586422842781c7a31dc70db49794ae195c23b8c89283b91e060a2489340cb81960f728becc290fd541fe35b868d0d2e2f8a2cac59503a1032e06591f0a033181c58181d09c7b076467186f5232a41fcafc8e7e975730a45708bab20aa0a1480c84fd1c7930a66718c29224945e63369196a29b45349484efba2f2287269bc49d1a6d30a66718c289d7f3afc6718efaa2f3241c5678a8524c22b42682c66b1a091f1e68487c697cb3ddc22d441397ca104c21583b923bd3c0e8d18f029e2b0a6414d8fb4926b005478a459588c21652317c63f0b7618ba491c0af11b224d44a4892305a224528b3c0a51661421e45b84c2a0ab41547654d999b32421a8a5c5c12251434697783e4a19b199c3f5889b0532338c7d74745815e47ea397c72f21a24332397c74508e21cba89dc389226b05bc2b9861d0ca14496817912505124662895cb99058d2fc628d8bf0a2430ef41e19415231d440651f8bbd1135020633a80808f1709bc33e827101de0f6c3c5489ba066338c8c944b7897212dc51144118822226a333ca590ccd434621284272331254e9248068861f4eec4a9830e9137226c8e3841323d543368d4842b23250c3e187830d0b76541a251c4a30972299a1c4c389073142e6339867b128d0e261c483e49fe7589c1f24d079fe6341a5bac10d16e9176e2ed8ce315c14276138878b0cf90fa628d83e8a0ab0ee482a45dba0fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24965889611133a2692187c4c9024a507c5de830f08e23ac2460d60b089522f65e8938e91432e6c174409da7c20894649809d111f39ac600446388c6073239ed3e117a1027604e83dc822b0da44f781148b734ef4510424597fa19f41228d9c850b3a4406f8f0c8023004414285b90446496406380c3293e496c1aa8357065a0ccc63c88810d72223c1cc46b98d720baa35bca1d15a22b4c6588a9d022e06cc35b8d330e7922061a082dd0a8207fa2dcc01111020b7c2dc828506660cb41f2811f114211a41cc83871a7a240ca9b8a1891432a9454848818b720a14175801106660d54196821f0446158c1f28e3d023e3becb138ac48e671ccc648486191ea2584a7789308fd711cc4bc438986de11cc1c445b9850a00441aa821f044638f42dc46bb91ce50ec48544bb9026091a257c2411e45127e0f1802a861f228425784bb17c10a160088341050a32b494b866d0cd6071ca9a849f0d760bac3f58221016602d4994816f07322f740738d53061e23023f5c225009e496c92c88bd0aaa02740618fd904351aee0088285195a4a5c3368c7905ba07fc35d8221265216e235dc1c70682496ca4f8540893f00441a08a5900220a14a9a8cad18f2177444092970cd6089492c88bd0aaa030c063849f1ae252dc17582a50bba218422d85a1081e10ec35d8bf10fd5220694b866d05ba07fc90e88bd04424ca444048bda4b622f2460c38d00d122f694b8669044a4964a4f8555013a571a44dc2dd1c110c869208224850b0a141f2962700220a1416f832116851876a7892690c391ae694d8b42880b02bc50643d794f62a4a142c32107ca0a142ee801106820e641c383d707a20bac91886a506be06542028d570622088490e925d04e622f4223935f07fa4332202c01105d617741a082710d7240e4352835f032e065491885dd06821324a8b840502223dd235cca59024a103c893432187ca2304190438992b62494617892c86df234447188d3185e2392190c01105c60b741f282850bba31e41a085f3064219b433a85931fb90c8600882dd07ca0c8411081ff26262142190c0110b720a1463c801105ba0b8c2ee93e526f609c41b78069081e2b846148bab16ce2d5c19085c9148902060408946850b226c00886a106820e2400886a106be06541428221255a35341a096290b6e1c022dcc2dd17dd0a1644d80110d420d0414283898cf619d47ee428580220d040b785730ada1a841af819707ca0e241428c51227616e41754389870e117a142c01105c60b741f2889b0d420d7c0ca857302de0d042b182c9073e1c841cc838922760f4489484810936135c4d98b1104aa1ae468f8abd050a2cbc76649b3a6121a5c3ca87970e621f049fe899d2c1e26ca4cec46708e626724d9c9f5138a56bc4d9492780522a22477c341124d226e44d8221108d226e008889b081e1a841a088ee924f359425f8d0491df0f942c9863102de0e641c483d12252135c5d5489b8022049435083e526264f84107804f07ca05bc1cc838922764bd41e8912925b6130a3f6ca21015e242a231c58f122e118c49b44138826347c20a90e88e5f4a1412646b99da2436c1dc90dc8ccf436c871842b11dd17069898d690cad0f6627c942b0d7101f601a803f1c45004644d85c10022087c11083d90e5e103c03e83e1073249041be8bdd05de0b9491882a5224a1aec3438e85124e126c2598b048b8300441ec807d0e5e1704106821f04420f84207866726a236dc52382ec8ccf49042aa8575292a199a397c72f00fa00440ea82c90fda221c177472f8022083410f889b09921cba44dc01100fa17062aa81d50ae61702440c36903ed01f644d8881142a1aa444d83d9002208841f092410aaa15d403e840f03fe066c10f81d507324bd44308835290a49249e4845307f2406491082130056013c21d917c91370f64008822107c2285403e840f03fe52dc10f820d041e078c0f082e90c720e644308ebf0a6a1cd444d407d80fa2854008822107b252dc10f83e103fe0e6497a884525e614d410687350e5f049431c8e6f220101f6008821f142a1cbc0ff8399106a1324092802100f91cbe10684c90e5e44025aac1d503ca09041f74a1580220f640ff83e1162628542b9855503aa2d541cc8ee329092d5600883d903fe08841f08b13142a527c10f857303fe0e6441388350622324c49a8700942b08842b981ff033615540ea81e103ca303a422c1ff05c252121ecc01107b21356a3d839887b30f6450a84d510892c166db8a1d14464ccc1e544d58022087c1cc8a87081e23bc26a83e5070e2c1252bd1bb01e528565be839907b20044941820d09aa088410f8666908b0f641cc84d5002208842ee83e5070e0bbc91884c92a2e10142088e69271d18765368d0687b31874207801103fe076c01684d50442087c1cc8845106a521417082b9056e1aa47ee83e507b22d548be4845802207fc26a8221043e08340f085dd1089226e890889a908b09c4333c63915c1187600881ff09aa088410f83990c3a0b84a42820d073217741f286d524620e1c2649517080a10448be461d83fe0e6474f90d12909033e06781f689ab0f9426a839907120e1c00881d524ca01a2093c1db005a075411f81e3041e049a26ac01103aa15cc110821f07320e2430e81d50aaa365c3b9947b03aa15546cb840f108a0ba490390550c8a) (ReplayFast.packedGroup 6 0x31e427d82252786012c21c80bf28fa22f4262483f8022148441f852c90d30b840ff82412b5920fe05f92c6902b0f944029313034206642f18a868caf20542ba40cd84ae588200dc57518f217740a680cd003514ce3d186570a6514b629682ee8e7b482c015452d8a5a1cf241ccf45053e3f5a296c1db005a07e40f980110a420ba415882b90a5a2a3c2ba452d8a5a0732333c39126d114b649f8700819702fc1c880cb07c912469198edc83e720e429680250022199c21e804d292602fca339231110e13ec24882e5024237c40e485e701fe0b1c0268121020237c4290857518f258a42aa853d1c7a07ca41cc52d05dd206e40d910e8ccf373400844af83c612ba2edc1e31e4514b6296821f002215740268521017e176c2ba85dd0cce205e1cb81fe8ccf205c333481b9cbe400c0c690f68bb7087c111856d0c8e365c4508121155619ec1ed452d802214842ed80bf002214842b68d9729261574296873d8e7a07fa402c391107d1cf61cb80108e533c8c0fb466782420cd408084ea8bb715d42aa9629044914b6174920703d2134e6828bfa88270414402410da2f21c6a04ec88d18f1020667984f91abd004600880250022104c04e810d05c614b40408961010a02fc269807f01060b74006854f0cea19ec63c85dd254e3b5c93884c9113914b6209809d0022020c2698081024a04842a78675118231e495383fc8163291451c8a7914ca02c4535451b815e4c42269c1f9176504360408c790022104c41c809d021a0b24012854f18f219d42bb80850ac652b4953800d11de23048f1938f0442088c04b8313138e199a209c09d00220214a5843db81fe0f4a086c09d295a004401281f90936020404e854f18f202144b092a7021a029c11183db001a199c1749369073e24943908c9721350f6e0428b7c821b158c0088081013a104c10f810d004a020c0fc85dd0cf6021405f82e9143657d4a6687a523c61f1c05283db0e510436012808505920432231c70b245e1f548558ddb20c9104e4b08011004a126c04e808500de0b24112820529560f942c9800d05d24da41cf89250e422af405d939b24062e52086c57707ca164c00688ee813b004404e80810826118c111821f004a1774042856303f20b8c1708f61049248c439e8bdb24ba478c086831488c70044012841300220274040896100fe020c17182e1010a118c112886907c9118e2ee856304421c0492e8271041a1cf2209c0110102027401282e30bba0b8490e8413043e13b419a81012319104e04085dd013a004401282e1243a0b8c0fc8961010a58a4960812509da104c207810124620c442ed43e989da0cd408080ff17d20c521a6cf99053e466204ec961002202140378563004a07e404e852d062e088c10f8249069a0d0416e8357065a19f423181cd081e110c6a28d430ba614a46718a5f07d21d443a9922f0d624aa42fb95ef1fbd118e0e684431a8a350c2e985290a36118c0998ce314be0fa43a887530d5a1ac4954846b0bee495c7ef4463885a10ac75b8f4f1e8600ec02c8958869b0b24174936909a6118c225849b15ee24941cf8721017615fc901834d1251118e20484628a5b0274008802512c2206c16e90130a5921a605f89c51a9a032a296c4470e0214b4034481b81020274008802503f2258404282e926d2134c5be8af70d52073415a942b24be4a4239ec4470fd225b449b89231769027600892c101390b9e8768ce32009027600880852c520044012808303f2021404e841307ca0f54173834106aa0e82173c2e9068a020c1ea82e6882708944d980a30206478a04ec09d002200940fc89610c6e104c40d8bb50772346204ec011004a020c0fc8961010217740428869013a26cc10f82490e7a0d041aa83a107aa21224d9c8a7044921a6012808300fe14b490e810305ba3c8c5e8409d802200940fc8961010a027410f8249024a13b45dd858a8e7b0ba42c78d2326d2589204ec011004a07e44b080850e7a0f941ee809d03420664434473d85d24da439e83e48bb718e42ed47eb8fd629ca45ed0a5059d1f1e04191e30977083c25d458b924a0e7c12a872087a70ba46f895f48103004404280bf110e0044042808107ca164c1e9867b00de0b24012800d0b160aac16e8195032e4abc3e382212c523534a25826f03991f1e9c78925073e1c8467c849b0176480c5da8abd165d162e05f857307ca0f4c2c986750cda15dc2b188bd11de162c492839f0e4202ec3e38d14917b164c05f857711de162c492839f0e4202ec45e87c7873e126c3e39203125123bea6e87c7114922862b685730c822282040c011010a25841f28025010a02fc4d9856d0ae607e403f8081010a02fc4d9856d0ae623bc05389f50efe19c433c82a119c64a4c67c49f58ae6021405f89b311de01fc04189f5138a0f724fac1a7210123be0fc8225013a188c10991e302c214ec2f782e881031a84155819907ba271411288ef068202024e2c0bf1a9a429a477cd6911de01a2042c085004926ce2b685730666190432388a0933b07e40124961872a00424adc3570d5125661188184927f0bbc17481ff05720784006888c83e73e140f9493195162b5c12a890c866f0cdc49f4827960652144138b9a925b338c6984905a51e395a430c4a717b10f2e466890d120e239c4829529022e0f2c346832b2ad50e261c4886112b1)) (q (ReplayFast.packedGroup 6 0x1ff433e830b07fa2da2136c93f00f61a9c1ef856b1b060ebc0c482dd272a065c0ca82790ade178c05f81ff04da0de421e843f1be22f9424983d30c3a341c30284570db615921e9c6571a0d01ee03d802500f6178c17783d32c5205821e9c07b0bc60bbc0b0807b0bc609e449f856b0ade360c68e82ef017e16ec0e4837907220e8409081a7197103fe0e8853b0c5101ee07f827900f624fc2b5856f0bc602fc2d385a5072e0e441e984c5088a080c17483450bd616c47f381e922ed0f4e2d285a70ad615bc2f180bf04060ba42f58b9b102a18a2139cec30e0105de0f4817681ff58a449f827900f60de41ef81c91b060da440b82251a3a22241d0407b927e16942d382790ad615bc2f180bf00f6112c22384c51afe12141fd8b9b04e60ba4a7886390e2d01ee1ef80bf1b060ebc03d839912b20db4a87407b810613b446083fd01fe1314339862d00f60f4c4504959919207fa429c4b315a505de2d385a507be2e6c42987c902ed16ee13b85a70b4a0f7c1cc88c90f46387c603427984f2178c2dd893f017e0bac4ac866700d1256617580250ad615bc1368a568b7724fc13c85e3017e16ea4a6d2070e0116ee2b5856f0b4e16ec0fc8395129a0d049ca819712b125362b5856f05d246ec03445bb8b4a169c2b781ff03b600b413693c31b9a0dec00a8017170607fc2d285a70ad615bc0f48b9317362534649426d83b600b42d285a70ad615bc1cc88c90a72251c7f385bb24922f9413682e884f3178c13c85a092b3117c03442798406020c13c493f8196178e05f892b110e1824a568011021e13ec35285e2925715bc2b58c36911308fc44447f98ade15ac8488e04853b1a443458a78851b1fe414e8291051a4172491ca6914dd05b6289816c91df508c4b948afa8fa271222bc4b308ad202e920880a911b0f8c95f4823a41a42a22f6c66911190e2e2f6838a8c5f1544317432f865e356a0a6d20d0299075e0eb8822912f075444b450589e614121c1c36507051fee31487fa909f074c427485383ae214a446c6751af9210656684a115a109e60b093bf04f120e60b08df104f120c69bd8e648587067c0d3916682ef17ac161417582e605dc0ba8eaa805f00bc63b481583d214ea0b9cf8722ba05cc77748139326539c12a94e88587286c16142d395a22a44169898a8f9b20e4838447d837e11f239ecce7247d1706a0481eb0cf6270225bc25512550d660ed81fc853b40cc14a91a882c3058439e829d10623cd214ec291051e3d0a0b0c84122be40b414e8f32826f19ac7bb410daa6e2882065c137021a004429084fb0aea1c6c2aa82251a9a012c065410d82c204dc2ee8c79021a158c6a783591df639942398d5c86b30d6c336835903324dec379923f023e081491682d9102a3554551831f144504de086813718d50c4e25b8bbc82c30c4c09b80110a4215d408685dd18f20b742a8816107621c02189c5c1021a4fe41ad866b06b2065c18985dd18f2080c112808300fe07f40fb910705850c4e2e0810d27f2177463c835b0cd219ac1ac8197032a3534a3e8221062609d416181f703f9170608693f90bba4dec3e6900a821b043c2e088af021e04342e08847041a353c67892d11efe21042398a40821b170408788af111a1484985810d021e013413c8103102637449a39416911b1704087888d115f2a1c6a748a193de09e2446c88d0b82043c5ce92d12c523dfc1128473041a290440a488d8b8233c2430cf53203d170608785c12a560f94b138bd11a9d20fe31b8202902b407c8b191590b96338a3fcd20f22b9170608785c115ee353a2e0c1c9021e0d1c13c83e526260344106826087ef17041fb473d85260a3414a8fa68e2b24943908715073d127e107849e8e2f3bcc88d416184e6058413846a19e1e3c7c762818d1c3518968c285f7230117062e08f73051e438a2e0c291052e3d92240d62b0b1d0fde86490d9053a3d8a130c0ef04dd04de13081370ada004429083f7168646ec9b488350b010fde00885210ada02fc13085eb021e0d041c883e50b82164c6b2426185d604de08782ab032e0b74350856d068202fc0088521026e42e45f292cf24ba142489a83f7210d04de08782dd0d420ec41a0813722f2189433e8700826f043c16e83b10022126c31f873d0e02205c130810f055606540d882dd0d4202fc00885210ac60b240ed8bfd08c2512c24082050aee00344928721073e02ec38a823d0b3e1a4438b8b47179a1cc409b473d8d420d049bd8701296219f235cd52908f90ec608783b106ae0d040088521066615d430385dd065a31e4a6d804d017e048439e82dd0572053435c473d8be60e445dd465794da159451a8457897a21821c5c38b08ad0ec6008804d0762353409043b18022148402681210046195c008810f29260d042b68d0522f21a846b283b10bc70d7c0cc88048a5b09c41a282b50c0d07ce14f8e3a80bb382c2218d431b8635140c6805714be017406f89e30fa9043e008852d021e0c5c10f883f03e50e36457833483e713ec05f85210ac60b241cb83e507221c6c63c9313246251941ee8815034206640d385e3080634f40798d3f0ff63424a0c87bf1591043e0088521114215d42aa85510e3613ec446852d03e602fc11293c300961114380925d0ff24a4408784e526d20e3439e48a1911a1e6c296488d8022148441f85750aaa) (q (ReplayFast.packedGroup 6 0xb2e00d82cb17121cb2165c01b089602fc29182ca861f1f9c30d829f208105de0bb81fe819f342406789d0860312341d642cb8e5a0db461942c387820edc7de429d9d1e3a2c1df8e1684f355447fd851321d909ce01183f91bcd09b69b4898683e7389c0f98e6282ef2e4c20c410fa40e0732067c1c3118d01fe342849280bb19ec36382c7027a161a00dc0bf00f601742b685730c8e09e4049807b00ba09e400d843d00f6017413c86410c8e15cc325856d066615c400d8223043e02fc0fe84612252211c0fe846100fe12240ed802d08c202fc5cd85b103ee1104208927d059624dc8cf407f817e07f441381fd017e0f9403f84611736033c1ee407f801a4e3a02ec07f00ba006c05f843d05c624ac087407f80ba01fc008860880ff181402e4069965a53bc5a6405d80ba0494207807b043e01fc1f2931318f2006c02e83b103fa10f41118563107e076c1b481f7249a162c1cf87210e2a2ed4057829c80bb01a40bb807f00f6017410f83e526261cac40c406980ba01ec196817700fe087c1f2931300d25374b138819071209542ef417780fe01ec00d805d087a087c0bb83e526262bdc40c4177843e0cb4223844b0c5e36441f28de32626162c40c405d80fe006c03d8223043e02fc0088521072e0e448ad881709ee13fc2a781db021e00b419682dd06aa0d5c30385f302ee38f402e417783b600b41bc83a917763b7c39440ff99b60cd2058c251124901fe00d807b0162080c04180bf072a01fc07f893525fe164207fc56f03fa080c041821f0ad6088c0bb85a50b4e10f4264830f01fe26ac813916b0852338a07fc20303fa076c01680830446087c196948b0cfa09b4034407f817e15bc00d807b016207f41018083043e15ac11181770b4a169c21e80ff00fe4b04220407f8226103c101839507be020c03f806f062e02fc24d843b098a18dc6c183a9075e22f4252839f124a02ec28d827305860b641668a388587488c67191710512447207fc1db005a112c2238c631fce118424284c4816302c400d856b0ade01ec111821f017e0f7c2d385a501fe020c0fc839500d2348409b94c525261f2416140ff817e01ec00d856f0b4e16940ff856b016201a409b80ff0b2e088c10f830081ff0cb407f83a28603049405f813703fe076c016833505ba19f420283911136343c027910c81ff07a417440c99c923a741448e6c816316942d3801b0ad615bc03d821f017e02c417483350bd62e6c31683a3060213140f4894107b2205c0ff83e9089102c62d285a707be0b2400d856b0ade01ec111821f017e0d0419682dd0cfa03249519315265607940fc81a1034e3f9c2d882cf098a0c84220839108be0e7c77380af116602c42e487ea8193169c2d2834100f60d5419683df0036088c06480ff01060e5c5fc844a81ff0d0416e867d07be165c44d839906f22fe420240c98b4e0d042d2807b065a006c16e867d06aa0f7c207856b0ade087c05f84c508f201fc04181f9072e0e5485283a901fe032433983fd0242073422185d3124a08c46718f2a88f301ec2d383410b4a0cb400d82dd0cfa165c111889b0732524c202ce0b1a8607341c48dc31a8a037c52f83cb8f1e144c03040c990920ebc011847880bb14ec60a401b80ba01ec1e58223043e02fc00d83330ada15cc323809319e213ec4238a868037006c02e860880370f2c02e807b080a33c419a8223043e02fc2ee8c7909f62a1c9688f7f0b761bcc238852122b606840648e6900362f0c29e8379197d16ee9688f7f190211c4671928a880b01ec1e583170ac60cb4202811f0d6e2edc239953715b113ee44187ed1d9d101648686bb120d0f2e1ef85a50b4e017403d80250ad615c42b78223043e02fc3fc83cb066a0d0c2dd85a116860e441bc894708be0ea40c382c2879702fc02e87f90b4e00942b5856f0682522c2dd81970722117c5a142798ae20f2a02ec27900f601741e5c333021d017630e85f50bc60e4413c852100f600941118563017e456c2a8805d0a8a360c1b4804d29263884408810f03ae0b7c00d83211dce206c56183cb04aa101202ec2790bc618741c8807b22b61544290871b09f617d40128223043e158c1f28805262606840cc81a7035643fc20184c50642043c40d832d05be1a94561878b0796095402e4279817e24ac13c461d8bc60bac3338b428c0b02fc49545e3802202fc495801104f30bac05f856f0ad609e22b2c3b51f1914eeaa5837a8a0b11840fb44a583ca07f222bd3c3044903860dd80e0887b0e5c10143fb8a720e621e9cd3310a6288a190c45714da29cc2528a66819749dc190407b8bc601ec2b880ca86db4af4264430ba226443c2fb881a84f32d0c2d0836d26d109ce4b9942712ed09b62b7856b026e06540cb8199259e4abc7f388b71ab2141203dc93f04f201ec0c4826d004a0b741398397207109ce9ca8199031200940fc92452582360c31b9629192649a41cb844084db0c2c13c80bf0bc624fc2b7856b00f61a9c0c4826d05d60f4c2f583410b4a0e4413943d38896111c2d284c5090a2e6a185c93f00f658a46c180bf0ade15ac0c485e304da0bac2f59395032e1a9c13c85a507be2e6c1858f03216d0c2e1128d79058e0c2c649426d84da24fc03d86a703120b741a085a507a635345c143d3927e01ec35383df044a49040c4826d05ba0d0413c85a50e02) (ReplayFast.packedGroup 6 0x1ca2229c4c505d20cd41c682b92956497a20ec3e312b601ac184822903fe573ca5b841d0a460f84589844117460e642d892cf08a6150a20ec3691b0652dca4f83e301aa151402681d707c20e4403f845906420c2c3908489091a03242cd83afaa06416a1c5c1d1057220b21a6c45126820ef485f430994b201aa182c34d205d0b0633a90fe83c71484008410f9c96052479f406b83c601ac1f1801103fe043c656894d03d315b4290816f1b2d043e0ff83e30022456c2ee8555044a039c076810f0e01078e0358223024f087c0ff949f0222027416e82e107c203da04ec1d307c60044290821f0446027400f80c324b20ba444385750bba0cd467984ea813b56b40fb8537013904465c9925b182e4ca2087c2b1021503de0e983e30022148410f82e9240e07a415c8627066a191c320856d0b2901ce8f680731fa101ae0ff806b038e03dc44d810f06be19ac334866d2652071c5b580c5016a0444093410f81ee07fc03581c711362dac16e80c5038e4dec130810f02230e4429140f780d60b740e381ff01ee527c92d80f1045a019c3378357105903de03582dd03fe039c07b8111044d049e0e98127093e224464e4111838e0c22087c21d03a6078c0879329193a327c33d889081ef01ac0e380e705ba0cb4130821d195a50e40ff80f7022201440e680d51b86350c6a28443060a494c1b2852900623cc47a08f430b5e151c5f5411184c2074c64f81f702120e2c0e683e301aa370c6a18d45060a540c390803129a503de10e80b3016a039c0ff81d303c6043c9948c9f0cf62f5c08483fd286a1072035c0f7022203b407381ff016a02cc16082e1075e01ac29c85f302123dec54a43af844e07fc184c7010612098413680670d810b0607b894d03fd043e33a821d265103de1f0811101da039c0ff81d3016a02cc07b806b0a720e3c2f98b3102121d74ae240f78222087405983e101da029c0ff82c901aa0e6408782e1295a4ca407b833509ae0bc41d784450b7e311c94083211a8614ec16043af866a02d406a837b09de142c27884f30a820ebca6681690642131a07bd4ad265248c43db831707c60cc434e8c7b25aa2ff44168bc90bca126c00f81530b7603dc232960127521d2c374817f2b82073226bc335043a131407f816905762ec2087c1ff07c60ba45c9936917a2043a088c1110459128e2cd825c822304440ff9207045242ec19a93f70daa1a7443484d687df350c120c59b0c090446120811109460fbc0e644a3845207fc108820d066a4e0c5aa43ef908a0fba182cdc31a863514a8191b32a45044608881ff05d2043c5c98304880b248c5348404880330046b4833124750c161f18bc4848309041828391039a0fbe70585f501aa370c6a18d450bc6540c8d981491e810c1611481ff07c610040ff82e905722e4c36d822907c6128c198830507dd128e114949f066a300445a931d09464d021f7c95b03a10906291822903fe074c08882e110a20794108820d04820fbc19a47298cde2f22088c22903fe0f8c088840187c22c4a088c1ff05d20ae40f481e7172608a4a5b949f02220cd460088b5028d0446291804f03a6084c10a802b0a12044420086b88e2b12f4ae046f397be2e5a36dc3e300411aee1f18010853b0a740a487e683bb08c402c81dc8d730f84aab46b78be22f420efc52b03bd1a9e708808b1ce1187630e8bb88d0b148c62844c785e2087419884c7058119be0608da2853b371c14e465790822882319d0eb2386166c8e245339ad214ca314c6230c9d1876a758b7e8c0b1d0c8ab9063050e3f522f9c1d300d600aa2f1cd431b86351429d92b2875f02841d745df96260742184c30904c116eeac280fe8b4b52fc7264599967e0efc8da45918c7215aa2c1c011045115ae67b8f008a9f153c7848f2507823c7a2a7c54f23920f0c8f9454f878e0f148e1453d8a3a3c62287c50f1ae914ee289850f0a1a418a28dce711c9a0a24751449389263912160c2c1091913ee0ce8a9c89db47e41449152894b549475044939cce0a2474942c1819212242949503202e3fbc82e82c1209d123682c91f50512453a244d13d208e0a248eb44858682527c92d8bf288f342ec69c89668823327ca5b4405894e2f521fccc9f01e10f662cc8632819f342406781bb12710e8e567856715a50db635c952913150abe0d988a282ef2a7c53e825511f901760bb801b00ba1a7c15791bf0c9a10ec00d83f106da0ba40e4836907be0d1492492fb0b522fe404187e482ef017434f801b237e499a02ec3d900360abc02e87a502ee1834165d0bb066905de157805d0f4a0f6400d83f10d4e32642f6860d1b0613b41d182eb056a07442c1858912cd017615783d900ba0f7c165801b07e20ba41779629068a110496081c91b060cd41818176859710ec07f92410719017600d83f1055e0174396962918fa08ec05f843b0a46370202ec01b07e20bac01286a707321cb416582b700b90fa610a822687b30abc00d962904590b2e16592fb0b010ec600d822c87471a9c16e872d06aa4becad8858511010db6ab082ee85974fac46482c6855f006c22382cb06da0abc94883f10d3e16a41778c7d03990db61b6801b07e20b2c223844b098a0fd41d1801b07e2210c177947d10fe0f7c17481c90cde0acc4ac87df01fe1c021d1c589242e1b7c464877286db006c1ef83f3061d)))) (q (q (ReplayFast.packedGroup 6 0x17ee33886790ca2046c1a383410bf61c5437945fb83560a841e08341068e046c33886790ca20d1425884b311de28ec5188a5105a229da2f2c94f09620cda0d5c5e5009206ac0d483450cfe0d04a3282ed290602cc435901a8357046c34181ab291e20122f2d46528e20e5c9d3802c82370d042f2811b06b200b22f2d4670ce20f8c1a2867f068e0d0430194831216386477b45e398ea086a2efd12b058e02d4a5b440984da1022230c4611c7e40a48108c431fb511866018ce31cea350483d428d820204820d1c06b05dd0276111809c819701ac101409d81964a741ae8d05010a31ec0d181ff0c1e02720d1cd052271032e1ae80850ada080c1f080cb051a068c52c8160851b4c7469b828c8127024c4d5435d8bbe0d74325816f010a15b42b983e108c20e641018f0288c30d742ef864b02de18fc32284612252182404283911ae6080c5a144d7810a0aea1aec5df0c960d74042816129260e62269ccad0c8a0aea1aec5df2ad2177c32586090c8a0d742078cf109a6524c4308bb7064a5462269c64b0c8a177c1ae860919e20e4422384d71ace51d426944d78ae615b4223864b0c8a18fc29893d709ad0d760e3835c8bbf19140428cad0575157601c85248a87045caa14539a7621f62271c0d5193e014478c41859aa2224ca364079a18e40740c291570a3201e437a87a919ae44dc1c8855d22a901e627191470a7206148ab807920f21c2c9178ddb228651ec850800922a914e60c291570a8601e483c82312142138c8a3821d114d138e0c2915722aa166c03c90790a56407428c83b7226e1ad480e948109c5061680e807920f2061489b91550a7216ee2958cd70dee1ac437a922f0a3e3444a4b8d40830b01e483c901d072e455473983910a2614ac0198055228635040c2825500c114e629b8e7280f3431c8aa85390b3601e229cc53900f3455c2d780788a7314e480e91550b76450c03084e28b770e4429cc07901aa40748aa8513226e335c37b86b1076e34d48a3914319c60f141e08eed22a20f44aad92810947120c3f44079a03a431c8aa85bb226e335c37c871f00f2177c739950324a6450c028853917ba1e8c117825d0946165c8ab801b0d72004492645dfa03a431c8aa85bb226e335c37b86b10a260e540429143003634d42cd915680f316ec89b80791ce607e4891901d22aa335c37b86b1072a2fdc8a14079a03a431c8aa85bb226e335c37b86b10dfa1b0c6718d6300de01e4101806b0036455c2cd847109b916ee271901d22aa540c1c891428b5f035400d40618a260184a4045958a260184a7a457d8a26034e02b80d28abb166c69a91428a8f0414008454381163bb22a0c4831ad114de042801a8a5f0cac1938a12886b33543fa843489d7185c191939089af1c5c269ccff2bc23e5a263cc3917ba1dc2210c42105ae0b544d2449f9836478a244cce72bcd064eaed82f6819f038c0c980ce890b40941db902a860b3c54182446580aa034a22cc51913ad0b0e9b082c31f5e0eec7d5445383fa00921d7cc810bfe17ec83042bb823601ac6a582ee82370d14a3282e8822b05a462382bb035d04161f1801a818f4974a2993f280bb0f8c02e40c3aaca1b1a060c2e320e501fe2be811a805f03dc0e3802508b203c4a5b925b0182030c0eb8121020a00bc6768db0805f2d0c1d78025038e116407880c7020a527c060811508a601fc2fa80f70186075c09288c10722119424e802501aa32b4196811f08d20324244802f091911960128391093a1a8222cc0f7038e0d0407383a0875f03dc0e38341074205bc07b81c70182030c0628f2103ae04141af86a5075e0baa229c113038e262c2298ad10d4a0d7c50e8459195a2b4a22cc1b305be2a4425e959d065a2a72229c0f70bea0bac2fa81c7068204841d08df1020a03141d7cced1685085e10b86972099085e567869115a1045607b896f042e03dc08a8121024a0bac7be802506d210fc1ab87c30d7104560e3811501ee25bc10bd24905be2d0a08ac8ad05d503de0e380f70d4a0d7c02283af00920b7c24284530682496c0268015002608a49db821709ee179435c40f7875e114c1a080450092527c0e394b71a1603c492d801507c608b411493b70cde0bac1ab832d09ee13fc07b811508ab01140268398875f0d0402283ae88a7013435d441d86820ebea23809c86d736b4692434d9b9e317c62742178ab2085c3bd41dd8a5e0772185c3e3069a0c2c485434d87c6331a185c3e306165264481430b87e20f8c2268ff881a700cc624405b80b6034a184c44b0c5e111a0f4c1b506d5049e22a839881ef0ae42ef406b813a01ac07b812714b20f8c00881e3044a15540f48574824f01ac07b8a59024d04469188fe281ef01ac52c822d013a01ac52c8369288e0f84a5680f7073214d463d83352692211207bc12524620f84a4f8d830bea03542a2804d087e0e446f8807f1fc60c8418586a1091212340648135075d0276184806b07c60d3400894930aba01341f0809d1b0637c40b783e303c6527c11281ff0aaa15d444692b709a626f4174409da93e087c0ff8111013a0b7407b434d86120d34116440187fa051a1a6c06b024a0c2411481ff00d60f8c6c1841d195a0cc417492070d022e4c15c8401116a051c1f1866717a20d3220ec309045207fca4f806b07c6256c20e843b08a6071c16e925924b6) (ReplayFast.packedGroup 6 0xedc7cf840f1d5a3e840548f9c868f053c1a38bd31c590d1e0a78227068e3e6479a8fa50a2e0354af58f9b28f60edc7ce43479f4603540a783911f363cd45e995031c59053e00d868100360214716821f07c603540b78f35029e3e649e185210816027429e851d0e36015402b84e307c24ca47a48f9b25e652142f88272829f3cd41b9851f0a8e30f40a78f86868b03141068247197e078405a8025293d0d0e2b8819286832e142b38b80861b3d04797859b1e7d0686106830d034214e2150c3ed20bd06a6016804b2075066e60d86df045904ce2c494b0823b034c8e440598a8604cc08e8962805b016401681db03360e5c0ff94668337016401681db035219c433f81fd0722182c7f2411b87c61b1a02cc059033634b408d82a100761af40168059033634b465d878f0dee1ac46fc42018bee15720cdc20107c6004433c819a840319e400d819b80b230ec15040598cf2066c04283470686016460082a100360d320cdc19b005a076c0ff86830ce20d1c1a086c7150d016601681db068a0d0402c820103fe0b92100c02d040232dc11884530f5248bc6ed839519a1114e01680590d7a14ac1508345068231c4174420180b20d141a082e9005a1af429582a119ae1bdc3588c7080b3114c01682011a2e30fc661839504620162229c2c908a5016626f80591ad9114e01681db08a60802363c01b0b51080601681db068e0d04100827703362a1a33cc0a70cf11b0608294728d7b33a46ff86bd1932307235ecdff19d20a7c652411b98fe046c3bf829518c919e608d8c7e84db09b48a645ed98fa1cb22d7c055015617dc3ad86c48b330f8c4c644f586162422226c05d07c9105e1b5850886cb41fc26d407586ca01d21c1c5490705041e1f1826f2b6242740838d0a833b05640ce83c72b7d043e07c8391078e11340878417009a474c21f9049277e0a24045444d8722476a087c29f021d105e1c88fb881f303e47634409a40a10e41bd8015002e13d207cc0f91d66013479382891be23ba207cc29f1e4d034e2cc83b7077e0fb4784840901f214640698eb3087e01347938289277e3ba2069c39707223874788814901a50fb62cc83b7003a472c2cc83b7003a03e41f6829f1f610fb62cc83b7003a0a8452c401d881203e428c801d1bfe0e5c75083ed0722034c8ed43ed829216bc21f837f90aa47f200ec3ed003904a660d80b6803b0e442048129003a0e5c71a401d81f2146420481291f72012c2cc8057082e0074207843906fe3f1a20bc51900464fa200ec40923fe13bc92580f90a3204a47dc804b0b32152420b844d26d2015c01981d927d21bd4044801d01321c2c3568f5b0412495c11781f71e99105e02b80f90a32166495a8fc7082e0dfe2d6844f06fe1bd42f4c03303b104a60258128881316641dd83bf1e3e37a452c8599077647d42cc83bb1f960fb614f80f98b320eec07c905886ff1ab43bc8381073a0fb207cc599076e40fc07c83971c9503e62cc83bf1d8e012c07c8129887e046c42a812881f3166479f80f9021f0e4482440f981f2415c21c906106fa1024a9340f9a0c210bc01880f900de043c227837f0d7a314a2ccc5e91e2e0f1c8f085630b32003c2b185e91e2e166482885191f7e41441cb8e95029250f488145e98d423efc828829f23cd122621f91fc83ab07542444507868630c2139c01704e50dae28385e886030dcc1b5416582ca41f2157c1b9055d0286050830080c7018c444456f8cf217b20f1c56f03c5087e1f1821e83eb07d427c81d309de1cf40f74419868a106235dc89b04051ae61a38b548d6b2114101445f98ae117a122cc09048914b627f852c8d43046c52c45e989f217a2348c3bf26751a061f1822d043e0892337c18b054507a605e815b073a07a4370876d0f120f3433087ce8c9b46fc34f864c8ca312f4ace457585d22e4c177455580d60b9210fc555043e0884328857503c602140cd80cb2a2618240ba926f10ea34cc558898f15a24b649d44651810a0884328819b019519462b9855503aa365c2b98221004a52dc5a185a1259e372444b41758a5e2acc1928a2282e7078c2ba417182ea05cc77a81711f21191606288228c7f191c15d41d79b06075a251c29f2395102e31f8fb509463f5420583c51d6d102e2518fd50c7e3ed46578f4319c610a41db8fc3081e1fa4054d477090613fc054840b1bbe0422251c4a30c7e00447cb8fb51e86147c00d80d5010a38e40a78c3c8c7f16bc1cb8e388b5f3dcc7e985af1faa166c1c88fbb00c23d0a2d7c5af07223eeca818f428947191471c81051faa3dcc2518eb71fa604d47dd83c50c7d128e7a184a31f6a191471c85971fa601841c88fba894704147ea83b71f862f5c1b98ce307823f3c20781050b521a7c25184c08c8b0e547dd83971e863ed47e98597079701041e5463f87223ed2238c0330f1e1bdc35885130a56338c954847108c909ee13d80788c030f443d545a78aa6120c9c986c90046102c30084f30c8a169ca39462f9a6a408a2f4c5e9116d183e1e08f588bf70b64571445b95da2bc4239899487af0f5c47d41ab949a0334476411b8bf6046c0d4867f068e0d040d5897108b651945e841ab814e06ac3bf8d49014e06ac376860e8bf7029c0d586ed0efe17ec6a4860f851234aa2fdc5fb0cf21a0c338867f0682088c3f945fb8bf606ac05386ed1a0d)) (q (ReplayFast.packedGroup 6 0xe5c0ae83ff070217dc23a87830d5a50141df83c709990e0626884cf1b6a307c02b83810ec61bfc1df83c708f50ffe26884cf0a421d7c2a983ff1b69154e26784cb0bee501423a944f1b55148626784cb0d661e14a2d84750bee37720aec41502ba36ac6098ddd0bee063466f415d884e057460c8409077e30320aec427077e1344267847b0dea1ab40ae84cd9b4a10246d7447b88f637aca408ce488f710246e5948119b1117622e83c51b291176003845d0076101a22ec0070a2a117460283951b0250142fb953c88bb001c22e94811999117626784cb0dea1bf43568787280a0efc6c08d870bee11d42178415084e32246c5845d1b1d11de26784cb194e538c23b445d87a2533c23d9478880f10ac1b143ff8702015c60f4363899e132c203413786c617e41ff8553072214841cb84d10996006c1f094b711522e8409b845c87ff17e400383630a420e5c26884cd0996006c1f08391296e527c4548ba517424b3c16787fb08060ffc8948b9f0b8e2ea22fcc6010a8e1da42fc8ce3198917e630087690bf2338c67545f98c021f7c1dc8547000e134426585f90f9e0a5466c8cd307a21f62300c5470c02001a3efc3630a8e310400384d10996316c2fc801b07c21f663048ba88f9f4354a0247698a8e001c21586019ad60a54666440790064f121b1c01b09a2132c07580cb07c22ad2003c3631c0e001c29b8c2a800f001c6ea8cf506c6381c3b48dbf0c020e446338da119c6101c1e1840f1bca169c6fa47699c021f3c67a40079c021f6463383631c0e1da46158395044236fc6949405000e526a3b4ccf50fbe34a4a4d93cf0ed11f7e3ec8c6706c6088470347d999ea0ee46d08397072230ac6df8e010f9f4f64a02436399ea0d8c63387cf0fb11f2626884cf02b90d8e3e78da1076e37543e4851906c636fc1e89281078237d424184071bc91f3e3e480330a32364c70084d10d5a35841c88dbe8f9330ac3e48c670f9e1f661e28da08f9f1f246338e01072236fc6f686f50d5a50123e4c7c9072e36823e4c3b70de237521b1c04109a2133c02b81d906c60e021e5c59b07951f0e1f0801a8f2f197c9f5873486974b341a58ef11d7a338c2158ef886973f2432880df0696147c1e295eb22e5194681083c520550d2e8b791650a3257aa078c9ff1cd208bc02f40c195020304613805f01e224dc6f08b09161e309c0d280c100be03c449b87ef1c0a03c457a82c9064e1b2a078c05f122a266c0dd8c2705c621dc5148c6b16120cb408b8b0f096a2ba4ace89e115b903064cd80c101e20b5457a40f181e2309ca4e8a8081e32a045148b0f1612266c61384b528021e4c43b861f065a1e9457440c19452017c48a80af161212cc0788af5133606ec61381172a6e2c3c1a580e303162a048fd80c10d2e2c2a1a5c99b00be2454a9b8b0f096606ec61392290f2e4a64585801b1ba503c64cd805f122a2c240dd80f106961d2c374801b0ca22ba41a4899b184e28a40928117127a1e940a78b0709360cd43108fe28ca32c244cd80f11452049408b814f066202345874543802208b21b0c5c9022e102a0fac9e7022e296a02fc1bf00be2ae40fa8a17130a06f41f18abb0d3212cc94c879d0e9a506a0fac325142d07ae042806a837f02140654109810a07fa078c3251451017e02f89cb01e2565458640f180be06fc35281c706c20d7c56e805f1452017c4e58117036606fc656832d161e1944574405f837e071c4e581a5018a017c08494470d4a0d84012835f01e232b4111821d294e07d400f854303d51e2e345944083d700945de84c91f9a38cc79e851909c5017e02f8045009203c2084c1bf018a071c0d2808501e20424462821d2a2504260e380c501e2107417581eb193e04244a9458d9bae2efa1a0ccad07c6087c8a28173118906fe57a88a507c62e045bf8697139606fc06280851492049468084b325321e4c30f878b014e527c3d28b4f268e0ecc2c6834109923f348ad8011298d1e9618f90a28f171c4cac48b8502a605641d98b4e8eff285c55c8aa7011a2afa26ccb8709b2102c3bdc28700f1136614484d88ee3350c6e1818d1a890c2e4af93fb061502a608b814e805b00b40544555805a15523aec02d10a9041e01681068b4f00b42d3405f805a017a065c02d0195068e01681a2822b00b408a406b805a01aa3adc02d18b10e2e016838a84c300b41304743805a362239ec02d2075155e016855681df00b4077472b805a2762394c02d128d1c5e01688b48e2b00b45d84067805a019a002c02d000914c601685308cfb00b433e4607805a181a2dbc02d0b6d16ce01685b28b6300b42d84109805a04221d0c02d0741082e016820a83a300b40e841af805a06ba379c085260d1b4e36983f5175d1bb614a840a8d831484360437f805a0dfa36dc0150046176a25dc01509751b1e01680850aa91af600d82268cdb006c114404f86f2013a25dc0230975176e2ed8eba83d7071c9f281eb0cda529c10e835e811b12d4046468380364d9a15dc69d057519fe1f18679803617b2338c2dd18d514e61f1801b27d50fc61f1801b07e1147600b82691981137e215842d0815114e6178a74869b521492492f2829f3e8c0a78fa508a6137c7168f35069a3e641c880611f35137e1a683971f31114e2cd8f6480131c2c9178008869b3cd4016814f1f4a101c67183c50782) (q (ReplayFast.packedGroup 6 0xc8465a881a80a3004400d80850042078c38d81730aa201ac2fa8277072251cc63c8a63009e155402882b116f60da438040518036087c042806d08ae0de444e832102ea369a010c5730ada0084008805106f600646cb8021003632b404281a280bf04e420840518042006c6568085013a18fc34040218ada006c6568573010a1f0c02780510446190432394b70042017c22584411182101c6c181210a9a35dc00c80930f75017e1c8843d0c1233c417a845f1685008600d8cad009e0494010843d0c121682010c42900be08bc40c8609004101460b0801b043e089404e837e809f006c027805106ba0492028c01b04ea013c264843b292631e420783e1010a035430483990406139c2308369178e25f2027c04f04ea0582027c64b009e1b046c8404f8c961314264830900360214111804f1846134c1f08275059e087c06a83fd09323c84052802b00a210c418a925d0b8201940fd8db280cb20642c28b5f22c2019408b853d081510c600d80850c960f8413a82cf06690c262a8862d22b60c22167ccad2a26071c93984c514c6088c269866924b221241fe90ff18d109d600d808503c60044a49843106ba10e42628a6318f251cc9af82cf09160ff413a84d38446527a13ac5dd04ea1c02218c4d30991108e02580b70036306a1e5c3d90e42095c1cf43c388f60bba1dcc9910ace2632110c3290a0103be26291bf21fd024604883971cf902460168391231245d40a4857d205900b60778f951e6614640168f89072e024471540ef9e6614dc7158587005b03bc75583b91f1a00b46718f32805b0f0c0168f9506e6103c2d3842281df3ccc0168f950a6e38ac7c9851f044605bc7b182030b763d1c110801b01aa03b407384e32bd603bc3e58f8a805b145c1e58edb005a1d6437f81d91e650f2e2b1843087870f2c7158f330aca3aac7c883c30b0f3e2404885131f250f2e7998537072e0e547ca8f891f160f2c7c945659f22161c7c485bd0b0e3e247c887c30f5615922dec3c11f29161e7c9840b0bee0e447c583971c563e4c0c68f328a9b4f5c15f41dd8a9a0772218c3951f160e5c7c48f951f263ccc1e5c3cb1ec500b628b8375005a102a048c3911f16011c7c9402d805a3ccc1cb83911f2638ac0488f8a805b103c7c4842308620f141db8eab005a3e322c2c5850a42403a2c2ce3f1b8a388a2b0c2d916f111ee1f1868288eb15c4326438fa78211ea1b5d0ef1376439a1a6ca2112c611ac50c4277843e4ca20f8c1031b79065673a8e7b1f92384a0c9d12f0019028608285bc80c70f8ca3e81f100360e541f88063032a0284396832d0d760bac94d858681430fc41ca839107be07c41f18063043a006c8df947d01420bdc2c295a70b0e193402e85230986158415e836a8143018c10e81f10c020f7c1c8839507e2028415e80fe81430f8c0e4821d032a0c5c00d82c905de07fc1fd834d182a20d419a83e708ea311c05083210326103c16194a919c60a1c89841938642064c6e1419587c6006ca97857483270b0c4528149275227e2031c3e303e2006c30083df072a0fc4113819303fe018c0ca887b2a5e0ba20cac1ff106a1c020c9c1f107e2064c0ca939505dd064e1f1839103e2006c113947b237e51f41ef83f1032613e41c782772a5e197c1069357098a3b2213bc4f309fe13e45ee925505d5064e1f1839103e2006c60d80b70c020f8c00d82c900ba148c0c984c928de10a4396877e83e30f7c1c8839504ee4bcc0f883df07220e5413b92f307f60fc41f1801b27d646fc10194c117ba0504a9787970c3a0eb436985a08c3b33c44a541f1812a026498a820303e118061f196288bf31a8c08d45c79eae3ea40ee8f4a890b121481045c5a482089a2a9c03312850f56332900880b70f5402d452185261bb2288d2490db24932066c0cd11d1142e18b8319150e083411343198632284c18f8a9886330c9418c42bda40e1dca15ac55903a109a60118269043507ee15a82bd03f513464bb82d712d1133e0028534899b08bc0d28ce687b324a44e6846908e62e2a003c00707b1036600380d88997001c3d0447b800e1bba23bc0070f3d11d60ff95990b66106222ec45d199e3fea22ec041007a3d9a203c53107310ffe7b38f6b076e3dc21c1c23f0bc50e060e682b1103105768c290270512447a09bc52920d103ae1c383dc81af0ea41bd403b8a220dd2003c0eb0076035c003839717cd001e01d80d701d6316c003813718c214541c885f71896354491e87c881af03ac09b800709a2012c35080d7081e0e5c1bd83910a163284a5194e302ba10bc6558c9b18da323c01681cb0a52015c64a85c50705035e07580d70d42001c6d483810722323a1c0c0eb0722001c14f8da919a5035e35080eb194e0e446da80d7072e307a06bc4cf0996052406b87c882bb0f9c20a83fe81d7057407583810d4232221c0c0eb2816001a1b1c3e300be08bc30e40eb81d605743508363006a00fc5f64363800e10ac1b193c50eaa1e1423b8bed000e10ac01f8363183d03ae0ae804301d61d7409040eb81d6001c2158395191e36a465340eb800e10ac0ae80eb026e00fc1b18dfb076e22bc6e5415d8076311401d8c350076001c020842b06c6316a01dc13702ba0e046cd803b026e001c2038dfa870304dc0038391072e36e46fd8c250bee0634677415d800e133c265845d0722) (ReplayFast.packedGroup 6 0x77625893f483af1a3437141d594422ac456c8ad1131e0ca416a86ca835f263c08b8a2082eb0da400a81d6800f1a2c00385d50c0505ae102933c803b159c3c540098de2021436f80990012088c35e4009804a0024042801d2c520fb410f8a112391007636f801b07260264044801d03f205aa00ec01d230d05ae0b583ed23b2479485981dd211d05ae00e911480eb041c6714009801202141cb8025003601d40fc917e80eb02141cb80090dbe006c1ca80990a26072cb14845d03b21bd438586ad245e05ac873906721de34bc84990e50efa3d9c79484632542149403a83eb053e176411b85fd04ca18642da84ca82d7338c21683fe8013021436f809901120e5c012816b003658a40fc8513072a05d437a86f70d6200240c9c4df19c5002600481930a5608c45f590ae83274224af690828013118c8db9085001242b20baccd729ea05d20b5c0850dbe025404c8397004a029c0b583170446252c1ca8193035e0f9464594c7001906be099923e83274c5438185ed0a7231f49d084c5099216a4a128687073e24949a783d882d71b7c04c86bc820f10b401640f78d9a4c2206ac557028d013e4788a6f095228aa024c97705aa293a00ac049002a013c1148045009a13540248015009e00440268a32809f006c1f1804e802b00440268049002a08ec9c787c31aed006615380511d2e4022009c6810761004602680d50a8e03dc0248229045a0354009801105c2179c16f8045009a006400a886305964dd41a58581150e0f845d185de81ef004c00885e718f50046009804500222e4c06a82ef01ee19ec00880d500260ae42f785f10e5e115207bc0d5009203dc1d8835500360044114820d0026013400b8015020e19d42b781af03260c1c0b5848f028d06be0d38a828327093415b81ae820f035407b804907620d5c0e880d501ee006c0248013024a0044114820d009a005400d82290a46041c0ea401181aa01340248015032600442a1858326ea07940f780f7150e4edc1ab82b483df0354009804505ba068c06a819300260b7457b41e581aa004c02282b903fe013402480d50326004c0f280f781ee0bba0f2c5f10b0608142a18011150e39942ad840d065a051c498849b0b9205dc3a7834c83270354024801507c6006c1d8822926ea064c29c822903a2156463e93b705dd064e00a804901aa0f8c00d83b1002601141ab869f066a0c0c0c981c907be10620c9c1ff2941035608280d480430f8c0104107aa9a2d0a06ac049002607bc3048229045a14445a1401381aa0db4009827505ca19e41744013809201341b6827505d204942c1804501aa07fc00980150a860cb42f181f105ca0064089854305d20d5c0ff8011032607942c182110a4614242d8844109360cb41998205062e0b240ff81db07120a140f285230a12103c1cc837d020e26bc1bd8dc9070e04b41f780d907fa29c2083c1ff03ca11f41b287950f221e4c36e87370c3e041c0be88070b920dfc4da410788e60f5406f8107094a05442cd812f16950f56654892d03023b1c2cd8a74850b103c1c4828519c60f5472743fd946a198c5a28b37169232449bc873f0eed0fbe5b78b6d16562d64399943286ff148c20b437b935e2d041bd8a7101b22dba1bdcb41146a11ac06c8b6286db09d417280490cda011406a804d06da0dbe35a839886db035402281ff04ea0134024820d08f600442a1852306de3d82172c0d5008a01aa13ac0d503df011410140d5808a013402482e506da31ac06a822d04520cb41028275023e3bac1668a97151a1ce450740d5808a0b9402480d524b6006a06ac2e506da04942078013009a01141bd897d03de006c06a846086f74b9c00d436d809a151c024822d05ca0bac0928229040a0d5c196840d01ee0114026801902264c0402e86852636053449881771aba0db469991a5156e2872172c2e5074e013408280490452011413a4105820a00821b7c2110d710d766b78fb3085e473201bcdad1d8200dc79b434ba95a3ad21a0d5db26910c563d18dd117b9041e7268ce31d1d031608380c504c10c2630b86eb25d50b3e0ac93f085530e043e642998a6e066e042819a807700ec2fb8dfc85230fbc0e6428f8b9e102a13dc291051e102a13bc063073109d6a84947b069509b640f8d0104ae302a112c4cd247d087e1f68fd080fb010403e41fb807e00f472141e3a1ba436c1db90e082eb3eac7d985490b8d05ce0d981b506dd05762f394c7279504e6a9880c9824a053a052c69d0551024614f85210121027606991f281270a6414d840a80cb4b5c1774051852a09ea010c02100a21822010c0510036008410f8225016a20e2010c01b010a008403280cb248d019618b806500a2008400d8085009e032c67891850c4a1ffc9d48ab080cb014400d802118f2177404287c3009e4b9ca898341038e49cc111832d09a619ac3349259296e212424b832101961d0c162827112fa0572028c01b0042021402781e3002205cca3983910aa2014403285f52a6a511c352832d09a614b424b802f023e0c843b893050191019600d802102e60214032895b0c0e01ac7148b4280cb006c02881c700220e4410f804f08ae0de411280e707421114136870080a3008402886a909ae006a028c01b0042078c38d827702e61544008839128e60b24042804f0bea01ac02883170446134ca5b84970806))))) (q (q (q (ReplayFast.packedGroup 6 0x2d0a079d2e7288e071c042807f073200bc1f086a50c0638a42f08535099e007c45580f281bb21342ce40c5a96e08a43228cbd04d24aea03fc0850196079406e83910042031403f8403032e069c09f813b034a021442e83f8834b037403f86670722100c0cb81eb027604fc0d3808507f2069442b82d1101d07ae1f1807a80ff008406e81eb0c120314164837307c20f8c03d8d3f1a7a0b4c0958339131601fc55a42d3825634f469f802105a61a0418b886307e90b4e1f1807b0d3204ac05383c90f6e14bca5e876a818b18240e389e10d4a0d7c017832d018a18120f5c1e50c1252b491883fc83cb043406e8391004217d4a1790b705d503761c883e1010a0f8c0f5840d0cce06fc2d0810d00f60de41bb812b074603741698867156a2a4465683a90bb20794564839d06763d7c54e833110150376095810d0b420f8404283e308e6203c4c183a9195a26240f28b3513020e7419c8f5f01ba2d7a1d1c3e3074611cc1dc440d83d602140658b4283d70f8c30494ad246207ac03d840d0ace0ff469e440d8c1207ac1c8808507c6100c1798197034e04fc09d954f07f1101e3e89437179d0ff6656806487eb0f8c65a43ef81a653fa03fc1bd00fd0fb64db8ffa83231bd42a5819087d7080c08643db820a08a21eac00903fd0f4e082849e85af0b5c4ef43b1864e26421d0c4df1e6e10bc821439b822e292a1c4d04f20b60efc76243879da63c242cd8f0a86ff0f8caec437d802a4bfa16dc2db15ce12dc16d8b5286f7137c2e943439032493c00c42d9824a0d0a024c4d105b201221b6c6511d790dae08c95a886cb3dc47b683c11ecd0d3e00a83a0869b07040db88f283f707ec79b434b822e29821a3c13900f5060e259834c827304e444c8bbe827304e45c08a5d293a21dc5e08bb9065a53bc5ae4139869e0d1c09c86310b1a0494605840a82730d1c5df869513d20d2c4a48a5d1782302c19281390662060c5ae434786ca2f041a389e914ba0b840928c0b167a0c94126814f06622d721b2c9e914ba0d2c3838948869b070c432434b93d20d2c1a682d517010d3e16a89e886970d2c5c0834da9ba511c03d434b94ba58e45dc4347824a302c01642ad85c6545213ac0af04e909360ac82d5036e0c940978263055a0d3c32c865b0e760932072c0bb01c909ae1358c5486874b7402c840a85db27b4176430791ce241c25a890c81530cac0544303855e11f4664418b84aa062a180cf1b0c1e0daa172c333068501ee03d94e0846b05a411a862d27764d5c1c3924080f701ec56b82e512122b3c50f9537131901ee5678303155e1a6c172890900f60c5c1988301143d0c0e199807b80f61e6c91c407b959e48e41728a1f097e2b2c0ad8303066601ec3c04303943e0b944848aaf0d360a8c18b896b0c4601ec327430190e22a7a172cacf05ca2abc1818a1f06022b5c2cc8307065a2a7c6088473152650a408643078b320b94557953504fd0c0e50f830115ae12d4567430185ca32b455742e5959e1664239810d159e0b9434d8599037a008409593a909b60c5c3ce87810e9a507456b42e585aa166214bc297271106ae24d8317264503360d580cd213d0b6e4888aef04a224ba167d063072e4734167835d19c50b3e8e68ce3081e184c4aa42b987c62d7c08b9160856b0f8c4e9811714990a1625e922683e30cac14241ef89b207bc14a81f0854f507c83541af836a02bc00e418b91860302099c133001905e663e93a082cf170c2e6895082570f4c00dc49b054e0ad425c8d371572006c556832513162ab40958907015e26b40bc8acf2696095c998818b0e961ba40b3417993162ab43108571014a194c08682db06621a5454e8117035d006e15a82a7093634dc25c8ab90256188400d412b995a04aa0b3c11702f104ae4c581b310ce0ae42b9856d1b2e262c08682db02561f0c0b342b9931606cc052810d05b60f840b3812b857204aa0b3cab507c62b3c5568699131605a40b3895d069e1d2c3ba82b91b3e0e6c92095bb27324ca454242b987ea563a00dc01b0e090ad650e82a7893612cc24e84ab0c420a9c7f18bb6854f258c00d862108d228641fa84951b3e0f844364297a9f64cd2142c68d0cde503a13fc473021909f69898b7684eb12f4a7e8329277109ce4048d688047008c209416d8a5605b2132c5ff0219093618f82ce81d318ac406405b81d2016a01bc301006d08de02085528463008c28e4027804e09ca111c01707b507a625381e883e309fc14b8f3083df102c03c827d09b1079603582ec83ab03e42a741b9a62614cc9f0410d821a2b420d7c1592b7d06269528b00821b28840c48ad9021a2a840d78ad50c2e0c8c0dc81dc835f28840868aa102b2062456c83230d1a0f8c151890a821b062408681e5035e00bc0ea41e5931e062456c8a212a6e242a0d7c18903aa0cb40c48ad9144206bc1958346821b0624086890b03aa0cb4a89410d931e06240868ad8831328840c481e5066207bc0f88223156208c49448657064a4c8a118c18903de2b5448589271441088e0f7890b03ca062456a8a2126f6249a0f8c83125a107be0f78cad156258e451041ef995a33c20f2caa1031207945588cad121628840ac82171945079651081590312085c18d84b3035e1fda0e8c15b054506260c48ab1144233c4b1c41898ae21a7c19981891686576c8df8e2903a1) (ReplayFast.packedGroup 6 0xb2402e80e8816b0f8c017947d020a46fc34f92fb072e0b940ff82030a0a0adc0e481a8805f02d423a83f1021a0f8c1728d4d09120bbc678802f075d02d601282768167564410f40a3828a4dfa048c1b7110a0a5c19483bf26e1021608291ab010a024414c8e87010a029c08291ab235a14540878057206a437c06f8f18810b001477f8085020a034c8d54091878a4652047c149029d021604d934d029e46b414f903480ff0f641cf892504a20e7c1ec840701ca2492029c05301ea1aaa036c2c90bfe3814086406b82922d92032c27905ce14fc3d887b30eae1bfc1ba878f1ff5017e8018e5f221e018487b402f812200b2010c4790452084c693401b822e0c7c06c4005810a032c002802f010a017c017802100fe148c002867b0ce619ac00d82ef19e201949a482f500d616ac3948b4280d700bc3508343057200b2032c02f003618e419a8021010a0f8c0d18cf100c9017e2f385550c110016035807f00be0014010830e80d7001401083e107e5017e02f8005003600bc010817500d60f8492080ff045501ae02f801512de00bc0108005003601fc262838d26be164202fc005004201fc0a3805f004201fc291406580ca432202fc085019601ac042807f07f60084042802f00d601b4051808f0aaa13e402f80052b9e0312047c005005e008403f808f074e3632047c05f010a0014a5b802f07c60afc162817503da086c17e83f722c20ae40b8827b029d01b60028021045101ae02f8021000a573c2848085293e006c017807f00d649ac6b4822b066a189c9eb8175089101ae0428005003600bc010807f07c6049434082cb03de01ac21480f10475017e002801b005e00842d54005803600bc07380ed069e023c19a821d00be13c427f85030c5608942838c9f000a031c190806d016602d41d3802d0572434a05ac829016703f4036c01b005e023c19a821d01ce03b402f85030c56141c05980b500fe02145cc871505fe17cc1cc4005805e006c19a8085098a03fc0b4811502160014036405f811e0874017801b066a039c076834f00fe021406a84c5099203fc0b495490e2a017c3ed810a81ab023c10e802f00360cd407380ed004201fc04283e3018e49b407980fd0eb603540e982c70602566491b40fd805e1b1a06ac01b005e023c19a80e701da0d3c05980b517321d6c38a912b0fe2079c017807f07c6112c21480f101a9031e04281692a92311c38a805f018d03ce93680e701da0d3c010807f058652a4149894a811f03cc07380ed069e05840b780e701da0d3c05980b5003600bc010807f010a01ac2aa8b990e2a023c31c8169098a49b418082c305720d140d0408f816a05bc059802f010a15545cc87150592039c076834f0036008403f814f011e03f424d8321089205a45ba86ae81fb039c076834f029e02d40b780b3005e02142aa8b990e2a054c03582c90f6e029c00d802100fe0f8c07e82b5021220f426d87930c3e2fd452885671086469a084c39b13a103f607380ed069e053c01787b7014e0f8c9d48c4d2c021d2c374817f1439023e153808e81e713fc27880e701e6208c07e80e701da0d3c00d802f004201fc113855f042a18e40a782b903c503f608480f389ee039c076834f016602d400d802f004201fc11383e90422157c31c884f10861aba074c1270672340206ac02100fe0c02047c12727523402032c07b0632580a00dc01b059200bc032882919e10196965801b87c200840479241044e0cc418b81bf00360192047c021010a00bc04781a30f02019418b81bf004204fc00dc02f0f6e0f8c03d801b25324ea43c98a991426260430f87a4811f008403f950912ae1a84016829f09090196032802f010a0aec0d1405f827a017a032c07f00ca00844a5849b242600bc04283e3011e080ca638aad1316287410b876e811f0f8403f80650042542406a8113005e0214047899914824d24074819522fe00bc0a4837e811f039c0178021010a08748cf923f04060c2a032c0d50226023c03f8d8501aa00bc04286c901fa01ac079806481fb03f41f0928081fb0f8c017802100fe0f841d583ad04324b341bf81172b810356047802100fe03540168d830d4254246c684bf07c20eb206ac08f005e008403f80850aaa068c2f3869d014a04ec09f8a4101fa035427286c902be1a84519415f804201fc1ff40d5814a1a74321844b0d42360c06a40fd804201fc32a864f029e1a846c180fd0ad504fe1988628827700840478085005e068c052806b07c6257c09d8331068104ee01783e312be290409d89d116a2292c5c68159094e500c37087370f124cf40af820504f904ee0c38a6f16da10145ea92ed0dc21cdc3c4933d02be08149898ba6811f00bc010807f024a04fc1b1835d024e0494205802f027e0d8c2e88021010a04ec0d1869d1d4a0cc418b806b155a00bc1f1895f045e18c40c38a0114de2db425c819d0f4a056432c865d0dc21cdc3b682fb040a152c9898569174e1ed438582090faa023c1e641878d32287400d84fa827f0084042802f0276068c34e8ea50662049c092807f07c604fc7b88b7f068e2d6c52d8699033904fe419812709864b941ff413b824a00b4093c36b03e9047e16a963881e70f840c3402f805e544c1968cad01e60214101811f024e4aac5a14127821a11cc7c7402f810a10740178cad01e601fc04282d9024e)) (q (ReplayFast.packedGroup 6 0x20624d8080815b28dc53b8453148501c61c7815902aa22544e186ab00e2370a040c44b085204e2029c0b70136041400194a90d424a52001c06b0d42087410b831706ee012c04a80ad01020d541ab8333065a0b7417185b304c2050c0598003001a205ca4281f7071613bc06b929e80070b8c16e8377011208ac0538105045e4c4c36d84bb0aee076c0fc800300a6090460540b380d6020416e832d06ee02541aa826104561a8408280d301660a82029c10500a602f428994f50dea1c2c05f87d5053e47a205fc105053e42d205ece4d1fe2414c0a480310faa1c443618c530722412a029c2c900a61d9405f83bb017a08247f7839108723fa4529800b1fd902f6286859b0e221c3438587670d621c743da825b04ba15a41a687d70e961dd406d80bd2bda0f3a06dc34d14aa0e940ad8274817f391c7f581490062082438886c318a60e4482240538a1a166c164803d29ea346c37a86f9069a1c2c38f825d00a64fb414f90b080a71434a7a86f5007a166c1b3854908b21f5c34787470e961cc43ba805328fe2dcc5d68b39031e50c2029c03d0396018402980db079e2eb4a188b38800708ac05381050592087c05f859b0a1a05340018e2500c21c22001c54b000608242b487110e1a1c2c3b3871d0dea096c12e85e9038238c4a3f8bad14aa56341d2414d8a1a166c3b28f2d04121c3435883911a6a3ce205fce371e823f047ae94b92901020603583770102486c36d867b0c063a7c25d4081815a0ddc04b822b00d61a8410e81e5042e029c08280cd017e0b840fa821b022e04bc10f8081029a0444181414d820a0b2479e8fcd0012166c35a8e3300c23eda040c7b7062e0b2424d8181295a48c437286dd02a201bc0ff80810c920e2a05fc0ad00d600341bb809504560c02056c06b020a0fc42f6802f06ee025c082806b237e087404a931503ca085c1cb81ff01030cd40b2826b19e501ae0568063015a0204035821d017e0ccc3218649044a14c41b882f305dd02fe03d80ad004a1a840f28217020a02fc1aa8357065a01fc94885b704de492415981a90fc902fe04086a1043a041419d82250ace181494194bb048e09240a68377034e52b429180be81df04141ef80ef073102b6040824b015a0a2a148c377012e025411580ef098a0b041ee428b804a0e62125c21d005e0ccc112816da6260312040c02502da0e6404086a102da009410e828b04961e8c13b836a851704144ed828b1422389c7a284711edd0a2e72b9067120a11920f9c29f1cc503be1bb8097045603bc062416d804a0ddc04a822b01021a8410e8217015a00bc19980c5060207cc2d19313137205b43e640ad86ee025c115806b020a03bc1bb8097012a08ac035830105821312040c0251c761a847978031200a40240a485af051602b47eb8ff525063ff2035c12b0d4201ac01281e5042e04147b690032222397c28c82870292430c040846520d901ae01286a1043a041409582b904560ddc04a809d0a760a4403d83f1262a04342fb840b1d3a417401e806b00c242345ee91d68523166c148905b053e3f3215cc6a1089610a41d18a17157e0ae41968ab929de2a6a15cc2b9078603c21d1c02f066603c21cfc9bf073e416c82c905d1c9222fc81e439f846e076437e8757073e0e8c7e58f0523850e8e1d1827700f50e8e2cd86331e0a3f321cfce8d142238ca148c12b23ed01fe148807a800b001403f434d800a0d321cec0050ced0e6e002889e8253001409442db800a0b6a1c6c005139d0dfe00283ca86ef00142704303800a1792176c005060502fe05f82ec860f00141834023817e008a099c00502650dae0028ff2809f00140274363817e1a120b9c00502e509b6002826c86bb001428540d7817e035a0d4c00503510d1600284f4868700142264341800a0f5a066c00501990cee0028a3c819f001406742af800a0aba0bbc00502ed0cde0028af6861700144094301800a201217fc00509010bf6002873c85f7001419b42f7800a162a17ac0051ab90b66002893085a7001499242d1817e365a163c00526990b16002847c857f00147e242bb817e379a15cc00512010ad6002839e852f02fc2f5427d800a207a13dc0052ab509e600292d084d300147bf422b800a523a112c005150d086e002890e843300145994217800a51f210ac005122d07d60028d2283df00144a741ed817e50d20f5c0050b1d079e002952883cb00146a640b7800a02da0e4c0050391078e00288d883a70014470402b817e00aa0e3c005120506fe00288f8836f001447341a5800a23fa0d1c0051265068600288fc833b00144694195800a247a0c3c005122505fe002891882e3001446b416f800a23920b0c0051275057e002890682a700144664145800a233a09ec005123904ee00288de824f001446d4115800a2342089c00511c5042e002890c8213001449040fd800a232a07ac00511d503ce00288f481db001448d40e9800a2352073c00511ed039600288dc817f001405f40d585aa1582065c8b9078e3eb205ac0b5010a143406a8e7f0196385472a859b1c8237b437b86b1072234d474040d5819638541e280b48197001472081051d12031c73f8cd7076e1bf474187572ab6216464340c7800a108a062c00507c902d60828e88805f0b9405a802f020a0bdc5eb83f118fa11d424d83e31a9a041430683ff1032) (q (ReplayFast.packedGroup 6 0x490406b867f02f20274001928104f602149dd805d147e10cc241841e81af0f7c08280d7222a0fcc06940d7820a44541ef809d0006035c069409d840614e408283df072e381409e8179013a1bc41f9409d87de047406991e5076a027415092e3099104f688a90ed01a60f143788edc8273000c0638398825f04bc09690cb204245b4082916f0b36300c8b6839522ca14a469a85950f521ecc3d787ad005a1ab437f87a70f7232143c78ef100020e14227916912e245ac8b884270c6a13a42874131853e00b2097c397025b39e41018e53003604342fb8e7c8213412c14491408203034c07c809d077a479207fc105022103d6170815c813f04143c040918d9a136a011c4a70121005e00b802280b7027c02d40f3803609e2078c1050e59039e082870481b70b3c75140d9820a46fa006c00d0011035e3d585c4812b08a404a8020819b132421f805c817f220c08640b9873a0b54166810881670414a97406ba0123b8488c8c8500720f1437a86fd0dee43c435686c30d620e441cb90fd030a398a004c009020a0094059806b04ee08b2059c10500d602b6063822c812f0514239813c80ff39dc1cb83ee80d701ac4b18a1d003609fa035c01b021a0024035807f05ca0cb404b898b1f1e11ac2638ac0812f006c458810c80ff006c086800900d6041415f8cf1022e11ac016807f0022026c6c193eb057501ae00d806b05dd01fe40081c680d7006c00482eb05920c5c172832d00d626440858aa3022e0364098929b158d01ae196801b021a49e400d810d0d121724035831700fe045c0a9812b015e073a03fc01b021a01ac18b812b061101ae0d981b502a5002600d80090219006e1f8806b044a1a9403f801b18d60d6c16c832d05a653bc0bb401b87e201ac11282f505be0d04082807f012e00440908df10202006c169878124620b6418884b5182205da00dc3f100d60894092801102423df417a82df068204bc164807f03660d54196834f02ee02e4131801b02b20cf40e3409787e201ac11282f505be0d040978105059201fc04b8333065a0b640bb801b060e304204bc3f100d60bd403f81170152053c16c831f027e05da03fc3f100d601ec5068255036d01ae03f8105246252b4035869d16762e44108836280d701ac04b810510c501ae04b810507e20d743048003012e0fc4082806b044d026e00895a2812f01fc01283990c120b7c3d193e10135022600180c680ff182403f82df07e201ec04483f100f6182403f82df04d252b423780f108d2025c1bc8f7d1ba101fe03f8486812f2aa412b81c680ff0fc49bd8105012e026c9f0801f00fd026e1f880c4812f1a941b494ad24621cac9f080c4803f09bc138801f1af5025613082430cf902268d7815e80fb06dc12b8a1280d70894107810500f602142cd822d058e40da02fc39b03c5014e0018298807b01f411b81fa80130bd423982d28007000c35081050012165c01791bf00c600f41158377072e0a4404b84970642017a01ec1050b2e017415384c906ca443c04a9002803b10dc7974009803a085c0f2821d0d4201ac001822b06ee0224029839703fe026c0828009007a20944ed94f4807b00f437e86c31c7602ac02b80bc807b276c1c881f3007a1bf43618149015a314c87c40ad807a1bdc35886fd0d861bd43568185050e42f2004c10505923cbc7b780091c4e276c37a86fd0dee00cc35686c30d620e440c28f6880133cbc7b780092902389a029c105045e014c05680b31e5e389c7a88f6f03225202059c0b31fc2401471d93ed0a1a00c4388870d0ec21b0c3588185017b0e447fe40b393b600f40ec86f50dfa1bdc38586ad0d861ac49f68e51212e061484a40ada1323dc4803910513b600f4a82401d803a08740b6409b9be6094a00ec00300d600740ff885100d6000c350801d070207fa00ec10505921bc400483ed200d000e035821d03ca00740178333066205b4001825304de07fc159804303920bf2001c01d066600bc10e86a100d6000c0b680cd06620b6c18b809b001a0ba40fa86b7019a045c0828717071a174c3028ce307823cf204dc10505920b840fa821b022e098c097824d1f063e0406c859b02c1014e0fc87c6803b041410e806b00060074021805305c617b41cc816d0d7502562ca829f23ad0206a5482c30b2a46c48e783b723a9014e00e8043000601ac10e8317014e0cd40ff827700a60b840b6885080e307d406682fb06c207aa029c2c9057a544462381f50606033417d81eb022e1a2461681810ede1f4c5c7401d800601ac350821d003a0cb402980b70136025408282c9039216cc0a082e900e2091c0ff800907e2554c0fa8117019901c605b81c90b66050417481e503f245244284053803a0cb405b809b000601ac10e8105059207242d9814305660adc07f83d52951007605b806b003a0cd41aa82dd028616ca00ec0b700a60b2400480030d4208dc0358f6101360254044821d062e029c08289bf03b21bd437c870b0e3e0cd41a4835505ba16cc130812d0bda01c40b6808102e60072040c0ad04aa28c40408a2f185e2892056c0e701e602f461780f4803b02b412c80bd067e0074059816f0936045c16140bd8346159c30240b382b20e3c1198442815b0954040801d15ca2ca433189a68103081c2214071937e08dc0e58089014e097c4a2833f017602b4040817300e1) (ReplayFast.packedGroup 6 0x36600d800a817f0414187407582d20eca034c1e101b1010e078817d02820b340348a38806f2064304802d020a00fc1d78037061a052c0be811304aa269201bc395072e010c01f83af0c1200b408280bf1e6e3cfc7a08f39076e14a479d8c210de200da021c03f072e0e8201fc521005b00b40a1806f00ea04ba016c06f025e050c016803f00860414815851706ea1d4c3588ff720520e542cd862e828701bc097804319c601bc097810506e60db413d8484808701bc0978373020a010c2158425231637dc8c2806f025e25c41e28ef8828317ec501411b89463ec205fc14b0141010608d840b051e02fc020413d831609f2038c5670039001600280708273001416d4137800a0dfa099c005060504a6002834680f7001403d4123800a0daa027c005009d04760028542823700146054107800a0ee2080c00504d903e6002858281e7001419b40f1800a0c2a077c00505fd03b600282fa81b3001417b40d7800a03ca06ac00504d1034e00294dc819b001410a40cb800a07d2063c00503dd031600281ea817f00146eb40bd800a074a05bc005138502ce0028afa816300144d140ab800a2772050c005140d02760028a00813300144f94083800a25d2040c005164901ce00280ec80db001458f4065800a28b2031c00513f50186002882a80bf0014417405d800a282202bc005164d01060028be28073001458c400b8096015c02e800b1d720174770829f1d4e013421f93bf08a1002e02b805d00be14341df80610072002ca4086f50dfa1bec37b86ad0d861e9c3588185008210241c890f521fa17dc2d6841509ba159c2874041872243ca005c3bf00ae002c03183970812396a005c00b072e0e4472c400b80ba017c286856300160102031c3971cb9018602b83bf00c6400403080bc80c710247ff406180ba017c005900880bf3b748028c850dea1de402b810f01a610248849117053e10547b7881d009a10fc9df90c480af017402b83911daa158c0ea83971c1e12440c68eb880af0f1c887839100ae17dc1cb881a80bb014c1cb860911060faa02bcee1078e444a029c0030d4210d2025c1050039012621a8819201204144ed8003008301ac88b401fa1760ac400f403b800a28142b38a00806b0014062402f800a5292012c28100f1007600e8e61004a0e5c8774025a232401c020842b004a41bc88a852b00750096803801d1cc2267414a90d6803b007488c9007222a17dc1c8818d21f5007687790070a3e00747b88f050eb21bfc803851f006a076200ed11921de33ec3a886ad0d4228cc11d8025003a442a012c5410451007688a80050a4e43ec1e880c4800b14e48dc8025000a00741758667000a2d0a00ec049003a00140828a330012006c059802f004b0124012804b003a0414a8480050a72036402f8009270e006c0308b428097041400e80b10196460a012c0a1000a09940128049003a001408285970096034c07c911501be0d12025c01d020a0fba012c539003a012401281051cee0014036404987be490400e83da8087041c097401d803a00960028024803b007413b402f800a0bba00ec08907e209dc00e8005009600bc0048589242e14e45a1802703da0c54659402f800a02fa00ec005017e00140048589242e02dc00a802f0626012c08284c9073d001602b8597000a00bc26482a703ca018c00e8073020a080c21e80430de2048c040401d803a041402b86a10006001401780730b2e0f7c03182a7018e03bc1139241010100760298056800b015c350805d000a103c02b80730b2e0f7c031839708ba012402b83f1005e029c039841b003a052c2ff8a0b1406277c4bb94110225012603281f901a90016082805d072e015c03183df07e231f408d86870cfe01bc017853900e6165c44586f124360014262832101010016a1280490009017602b805d0096080c00181050251017613b805780ae02cc02e847b2a21017604183df00ba015c9c3858901b2041411485db2482100202ec05d087901862628735033e43fa02ec05708f60e5c5c980b305d1015e03981050b2e026402e809d00ae39841c890fb00c2401a02bc0cd013a017403980570a5248d4039852907220efc879405780e614342cb853f0f621b0c3d486ad013a0e4402e809901ae383c76a852700ae3b6405585451d4d035e039850d0b2e14fc3d986ff019a017464283bf1ffd03562958136813b0274066c3df020a0fca04ec05d020a28ca02fd0d71d9e0efc867405d8132080c04e805d00be026404e80cd0cfe01fc174924918fa4e84039810506fa04f43f3829d0c3610bc2fb89ea80bf026404e80cd0cfe01fc1749249073204140a383d1068622941be84290182094402f40cd81320dbc04ec39107e219fc04e936900fd02c624d80cb11720ef48bd409d8132080c1f8867f05d10266082822901320f7c1cb8bca8133041404c85f901e24e8429c83df072a0e5c39384c9098a509403fc3d901620ad2024c21900fe27dc4f8804881330e5c04c94ad026502660828229295628ca03fc0d505ae2722039c3f107be041408e83f30132035c082811d01f20e440bc809d0202034c03f91d90992033421c8072823b02641cb83910272027204cc09d020a04748e481410006089c04c905f058e43046714141820a0f7c1f983ee823b0f7c08280d324820474114413d89060174260411d87be)))) (q (q (ReplayFast.packedGroup 6 0xc4051815726ba198403b8055047900ae003810504aa007401d8567005225e2013c0af097a0cac0c04023804600ac01c8aff004e061c5139537132d00e601380230056061c059869700720c5c1988a2710e202e2015c02b0073009c05e803901ae21dc00980270072008c4cb8023014e1c4c5134039804e008c01c8aff013e020201cc0bd10ee03a4013c039004e03040118af9017a21dc637403980462be4015c32d01a1009e0118af901a20cb405e803906be19ac1558b2310ee04141138213134228ac0548369002a2494013802a8073008c57c80d1020a0cbc0118af91456065c05e80d1065a21dc03289a1164630b458b82351249008e01c83490046013c06340398046013c515802300ae0b5401c83530e961b3c374804f037a0d24192811702fe02bc98180ce80cb013c590405780462684027c081012d008e036803900ca095c0e08057013e56f499787490f822c8c011804e80db00e403282570382015c04f80e500e6058c19c874b09361e640368b7100721efc3c68b1c80db01cc02b809f01ca02f403685e705c236cc3058231081e482c01583792b7a2182039c0650072015c04f825705aa05544d3406d80720194060806d00e612b4193935280e7015c04f806d018211bc4d3406d9342030402b809f02322c8c19380c880cb05fc0e28057013e065401c8007283a1d2c3cc922480af0c5c02b806500da00e49a98257096221bc518406d862e015c032819509624b4a032c31700ae17d418b803906922c8c063817f10fa21e42b381c101ba2c0433085790af6059c1a84057820a00e434c83490222182424d82c90f6e58043a58799253226840bf86d1145500e603980ed00ae0414036869b0162030407a809f014a019418b81d1007103d60768057010201b2058c0b108de01b2076c06501621c1c03940e581ca02e406880ed15fe28c418d886e81cb02e430b80d101ca01cc0c382c5063a0772072c0d10386039405981d70f3a1d34a0e80b081cb070c05c861701a20394a9681dc81cb0c7412b887281a302e407280f4812f034404b40f581ea269c4d094ef12c903d64d080f101d1039607280f51646039407a80f7017202f40828b210ce20ccc56f822704c628ac10286bf063e510c66540f7817a527459140f581ea03a60748081012d03d605e82e30c11039605c80e50c2e02f417680f51456035c43b831703b903d605c80e502a206bc0bf40e580da53bc03240b988b6039457980bd293a04e457380b915d9039657680e515ce04e40aa40e595da265405e8469055a2baa04bc0d71651020607a808101d20392040ca2f01021a5c07a8afd134a025c082811708d22c54199863b029a2c6c250815b0e8903d607b8a2f069203d207bc4730692259407ac4212c71034606b80d081d3035c0688693020a0ccc113820508e6259423680c101ce267c36b87910e6e03a4197899481d30c7c99e40d781ae025a072c473132d035e06b8a2f08e6259206bc1c303ae1e4c3de80d701ca54dc4d240e58ace12d431e40d7810211cc05840d188e6269a05eca8512f609fc05e80f1151606fc00481f1141902f60048105003a01c403d80b90ace2a2a05cc105013e06ac088408d813e1a74198867c80eb47e402391dc80471a2c2b384bd004501c65568075063201c203ac071062e0414046822680e301c4082822700ea023642d885f034a01ec1068a7f025603da038c07b00e201d41988a13025e2aca03aca9900f601d40d24071834a26040dd807b155a023455980711532185c81881dc811b01c454c810d034a01ec04f8aad062e01d634b8871142501c6086807115660cc404f4071820a035c038807a80470a143e287e12659001e0118007011a03a401a80fd055e03d405e813b25321e4439b807501ca4f1c0ce9313063605aa046c0bd027603f415780f5028a032c4104007800e02340894007800e05bc07e82af01ea02f409d92990f26187c3c88789020a01d4072809f027e0c5c0ce869118b9023601180e901fa04ec2fa80d08047001c0b780f1022604ec01a80fd055e03d405e92990f221cdc03a80e50046067418f926308ce0232011c00702de04141974007817a04ec07e82af020a03d403a80e50c62159c01195f7098a13ac18b8def033a4dec0ae8006804702f42b380f500ea039407e80e90652008c3a080cb017205c207ac07501ca03f4250813a800f01d40728615058a02f434b80fd0dae11fc3c883e708ee03d408981410d4a06b42cf8007270103d62ec85d7022a4924093408d822a589c09340758276054c07e808d02de0cac05e807501ea53bc0ce832d10ee044c097c5c91c0503d607e80e901960882046c13b01ea078c09780f1011904be09d80f503c601d407e80e901960234097886e811b11b40894075811a05bc03a819d01fa0abc09d80bd09664a6407a87930e1e078a07ac13b020a03f405280e701d2034610c9638811b023409d40b98b26034405e868b01fa4c4c9a3820515b60672046c0fd011a088405c80e8811b02e404680e8817303f49bd94ef0339023607e8349011a035410c80f5017105762bf814482ab0c9c43941518c2e0c8c0ee414d897e4e9490f414b84aa15fc38c83590fb9051e6788338828702bc0c1414190ee006a073c621097e039a096c02d025904be18b809e81e30ccc04f404b8ace012a020c40f0081) (ReplayFast.packedGroup 6 0x103c082801d00c600fc2fb804d133a00e436287a90f6248bc3ab89fd03be00cc00093df278a015a026c03f00c60134005805709fa159c392404b80c60a941c082a9007e07fc2fb86c50f521ec4917875713fa012c1c98d1280a3017c114403b805a011c02a806104060142011c03b0045007e117801e811708bc09e4009845e0022002c22f000900360069552810f00341c44085801a0e82041c22f02650206431802280ff00342d2405b845e016a03ec575004501ee006830c80f300341d74077845e03ca03ac22f01dd01ce006828280e30034820406da7c2008a035c22f0199019e11780ca80cb08bc0634063801a4012030c00d2051017e11f802280bb08440114057801a3fea02ac00d2055013e0068f2e809b003471d4047801a3fda01fc00d201100f60068eb8807300347eb4033801a3ff2012c00d20c500860f0802280230034830400f94be0036003800d0406004400780250109003e0018105001e00444df800d19ba076437e875700421294019803919f60f147934039804244cc14491ca801f000c0828011001e00ce01084ec801f00cc00780110042123401c8289078e3c9a01cc02101163ba2019c003020a004401e8519004200e4043803301be57ac087403d804253e2019c0211a8d004600880330053041405640118022041401480030692144c010800d19ba00f43c783990df21aec38f822f128a09642cd8ca901be146a014c011001a562c0ff802900060d54026828d00ce04141968229069e360c1c14033823a1a8401f401180661a84008803f80424cfa019c0130023000c0148105006600f4008800d073207fc01d94850d6a026c02a403d804200fc00e4033800600a42a2804d001a07fc2898105004200cc144803d1cc638344d880db1d3637b42cd80fb0dea1bdc114803b0e461ac41df8e9918020bc413382a5290a34d4249403d8052144c0198289008e1514026800d03fe0414114803b007a015c007804e80af00340ff8513020a01d4a4286b500ab492403f404f84e60e4478983bf23a100f6289806a80670414014803d009a00340ff803b006500f6010800d0d4d00ee0828229047e12bc0e4820a8067041401d94810dee1ac437e86c30dea1ab4019802100f2003428985f7030a031426e86b50b36042201dd4810dee1ac437e86c30dea1ab401980210a2606141274029820a000c01080290c0a102c144808b1d5100e6010800d29e50096010829b004900860038021001a080c0ff958b007a00ec01c403d8026008400682032b1607fc01dc35706aa0cb41224021800e008401e8039a49e00ec0068093016a02140a78039053e15f41c8919c807b004c010c00d0406000c006820303fe0ac40828021045242ec10886d509e6481c35c8f608077013c082803b007a040c306811c807b26fc006803d01260c140ec80b5029e212c37e40518b3601ea01dc1750075013e003800d040500ee02780030075013e0c9803b020a26fc027913f0bd21bf4361811b00a216fc22387e902520e1c2cd928d1175014600681ff000d013e0068e2f053e3a4201dc1930a4204c4a6b40318d4208b2006c00d053100a614f877a801b0e5c014800d225a338a006c105001a00a4018804f137e267402880030076366402a82891e1a472ca09859b1e0d015603c85f72265014668682ce807700ec1448f0d23961574845404f803a1a8401fcd19078a1142018c00d00de014409640298052003631b8193001a000c01f400d806204140064031809e0414037812d05263ecc757851928261bdc3588fb1006233f2027c06f009e01149df840f19c643c414a812d133a1a8483382e704023b4a027c105003a146422e81d90dfa1d5c025400da17603e405f888f03f20032025c45d227e26a41ba403ba2663b942ae9076806317fc7d8402986f6338c2e940278d42004a00fc5e307b50036082801e800f001c013803b001a278413f400d801a006c03d804b006100360278029001a16e2027c02726f6008c196803b00f600c43458029000e079c00681b7106e20ec048849b16e2403201dc029143900e604780b4806300340148a2280574dec0114029801a00ac0148aa3063e0034015802915460564085807b15a61a5c1514029801a00ac085807b15a6009c9bd8029004500ae03d868b0ace009c00381e700561f8c01181af26f654dc54e402b80f6159c0af84eb03424dec011800905f1009e0138006801b001c006802780e20b5403d86990256009c3b7811f015e057a013c07100f6287403e8338801b001c0f380f1021a2edc5a185a108e6045c073812b02be2b24057815b03d205ec55a81230dce06e4914802300122792003c07b13161a5c013800d12c64dec4bf81591946001a013c03100560c5c04f802680630354038898b0256051a015c0d500e2262c0959322804f035403883b1000e07044c8807b020e04ac0c4400d804600344c5807b000e00a44b1400d8046001c05d8105004e0ccc155822703620664102800d04aa08e400e87190f321b3c07183c7015e4c244b9400d81e2008c00380bb0692027405080830d2611b40a184b31396003426d80e70f2235a4031876d26ca119c05580eb0131009e082802b013a0174013832d016e53bc0414027844e081443b80a100ba001c16281d70f26187c3c8927f0d1a12c402f80610176020c915832b004e)) (q (ReplayFast.packedGroup 4 0x7400a801b00ce04847be800e8037148c00d401d820a002c207801d00ae0f145da401b81f2020402e82d0801b0004304801b001a002c08280850252040403d401b8016014c010400d80020034005810500360b8422390390006497401e400d80160032010c057020a00cc00e400d809e04142238611086a000c85d9290801700340928001001a10fc07f800b0a8a04141cb86a100360054116822903fe2d846b480230106021a006c00d0c120002007c06508d201aa006c105015a0e5c00094ad0006036417081050016001404682ca800b350c3028dc3001e04d41c88d44800300040068075020a0074000800d059200140ed8cf10406018c03785ff043200bc05d857f029646841cb86cf13aa015c1e280e0801b0004164800519e200844d5400583fa001a000c1050076041400280310006041400280010a46005411482ef05d201c426a855f02420a5c1114001800a0ba40008545249204da002c001000a00a4082822705de0ba4006899d07a6405409b400d857a01f426a807300ce00340a4807e807b174c00783c50c09001608280030002001400082e9066200f44ce80c3026d00f603b807c800b001404040018002011a01ccd030b9257742e5834a80030bbc174800b000204144df8125009500ce1e2803c8003011c17782e9054a) (q (ReplayFast.packedGroup 3 0x416e800b004e0012005c005020a360c1b48001065a0d541a786a1003e0142002c005006e0014004c203000d00160008105000a0034005800905c6034c045807a801b000408280050016001c171800d00260b74015870103ca09ba006c333001a01ec01c80250b360042006c0410251002e000800500160b8c0278435066600e4024400b8002001402c804e800b001c000800b000a0b740019038801704140028001045a0cb4114800b133a223c038400b820a0014114839928f601c2002c089020a0004002822d06ae0d54196809505ba001a002c1cd072e0012000c0010c120034092800d0d420004006800b020a) (ReplayFast.packedGroup 2 0x2000c00386088007000c000800500121bcc63581fd008a04846f8802d003220e403c832d072a010c00b806880070024082819b000a0414004800b000226741aa834f001a000c02d8070801b01b401a400b872e0022003c2e3000d0026004800703fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33993 : (runProg 6 (evenMask 217) (s33993,get4 s33993 0) p33993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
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
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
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
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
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
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h38 h44 h76 h78 h82 h86 h88 h90 h100 h102 h104 h108 h112 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33993 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4026,(R (R Z7209 u82 82) u88 88),(R u1 Z3 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5051 u76 76) u112 112),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2125,Z5982,Z2125,Z2125⟩,⟨Z3093,(R (R Z6707 u116 116) u122 122),Z3093,Z3093⟩⟩,⟨⟨(R u100 Z180 100),Z4362,(R Z7352 u122 122),(R u100 Z180 100)⟩,⟨(R u26 Z1293 26),(R Z5215 u20 20),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2319,Z6119,Z2319,Z2319⟩,⟨(R u127 Z3260 127),Z6830,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4777 u20 20),(R Z7542 u88 88),(R u65 Z437 65)⟩,⟨Z1480,(R Z5484 u112 112),Z1480,Z1480⟩,⟨(R u113 Z2535 113),Z6248,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3498,Z6990,Z3498,Z3498⟩⟩,⟨⟨Z696,(R (R Z4926 u20 20) u76 76),(R Z7682 u116 116),Z696⟩,⟨(R Z1787 u36 36),Z5735,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2826 63),Z6535,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3706,(R Z7104 u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4096 u76 76),(R Z7228 u82 82),(R u65 Z26 65)⟩,⟨(R u86 Z1112 86),(R (R Z5071 u20 20) u78 78),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2145,(R Z6020 u116 116),Z2145,Z2145⟩,⟨(R u127 Z3153 127),(R Z6730 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4542,(R Z7422 u122 122),(R u65 Z238 65)⟩,⟨(R u26 Z1310 26),(R Z5256 u20 20),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2352,Z6155,Z2352,Z2352⟩,⟨(R u127 Z3294 127),(R (R Z6882 u116 116) u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4827,(R Z7575 u116 116),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u26 Z1507 26),(R Z5504 u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2573 113),Z6320,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3550,Z7032,Z3550,Z3550⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4962 u76 76) u112 112),Z7710,(R u79 Z748 79)⟩,⟨(R u38 Z1875 38),(R Z5824 u112 112),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R Z2884 u40 40),(R Z6567 u122 122),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3767,Z7124,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4142 u78 78),(R Z7255 u82 82),(R u1 Z45 1)⟩,⟨Z1168,(R (R Z5134 u78 78) u112 112),Z1168,Z1168⟩,⟨(R (R Z2183 u108 108) u122 122),Z6055,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3212,(R Z6753 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z328 79),(R Z4714 u112 112),(R Z7495 u88 88),(R u79 Z328 79)⟩,⟨Z1389,(R (R Z5299 u20 20) u112 112),Z1389,Z1389⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6184 u82 82),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3355,(R Z6907 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z557 79),(R Z4879 u112 112),Z7603,(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5639 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6386 u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3613,(R Z7051 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4998 u76 76) u112 112),(R Z7758 u122 122),(R u15 Z766 15)⟩,⟨(R u38 Z1941 38),Z5851,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2961 u122 122),(R Z6600 u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩,⟨Z3829,Z7150,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4226 u20 20),(R (R (R Z7291 u82 82) u116 116) u122 122),(R u65 Z118 65)⟩,⟨Z1235,(R Z5177 u78 78),Z1235,Z1235⟩,⟨(R u44 Z2243 44),Z6095,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3238 63),(R Z6804 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4748 u76 76),(R Z7520 u88 88),(R Z375 u40 40)⟩,⟨Z1429,Z5440,Z1429,Z1429⟩,⟨(R u49 Z2514 49),(R Z6212 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3451,(R (R Z6958 u88 88) u122 122),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z656 79),Z4903,Z7641,(R u79 Z656 79)⟩,⟨(R Z1657 u88 88),Z5692,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2750,Z6442,Z2750,Z2750⟩,⟨Z3649,(R Z7082 u88 88),Z3649,Z3649⟩⟩,⟨⟨Z948,(R Z5035 u76 76),(R Z7812 u116 116),Z948⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5871 u112 112),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u127 Z3045 127),Z6668,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3878,(R (R Z7188 u82 82) u88 88),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4042,(R (R (R Z7214 u82 82) u88 88) u122 122),(R u1 Z8 1)⟩,⟨(R Z1046 u22 22),(R Z5055 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2133,Z5994,Z2133,Z2133⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z6712 u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z194,(R Z4454 u112 112),Z7360,Z194⟩,⟨(R u26 Z1297 26),(R Z5220 u20 20),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2329,Z6131,Z2329,Z2329⟩,⟨(R u63 Z3265 63),Z6837,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4781 u20 20),(R (R Z7554 u88 88) u116 116),(R u65 Z447 65)⟩,⟨Z1490,(R Z5490 u112 112),Z1490,Z1490⟩,⟨(R u113 Z2540 113),Z6272,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3506,(R Z6998 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4932 u20 20) u76 76),(R (R Z7686 u116 116) u122 122),(R u15 Z731 15)⟩,⟨(R u100 Z1797 100),Z5740,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2841 127),Z6540,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3733,Z7108,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4106 u76 76) u112 112),(R (R Z7235 u82 82) u116 116),(R u65 Z32 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5095 u78 78),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u44 Z2149 44),(R Z6026 u122 122),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3164 127),Z6735,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z249,(R Z4634 u112 112),(R Z7443 u122 122),Z249⟩,⟨Z1362,(R Z5262 u20 20),Z1362,Z1362⟩,⟨Z2358,(R Z6160 u116 116),Z2358,Z2358⟩,⟨(R Z3316 u112 112),Z6888,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4836,Z7584,(R (R Z510 u78 78) u90 90)⟩,⟨Z1516,Z5508,Z1516,Z1516⟩,⟨(R u49 Z2597 49),(R Z6347 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3566,(R Z7036 u122 122),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z752 79),(R Z4979 u76 76),(R Z7729 u122 122),(R u79 Z752 79)⟩,⟨Z1917,(R Z5833 u112 112),Z1917,Z1917⟩,⟨(R (R Z2907 u88 88) u116 116),Z6578,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3793,Z7128,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4170 u78 78),(R (R Z7262 u82 82) u116 116),(R u65 Z66 65)⟩,⟨(R Z1177 u88 88),(R Z5141 u78 78),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2187 u122 122),Z6066,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3219,(R Z6760 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z340 79),Z4730,(R Z7501 u88 88),(R u79 Z340 79)⟩,⟨Z1394,(R (R Z5303 u20 20) u112 112),Z1394,Z1394⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),(R Z6192 u82 82),(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,⟨Z3392,(R Z6915 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u44 Z580 44),Z4886,Z7619,(R u44 Z580 44)⟩,⟨Z1606,(R Z5649 u112 112),Z1606,Z1606⟩,⟨(R u49 Z2706 49),(R (R Z6398 u88 88) u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3617,Z7057,Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R Z5004 u76 76),(R Z7766 u116 116),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨(R (R u38 Z1950 38) u40 40),Z5856,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u26 Z2978 26),(R Z6618 u116 116),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3837,(R Z7162 u122 122),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4242 u20 20),(R Z7311 u88 88),(R u65 Z129 65)⟩,⟨Z1273,(R Z5184 u78 78),Z1273,Z1273⟩,⟨(R u44 Z2249 44),(R Z6100 u122 122),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3248 127),Z6810,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4753 u78 78),(R Z7525 u88 88),(R u104 Z386 104)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5447,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2518 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3456,(R Z6968 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4910 u76 76) u78 78),Z7646,(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5698 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2775 u22 22),Z6454,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3670,(R Z7086 u88 88),Z3670,Z3670⟩⟩,⟨⟨Z952,(R Z5039 u76 76),(R Z7817 u122 122),Z952⟩,⟨Z2096,Z5956,Z2096,Z2096⟩,⟨(R u127 Z3056 127),(R Z6690 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3882,(R Z7193 u82 82),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4061 u76 76),(R Z7218 u82 82),(R u1 Z18 1)⟩,⟨(R u86 Z1053 86),(R (R Z5061 u20 20) u78 78),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u44 Z2137 44),Z6006,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3125 63),Z6718,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4498 u112 112),(R Z7400 u88 88),(R u1 Z211 1)⟩,⟨(R u26 Z1301 26),(R (R Z5243 u20 20) u112 112),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2342,Z6136,Z2342,Z2342⟩,⟨(R u63 Z3269 63),(R Z6847 u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z455,Z4801,(R Z7562 u88 88),Z455⟩,⟨Z1496,(R Z5495 u112 112),Z1496,Z1496⟩,⟨(R u49 Z2544 49),(R Z6292 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3524,(R Z7006 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4936 u20 20) u76 76),Z7691,(R u15 Z737 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5745,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u127 Z2850 127),Z6556,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3758,Z7114,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4114 u76 76),(R Z7240 u82 82),(R u1 Z37 1)⟩,⟨Z1130,(R Z5101 u78 78),Z1130,Z1130⟩,⟨Z2153,Z6032,Z2153,Z2153⟩,⟨Z3177,Z6740,Z3177,Z3177⟩⟩,⟨⟨(R Z268 u22 22),Z4662,(R Z7467 u122 122),(R Z268 u22 22)⟩,⟨Z1369,(R Z5266 u20 20),Z1369,Z1369⟩,⟨(R u38 Z2362 38),(R Z6168 u122 122),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3320,Z6893,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z519 15),Z4847,Z7593,(R u15 Z519 15)⟩,⟨(R u86 Z1535 86),(R Z5604 u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2632 113),(R Z6362 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3575,(R Z7040 u82 82),Z3575,Z3575⟩⟩,⟨⟨Z758,(R Z4988 u76 76),Z7737,Z758⟩,⟨(R Z1922 u102 102),(R Z5839 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2929 49),Z6588,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3799,(R Z7134 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z88,(R Z4182 u78 78),(R (R Z7269 u82 82) u116 116),Z88⟩,⟨Z1190,(R Z5147 u78 78),Z1190,Z1190⟩,⟨(R u44 Z2198 44),Z6072,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3226 u122 122),(R Z6779 u88 88),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4738 u76 76),(R Z7506 u88 88),(R u79 Z346 79)⟩,⟨Z1400,(R (R Z5308 u20 20) u112 112),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6198 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3399,(R Z6948 u88 88),Z3399,Z3399⟩⟩,⟨⟨Z586,Z4892,(R Z7629 u122 122),Z586⟩,⟨Z1630,(R Z5659 u112 112),Z1630,Z1630⟩,⟨(R u113 Z2731 113),Z6410,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3632,(R Z7068 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5008 u76 76) u112 112),(R Z7775 u122 122),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2004 104),Z5860,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u26 Z2985 26),Z6624,(R u26 Z2985 26),(R u26 Z2985 26)⟩,⟨Z3858,(R Z7170 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z146,Z4322,(R (R Z7319 u88 88) u122 122),Z146⟩,⟨(R Z1283 u90 90),(R (R Z5188 u78 78) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2258 44),Z6106,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3252 127),Z6816,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4764 u78 78) u112 112),(R (R Z7530 u88 88) u122 122),(R Z400 u88 88)⟩,⟨Z1447,Z5452,Z1447,Z1447⟩,⟨(R u113 Z2526 113),(R Z6228 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3463,Z6972,Z3463,Z3463⟩⟩,⟨⟨Z688,(R (R Z4916 u76 76) u78 78),(R Z7651 u122 122),Z688⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5704 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u86 Z2794 86),(R Z6482 u116 116),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3683,(R Z7093 u88 88),Z3683,Z3683⟩⟩,⟨⟨Z965,(R (R Z5043 u76 76) u112 112),(R Z7842 u122 122),Z965⟩,⟨Z2107,(R Z5962 u82 82),Z2107,Z2107⟩,⟨(R u127 Z3063 127),Z6696,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z3974 u76 76),(R Z7200 u82 82),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4074 u76 76),(R (R Z7224 u82 82) u116 116),(R u65 Z22 65)⟩,⟨Z1065,(R (R Z5067 u20 20) u78 78),Z1065,Z1065⟩,⟨Z2141,Z6015,Z2141,Z2141⟩,⟨(R u63 Z3137 63),Z6723,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4522,(R Z7409 u88 88),(R u65 Z226 65)⟩,⟨(R u26 Z1305 26),(R Z5247 u20 20),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2347,Z6146,Z2347,Z2347⟩,⟨(R u63 Z3273 63),(R Z6862 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4809 u112 112),(R (R Z7566 u88 88) u122 122),(R u26 Z475 26)⟩,⟨(R u26 Z1501 26),Z5500,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2548 49),Z6310,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3542,Z7014,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z744 79),(R Z4958 u76 76),(R Z7696 u122 122),(R u79 Z744 79)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5750,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2860,Z6562,Z2860,Z2860⟩,⟨Z3762,Z7118,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4122 u20 20) u78 78),(R (R Z7247 u82 82) u122 122),(R u1 Z41 1)⟩,⟨Z1153,(R Z5125 u78 78),Z1153,Z1153⟩,⟨Z2167,Z6040,Z2167,Z2167⟩,⟨Z3200,(R Z6747 u122 122),Z3200,Z3200⟩⟩,⟨⟨Z300,Z4686,(R Z7490 u88 88),Z300⟩,⟨Z1376,(R (R Z5294 u20 20) u112 112),Z1376,Z1376⟩,⟨(R u38 Z2366 38),(R Z6176 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3327,(R (R Z6903 u82 82) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z550 79),(R Z4855 u112 112),Z7597,(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5629,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6370 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3591,(R Z7044 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z762 15),(R Z4994 u76 76),(R Z7747 u122 122),(R u15 Z762 15)⟩,⟨(R u38 Z1931 38),(R Z5847 u112 112),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2953 113),Z6595,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3813,(R Z7142 u116 116),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4206 u20 20),(R (R Z7287 u82 82) u116 116),(R u1 Z104 1)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5173 u78 78),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R Z2237 u108 108),(R Z6090 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3232 63),(R Z6797 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z356,(R Z4744 u76 76),(R (R Z7511 u88 88) u122 122),Z356⟩,⟨(R u26 Z1410 26),(R Z5312 u20 20),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u44 Z2466 44),(R Z6203 u82 82),(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3420,(R Z6953 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z621 15),(R Z4899 u112 112),Z7633,(R u15 Z621 15)⟩,⟨(R Z1653 u88 88),(R Z5683 u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2739 113),Z6418,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3641,Z7073,Z3641,Z3641⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5030 u76 76),(R Z7794 u116 116),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 Z2010 104),(R Z5865 u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3025 63),Z6660,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3868,(R Z7175 u82 82),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4353 u112 112),(R Z7331 u122 122),(R (R Z166 u20 20) u36 36)⟩,⟨(R u26 Z1289 26),(R Z5192 u78 78),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6114 u88 88),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3256 127),(R Z6826 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4769 u20 20),(R (R Z7536 u88 88) u116 116),(R u1 Z415 1)⟩,⟨Z1470,(R Z5460 u112 112),Z1470,Z1470⟩,⟨(R u113 Z2531 113),Z6236,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3491,(R Z6981 u122 122),Z3491,Z3491⟩⟩,⟨⟨Z692,(R (R Z4920 u76 76) u78 78),(R Z7664 u116 116),Z692⟩,⟨(R u100 Z1753 100),Z5730,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u63 Z2808 63),Z6494,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3697,Z7097,Z3697,Z3697⟩⟩,⟨⟨Z1004,(R (R Z5047 u76 76) u112 112),(R (R Z7852 u116 116) u122 122),Z1004⟩,⟨Z2113,Z5972,Z2113,Z2113⟩,⟨Z3086,(R Z6702 u116 116),Z3086,Z3086⟩,⟨Z4002,(R (R Z7204 u82 82) u88 88),Z4002,Z4002⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4030,(R (R Z7211 u82 82) u88 88),(R u1 Z4 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R Z5052 u76 76) u112 112),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2128,Z5990,Z2128,Z2128⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z6708 u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u100 Z183 100),Z4364,Z7353,(R u100 Z183 100)⟩,⟨(R u26 Z1294 26),(R Z5216 u20 20),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2326,Z6120,Z2326,Z2326⟩,⟨(R u127 Z3261 127),Z6831,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4778 u20 20),(R (R Z7543 u88 88) u116 116),(R u65 Z440 65)⟩,⟨Z1481,Z5486,Z1481,Z1481⟩,⟨(R u113 Z2536 113),Z6256,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3500,(R Z6991 u122 122),Z3500,Z3500⟩⟩,⟨⟨Z697,(R (R Z4929 u20 20) u76 76),Z7683,Z697⟩,⟨(R Z1788 u36 36),Z5736,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2834 127),Z6536,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3725,Z7105,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4097 u76 76),(R Z7229 u82 82),(R u65 Z28 65)⟩,⟨(R u86 Z1122 86),(R (R Z5072 u20 20) u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2146,Z6022,Z2146,Z2146⟩,⟨(R u127 Z3154 127),(R Z6731 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4546,(R Z7433 u122 122),(R u65 Z239 65)⟩,⟨(R u26 Z1311 26),(R Z5257 u20 20),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u38 Z2353 38),Z6156,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3295 127),(R Z6883 u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4831,(R Z7577 u122 122),(R (R Z507 u76 76) u78 78)⟩,⟨Z1510,(R Z5505 u112 112),Z1510,Z1510⟩,⟨(R (R (R Z2593 u82 82) u116 116) u122 122),Z6326,(R (R (R Z2593 u82 82) u116 116) u122 122),(R (R (R Z2593 u82 82) u116 116) u122 122)⟩,⟨Z3553,(R Z7033 u122 122),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z749 79),(R Z4963 u76 76),(R Z7711 u122 122),(R u79 Z749 79)⟩,⟨Z1886,Z5826,Z1886,Z1886⟩,⟨(R Z2885 u40 40),(R Z6568 u122 122),(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3769,(R Z7125 u116 116),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4146 u78 78),(R (R Z7256 u82 82) u122 122),(R u65 Z62 65)⟩,⟨Z1171,(R Z5135 u78 78),Z1171,Z1171⟩,⟨(R Z2184 u108 108),Z6062,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3213,(R Z6754 u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z331 79),(R Z4718 u112 112),(R Z7497 u88 88),(R u79 Z331 79)⟩,⟨Z1390,(R Z5300 u20 20),Z1390,Z1390⟩,⟨(R (R (R Z2396 u78 78) u102 102) u112 112),(R Z6186 u82 82),(R (R (R Z2396 u78 78) u102 102) u112 112),(R (R (R Z2396 u78 78) u102 102) u112 112)⟩,⟨Z3357,(R Z6909 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R Z562 u76 76),Z4881,(R Z7604 u122 122),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5643 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z6390 u88 88) u116 116),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3614,(R (R Z7052 u82 82) u122 122),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z767 15),(R Z4999 u76 76),(R Z7763 u116 116),(R u15 Z767 15)⟩,⟨(R u38 Z1942 38),Z5852,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u26 Z2972 26),Z6606,(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3830,(R Z7151 u122 122),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4230 u20 20),(R (R Z7292 u82 82) u122 122),(R u65 Z126 65)⟩,⟨(R u26 Z1236 26),(R (R Z5179 u78 78) u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u44 Z2245 44),Z6096,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3239 63),(R (R Z6805 u88 88) u122 122),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4749 u76 76),(R (R Z7521 u88 88) u122 122),(R Z377 u40 40)⟩,⟨Z1438,Z5441,Z1438,Z1438⟩,⟨(R u49 Z2515 49),(R Z6218 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,Z6960,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4904 u20 20) u76 76) u78 78),(R Z7642 u122 122),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5694 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2753,(R Z6446 u122 122),Z2753,Z2753⟩,⟨Z3651,(R Z7083 u88 88),Z3651,Z3651⟩⟩,⟨⟨Z949,(R Z5036 u76 76),Z7813,Z949⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5872,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z3049 127),(R Z6670 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3879,(R Z7189 u82 82),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4046,(R Z7215 u82 82),(R u1 Z9 1)⟩,⟨(R Z1048 u22 22),(R Z5056 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2134,Z5996,Z2134,Z2134⟩,⟨(R (R Z3122 u108 108) u116 116),Z6713,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z200 1),Z4458,(R Z7361 u122 122),(R u1 Z200 1)⟩,⟨(R u26 Z1298 26),(R Z5221 u20 20),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2331,Z6132,Z2331,Z2331⟩,⟨(R u63 Z3266 63),Z6840,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4782 u20 20),(R Z7555 u88 88),(R u65 Z449 65)⟩,⟨Z1491,Z5491,Z1491,Z1491⟩,⟨Z2541,Z6280,Z2541,Z2541⟩,⟨Z3517,Z6999,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4933 u20 20) u76 76) u112 112),(R Z7687 u122 122),(R u15 Z732 15)⟩,⟨(R u100 Z1799 100),Z5741,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2846 127),Z6547,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3735,Z7109,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4109 u76 76),(R Z7236 u82 82),(R u65 Z34 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z5098 u78 78) u112 112),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u44 Z2150 44),(R Z6027 u122 122),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3165 127),Z6736,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u38 Z251 38),Z4646,Z7444,(R u38 Z251 38)⟩,⟨Z1363,(R Z5263 u20 20),Z1363,Z1363⟩,⟨(R u38 Z2359 38),Z6163,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3317,Z6889,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4838,(R Z7587 u122 122),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u26 Z1519 26),(R Z5594 u112 112),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2598 49),(R Z6350 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3569,(R Z7037 u82 82),Z3569,Z3569⟩⟩,⟨⟨(R u79 Z754 79),(R Z4980 u76 76),(R Z7730 u116 116),(R u79 Z754 79)⟩,⟨(R Z1918 u102 102),(R Z5834 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2912,Z6579,Z2912,Z2912⟩,⟨Z3794,Z7129,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4174 u78 78) u112 112),(R Z7263 u82 82),(R u65 Z68 65)⟩,⟨(R Z1179 u88 88),(R (R Z5144 u78 78) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6067,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3223,(R (R Z6761 u82 82) u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4733 u76 76) u78 78),(R Z7502 u88 88),(R u79 Z341 79)⟩,⟨(R u26 Z1395 26),(R Z5304 u20 20),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6194 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3393,(R (R Z6916 u82 82) u122 122),Z3393,Z3393⟩⟩,⟨⟨(R u44 Z581 44),Z4887,(R Z7620 u116 116),(R u44 Z581 44)⟩,⟨Z1627,Z5650,Z1627,Z1627⟩,⟨(R u49 Z2707 49),(R (R Z6400 u88 88) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3618,Z7058,Z3618,Z3618⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5005 u76 76),(R (R Z7767 u116 116) u122 122),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,(R Z5857 u112 112),Z1977,Z1977⟩,⟨(R u26 Z2981 26),(R Z6619 u116 116),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3842,(R Z7167 u116 116),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4246 u20 20),(R Z7312 u88 88),(R u65 Z130 65)⟩,⟨Z1274,(R Z5185 u78 78),Z1274,Z1274⟩,⟨(R u44 Z2252 44),(R Z6102 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3249 127),Z6812,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4755 u78 78),(R Z7527 u88 88),(R u104 Z392 104)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5448,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2522 49),(R (R Z6223 u82 82) u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3458,Z6969,Z3458,Z3458⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4913 u76 76) u78 78),Z7648,(R Z669 u78 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5700,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u86 Z2783 86),Z6455,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3679,(R Z7087 u88 88),Z3679,Z3679⟩⟩,⟨⟨Z960,(R Z5040 u76 76),(R Z7839 u122 122),Z960⟩,⟨Z2099,Z5958,Z2099,Z2099⟩,⟨(R u127 Z3057 127),(R Z6691 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3883,(R Z7194 u82 82),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4062 u76 76),(R Z7219 u82 82),(R u65 Z19 65)⟩,⟨(R u86 Z1057 86),(R (R Z5062 u20 20) u78 78),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u44 Z2138 44),Z6007,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3126 63),Z6719,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4502,(R Z7401 u88 88),(R u1 Z213 1)⟩,⟨(R u26 Z1302 26),(R Z5244 u20 20),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2343,Z6138,Z2343,Z2343⟩,⟨(R u63 Z3270 63),(R Z6855 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z459,Z4802,(R (R Z7563 u88 88) u122 122),Z459⟩,⟨Z1497,Z5496,Z1497,Z1497⟩,⟨(R u49 Z2545 49),(R Z6296 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3525,(R Z7008 u122 122),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z741 15),(R Z4953 u76 76),Z7693,(R u15 Z741 15)⟩,⟨(R u100 Z1848 100),(R Z5747 u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2852 127),(R Z6558 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3759,(R Z7115 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4115 u76 76),(R Z7244 u82 82),(R u1 Z38 1)⟩,⟨Z1132,(R Z5120 u78 78),Z1132,Z1132⟩,⟨Z2154,(R Z6034 u82 82),Z2154,Z2154⟩,⟨Z3182,Z6744,Z3182,Z3182⟩⟩,⟨⟨(R u86 Z276 86),Z4668,(R Z7486 u116 116),(R u86 Z276 86)⟩,⟨Z1370,(R Z5267 u20 20),Z1370,Z1370⟩,⟨(R u38 Z2363 38),(R Z6170 u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3324,(R Z6898 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z524 15),Z4848,(R Z7594 u116 116),(R u15 Z524 15)⟩,⟨(R u86 Z1541 86),Z5605,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2633 113),(R Z6364 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3578,(R Z7041 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z759 15),(R Z4989 u76 76),Z7744,(R u15 Z759 15)⟩,⟨Z1923,Z5840,Z1923,Z1923⟩,⟨(R u49 Z2932 49),(R Z6590 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3800,Z7135,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4186 u78 78),(R Z7270 u82 82),(R u1 Z90 1)⟩,⟨Z1191,(R (R Z5168 u78 78) u112 112),Z1191,Z1191⟩,⟨Z2229,Z6078,Z2229,Z2229⟩,⟨Z3227,(R Z6794 u88 88),Z3227,Z3227⟩⟩,⟨⟨Z349,(R Z4739 u76 76),(R Z7508 u88 88),Z349⟩,⟨Z1404,(R (R Z5309 u20 20) u112 112),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6199 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3403,(R Z6949 u88 88),Z3403,Z3403⟩⟩,⟨⟨Z618,(R Z4894 u112 112),(R Z7630 u116 116),Z618⟩,⟨Z1631,Z5660,Z1631,Z1631⟩,⟨(R u113 Z2732 113),Z6412,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3633,Z7069,Z3633,Z3633⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5009 u76 76),(R Z7791 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2006 104),Z5862,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2986,(R Z6626 u122 122),Z2986,Z2986⟩,⟨Z3860,(R (R Z7171 u116 116) u122 122),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4326,Z7320,(R Z163 u36 36)⟩,⟨(R Z1285 u90 90),(R (R Z5189 u78 78) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2261 44),Z6108,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3253 127),(R Z6817 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z406,(R Z4765 u78 78),(R Z7531 u88 88),Z406⟩,⟨Z1465,Z5453,Z1465,Z1465⟩,⟨(R u113 Z2527 113),(R (R Z6230 u82 82) u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,Z6974,Z3465,Z3465⟩⟩,⟨⟨Z689,(R (R (R Z4917 u76 76) u78 78) u112 112),Z7658,Z689⟩,⟨Z1712,Z5705,Z1712,Z1712⟩,⟨(R u86 Z2797 86),(R Z6484 u116 116),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3684,(R (R Z7094 u88 88) u122 122),Z3684,Z3684⟩⟩,⟨⟨Z966,(R Z5044 u76 76),(R Z7849 u116 116),Z966⟩,⟨Z2108,(R Z5964 u82 82),Z2108,Z2108⟩,⟨Z3068,(R Z6698 u122 122),Z3068,Z3068⟩,⟨(R Z3978 u78 78),(R (R Z7201 u82 82) u122 122),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4075 u76 76),(R Z7225 u82 82),(R u65 Z23 65)⟩,⟨Z1075,(R (R Z5068 u20 20) u78 78),Z1075,Z1075⟩,⟨Z2142,Z6016,Z2142,Z2142⟩,⟨(R u63 Z3140 63),Z6727,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4530,Z7411,(R u65 Z227 65)⟩,⟨(R u26 Z1306 26),(R Z5251 u20 20),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2348,Z6147,Z2348,Z2348⟩,⟨(R u63 Z3274 63),(R Z6873 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u26 Z476 26),Z4810,Z7567,(R u26 Z476 26)⟩,⟨Z1503,Z5501,Z1503,Z1503⟩,⟨(R u49 Z2549 49),Z6312,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3545,(R Z7015 u122 122),Z3545,Z3545⟩⟩,⟨⟨(R u79 Z745 79),(R Z4959 u76 76),Z7701,(R u79 Z745 79)⟩,⟨Z1871,Z5751,Z1871,Z1871⟩,⟨Z2872,Z6563,Z2872,Z2872⟩,⟨Z3763,Z7119,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4123 u20 20) u78 78),(R Z7249 u82 82),(R u1 Z42 1)⟩,⟨Z1154,(R Z5126 u78 78),Z1154,Z1154⟩,⟨Z2169,(R Z6046 u88 88),Z2169,Z2169⟩,⟨Z3201,(R (R Z6750 u82 82) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z308 15),(R Z4694 u112 112),(R Z7491 u88 88),(R u15 Z308 15)⟩,⟨Z1381,(R Z5295 u20 20),Z1381,Z1381⟩,⟨Z2367,(R (R Z6178 u82 82) u88 88),Z2367,Z2367⟩,⟨Z3328,(R Z6904 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z551 79),Z4856,Z7599,(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5634 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2645 u116 116),(R Z6372 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3593,(R Z7045 u82 82),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z763 15),(R Z4995 u76 76),Z7755,(R u15 Z763 15)⟩,⟨(R u38 Z1932 38),(R Z5848 u112 112),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2955 113),Z6596,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3817,(R Z7144 u122 122),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4209 u20 20),(R Z7288 u82 82),(R u65 Z115 65)⟩,⟨(R (R Z1204 u20 20) u22 22),(R (R Z5174 u78 78) u112 112),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R Z2238 u108 108),(R Z6091 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3233 63),(R Z6798 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z359,(R Z4745 u76 76),(R Z7512 u88 88),Z359⟩,⟨Z1413,Z5432,Z1413,Z1413⟩,⟨(R Z2478 u40 40),(R Z6204 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3432,(R Z6955 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z622 15),(R Z4900 u112 112),Z7635,(R u15 Z622 15)⟩,⟨(R Z1654 u88 88),(R Z5689 u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2743 113),Z6426,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3642,(R Z7079 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z917,(R (R Z5032 u76 76) u112 112),(R (R Z7795 u116 116) u122 122),Z917⟩,⟨(R u104 Z2013 104),Z5868,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z3031 63),(R Z6662 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3873,(R Z7176 u82 82),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4354 u112 112),Z7333,(R (R Z167 u20 20) u36 36)⟩,⟨(R u26 Z1290 26),(R Z5209 u20 20),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2295,(R Z6116 u88 88),Z2295,Z2295⟩,⟨(R u127 Z3257 127),Z6827,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4771 u20 20),(R Z7537 u88 88),(R u1 Z426 1)⟩,⟨Z1471,Z5461,Z1471,Z1471⟩,⟨(R u113 Z2532 113),(R Z6240 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3493,Z6982,Z3493,Z3493⟩⟩,⟨⟨Z693,(R (R Z4922 u20 20) u76 76),Z7665,Z693⟩,⟨(R Z1763 u102 102),Z5731,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u63 Z2811 63),(R Z6530 u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3699,Z7098,Z3699,Z3699⟩⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z5048 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2115,(R Z5976 u88 88),Z2115,Z2115⟩,⟨(R u44 Z3087 44),(R Z6703 u116 116),(R u44 Z3087 44),(R u44 Z3087 44)⟩,⟨Z4006,(R (R Z7205 u82 82) u88 88),Z4006,Z4006⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4034 u112 112),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u1 Z5 1)⟩,⟨Z1023,(R (R Z5053 u76 76) u112 112),Z1023,Z1023⟩,⟨Z2130,Z5991,Z2130,Z2130⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6710 u122 122),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u100 Z186 100),Z4366,Z7354,(R u100 Z186 100)⟩,⟨(R u26 Z1295 26),(R (R Z5218 u20 20) u112 112),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2327,Z6128,Z2327,Z2327⟩,⟨(R u127 Z3263 127),Z6835,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4779 u20 20),(R Z7544 u88 88),(R u65 Z441 65)⟩,⟨Z1482,Z5488,Z1482,Z1482⟩,⟨(R u113 Z2537 113),Z6260,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3501,Z6993,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4930 u20 20) u76 76),(R Z7684 u122 122),(R u15 Z726 15)⟩,⟨(R Z1789 u36 36),Z5737,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2837 127),Z6538,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3729,(R Z7106 u122 122),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4098 u76 76),(R Z7230 u82 82),(R u65 Z29 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5089 u78 78),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u44 Z2147 44),Z6023,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3162 127),Z6733,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z244,Z4548,Z7434,Z244⟩,⟨Z1341,(R Z5260 u20 20),Z1341,Z1341⟩,⟨(R u38 Z2356 38),(R Z6158 u116 116),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3297 127),(R Z6884 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4834 u112 112),Z7578,(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u26 Z1512 26),Z5506,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2594,Z6328,Z2594,Z2594⟩,⟨Z3563,(R Z7034 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z750 79),(R Z4964 u76 76),(R Z7727 u116 116),(R u79 Z750 79)⟩,⟨Z1897,(R Z5828 u112 112),Z1897,Z1897⟩,⟨(R u104 Z2888 104),Z6571,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3773,Z7126,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4158 u78 78),(R Z7257 u82 82),(R u65 Z63 65)⟩,⟨Z1174,(R Z5136 u78 78),Z1174,Z1174⟩,⟨(R (R Z2185 u108 108) u122 122),Z6063,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3217,(R Z6755 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z334 79),Z4722,(R (R Z7498 u88 88) u116 116),(R u79 Z334 79)⟩,⟨Z1392,(R Z5301 u20 20),Z1392,Z1392⟩,⟨(R (R (R Z2398 u78 78) u102 102) u112 112),(R Z6187 u82 82),(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R (R Z2398 u78 78) u102 102) u112 112)⟩,⟨Z3359,(R Z6913 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u44 Z574 44),Z4883,(R Z7609 u116 116),(R u44 Z574 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5647 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z6392 u88 88) u116 116),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3615,(R Z7054 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z768 15),(R Z5000 u76 76),Z7764,(R u15 Z768 15)⟩,⟨(R u38 Z1943 38),(R Z5853 u112 112),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u26 Z2975 26),Z6608,(R u26 Z2975 26),(R u26 Z2975 26)⟩,⟨Z3831,Z7159,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4234 u20 20),Z7297,(R u65 Z127 65)⟩,⟨Z1248,(R Z5181 u78 78),Z1248,Z1248⟩,⟨(R u44 Z2246 44),(R Z6098 u122 122),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3242 63),Z6808,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4750 u76 76),(R Z7522 u88 88),(R Z378 u40 40)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5442,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2516 49),(R Z6219 u82 82),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3454,Z6961,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4906 u76 76) u78 78),Z7643,(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5696,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2755,(R Z6448 u122 122),Z2755,Z2755⟩,⟨Z3663,(R Z7084 u88 88),Z3663,Z3663⟩⟩,⟨⟨Z950,(R Z5037 u76 76),(R Z7815 u116 116),Z950⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z5954,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u127 Z3050 127),(R Z6671 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3880,(R Z7190 u82 82),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4050 u76 76) u78 78),(R Z7216 u82 82),(R u1 Z10 1)⟩,⟨(R u86 Z1051 86),(R (R Z5058 u20 20) u78 78),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2135,Z5999,Z2135,Z2135⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z6714 u82 82),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z201 1),Z4462,(R Z7394 u122 122),(R u1 Z201 1)⟩,⟨(R u26 Z1299 26),(R Z5235 u20 20),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2339,Z6134,Z2339,Z2339⟩,⟨(R u63 Z3267 63),Z6844,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4783 u20 20),(R (R Z7556 u88 88) u122 122),(R u65 Z450 65)⟩,⟨Z1494,Z5492,Z1494,Z1494⟩,⟨(R u49 Z2542 49),Z6288,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3519,(R Z7000 u122 122),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4934 u20 20) u76 76),Z7688,(R u15 Z734 15)⟩,⟨(R u100 Z1800 100),(R Z5743 u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2847 127),Z6548,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3739,Z7110,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z35,(R Z4110 u76 76),(R (R Z7237 u82 82) u122 122),Z35⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z5099 u78 78),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u44 Z2151 44),(R Z6028 u122 122),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3166 127),Z6737,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u38 Z256 38),Z4652,Z7445,(R u38 Z256 38)⟩,⟨Z1364,(R (R Z5264 u20 20) u112 112),Z1364,Z1364⟩,⟨Z2360,Z6164,Z2360,Z2360⟩,⟨Z3318,Z6890,Z3318,Z3318⟩⟩,⟨⟨Z512,(R Z4845 u112 112),Z7588,Z512⟩,⟨(R u86 Z1528 86),Z5596,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2608 49),(R Z6354 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3572,(R Z7038 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z755 79),(R Z4984 u76 76),(R (R Z7731 u116 116) u122 122),(R u79 Z755 79)⟩,⟨(R Z1919 u102 102),Z5835,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2920 49),Z6580,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3795,Z7131,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4176 u78 78) u112 112),(R (R Z7264 u82 82) u122 122),(R u65 Z70 65)⟩,⟨(R Z1180 u88 88),(R Z5145 u78 78),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2189,Z6068,Z2189,Z2189⟩,⟨(R Z3224 u122 122),(R Z6762 u82 82),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4734 u20 20) u76 76),(R Z7503 u88 88),(R u79 Z343 79)⟩,⟨(R u26 Z1397 26),(R Z5305 u20 20),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6195 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3395,(R Z6946 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u44 Z583 44),(R Z4890 u112 112),(R Z7622 u122 122),(R u44 Z583 44)⟩,⟨Z1628,Z5652,Z1628,Z1628⟩,⟨(R u49 Z2719 49),Z6402,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3619,(R Z7065 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5006 u76 76),(R Z7768 u122 122),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2001 u40 40),(R Z5858 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u26 Z2983 26),(R Z6620 u116 116),(R u26 Z2983 26),(R u26 Z2983 26)⟩,⟨Z3847,Z7168,Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z139,(R Z4250 u20 20),(R Z7316 u88 88),Z139⟩,⟨Z1280,(R Z5186 u78 78),Z1280,Z1280⟩,⟨(R u44 Z2254 44),(R Z6103 u82 82),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3250 127),Z6814,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4757 u78 78),(R (R Z7528 u88 88) u116 116),(R u104 Z394 104)⟩,⟨(R Z1445 u76 76),(R Z5450 u112 112),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2524 49),(R Z6226 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,(R Z6970 u122 122),Z3460,Z3460⟩⟩,⟨⟨Z676,(R (R Z4914 u76 76) u78 78),(R Z7649 u116 116),Z676⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5702 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u86 Z2788 86),Z6458,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3680,(R Z7091 u88 88),Z3680,Z3680⟩⟩,⟨⟨Z961,(R Z5041 u76 76),(R Z7840 u116 116),Z961⟩,⟨Z2104,Z5959,Z2104,Z2104⟩,⟨(R u127 Z3061 127),(R Z6692 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3886,(R Z7196 u82 82),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4069 u76 76),(R Z7221 u82 82),(R u65 Z20 65)⟩,⟨(R u86 Z1058 86),(R (R Z5065 u20 20) u78 78),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u44 Z2139 44),Z6008,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3127 63),Z6720,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4503,(R Z7402 u88 88),(R u65 Z221 65)⟩,⟨(R u26 Z1303 26),(R Z5245 u20 20),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2344,Z6139,Z2344,Z2344⟩,⟨(R u63 Z3271 63),(R Z6860 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u26 Z465 26),Z4806,(R (R Z7564 u88 88) u116 116),(R u26 Z465 26)⟩,⟨Z1499,Z5497,Z1499,Z1499⟩,⟨(R u49 Z2546 49),Z6298,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3536,Z7012,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z742 79),(R Z4954 u76 76),(R Z7694 u116 116),(R u79 Z742 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5748 u112 112),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2855,(R Z6559 u116 116),Z2855,Z2855⟩,⟨Z3760,Z7116,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4118 u76 76),(R (R Z7245 u82 82) u116 116),(R u1 Z39 1)⟩,⟨Z1135,(R (R Z5123 u78 78) u112 112),Z1135,Z1135⟩,⟨Z2155,(R Z6035 u82 82),Z2155,Z2155⟩,⟨Z3194,(R Z6745 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u86 Z285 86),(R Z4678 u112 112),(R Z7488 u122 122),(R u86 Z285 86)⟩,⟨Z1371,(R (R Z5288 u20 20) u112 112),Z1371,Z1371⟩,⟨Z2364,(R Z6172 u82 82),Z2364,Z2364⟩,⟨Z3325,Z6899,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z525 15),Z4852,Z7595,(R u15 Z525 15)⟩,⟨(R (R Z1549 u78 78) u90 90),Z5606,(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u113 Z2634 113),(R Z6366 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3579,(R Z7042 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z760 15),(R Z4990 u76 76),(R Z7745 u116 116),(R u15 Z760 15)⟩,⟨(R u38 Z1929 38),Z5841,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2935,(R Z6591 u116 116),Z2935,Z2935⟩,⟨Z3810,(R Z7136 u122 122),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4194 u20 20),(R (R Z7271 u82 82) u122 122),(R u1 Z91 1)⟩,⟨Z1192,(R Z5169 u78 78),Z1192,Z1192⟩,⟨Z2230,Z6080,Z2230,Z2230⟩,⟨(R Z3228 u122 122),(R Z6795 u88 88),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z353,(R Z4740 u76 76),(R (R Z7509 u88 88) u116 116),Z353⟩,⟨(R u26 Z1406 26),(R Z5310 u20 20),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6200 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3417,(R Z6950 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z619 15),Z4896,(R (R Z7631 u116 116) u122 122),(R u15 Z619 15)⟩,⟨Z1644,Z5661,Z1644,Z1644⟩,⟨(R u113 Z2733 113),Z6414,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3637,Z7071,Z3637,Z3637⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5010 u76 76),Z7792,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2007 104),(R Z5863 u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3018,(R Z6627 u122 122),Z3018,Z3018⟩,⟨Z3861,(R Z7172 u122 122),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4346,Z7321,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1286 u90 90),(R Z5190 u78 78),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6110,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3254 127),Z6819,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4766 u78 78),(R Z7533 u88 88),(R u1 Z408 1)⟩,⟨Z1468,Z5457,Z1468,Z1468⟩,⟨(R u113 Z2529 113),(R (R Z6231 u82 82) u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3488,Z6978,Z3488,Z3488⟩⟩,⟨⟨Z690,(R (R Z4918 u76 76) u78 78),(R Z7659 u122 122),Z690⟩,⟨(R Z1736 u36 36),Z5707,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2800 u102 102),Z6486,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3686,Z7095,Z3686,Z3686⟩⟩,⟨⟨Z967,(R Z5045 u76 76),(R (R Z7850 u116 116) u122 122),Z967⟩,⟨Z2110,Z5968,Z2110,Z2110⟩,⟨Z3071,(R Z6699 u122 122),Z3071,Z3071⟩,⟨(R Z3982 u20 20),(R (R Z7202 u82 82) u88 88),(R Z3982 u20 20),(R Z3982 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4077 u76 76),(R (R Z7226 u82 82) u122 122),(R u65 Z24 65)⟩,⟨(R u86 Z1110 86),(R (R (R Z5069 u20 20) u78 78) u112 112),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2143,(R Z6018 u116 116),Z2143,Z2143⟩,⟨(R u127 Z3151 127),(R Z6728 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4534,Z7412,(R u65 Z232 65)⟩,⟨(R u26 Z1307 26),(R (R Z5254 u20 20) u112 112),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u38 Z2350 38),Z6148,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3291 127),(R Z6880 u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4811,Z7568,(R u26 Z478 26)⟩,⟨Z1504,Z5502,Z1504,Z1504⟩,⟨(R u49 Z2550 49),Z6314,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3546,(R Z7026 u122 122),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z746 79),(R Z4960 u76 76),(R Z7704 u122 122),(R u79 Z746 79)⟩,⟨(R u38 Z1873 38),Z5752,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2882 u40 40),Z6564,(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3764,Z7120,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4130 u78 78),(R Z7253 u82 82),(R u1 Z43 1)⟩,⟨Z1155,(R Z5127 u78 78),Z1155,Z1155⟩,⟨Z2171,Z6050,Z2171,Z2171⟩,⟨Z3203,(R Z6751 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z309 15),Z4698,(R Z7492 u88 88),(R u15 Z309 15)⟩,⟨Z1382,(R Z5296 u20 20),Z1382,Z1382⟩,⟨(R u38 Z2368 38),(R (R Z6180 u82 82) u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3351,(R Z6905 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z555 79),Z4857,Z7601,(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5635,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2668 u36 36),(R Z6378 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3595,(R Z7049 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z764 15),(R Z4996 u76 76),(R Z7756 u116 116),(R u15 Z764 15)⟩,⟨(R u38 Z1933 38),(R Z5849 u112 112),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2956 113),(R Z6598 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3823,Z7148,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4210 u20 20),(R (R Z7289 u82 82) u122 122),(R u65 Z116 65)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5175 u78 78),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R Z2240 u108 108),(R Z6092 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3234 63),(R Z6800 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z364,(R Z4746 u76 76),(R Z7514 u88 88),Z364⟩,⟨Z1425,Z5436,Z1425,Z1425⟩,⟨(R u49 Z2509 49),(R Z6210 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3434,(R (R Z6956 u88 88) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z630 15),Z4901,Z7639,(R u15 Z630 15)⟩,⟨Z1655,Z5690,Z1655,Z1655⟩,⟨(R u113 Z2744 113),Z6428,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3644,Z7080,Z3644,Z3644⟩⟩,⟨⟨(R Z940 u20 20),(R Z5033 u76 76),(R Z7796 u122 122),(R Z940 u20 20)⟩,⟨Z2029,(R Z5869 u112 112),Z2029,Z2029⟩,⟨(R u63 Z3036 63),(R Z6663 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3874,(R Z7177 u82 82),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4355 u112 112),(R Z7342 u122 122),(R u100 Z174 100)⟩,⟨(R u26 Z1291 26),(R Z5210 u20 20),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2300,Z6117,Z2300,Z2300⟩,⟨(R u127 Z3258 127),(R Z6828 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z429,(R Z4772 u20 20),(R (R Z7538 u88 88) u122 122),Z429⟩,⟨Z1478,Z5462,Z1478,Z1478⟩,⟨(R u113 Z2533 113),Z6242,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3495,Z6984,Z3495,Z3495⟩⟩,⟨⟨Z694,(R (R Z4924 u20 20) u76 76),(R Z7666 u122 122),Z694⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨(R u63 Z2814 63),(R Z6532 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3703,Z7101,Z3703,Z3703⟩⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5049 u76 76),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2116,Z5978,Z2116,Z2116⟩,⟨(R u44 Z3088 44),(R Z6704 u116 116),(R u44 Z3088 44),(R u44 Z3088 44)⟩,⟨Z4018,(R (R Z7206 u82 82) u88 88),Z4018,Z4018⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4038,(R (R Z7213 u82 82) u88 88),(R u1 Z6 1)⟩,⟨(R Z1044 u22 22),(R Z5054 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2131,Z5992,Z2131,Z2131⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6711 u122 122),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R Z188 u76 76),Z4426,(R Z7359 u116 116),(R Z188 u76 76)⟩,⟨(R u26 Z1296 26),(R Z5219 u20 20),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2328,Z6130,Z2328,Z2328⟩,⟨Z3264,(R Z6836 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4780 u20 20) u112 112),(R (R Z7545 u88 88) u122 122),(R u65 Z446 65)⟩,⟨Z1483,Z5489,Z1483,Z1483⟩,⟨(R u113 Z2538 113),Z6264,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3505,Z6997,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4931 u20 20) u76 76),(R Z7685 u116 116),(R u15 Z727 15)⟩,⟨(R u100 Z1796 100),(R Z5739 u112 112),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2840 127),Z6539,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3730,Z7107,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4100 u76 76),(R Z7234 u82 82),(R u65 Z31 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5091 u78 78),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u44 Z2148 44),Z6024,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3163 127),(R Z6734 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z247,Z4550,Z7440,Z247⟩,⟨Z1361,(R Z5261 u20 20),Z1361,Z1361⟩,⟨(R u38 Z2357 38),(R Z6159 u116 116),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3299 127),(R Z6887 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4835,Z7580,(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1513 26),Z5507,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2595 49),(R Z6346 u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3564,(R (R Z7035 u116 116) u122 122),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z751 79),(R Z4965 u76 76),Z7728,(R u79 Z751 79)⟩,⟨Z1911,(R Z5832 u112 112),Z1911,Z1911⟩,⟨(R u104 Z2899 104),Z6572,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3774,(R Z7127 u122 122),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4166 u78 78),(R Z7261 u82 82),(R u65 Z65 65)⟩,⟨(R Z1176 u88 88),(R Z5137 u78 78),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6064,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3218,(R Z6756 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z335 79),Z4726,(R (R Z7500 u88 88) u122 122),(R u79 Z335 79)⟩,⟨Z1393,(R Z5302 u20 20),Z1393,Z1393⟩,⟨(R (R Z2399 u78 78) u102 102),(R Z6190 u82 82),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3378,(R (R Z6914 u82 82) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u44 Z575 44),(R Z4885 u112 112),(R Z7611 u122 122),(R u44 Z575 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5648 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,(R Z6394 u88 88),Z2700,Z2700⟩,⟨Z3616,Z7056,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z792 79),(R Z5001 u76 76),(R Z7765 u122 122),(R u79 Z792 79)⟩,⟨(R u38 Z1944 38),Z5855,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2977,Z6616,Z2977,Z2977⟩,⟨Z3832,(R Z7160 u116 116),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4238 u20 20) u112 112),(R Z7310 u88 88),(R u65 Z128 65)⟩,⟨Z1261,(R (R Z5183 u78 78) u112 112),Z1261,Z1261⟩,⟨(R u44 Z2248 44),(R Z6099 u122 122),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3247 63),Z6809,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4751 u20 20) u78 78),(R Z7523 u88 88),(R u104 Z383 104)⟩,⟨(R Z1442 u90 90),Z5443,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2517 49),(R Z6220 u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3455,Z6967,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4909 u76 76) u78 78),Z7644,(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5697,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2767 38),Z6450,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3668,(R Z7085 u88 88),Z3668,Z3668⟩⟩,⟨⟨Z951,(R (R Z5038 u76 76) u112 112),(R (R Z7816 u116 116) u122 122),Z951⟩,⟨Z2083,Z5955,Z2083,Z2083⟩,⟨(R u127 Z3051 127),(R Z6672 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3881,(R Z7191 u82 82),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4054 u20 20) u76 76),(R Z7217 u82 82),(R u1 Z15 1)⟩,⟨(R u86 Z1052 86),(R (R Z5060 u20 20) u78 78),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2136,Z6000,Z2136,Z2136⟩,⟨Z3124,(R Z6717 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z206 1),Z4470,(R Z7395 u116 116),(R u1 Z206 1)⟩,⟨(R u26 Z1300 26),(R Z5236 u20 20),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2341,Z6135,Z2341,Z2341⟩,⟨(R u63 Z3268 63),Z6846,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4800,(R (R Z7561 u88 88) u116 116),(R u65 Z452 65)⟩,⟨Z1495,Z5493,Z1495,Z1495⟩,⟨(R u49 Z2543 49),(R Z6290 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3521,Z7005,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4935 u20 20) u76 76),Z7689,(R u15 Z735 15)⟩,⟨Z1817,Z5744,Z1817,Z1817⟩,⟨(R u127 Z2849 127),Z6555,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3756,Z7112,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4111 u76 76),(R Z7238 u82 82),(R u1 Z36 1)⟩,⟨Z1129,(R Z5100 u78 78),Z1129,Z1129⟩,⟨(R u44 Z2152 44),Z6030,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3175,Z6738,Z3175,Z3175⟩⟩,⟨⟨(R u38 Z262 38),(R Z4660 u112 112),Z7451,(R u38 Z262 38)⟩,⟨Z1366,(R Z5265 u20 20),Z1366,Z1366⟩,⟨Z2361,(R Z6166 u122 122),Z2361,Z2361⟩,⟨Z3319,Z6891,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z518 15),Z4846,Z7589,(R u15 Z518 15)⟩,⟨Z1530,Z5601,Z1530,Z1530⟩,⟨(R u49 Z2610 49),(R Z6361 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3574,(R (R Z7039 u82 82) u88 88),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4987 u76 76) u112 112),(R Z7732 u122 122),(R u79 Z757 79)⟩,⟨(R Z1920 u102 102),Z5837,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2921 49),Z6587,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3797,Z7133,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4178 u78 78),(R Z7268 u82 82),(R Z87 u82 82)⟩,⟨Z1181,(R Z5146 u78 78),Z1181,Z1181⟩,⟨(R u44 Z2191 44),Z6070,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3225 u122 122),(R (R Z6763 u82 82) u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4736 u76 76),(R Z7504 u88 88),(R u79 Z344 79)⟩,⟨(R u26 Z1398 26),(R (R Z5307 u20 20) u112 112),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6196 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3397,(R Z6947 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u44 Z585 44),Z4891,(R Z7627 u116 116),(R u44 Z585 44)⟩,⟨Z1629,Z5656,Z1629,Z1629⟩,⟨(R u113 Z2727 113),Z6408,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3620,(R Z7067 u122 122),Z3620,Z3620⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5007 u76 76),Z7772,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2002 u40 40),(R Z5859 u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u26 Z2984 26),Z6622,(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3854,(R Z7169 u122 122),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,Z4318,(R Z7318 u88 88),Z141⟩,⟨(R Z1282 u90 90),(R (R Z5187 u78 78) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2255 44),(R Z6104 u82 82),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3251 127),(R Z6815 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4761 u78 78),(R Z7529 u88 88),(R u104 Z397 104)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5451,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2525 113),(R Z6227 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3462,Z6971,Z3462,Z3462⟩⟩,⟨⟨Z682,(R (R Z4915 u76 76) u78 78),Z7650,Z682⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5703 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u86 Z2792 86),Z6460,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3682,(R (R Z7092 u88 88) u116 116),Z3682,Z3682⟩⟩,⟨⟨Z964,(R Z5042 u76 76),(R (R Z7841 u116 116) u122 122),Z964⟩,⟨Z2105,Z5960,Z2105,Z2105⟩,⟨(R u127 Z3062 127),Z6693,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3931,(R Z7198 u82 82),Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4071 u76 76),(R Z7223 u82 82),(R u65 Z21 65)⟩,⟨(R u86 Z1059 86),(R (R Z5066 u20 20) u78 78),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u44 Z2140 44),Z6014,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3128 63),Z6721,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4506,(R (R Z7408 u88 88) u116 116),(R u65 Z225 65)⟩,⟨(R u26 Z1304 26),(R Z5246 u20 20),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2345,Z6140,Z2345,Z2345⟩,⟨(R u63 Z3272 63),Z6861,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4807,(R (R (R Z7565 u88 88) u116 116) u122 122),(R u26 Z471 26)⟩,⟨Z1500,(R Z5499 u112 112),Z1500,Z1500⟩,⟨(R u49 Z2547 49),Z6302,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3539,(R Z7013 u116 116),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z743 79),(R Z4955 u76 76),Z7695,(R u79 Z743 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5749 u112 112),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2859,(R Z6560 u116 116),Z2859,Z2859⟩,⟨Z3761,(R Z7117 u122 122),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4121 u20 20) u78 78),(R Z7246 u82 82),(R u1 Z40 1)⟩,⟨Z1142,(R Z5124 u78 78),Z1142,Z1142⟩,⟨Z2156,(R Z6036 u82 82),Z2156,Z2156⟩,⟨Z3199,Z6746,Z3199,Z3199⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4682,(R Z7489 u88 88),(R (R Z295 u78 78) u102 102)⟩,⟨Z1375,(R Z5292 u20 20),Z1375,Z1375⟩,⟨(R u38 Z2365 38),(R Z6174 u82 82),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3326,(R Z6900 u122 122),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z531 15),Z4853,(R Z7596 u122 122),(R u15 Z531 15)⟩,⟨Z1553,(R Z5628 u112 112),Z1553,Z1553⟩,⟨(R u113 Z2635 113),(R Z6368 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3589,(R Z7043 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z761 15),(R Z4991 u76 76),Z7746,(R u15 Z761 15)⟩,⟨(R u38 Z1930 38),(R Z5843 u112 112),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2952 113),(R Z6592 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3811,Z7141,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4202 u20 20),(R (R Z7280 u82 82) u116 116),(R u1 Z92 1)⟩,⟨Z1202,(R Z5170 u78 78),Z1202,Z1202⟩,⟨(R Z2236 u108 108),Z6088,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3229 u122 122),(R Z6796 u88 88),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z354,(R Z4743 u76 76),(R Z7510 u88 88),Z354⟩,⟨(R u26 Z1407 26),(R Z5311 u20 20),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6202 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3418,(R Z6951 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z620 15),(R Z4898 u112 112),(R Z7632 u122 122),(R u15 Z620 15)⟩,⟨Z1645,Z5662,Z1645,Z1645⟩,⟨(R u113 Z2738 113),Z6416,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3639,Z7072,Z3639,Z3639⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5011 u76 76),(R Z7793 u122 122),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2009 104),(R Z5864 u112 112),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3024 63),(R Z6628 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3866,(R (R Z7174 u82 82) u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4350,Z7322,(R (R Z165 u20 20) u36 36)⟩,⟨Z1287,(R Z5191 u78 78),Z1287,Z1287⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6112,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3255 127),Z6821,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4767 u78 78),(R Z7535 u88 88),(R u1 Z414 1)⟩,⟨Z1469,Z5458,Z1469,Z1469⟩,⟨(R u113 Z2530 113),(R (R Z6232 u82 82) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3489,Z6980,Z3489,Z3489⟩⟩,⟨⟨Z691,(R (R Z4919 u76 76) u78 78),Z7663,Z691⟩,⟨(R u100 Z1752 100),(R Z5728 u112 112),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2806,(R Z6490 u122 122),Z2806,Z2806⟩,⟨Z3688,Z7096,Z3688,Z3688⟩⟩,⟨⟨Z969,(R Z5046 u76 76),(R Z7851 u122 122),Z969⟩,⟨Z2112,Z5970,Z2112,Z2112⟩,⟨(R u44 Z3085 44),(R Z6700 u122 122),(R u44 Z3085 44),(R u44 Z3085 44)⟩,⟨Z3990,(R (R Z7203 u82 82) u88 88),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4078 u76 76),(R Z7227 u82 82),(R u65 Z25 65)⟩,⟨(R u86 Z1111 86),(R (R Z5070 u20 20) u78 78),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2144,(R Z6019 u116 116),Z2144,Z2144⟩,⟨(R u127 Z3152 127),Z6729,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4538 u112 112),Z7413,(R u65 Z233 65)⟩,⟨(R u26 Z1308 26),(R Z5255 u20 20),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2351,Z6154,Z2351,Z2351⟩,⟨(R u127 Z3292 127),(R Z6881 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z481,Z4812,Z7574,Z481⟩,⟨(R u26 Z1506 26),(R Z5503 u112 112),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2551 49),Z6316,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3547,(R Z7031 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z747 79),(R Z4961 u76 76),Z7708,(R u79 Z747 79)⟩,⟨(R u38 Z1874 38),(R Z5819 u112 112),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2883 u40 40),(R Z6566 u122 122),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3765,Z7122,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4138 u78 78),(R (R Z7254 u82 82) u116 116),(R u1 Z44 1)⟩,⟨Z1167,(R Z5131 u78 78),Z1167,Z1167⟩,⟨Z2180,Z6054,Z2180,Z2180⟩,⟨Z3211,(R Z6752 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z320 15),(R Z4710 u112 112),(R Z7493 u88 88),(R u15 Z320 15)⟩,⟨Z1388,(R Z5297 u20 20),Z1388,Z1388⟩,⟨Z2380,(R Z6182 u82 82),Z2380,Z2380⟩,⟨Z3352,(R Z6906 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z556 79),Z4858,(R Z7602 u116 116),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5636,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6380 u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3596,(R (R Z7050 u82 82) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z765 15),(R Z4997 u76 76),Z7757,(R u15 Z765 15)⟩,⟨(R u38 Z1934 38),Z5850,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2958 113),(R Z6599 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3826,(R Z7149 u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4211 u20 20),(R (R Z7290 u82 82) u116 116),(R u65 Z117 65)⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z5176 u78 78),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2241,Z6094,Z2241,Z2241⟩,⟨(R u63 Z3237 63),(R Z6802 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z365,(R (R Z4747 u76 76) u112 112),(R (R Z7519 u88 88) u116 116),Z365⟩,⟨Z1427,(R Z5439 u112 112),Z1427,Z1427⟩,⟨(R u49 Z2510 49),(R Z6211 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3436,(R Z6957 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z634 15),Z4902,(R Z7640 u116 116),(R u15 Z634 15)⟩,⟨(R Z1656 u88 88),Z5691,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2745 113),(R Z6438 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3647,(R Z7081 u122 122),Z3647,Z3647⟩⟩,⟨⟨(R Z941 u20 20),(R Z5034 u76 76),(R Z7807 u122 122),(R Z941 u20 20)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5870 u112 112),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u63 Z3037 63),(R Z6664 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3875,(R (R Z7187 u82 82) u122 122),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4358,Z7343,(R u100 Z177 100)⟩,⟨(R u26 Z1292 26),(R Z5211 u20 20),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2318,Z6118,Z2318,Z2318⟩,⟨(R u127 Z3259 127),Z6829,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4773 u20 20),(R Z7540 u88 88),(R u65 Z434 65)⟩,⟨Z1479,Z5463,Z1479,Z1479⟩,⟨(R u113 Z2534 113),Z6244,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3496,(R Z6989 u116 116),Z3496,Z3496⟩⟩,⟨⟨Z695,(R (R Z4925 u20 20) u76 76),(R Z7677 u122 122),Z695⟩,⟨(R Z1786 u36 36),(R Z5734 u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2815 63),Z6534,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3704,Z7103,Z3704,Z3704⟩⟩,⟨⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5050 u76 76),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2121,Z5980,Z2121,Z2121⟩,⟨(R u44 Z3091 44),(R (R Z6706 u116 116) u122 122),(R u44 Z3091 44),(R u44 Z3091 44)⟩,⟨Z4022,(R (R Z7207 u82 82) u88 88),Z4022,Z4022⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33993 ok33993)
